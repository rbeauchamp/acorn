module

public import AcornContractsVerif.CurrentDivision
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Find

@[expose] public section

open Acorn
open Float.Model (Format totalExponent UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision

namespace AcornVerif.CurrentRounding

private theorem r_two_pos : (0 : ℝ) < 2 := zero_lt_two
private theorem r_one_lt_two : (1 : ℝ) < 2 := one_lt_two
private theorem r_one_le_two : (1 : ℝ) ≤ 2 := one_le_two
private theorem r_two_ne : (2 : ℝ) ≠ 0 := two_ne_zero
private theorem r_half_pos : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one zero_lt_two
private theorem r_half_lt_one : (1 / 2 : ℝ) < 1 :=
  (div_lt_one zero_lt_two).mpr one_lt_two
private theorem r_one_sub_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by
  rw [sub_eq_iff_eq_add, ← add_div, one_add_one_eq_two, div_self two_ne_zero]
private theorem r_zpow_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
private theorem r_zpow_nonneg (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k := le_of_lt (r_zpow_pos k)
private theorem r_pow_pos (n : Nat) : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n

private theorem r_zpow_nat_eq (n v : Nat) (h : 2 ^ n = v) : (2 : ℝ) ^ (n : Int) = (v : ℝ) := by
  rw [zpow_natCast, ← h, Nat.cast_pow, Nat.cast_ofNat]

private theorem r_zpow_neg_eq (n v : Nat) (h : 2 ^ n = v) :
    (2 : ℝ) ^ (-(n : Int)) = 1 / (v : ℝ) := by
  rw [zpow_neg, zpow_natCast, ← h, Nat.cast_pow, Nat.cast_ofNat, inv_eq_one_div]

private theorem r_div_two_eq (a b : Nat) (h : 2 * a = b) :
    (1 : ℝ) / (a : ℝ) / 2 = 1 / (b : ℝ) := by
  rw [div_div, mul_comm (a : ℝ) 2, ← Nat.cast_ofNat, ← Nat.cast_mul, h]

private theorem fmt64_exp : 1 < Format.binary64.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem fmt32_exp : 1 < Format.binary32.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem nat_lt_two_pow_real (n : Nat) : (n : ℝ) < (2 : ℝ) ^ n := by
  rw [← Nat.cast_ofNat, ← Nat.cast_pow]
  exact Nat.cast_lt.mpr Nat.lt_two_pow_self

theorem exists_binade (x : ℝ) (hx : x ≠ 0) :
    ∃ k : Int, (2 : ℝ) ^ k ≤ |x| ∧ |x| < (2 : ℝ) ^ (k + 1) := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  classical
  by_cases h1 : (1 : ℝ) ≤ |x|
  · have hex : ∃ n : Nat, |x| < (2 : ℝ) ^ n := by
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      exact ⟨N, lt_trans hN (nat_lt_two_pow_real N)⟩
    let n := Nat.find hex
    have hlt : |x| < (2 : ℝ) ^ n := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hlt
      exact not_lt.mpr h1 hlt
    have hprev : ¬ |x| < (2 : ℝ) ^ (n - 1) := Nat.find_min hex (by omega)
    refine ⟨((n - 1 : Nat) : Int), ?_, ?_⟩
    · rw [zpow_natCast]
      exact le_of_not_gt hprev
    · rw [show ((n - 1 : Nat) : Int) + 1 = (n : Int) by omega, zpow_natCast]
      exact hlt
  · have hlt1 : |x| < 1 := lt_of_not_ge h1
    have hex : ∃ n : Nat, (2 : ℝ) ^ (-(n : Int)) ≤ |x| := by
      obtain ⟨N, hN⟩ := exists_nat_gt |x|⁻¹
      have hN2 : |x|⁻¹ < (2 : ℝ) ^ N := lt_trans hN (nat_lt_two_pow_real N)
      refine ⟨N, ?_⟩
      rw [zpow_neg, zpow_natCast]
      have hmul : 1 < |x| * (2 : ℝ) ^ N := by
        rw [mul_comm]
        exact (inv_lt_iff_one_lt_mul₀ hpos).mp hN2
      exact le_of_lt ((inv_lt_iff_one_lt_mul₀ (r_pow_pos N)).mpr hmul)
    let n := Nat.find hex
    have hle : (2 : ℝ) ^ (-(n : Int)) ≤ |x| := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, Int.ofNat_zero, neg_zero, zpow_zero] at hle
      exact not_lt.mpr hle hlt1
    have hprev : ¬ (2 : ℝ) ^ (-((n - 1 : Nat) : Int)) ≤ |x| := Nat.find_min hex (by omega)
    refine ⟨-(n : Int), hle, ?_⟩
    rw [show -(n : Int) + 1 = -((n - 1 : Nat) : Int) by omega]
    exact lt_of_not_ge hprev

noncomputable def binade (x : ℝ) : Int :=
  if h : x = 0 then 0 else Classical.choose (exists_binade x h)

theorem binade_spec (x : ℝ) (hx : x ≠ 0) :
    (2 : ℝ) ^ binade x ≤ |x| ∧ |x| < (2 : ℝ) ^ (binade x + 1) := by
  unfold binade
  rw [dite_eq_right hx]
  exact Classical.choose_spec (exists_binade x hx)

theorem binade_eq_of_bounds (x : ℝ) (k : Int)
    (hlo : (2 : ℝ) ^ k ≤ |x|) (hhi : |x| < (2 : ℝ) ^ (k + 1)) :
    binade x = k := by
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlo
    exact not_lt.mpr hlo (r_zpow_pos k)
  have hs := binade_spec x hx
  have h1 : binade x < k + 1 :=
    (zpow_lt_zpow_iff_right₀ r_one_lt_two).mp (lt_of_le_of_lt hs.1 hhi)
  have h2 : k < binade x + 1 :=
    (zpow_lt_zpow_iff_right₀ r_one_lt_two).mp (lt_of_le_of_lt hlo hs.2)
  omega

theorem binade_neg (x : ℝ) : binade (-x) = binade x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · have hs := binade_spec x hx
    rw [← abs_neg x] at hs
    exact binade_eq_of_bounds (-x) (binade x) hs.1 hs.2

theorem binade_abs (x : ℝ) : binade |x| = binade x := by
  by_cases hx : x = 0
  · rw [hx, abs_zero]
  · have hs := binade_spec x hx
    rw [← abs_abs x] at hs
    exact binade_eq_of_bounds |x| (binade x) hs.1 hs.2

theorem binade_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : binade x ≤ binade y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hsx := binade_spec x (ne_of_gt hx)
  have hsy := binade_spec y (ne_of_gt hy)
  rw [abs_of_pos hx] at hsx
  rw [abs_of_pos hy] at hsy
  have hlt : (2 : ℝ) ^ binade x < (2 : ℝ) ^ (binade y + 1) :=
    lt_of_le_of_lt (le_trans hsx.1 hxy) hsy.2
  have hi : binade x < binade y + 1 := (zpow_lt_zpow_iff_right₀ r_one_lt_two).mp hlt
  omega

theorem binade_zpow (k : Int) : binade ((2 : ℝ) ^ k) = k :=
  binade_eq_of_bounds ((2 : ℝ) ^ k) k
    (by rw [abs_of_pos (r_zpow_pos k)])
    (by rw [abs_of_pos (r_zpow_pos k)]
        exact (zpow_lt_zpow_iff_right₀ r_one_lt_two).mpr (Int.lt_add_one_iff.mpr (Int.le_refl k)))

noncomputable def cexp (spec : Format) (x : ℝ) : Int :=
  if x = 0 then spec.minExponent else spec.targetExponent (binade x + 1)

theorem cexp_zero (spec : Format) : cexp spec 0 = spec.minExponent :=
  ite_eq_left rfl

theorem cexp_neg (spec : Format) (x : ℝ) : cexp spec (-x) = cexp spec x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · unfold cexp
    rw [ite_eq_right (neg_ne_zero.mpr hx), ite_eq_right hx, binade_neg]

theorem cexp_abs (spec : Format) (x : ℝ) : cexp spec |x| = cexp spec x := by
  by_cases hx : x = 0
  · rw [hx, abs_zero]
  · unfold cexp
    rw [ite_eq_right (abs_ne_zero.mpr hx), ite_eq_right hx, binade_abs]

theorem cexp_ge_minExponent (spec : Format) (x : ℝ) : spec.minExponent ≤ cexp spec x := by
  unfold cexp
  split
  · exact Int.le_refl _
  · exact Int.le_max_right _ _

theorem cexp_mono (spec : Format) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cexp spec x ≤ cexp spec y := by
  by_cases hx0 : x = 0
  · rw [hx0, cexp_zero]
    exact cexp_ge_minExponent spec y
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le hxpos hxy)
    simp only [cexp, hx0, hy0, ↓reduceIte, Format.targetExponent]
    have hb := binade_mono hxpos hxy
    omega

theorem cexp_zpow (spec : Format) (k : Int) :
    cexp spec ((2 : ℝ) ^ k) = spec.targetExponent (k + 1) := by
  unfold cexp
  rw [ite_eq_right (zpow_ne_zero k r_two_ne), binade_zpow]

noncomputable def ulp (spec : Format) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ cexp spec x

theorem ulp_pos (spec : Format) (x : ℝ) : 0 < ulp spec x := r_zpow_pos _

theorem ulp_neg (spec : Format) (x : ℝ) : ulp spec (-x) = ulp spec x :=
  congrArg ((2 : ℝ) ^ ·) (cexp_neg spec x)

theorem ulp_abs (spec : Format) (x : ℝ) : ulp spec |x| = ulp spec x :=
  congrArg ((2 : ℝ) ^ ·) (cexp_abs spec x)

theorem ulp_mono (spec : Format) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ulp spec x ≤ ulp spec y :=
  zpow_le_zpow_right₀ r_one_le_two (cexp_mono spec hx hxy)

theorem ulp_zpow (spec : Format) (k : Int) :
    ulp spec ((2 : ℝ) ^ k) = (2 : ℝ) ^ spec.targetExponent (k + 1) :=
  congrArg ((2 : ℝ) ^ ·) (cexp_zpow spec k)

noncomputable def nearestEvenInt (s : ℝ) : Int :=
  if s - (⌊s⌋ : ℝ) < 1 / 2 then ⌊s⌋
  else if 1 / 2 < s - (⌊s⌋ : ℝ) then ⌊s⌋ + 1
  else if ⌊s⌋ % 2 = 0 then ⌊s⌋ else ⌊s⌋ + 1

theorem nearestEvenInt_int (n : Int) : nearestEvenInt (n : ℝ) = n := by
  unfold nearestEvenInt
  rw [Int.floor_intCast, sub_self, ite_eq_left r_half_pos]

theorem nearestEvenInt_zero : nearestEvenInt 0 = 0 := by
  rw [← Int.cast_zero, nearestEvenInt_int]

theorem nearestEvenInt_eq_floor_of_frac_lt_half (s : ℝ) (h : s - (⌊s⌋ : ℝ) < 1 / 2) :
    nearestEvenInt s = ⌊s⌋ := by
  unfold nearestEvenInt
  rw [ite_eq_left h]

theorem nearestEvenInt_eq_ceil_of_frac_gt_half (s : ℝ) (h : 1 / 2 < s - (⌊s⌋ : ℝ)) :
    nearestEvenInt s = ⌊s⌋ + 1 := by
  unfold nearestEvenInt
  rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h]

theorem nearestEvenInt_bounds (s : ℝ) :
    ⌊s⌋ ≤ nearestEvenInt s ∧ nearestEvenInt s ≤ ⌊s⌋ + 1 := by
  unfold nearestEvenInt
  by_cases h1 : s - (⌊s⌋ : ℝ) < 1 / 2
  · rw [ite_eq_left h1]; exact ⟨Int.le_refl _, Int.le_add_of_nonneg_right (by omega)⟩
  · rw [ite_eq_right h1]
    by_cases h2 : 1 / 2 < s - (⌊s⌋ : ℝ)
    · rw [ite_eq_left h2]; exact ⟨Int.le_add_of_nonneg_right (by omega), Int.le_refl _⟩
    · rw [ite_eq_right h2]
      by_cases h3 : ⌊s⌋ % 2 = 0
      · rw [ite_eq_left h3]; exact ⟨Int.le_refl _, Int.le_add_of_nonneg_right (by omega)⟩
      · rw [ite_eq_right h3]; exact ⟨Int.le_add_of_nonneg_right (by omega), Int.le_refl _⟩

private theorem floor_add_one_sub (s : ℝ) : (⌊s⌋ : ℝ) + 1 - s = 1 - (s - (⌊s⌋ : ℝ)) := by
  rw [sub_sub_eq_add_sub, add_comm (1 : ℝ) (⌊s⌋ : ℝ), add_sub_assoc]

theorem nearestEvenInt_error (s : ℝ) : |(nearestEvenInt s : ℝ) - s| ≤ 1 / 2 := by
  have hf0 : 0 ≤ s - (⌊s⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hf1 : s - (⌊s⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)
  have hceil : ∀ h : 1 / 2 ≤ s - (⌊s⌋ : ℝ), |((⌊s⌋ + 1 : Int) : ℝ) - s| ≤ 1 / 2 := fun h => by
    rw [Int.cast_add, Int.cast_one, floor_add_one_sub, abs_of_nonneg (sub_nonneg.mpr hf1.le)]
    exact (sub_le_sub_left h 1).trans_eq r_one_sub_half
  unfold nearestEvenInt
  by_cases h1 : s - (⌊s⌋ : ℝ) < 1 / 2
  · rw [ite_eq_left h1, abs_sub_comm, abs_of_nonneg hf0]; exact h1.le
  · rw [ite_eq_right h1]
    by_cases h2 : 1 / 2 < s - (⌊s⌋ : ℝ)
    · rw [ite_eq_left h2]; exact hceil h2.le
    · rw [ite_eq_right h2]
      by_cases h3 : ⌊s⌋ % 2 = 0
      · rw [ite_eq_left h3, abs_sub_comm, abs_of_nonneg hf0]; exact le_of_not_gt h2
      · rw [ite_eq_right h3]; exact hceil (le_of_not_gt h1)

theorem nearestEvenInt_neg (s : ℝ) : nearestEvenInt (-s) = -nearestEvenInt s := by
  by_cases hint : s = (⌊s⌋ : ℝ)
  · conv_lhs => rw [hint, ← Int.cast_neg]
    rw [nearestEvenInt_int]
    conv_rhs => rw [hint]
    rw [nearestEvenInt_int]
  · have hlo : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) (Ne.symm hint)
    have hhi : s < (⌊s⌋ : ℝ) + 1 := Int.lt_floor_add_one s
    have hfl : ⌊-s⌋ = -⌊s⌋ - 1 := by
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_neg, Int.cast_one, sub_add_cancel]
      exact ⟨by rw [← neg_add', neg_le_neg_iff]; exact hhi.le, neg_lt_neg hlo⟩
    have hfrac : -s - ((-⌊s⌋ - 1 : Int) : ℝ) = 1 - (s - (⌊s⌋ : ℝ)) := by
      rw [Int.cast_sub, Int.cast_neg, Int.cast_one, sub_sub_eq_add_sub,
        sub_neg_eq_add, sub_sub_eq_add_sub, add_comm (-s) 1, add_assoc,
        add_comm (-s) (⌊s⌋ : ℝ), ← add_assoc, ← sub_eq_add_neg]
    unfold nearestEvenInt
    rw [hfl, hfrac]
    by_cases h1 : s - (⌊s⌋ : ℝ) < 1 / 2
    · have hgt : 1 / 2 < 1 - (s - (⌊s⌋ : ℝ)) := r_one_sub_half ▸ sub_lt_sub_left h1 1
      rw [ite_eq_left h1, ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt]
      omega
    · by_cases h2 : 1 / 2 < s - (⌊s⌋ : ℝ)
      · have hlt : 1 - (s - (⌊s⌋ : ℝ)) < 1 / 2 := r_one_sub_half ▸ sub_lt_sub_left h2 1
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hlt]
        omega
      · have heqHalf : s - (⌊s⌋ : ℝ) = 1 / 2 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        have hcomp : 1 - (s - (⌊s⌋ : ℝ)) = 1 / 2 := by rw [heqHalf, r_one_sub_half]
        rw [ite_eq_right h1, ite_eq_right h2, hcomp, ite_eq_right (lt_irrefl _),
          ite_eq_right (lt_irrefl _)]
        by_cases heven : ⌊s⌋ % 2 = 0
        · rw [ite_eq_left heven, ite_eq_right (by omega)]; omega
        · rw [ite_eq_right heven, ite_eq_left (by omega)]; omega

theorem nearestEvenInt_mono {s t : ℝ} (h : s ≤ t) : nearestEvenInt s ≤ nearestEvenInt t := by
  have hf : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_mono h
  by_cases heq : ⌊s⌋ = ⌊t⌋
  · have hsub : s - (⌊t⌋ : ℝ) ≤ t - (⌊t⌋ : ℝ) := sub_le_sub_right h _
    unfold nearestEvenInt
    rw [heq]
    by_cases h1 : s - (⌊t⌋ : ℝ) < 1 / 2
    · rw [ite_eq_left h1]
      exact (nearestEvenInt_bounds t).1
    · by_cases h2 : 1 / 2 < s - (⌊t⌋ : ℝ)
      · have htgt : 1 / 2 < t - (⌊t⌋ : ℝ) := lt_of_lt_of_le h2 hsub
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (not_lt_of_gt htgt), ite_eq_left htgt]
      · rw [ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (not_lt_of_ge (le_trans (le_of_not_gt h1) hsub))]
        by_cases ht2 : 1 / 2 < t - (⌊t⌋ : ℝ)
        · rw [ite_eq_left ht2]
          by_cases he : ⌊t⌋ % 2 = 0
          · rw [ite_eq_left he]; omega
          · rw [ite_eq_right he]
        · rw [ite_eq_right ht2]
  · have bs := nearestEvenInt_bounds s
    have bt := nearestEvenInt_bounds t
    omega

theorem nearestEvenInt_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ nearestEvenInt s := by
  rw [← nearestEvenInt_zero]
  exact nearestEvenInt_mono hs

noncomputable def roundNearestEven (spec : Format) (x : ℝ) : ℝ :=
  (nearestEvenInt (x * (2 : ℝ) ^ (-cexp spec x)) : ℝ) * (2 : ℝ) ^ cexp spec x

theorem roundNearestEven_zero (spec : Format) : roundNearestEven spec 0 = 0 := by
  unfold roundNearestEven
  rw [zero_mul, nearestEvenInt_zero, Int.cast_zero, zero_mul]

theorem roundNearestEven_neg (spec : Format) (x : ℝ) :
    roundNearestEven spec (-x) = -roundNearestEven spec x := by
  unfold roundNearestEven
  rw [cexp_neg, neg_mul, nearestEvenInt_neg, Int.cast_neg, neg_mul]

theorem roundNearestEven_nonneg (spec : Format) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ roundNearestEven spec x := by
  unfold roundNearestEven
  have h1 : (0 : ℝ) ≤ (nearestEvenInt (x * (2 : ℝ) ^ (-cexp spec x)) : ℝ) :=
    Int.cast_nonneg (nearestEvenInt_nonneg (mul_nonneg hx (r_zpow_nonneg _)))
  exact mul_nonneg h1 (r_zpow_nonneg _)

theorem roundNearestEven_half_ulp (spec : Format) (x : ℝ) :
    |roundNearestEven spec x - x| ≤ ulp spec x / 2 := by
  unfold roundNearestEven ulp
  set e := cexp spec x
  have hp : (0 : ℝ) < (2 : ℝ) ^ e := r_zpow_pos e
  have hrewrite :
      (nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e - x =
        ((nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) - x * (2 : ℝ) ^ (-e)) * (2 : ℝ) ^ e := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ r_two_ne, neg_add_cancel, zpow_zero, mul_one]
  rw [hrewrite, abs_mul, abs_of_pos hp]
  have herr := nearestEvenInt_error (x * (2 : ℝ) ^ (-e))
  exact (mul_le_mul_of_nonneg_right herr hp.le).trans_eq (by rw [one_div, inv_mul_eq_div])

private theorem zpow_mul_neg_eq_nat (k e : Int) (hk : e ≤ k) :
    (2 : ℝ) ^ k * (2 : ℝ) ^ (-e) = ((((2 ^ (k - e).toNat : Nat) : Int) : ℝ)) := by
  rw [← zpow_add₀ r_two_ne, show k + -e = ((k - e).toNat : Int) by omega, zpow_natCast,
    Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

private theorem nat_pow_mul_zpow_eq (k e : Int) (hk : e ≤ k) :
    (((2 ^ (k - e).toNat : Nat) : Int) : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ k := by
  rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ),
    ← zpow_add₀ r_two_ne, show ((k - e).toNat : Int) + e = k by omega]

private theorem roundNearestEven_le_zpow (spec : Format) {x : ℝ} {k : Int}
    (h : x ≤ (2 : ℝ) ^ k) (hk : cexp spec x ≤ k) :
    roundNearestEven spec x ≤ (2 : ℝ) ^ k := by
  unfold roundNearestEven
  set e := cexp spec x
  have hmul : x * (2 : ℝ) ^ (-e) ≤ (((2 ^ (k - e).toNat : Nat) : Int) : ℝ) := by
    rw [← zpow_mul_neg_eq_nat k e hk]
    exact mul_le_mul_of_nonneg_right h (r_zpow_nonneg (-e))
  have hm := nearestEvenInt_mono hmul
  rw [nearestEvenInt_int] at hm
  exact (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hm) (r_zpow_nonneg e)).trans_eq
    (nat_pow_mul_zpow_eq k e hk)

private theorem zpow_le_roundNearestEven (spec : Format) {y : ℝ} {k : Int}
    (h : (2 : ℝ) ^ k ≤ y) (hk : cexp spec y ≤ k) :
    (2 : ℝ) ^ k ≤ roundNearestEven spec y := by
  unfold roundNearestEven
  set e := cexp spec y
  have hmul : (((2 ^ (k - e).toNat : Nat) : Int) : ℝ) ≤ y * (2 : ℝ) ^ (-e) := by
    rw [← zpow_mul_neg_eq_nat k e hk]
    exact mul_le_mul_of_nonneg_right h (r_zpow_nonneg (-e))
  have hm := nearestEvenInt_mono hmul
  rw [nearestEvenInt_int] at hm
  exact (nat_pow_mul_zpow_eq k e hk).symm.trans_le
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hm) (r_zpow_nonneg e))

theorem roundNearestEven_zpow (spec : Format) (k : Int) (hk : spec.minExponent ≤ k) :
    roundNearestEven spec ((2 : ℝ) ^ k) = (2 : ℝ) ^ k := by
  have hce : cexp spec ((2 : ℝ) ^ k) ≤ k := by
    rw [cexp_zpow]
    simp only [Format.targetExponent, Format.mantissaBits]
    omega
  exact le_antisymm (roundNearestEven_le_zpow spec le_rfl hce)
    (zpow_le_roundNearestEven spec le_rfl hce)

private theorem roundNearestEven_mono_nonneg (spec : Format) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    roundNearestEven spec x ≤ roundNearestEven spec y := by
  have hce : cexp spec x ≤ cexp spec y := cexp_mono spec hx hxy
  by_cases heq : cexp spec x = cexp spec y
  · unfold roundNearestEven
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right hxy (r_zpow_nonneg (-cexp spec y))
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (nearestEvenInt_mono hmul))
      (r_zpow_nonneg (cexp spec y))
  · have hlt : cexp spec x < cexp spec y := lt_of_le_of_ne hce heq
    have hmin_lt : spec.minExponent < cexp spec y :=
      lt_of_le_of_lt (cexp_ge_minExponent spec x) hlt
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, cexp_zero] at hmin_lt
      omega
    have hy_pos : 0 < y := lt_of_le_of_ne (le_trans hx hxy) (Ne.symm hy_ne)
    have hcy_eq : cexp spec y = binade y + 1 - spec.mantissaBits := by
      simp only [cexp, hy_ne, ↓reduceIte, Format.targetExponent] at hmin_lt ⊢
      omega
    have hcy_le : cexp spec y ≤ binade y := by
      rw [hcy_eq]
      simp only [Format.mantissaBits]
      omega
    have hsy := binade_spec y hy_ne
    rw [abs_of_pos hy_pos] at hsy
    have hx_le : x ≤ (2 : ℝ) ^ binade y := by
      by_cases hx0 : x = 0
      · rw [hx0]; exact r_zpow_nonneg _
      · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hbx_lt : binade x < binade y := by
          simp only [cexp, hx0, hy_ne, ↓reduceIte, Format.targetExponent] at hlt
          omega
        have hsx := binade_spec x hx0
        rw [abs_of_pos hx_pos] at hsx
        exact le_of_lt (lt_of_lt_of_le hsx.2
          (zpow_le_zpow_right₀ r_one_le_two (by omega)))
    exact le_trans (roundNearestEven_le_zpow spec hx_le (le_trans hce hcy_le))
      (zpow_le_roundNearestEven spec hsy.1 hcy_le)

theorem roundNearestEven_mono (spec : Format) {x y : ℝ} (hxy : x ≤ y) :
    roundNearestEven spec x ≤ roundNearestEven spec y := by
  by_cases hx : 0 ≤ x
  · exact roundNearestEven_mono_nonneg spec hx hxy
  · by_cases hy : 0 ≤ y
    · have h1 : roundNearestEven spec x ≤ 0 := by
        have h := roundNearestEven_nonneg spec (neg_nonneg.mpr (le_of_not_ge hx))
        rw [roundNearestEven_neg] at h
        exact neg_nonneg.mp h
      exact le_trans h1 (roundNearestEven_nonneg spec hy)
    · have hm := roundNearestEven_mono_nonneg spec (neg_nonneg.mpr (le_of_not_ge hy))
        (neg_le_neg hxy)
      rw [roundNearestEven_neg, roundNearestEven_neg] at hm
      exact neg_le_neg_iff.mp hm

theorem roundNearestEven_exact (spec : Format) (u : UnpackedFloat) (norm : ModelNormalized spec u) :
    roundNearestEven spec (unpackedValue u : ℝ) = (unpackedValue u : ℝ) := by
  cases u with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero _ =>
    change roundNearestEven spec ((0 : ℚ) : ℝ) = ((0 : ℚ) : ℝ)
    rw [Rat.cast_zero, roundNearestEven_zero]
  | finite sign mantissa exponent positive =>
    have hwin := model_positive_dyadic_window mantissa exponent positive
    have htarget := model_normalized_target spec sign mantissa exponent positive norm
    have habs_q := model_finite_abs sign mantissa exponent positive
    have habs : |(unpackedValue (.finite sign mantissa exponent positive) : ℝ)| =
        (mantissa : ℝ) * (2 : ℝ) ^ exponent := by
      have hc := congrArg (fun q : ℚ => (q : ℝ)) habs_q
      simpa only [Rat.cast_abs, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
        using hc
    have hbin : binade (unpackedValue (.finite sign mantissa exponent positive) : ℝ) =
        totalExponent mantissa exponent - 1 := by
      apply binade_eq_of_bounds
      · rw [habs]
        have h1 : (((2 : ℚ) ^ (totalExponent mantissa exponent - 1) : ℚ) : ℝ) ≤
            (((mantissa : ℚ) * (2 : ℚ) ^ exponent : ℚ) : ℝ) := Rat.cast_le.mpr hwin.1
        simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] using h1
      · rw [habs, show totalExponent mantissa exponent - 1 + 1 =
            totalExponent mantissa exponent by omega]
        have h2 : (((mantissa : ℚ) * (2 : ℚ) ^ exponent : ℚ) : ℝ) <
            (((2 : ℚ) ^ totalExponent mantissa exponent : ℚ) : ℝ) := Rat.cast_lt.mpr hwin.2
        simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] using h2
    have hne : (unpackedValue (.finite sign mantissa exponent positive) : ℝ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at habs
      have hpos : (0 : ℝ) < (mantissa : ℝ) * (2 : ℝ) ^ exponent :=
        mul_pos (Nat.cast_pos.mpr positive) (r_zpow_pos exponent)
      exact ne_of_lt hpos habs
    have hce : cexp spec (unpackedValue (.finite sign mantissa exponent positive) : ℝ) =
        exponent := by
      unfold cexp
      rw [ite_eq_right hne, hbin, show totalExponent mantissa exponent - 1 + 1 =
          totalExponent mantissa exponent by omega]
      exact htarget
    unfold roundNearestEven
    rw [hce]
    have hsign_apply : (signCoefficient sign : ℝ) * (mantissa : ℝ) =
        ((sign.apply mantissa : Int) : ℝ) := by
      cases sign
      · simp only [signCoefficient, Sign.apply, Rat.cast_neg, Rat.cast_one, Int.cast_neg,
          Int.cast_natCast, neg_one_mul]
      · simp only [signCoefficient, Sign.apply, Rat.cast_one, Int.cast_natCast, one_mul]
    have hval : (unpackedValue (.finite sign mantissa exponent positive) : ℝ) *
        (2 : ℝ) ^ (-exponent) = ((sign.apply mantissa : Int) : ℝ) := by
      simp only [unpackedValue, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
      rw [mul_assoc, ← zpow_add₀ r_two_ne, add_neg_cancel, zpow_zero, mul_one, hsign_apply]
    rw [hval, nearestEvenInt_int]
    simp only [unpackedValue, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat,
      ← hsign_apply]

theorem canonical64 (value : Binary64) (finite : value.Finite) :
    (decoded64 value).isFinite = true ∧ ModelNormalized Format.binary64 (decoded64 value) ∧
      ModelFits Format.binary64 (decoded64 value) :=
  ⟨(model_decoded64_finite value).mpr finite,
    model_unpack_format Format.binary64 fmt64_exp value.bits.toBitVec
      ((model_decoded64_finite value).mpr finite)⟩

theorem canonical32 (value : Binary32) (finite : value.Finite) :
    (decoded32 value).isFinite = true ∧ ModelNormalized Format.binary32 (decoded32 value) ∧
      ModelFits Format.binary32 (decoded32 value) :=
  ⟨(model_decoded32_finite value).mpr finite,
    model_unpack_format Format.binary32 fmt32_exp value.bits.toBitVec
      ((model_decoded32_finite value).mpr finite)⟩

theorem roundNearestEven_exact64 (value : Binary64) (finite : value.Finite) :
    roundNearestEven Format.binary64 (numerical64 value : ℝ) = (numerical64 value : ℝ) :=
  roundNearestEven_exact Format.binary64 (decoded64 value) (canonical64 value finite).2.1

theorem roundNearestEven_exact32 (value : Binary32) (finite : value.Finite) :
    roundNearestEven Format.binary32 (numerical32 value : ℝ) = (numerical32 value : ℝ) :=
  roundNearestEven_exact Format.binary32 (decoded32 value) (canonical32 value finite).2.1

def AccuracyRepresents (m : Nat) (acc : Accuracy) (r : ℝ) : Prop :=
  match acc with
  | .exact => r = (m : ℝ)
  | .inexact .lt => (m : ℝ) < r ∧ r < (m : ℝ) + 1 / 2
  | .inexact .eq => r = (m : ℝ) + 1 / 2
  | .inexact .gt => (m : ℝ) + 1 / 2 < r ∧ r < (m : ℝ) + 1

def ExtendedRepresents (em : ExtendedMantissa) (r : ℝ) : Prop :=
  AccuracyRepresents em.mantissa em.accuracy r

theorem accuracyRepresents_bounds (m : Nat) (acc : Accuracy) (r : ℝ)
    (h : AccuracyRepresents m acc r) :
    (m : ℝ) ≤ r ∧ r < (m : ℝ) + 1 := by
  cases acc with
  | exact =>
    rw [AccuracyRepresents] at h
    exact ⟨h.ge, h.symm ▸ lt_add_of_pos_right (m : ℝ) zero_lt_one⟩
  | inexact ord =>
    cases ord with
    | lt =>
      rw [AccuracyRepresents] at h
      exact ⟨h.1.le, lt_trans h.2 (add_lt_add_right r_half_lt_one (m : ℝ))⟩
    | eq =>
      rw [AccuracyRepresents] at h
      exact ⟨h.symm ▸ le_add_of_nonneg_right r_half_pos.le,
        h.symm ▸ add_lt_add_right r_half_lt_one (m : ℝ)⟩
    | gt =>
      rw [AccuracyRepresents] at h
      exact ⟨le_of_lt (lt_trans (lt_add_of_pos_right (m : ℝ) r_half_pos) h.1), h.2⟩

theorem accuracy_roundToNearestEven_eq (m : Nat) (acc : Accuracy) (r : ℝ)
    (h : AccuracyRepresents m acc r) :
    ((acc.roundToNearestEven m : Nat) : Int) = nearestEvenInt r := by
  have hb := accuracyRepresents_bounds m acc r h
  have hfl : ⌊r⌋ = (m : Int) :=
    Int.floor_eq_iff.mpr
      ⟨by rw [Int.cast_natCast]; exact hb.1, by rw [Int.cast_natCast]; exact hb.2⟩
  unfold nearestEvenInt
  rw [hfl, Int.cast_natCast]
  cases acc with
  | exact =>
    rw [AccuracyRepresents] at h
    rw [ite_eq_left (by rw [h, sub_self]; exact r_half_pos)]
    rfl
  | inexact ord =>
    cases ord with
    | lt =>
      rw [AccuracyRepresents] at h
      rw [ite_eq_left (sub_lt_iff_lt_add'.mpr h.2)]
      rfl
    | eq =>
      rw [AccuracyRepresents] at h
      have hsub : r - (m : ℝ) = 1 / 2 := by rw [h, add_sub_cancel_left]
      rw [hsub, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      simp only [Accuracy.roundToNearestEven]
      by_cases he : m % 2 = 0
      · rw [ite_eq_left (by omega), he]; omega
      · rw [ite_eq_right (by omega), show m % 2 = 1 by omega]; omega
    | gt =>
      rw [AccuracyRepresents] at h
      have hgt : 1 / 2 < r - (m : ℝ) := lt_sub_iff_add_lt'.mpr h.1
      rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt]
      simp only [Accuracy.roundToNearestEven]
      omega

theorem ofMantissaAndAccuracy_represents (m : Nat) (acc : Accuracy) (r : ℝ)
    (h : AccuracyRepresents m acc r) :
    ExtendedRepresents (ExtendedMantissa.ofMantissaAndAccuracy m acc) r := by
  cases acc with
  | exact => exact h
  | inexact ord => cases ord <;> exact h

private theorem r_two_mul_add_one_div_two (q : ℝ) : (2 * q + 1) / 2 = q + 1 / 2 := by
  rw [add_div, mul_div_cancel_left₀ q r_two_ne]

private theorem r_two_mul_add_two_div_two (q : ℝ) : (2 * q + 2) / 2 = q + 1 := by
  rw [add_div, mul_div_cancel_left₀ q r_two_ne, div_self r_two_ne]

theorem shiftRightOne_represents (em : ExtendedMantissa) (r : ℝ)
    (h : ExtendedRepresents em r) :
    ExtendedRepresents em.shiftRightOne (r / 2) := by
  rcases em with ⟨m, rb, sb⟩
  have hdiv : (m : ℝ) = 2 * ((m / 2 : Nat) : ℝ) + ((m % 2 : Nat) : ℝ) := by
    have hnat : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
    have hcast := congrArg (fun n : Nat => (n : ℝ)) hnat
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
  set q : ℝ := ((m / 2 : Nat) : ℝ)
  have hqHalf := r_two_mul_add_one_div_two q
  have hqOne := r_two_mul_add_two_div_two q
  have h2q11 : 2 * q + 1 + 1 = 2 * q + 2 := by rw [add_assoc, one_add_one_eq_two]
  have hlt1 : ∀ {a b : ℝ}, a < b + 1 / 2 → a < b + 1 :=
    fun hab => lt_trans hab (add_lt_add_right r_half_lt_one _)
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have hrb : (m % 2 != 0) = false := by rw [h0]; rfl
    have hm2 : (m : ℝ) = 2 * q := by rw [hdiv, h0, Nat.cast_zero, add_zero]
    cases rb <;> cases sb
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.or_self,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [h, hm2, mul_div_cancel_left₀ q r_two_ne]
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.false_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [hm2] at h
      exact ⟨(lt_div_iff₀ r_two_pos).mpr (by rw [mul_comm]; exact h.1),
        hqHalf ▸ div_lt_div_of_pos_right (hlt1 h.2) r_two_pos⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [h, hm2]
      exact ⟨(lt_div_iff₀ r_two_pos).mpr (by rw [mul_comm]; exact lt_add_of_pos_right _ r_half_pos),
        hqHalf ▸ div_lt_div_of_pos_right (add_lt_add_right r_half_lt_one _) r_two_pos⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [hm2] at h
      exact ⟨(lt_div_iff₀ r_two_pos).mpr
          (by rw [mul_comm]; exact lt_trans (lt_add_of_pos_right _ r_half_pos) h.1),
        hqHalf ▸ div_lt_div_of_pos_right h.2 r_two_pos⟩
  · have hrb : (m % 2 != 0) = true := by rw [h1]; rfl
    have hm2 : (m : ℝ) = 2 * q + 1 := by rw [hdiv, h1, Nat.cast_one]
    cases rb <;> cases sb
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.or_self,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [h, hm2, hqHalf]
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.false_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [hm2] at h
      exact ⟨hqHalf ▸ div_lt_div_of_pos_right h.1 r_two_pos,
        hqOne ▸ div_lt_div_of_pos_right (h2q11 ▸ hlt1 h.2) r_two_pos⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [h, hm2]
      exact ⟨hqHalf ▸ div_lt_div_of_pos_right (lt_add_of_pos_right _ r_half_pos) r_two_pos,
        hqOne ▸ div_lt_div_of_pos_right
          (h2q11 ▸ add_lt_add_right r_half_lt_one (2 * q + 1)) r_two_pos⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [hm2] at h
      exact ⟨hqHalf ▸ div_lt_div_of_pos_right
          (lt_trans (lt_add_of_pos_right _ r_half_pos) h.1) r_two_pos,
        hqOne ▸ div_lt_div_of_pos_right (h2q11 ▸ h.2) r_two_pos⟩

theorem shiftRight_represents (em : ExtendedMantissa) (shift : Nat) (r : ℝ)
    (h : ExtendedRepresents em r) :
    ExtendedRepresents (em >>> shift) (r / (2 : ℝ) ^ shift) := by
  induction shift with
  | zero =>
    change ExtendedRepresents em (r / (2 : ℝ) ^ 0)
    rwa [pow_zero, div_one]
  | succ shift ih =>
    change ExtendedRepresents (ExtendedMantissa.shiftRightOne (em >>> shift)) _
    have hstep := shiftRightOne_represents (em >>> shift) (r / (2 : ℝ) ^ shift) ih
    rwa [div_div, ← pow_succ] at hstep

theorem accuracyOfFraction_represents (num den : Nat) (hden : 0 < den) :
    AccuracyRepresents (num / den) (accuracyOfFraction (num % den) den)
      ((num : ℝ) / (den : ℝ)) := by
  have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hrem_lt : num % den < den := Nat.mod_lt num hden
  have hdecomp :
      (num : ℝ) / (den : ℝ) = ((num / den : Nat) : ℝ) + (num % den : ℝ) / (den : ℝ) := by
    have hnat : num = den * (num / den) + num % den := (Nat.div_add_mod num den).symm
    have hr := congrArg (fun n : Nat => (n : ℝ)) hnat
    rw [Nat.cast_add, Nat.cast_mul] at hr
    rw [hr, add_div, mul_div_cancel_left₀ _ (ne_of_gt hden_r)]
  unfold accuracyOfFraction
  by_cases hrem : num % den = 0
  · rw [ite_eq_left hrem, AccuracyRepresents, hdecomp, hrem, Nat.cast_zero, zero_div, add_zero]
  · rw [ite_eq_right hrem]
    have hrem_pos : (0 : ℝ) < (num % den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem)
    have hrem_lt_r : (num % den : ℝ) < (den : ℝ) := Nat.cast_lt.mpr hrem_lt
    cases hcmp : compare (2 * (num % den)) den with
    | lt =>
      have hltr : 2 * (num % den : ℝ) < (den : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul]
        exact Nat.cast_lt.mpr (Nat.compare_eq_lt.mp hcmp)
      rw [AccuracyRepresents, hdecomp]
      refine ⟨lt_add_of_pos_right _ (div_pos hrem_pos hden_r), add_lt_add_right ?_ _⟩
      exact (div_lt_div_iff₀ hden_r r_two_pos).mpr (by rw [mul_comm, one_mul]; exact hltr)
    | eq =>
      have heqr : 2 * (num % den : ℝ) = (den : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul]
        exact congrArg (fun n : Nat => (n : ℝ)) (Nat.compare_eq_eq.mp hcmp)
      rw [AccuracyRepresents, hdecomp]
      have hhalf : (num % den : ℝ) / (den : ℝ) = 1 / 2 :=
        (div_eq_div_iff (ne_of_gt hden_r) r_two_ne).mpr (by rw [mul_comm, one_mul]; exact heqr)
      rw [hhalf]
    | gt =>
      have hgtr : (den : ℝ) < 2 * (num % den : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul]
        exact Nat.cast_lt.mpr (Nat.compare_eq_gt.mp hcmp)
      rw [AccuracyRepresents, hdecomp]
      refine ⟨add_lt_add_right ?_ _, add_lt_add_right ((div_lt_one hden_r).mpr hrem_lt_r) _⟩
      exact (div_lt_div_iff₀ r_two_pos hden_r).mpr (by rw [one_mul, mul_comm]; exact hgtr)

theorem unpackedValue_roundWithAccuracy_eq (spec : Format) (sign : Sign) (m : Nat) (e : Int)
    (acc : Accuracy) (r : ℝ) (hrep : AccuracyRepresents m acc r)
    (hready :
      if m = 0 then e ≤ spec.minExponent else e ≤ spec.targetExponent (totalExponent m e)) :
    (unpackedValue (roundWithAccuracy spec sign m e acc) : ℝ) =
      roundNearestEven spec ((signCoefficient sign : ℝ) * r * (2 : ℝ) ^ e) := by
  set x : ℝ := (signCoefficient sign : ℝ) * r * (2 : ℝ) ^ e
  have hsign_abs : |(signCoefficient sign : ℝ)| = 1 := by
    cases sign
    · simp only [signCoefficient, Rat.cast_neg, Rat.cast_one, abs_neg, abs_one]
    · simp only [signCoefficient, Rat.cast_one, abs_one]
  have hb := accuracyRepresents_bounds m acc r hrep
  have hr_nonneg : 0 ≤ r := le_trans (Nat.cast_nonneg m) hb.1
  have habs_x : |x| = r * (2 : ℝ) ^ e := by
    dsimp [x]
    rw [abs_mul, abs_mul, hsign_abs, one_mul, abs_of_nonneg hr_nonneg,
      abs_of_pos (r_zpow_pos e)]
  by_cases hr0 : r = 0
  · have hm0 : m = 0 :=
      Nat.cast_eq_zero.mp (le_antisymm (hr0 ▸ hb.1) (Nat.cast_nonneg m))
    have hacc : acc = .exact := by
      cases acc with
      | exact => rfl
      | inexact ord =>
        rw [hm0, hr0] at hrep
        cases ord with
        | lt =>
          rw [AccuracyRepresents, Nat.cast_zero] at hrep
          exact False.elim (lt_irrefl (0 : ℝ) hrep.1)
        | eq =>
          rw [AccuracyRepresents, Nat.cast_zero, zero_add] at hrep
          exact False.elim (ne_of_lt r_half_pos hrep)
        | gt =>
          rw [AccuracyRepresents, Nat.cast_zero, zero_add] at hrep
          exact False.elim (not_lt.mpr r_half_pos.le hrep.1)
    subst hm0 hacc
    have hx0 : x = 0 := by simp only [x, hr0, mul_zero, zero_mul]
    rw [hx0, roundNearestEven_zero, model_roundWithAccuracy_zero]
    change ((0 : ℚ) : ℝ) = 0
    exact Rat.cast_zero
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at habs_x
      exact ne_of_lt (mul_pos hr_pos (r_zpow_pos e)) habs_x
    have htarget_eq : spec.targetExponent (totalExponent m e) = cexp spec x := by
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0] at hready
        have hlt1 : r < 1 := by
          have h2 := hb.2
          rw [hm0, Nat.cast_zero, zero_add] at h2
          exact h2
        have hx_lt : |x| < (2 : ℝ) ^ spec.minExponent := by
          rw [habs_x]
          exact lt_of_lt_of_le
            ((mul_lt_mul_of_pos_right hlt1 (r_zpow_pos e)).trans_eq (one_mul _))
            (zpow_le_zpow_right₀ r_one_le_two hready)
        have hbin_lt : binade x < spec.minExponent :=
          (zpow_lt_zpow_iff_right₀ r_one_lt_two).mp
            (lt_of_le_of_lt (binade_spec x hx_ne).1 hx_lt)
        have hprec : 0 < spec.mantissaBits := by simp only [Format.mantissaBits]; omega
        simp only [cexp, hx_ne, ↓reduceIte, Format.targetExponent, totalExponent, hm0,
          Nat.log2_zero, Nat.cast_zero, zero_add]
        omega
      · have hlog := (Nat.log2_eq_iff hm0).mp rfl
        have hlo_r : (2 : ℝ) ^ ((m.log2 : Int) + e) ≤ |x| := by
          rw [habs_x, zpow_add₀ r_two_ne, zpow_natCast]
          have h1 : (2 : ℝ) ^ m.log2 ≤ (m : ℝ) := by
            rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr hlog.1
          exact mul_le_mul_of_nonneg_right (le_trans h1 hb.1) (r_zpow_nonneg e)
        have hhi_r : |x| < (2 : ℝ) ^ ((m.log2 : Int) + e + 1) := by
          rw [habs_x, show (m.log2 : Int) + e + 1 = ((m.log2 + 1 : Nat) : Int) + e by omega,
            zpow_add₀ r_two_ne, zpow_natCast]
          have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m.log2 + 1) := by
            have hc := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hlog.2)
            rwa [Nat.cast_succ, Nat.cast_pow, Nat.cast_ofNat] at hc
          exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hb.2 h2) (r_zpow_pos e)
        have hbin : binade x = (m.log2 : Int) + e := binade_eq_of_bounds x _ hlo_r hhi_r
        simp only [cexp, hx_ne, ↓reduceIte, hbin, totalExponent]
        congr 1
        omega
    have he_le : e ≤ cexp spec x := by
      rw [← htarget_eq]
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0] at hready
        have hprec : 0 < spec.mantissaBits := by simp only [Format.mantissaBits]; omega
        simp only [Format.targetExponent, totalExponent, hm0, Nat.log2_zero,
          Nat.cast_zero, zero_add]
        omega
      · rw [ite_eq_right hm0] at hready
        exact hready
    set shift := (cexp spec x - e).toNat
    have hshift_eq : (spec.targetExponent (totalExponent m e) - e).toNat = shift := by
      rw [htarget_eq]
    have he_plus : e + (shift : Int) = cexp spec x := by dsimp [shift]; omega
    have hval_q := model_round_accuracy_value spec sign m e acc
    dsimp only at hval_q
    rw [hval_q]
    have hfirst_e : (shiftToTargetExponent spec m e acc).2 = cexp spec x := by
      change e + (spec.targetExponent (totalExponent m e) - e).toNat = cexp spec x
      rw [hshift_eq, he_plus]
    have hrep_shift :=
      shiftRight_represents (ExtendedMantissa.ofMantissaAndAccuracy m acc) shift r
        (ofMantissaAndAccuracy_represents m acc r hrep)
    have hrounded_eq :
        (((shiftToTargetExponent spec m e acc).1.roundedMantissa : Nat) : Int) =
          nearestEvenInt (r / (2 : ℝ) ^ shift) := by
      change (((ExtendedMantissa.ofMantissaAndAccuracy m acc >>>
          (spec.targetExponent (totalExponent m e) - e).toNat).roundedMantissa : Nat) : Int) = _
      rw [hshift_eq]
      exact accuracy_roundToNearestEven_eq _ _ _ hrep_shift
    have hscaled : r / (2 : ℝ) ^ shift = r * (2 : ℝ) ^ e * (2 : ℝ) ^ (-cexp spec x) := by
      rw [div_eq_mul_inv, ← zpow_natCast (2 : ℝ) shift, ← zpow_neg, mul_assoc,
        ← zpow_add₀ r_two_ne]
      congr 2
      omega
    rw [hfirst_e]
    unfold roundNearestEven
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
    have hround_r :
        ((shiftToTargetExponent spec m e acc).1.roundedMantissa : ℝ) =
          (nearestEvenInt (r / (2 : ℝ) ^ shift) : ℝ) := by
      rw [← Int.cast_natCast, hrounded_eq]
    rw [hround_r, hscaled]
    cases sign with
    | positive =>
      simp only [x, signCoefficient, Rat.cast_one, one_mul]
    | negative =>
      simp only [x, signCoefficient, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul,
        nearestEvenInt_neg, Int.cast_neg]

theorem unpackedValue_round_eq (spec : Format) (sign : Sign) (m : Nat) (e : Int) :
    (unpackedValue (round spec sign m e) : ℝ) =
      roundNearestEven spec ((signCoefficient sign : ℝ) * (m : ℝ) * (2 : ℝ) ^ e) := by
  by_cases hm0 : m = 0
  · rw [hm0, model_round_zero]
    change ((0 : ℚ) : ℝ) = roundNearestEven spec ((signCoefficient sign : ℝ) * (0 : Nat) * _)
    rw [Rat.cast_zero, Nat.cast_zero, mul_zero, zero_mul, roundNearestEven_zero]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    set target := spec.targetExponent (totalExponent m e)
    set shift := (e - target).toNat
    have htotal : totalExponent (m * 2 ^ shift) (e - shift) = totalExponent m e := by
      simp only [totalExponent, model_log2_scaled_positive m shift hpos]
      omega
    have hready :
        e - shift ≤ spec.targetExponent (totalExponent (m * 2 ^ shift) (e - shift)) := by
      rw [htotal]
      dsimp [shift]
      omega
    have hm_ne : m * 2 ^ shift ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hpos (Nat.two_pow_pos shift))
    have hEq :
        round spec sign m e = roundWithAccuracy spec sign (m * 2 ^ shift) (e - shift) .exact := by
      change roundWithAccuracy spec sign (m <<< shift) (e - shift) .exact = _
      rw [Nat.shiftLeft_eq]
    rw [hEq, unpackedValue_roundWithAccuracy_eq spec sign (m * 2 ^ shift) (e - shift) .exact
      ((m * 2 ^ shift : Nat) : ℝ) rfl (by rw [ite_eq_right hm_ne]; exact hready)]
    congr 1
    have hp : (2 : ℝ) ^ shift * (2 : ℝ) ^ (e - (shift : Int)) = (2 : ℝ) ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ r_two_ne]
      congr 1
      omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
      mul_assoc ((signCoefficient sign : ℝ) * (m : ℝ)), hp]

theorem unpackedValue_normalize_eq (spec : Format) (m : Int) (e : Int) (zeroSign : Sign) :
    (unpackedValue (normalize spec m e zeroSign) : ℝ) =
      roundNearestEven spec ((m : ℝ) * (2 : ℝ) ^ e) := by
  unfold normalize
  split
  · rename_i hlt
    have hn : m < 0 := Int.compare_eq_lt.mp hlt
    rw [unpackedValue_round_eq]
    congr 1
    have hr : ((-m).toNat : ℝ) = -(m : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -m), Int.cast_neg]
    simp only [signCoefficient, Rat.cast_neg, Rat.cast_one, hr, neg_one_mul, neg_neg]
  · rename_i heq
    have hz : m = 0 := Int.compare_eq_eq.mp heq
    subst hz
    change ((0 : ℚ) : ℝ) = roundNearestEven spec (((0 : Int) : ℝ) * (2 : ℝ) ^ e)
    rw [Rat.cast_zero, Int.cast_zero, zero_mul, roundNearestEven_zero]
  · rename_i hgt
    have hp : 0 < m := Int.compare_eq_gt.mp hgt
    rw [unpackedValue_round_eq]
    congr 1
    have hr : (m.toNat : ℝ) = (m : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ m)]
    simp only [signCoefficient, Rat.cast_one, one_mul, hr]

theorem model_add_normalized (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right) :
    ModelNormalized spec (UnpackedFloat.add spec left right) := by
  cases left with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero ls =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero rs => cases ls <;> cases rs <;> trivial
    | finite _ _ _ _ => exact rightNormal
  | finite ls lm le _ =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ => exact leftNormal
    | finite rs rm re _ =>
      unfold UnpackedFloat.add
      dsimp only
      unfold normalize
      split
      · exact model_round_normalized _ _ _ _
      · trivial
      · exact model_round_normalized _ _ _ _

theorem model_sub_normalized (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right) :
    ModelNormalized spec (UnpackedFloat.sub spec left right) := by
  rw [model_sub_add_neg]
  exact model_add_normalized spec left (UnpackedFloat.neg right) leftNormal
    (model_neg_normalized spec right rightNormal)

theorem model_mul_normalized (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right) :
    ModelNormalized spec (UnpackedFloat.mul spec left right) := by
  cases left with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero _ =>
    cases right <;> first | contradiction | trivial
  | finite ls lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ => trivial
    | finite rs rm re rp =>
      have hready :=
        model_product_exponent_ready spec lm rm le re ls rs lp rp leftNormal rightNormal
      exact model_round_accuracy_normalized spec (ls * rs) (lm * rm) (le + re) .exact
        (Nat.mul_pos lp rp) hready

theorem model_div_normalized (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (nonzero : unpackedValue right ≠ 0) :
    ModelNormalized spec (UnpackedFloat.div spec left right) := by
  cases right with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero _ => exact False.elim (nonzero rfl)
  | finite rs rm re rp =>
    cases left with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ => trivial
    | finite ls lm le lp =>
      have hready := model_divCore_ready spec lm rm le re lp rp
      dsimp only at hready
      unfold UnpackedFloat.div
      dsimp only
      by_cases h0 : (divCore spec lm le rm re).1 = 0
      · rw [ite_eq_left h0] at hready
        rw [h0]
        exact model_round_accuracy_zero_normalized spec (ls / rs) _ _ hready
      · rw [ite_eq_right h0] at hready
        exact model_round_accuracy_normalized spec (ls / rs) _ _ _ (Nat.pos_of_ne_zero h0) hready

theorem unpackedValue_add_roundNearestEven (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right) :
    (unpackedValue (UnpackedFloat.add spec left right) : ℝ) =
      roundNearestEven spec ((unpackedValue left : ℝ) + (unpackedValue right : ℝ)) := by
  cases left with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero ls =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero rs =>
      cases ls <;> cases rs <;>
        exact (by
          change ((0 : ℚ) : ℝ) = roundNearestEven spec (((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ))
          rw [Rat.cast_zero, add_zero, roundNearestEven_zero])
    | finite rs rm re rp =>
      simp only [UnpackedFloat.add, unpackedValue, Rat.cast_zero, zero_add]
      exact (roundNearestEven_exact spec (.finite rs rm re rp) rightNormal).symm
  | finite ls lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ =>
      simp only [UnpackedFloat.add, unpackedValue, Rat.cast_zero, add_zero]
      exact (roundNearestEven_exact spec (.finite ls lm le lp) leftNormal).symm
    | finite rs rm re rp =>
      unfold UnpackedFloat.add
      dsimp only
      rw [unpackedValue_normalize_eq]
      congr 1
      let target := min le re
      have hl := model_decrease_dyadic_value ls lm le target (Int.min_le_left _ _)
      have hr := model_decrease_dyadic_value rs rm re target (Int.min_le_right _ _)
      have hsum_q :
          ((ls.apply (decreaseExponent lm le target).1 +
            rs.apply (decreaseExponent rm re target).1 : Int) : ℚ) * (2 : ℚ) ^ target =
            unpackedValue (.finite ls lm le lp) + unpackedValue (.finite rs rm re rp) := by
        rw [Int.cast_add, add_mul, hl, hr]
        rfl
      have hsum_r := congrArg (fun q : ℚ => (q : ℝ)) hsum_q
      rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_zpow, Rat.cast_ofNat, Rat.cast_add] at hsum_r
      exact hsum_r

theorem unpackedValue_sub_roundNearestEven (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right) :
    (unpackedValue (UnpackedFloat.sub spec left right) : ℝ) =
      roundNearestEven spec ((unpackedValue left : ℝ) - (unpackedValue right : ℝ)) := by
  rw [model_sub_add_neg, unpackedValue_add_roundNearestEven spec left (UnpackedFloat.neg right)
    leftNormal (model_neg_normalized spec right rightNormal), model_neg_value,
    Rat.cast_neg, sub_eq_add_neg]

theorem unpackedValue_mul_roundNearestEven (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right) :
    (unpackedValue (UnpackedFloat.mul spec left right) : ℝ) =
      roundNearestEven spec ((unpackedValue left : ℝ) * (unpackedValue right : ℝ)) := by
  cases left with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero _ =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ =>
      change ((0 : ℚ) : ℝ) = roundNearestEven spec (((0 : ℚ) : ℝ) * ((0 : ℚ) : ℝ))
      rw [Rat.cast_zero, zero_mul, roundNearestEven_zero]
    | finite _ _ _ _ =>
      change ((0 : ℚ) : ℝ) = roundNearestEven spec (((0 : ℚ) : ℝ) * _)
      rw [Rat.cast_zero, zero_mul, roundNearestEven_zero]
  | finite ls lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ =>
      change ((0 : ℚ) : ℝ) = roundNearestEven spec (_ * ((0 : ℚ) : ℝ))
      rw [Rat.cast_zero, mul_zero, roundNearestEven_zero]
    | finite rs rm re rp =>
      have hready :=
        model_product_exponent_ready spec lm rm le re ls rs lp rp leftNormal rightNormal
      have hne : lm * rm ≠ 0 := Nat.ne_of_gt (Nat.mul_pos lp rp)
      unfold UnpackedFloat.mul
      rw [unpackedValue_roundWithAccuracy_eq spec (ls * rs) (lm * rm) (le + re) .exact
        ((lm * rm : Nat) : ℝ) rfl (by rw [ite_eq_right hne]; exact hready)]
      congr 1
      have hq : signCoefficient (ls * rs) * ((lm * rm : Nat) : ℚ) * (2 : ℚ) ^ (le + re) =
          unpackedValue (.finite ls lm le lp) * unpackedValue (.finite rs rm re rp) := by
        rw [model_sign_product_value, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
        simp only [unpackedValue, Nat.cast_mul]
        ac_rfl
      have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat,
        Rat.cast_mul] at hr
      exact hr

theorem unpackedValue_div_roundNearestEven (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (nonzero : unpackedValue right ≠ 0) :
    (unpackedValue (UnpackedFloat.div spec left right) : ℝ) =
      roundNearestEven spec ((unpackedValue left : ℝ) / (unpackedValue right : ℝ)) := by
  cases right with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero _ => exact False.elim (nonzero rfl)
  | finite rs rm re rp =>
    cases left with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ =>
      change ((0 : ℚ) : ℝ) = roundNearestEven spec (((0 : ℚ) : ℝ) / _)
      rw [Rat.cast_zero, zero_div, roundNearestEven_zero]
    | finite ls lm le lp =>
      have hready := model_divCore_ready spec lm rm le re lp rp
      dsimp only at hready
      let target := min (le - re) (spec.targetExponent (totalExponent lm le - totalExponent rm re))
      let shift := (le - re - target).toNat
      let num := lm * 2 ^ shift
      have hcore :
          divCore spec lm le rm re = (num / rm, target, accuracyOfFraction (num % rm) rm) := by
        simp only [divCore, Nat.shiftLeft_eq, target, shift, num]
      have hrep : AccuracyRepresents (divCore spec lm le rm re).1 (divCore spec lm le rm re).2.2
          ((num : ℝ) / (rm : ℝ)) := by
        rw [hcore]
        exact accuracyOfFraction_represents num rm rp
      unfold UnpackedFloat.div
      dsimp only
      rw [unpackedValue_roundWithAccuracy_eq spec (ls / rs) _ _ _
        ((num : ℝ) / (rm : ℝ)) hrep hready]
      congr 1
      have hte : (divCore spec lm le rm re).2.1 = target := by rw [hcore]
      rw [hte]
      have hshifted : (shift : Int) + target = le - re := by
        have : target ≤ le - re := Int.min_le_left _ _
        dsimp [shift]
        omega
      have hpow : (2 : ℝ) ^ shift * (2 : ℝ) ^ target = (2 : ℝ) ^ (le - re) := by
        rw [← zpow_natCast, ← zpow_add₀ r_two_ne, hshifted]
      have hrat_r := congrArg (fun q : ℚ => (q : ℝ)) (model_signed_ratio ls rs lm rm le re)
      rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul,
        Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
        Rat.cast_zpow, Rat.cast_zpow, Rat.cast_zpow, Rat.cast_ofNat] at hrat_r
      have hnum_r : (num : ℝ) = (lm : ℝ) * (2 : ℝ) ^ shift := by
        dsimp [num]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hnum_r, mul_div_right_comm, ← mul_assoc (signCoefficient (ls / rs) : ℝ),
        mul_assoc ((signCoefficient (ls / rs) : ℝ) * ((lm : ℝ) / (rm : ℝ))), hpow]
      simp only [unpackedValue, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
      exact hrat_r.symm

private theorem model_fits_of_pack_finite (spec : Format) (u : UnpackedFloat)
    (norm : ModelNormalized spec u) (hfin : (unpack spec (pack spec u)).isFinite = true) :
    ModelFits spec u := by
  cases u with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero _ => trivial
  | finite sign mantissa exponent positive =>
    dsimp only [ModelFits]
    by_contra hnot
    have hge : 2 ^ spec.exponentBits ≤
        (exponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1 := by omega
    have hpack :
        pack spec (.finite sign mantissa exponent positive) = packedInfinity spec sign := by
      unfold pack
      exact ite_eq_left hge
    rw [hpack] at hfin
    unfold packedInfinity at hfin
    rw [model_unpack_components] at hfin
    simp only [↓reduceIte] at hfin
    split at hfin <;> cases hfin

theorem model_unpack_pack_of_finite (spec : Format) (u : UnpackedFloat)
    (norm : ModelNormalized spec u) (hfin : (unpack spec (pack spec u)).isFinite = true) :
    unpack spec (pack spec u) = u :=
  model_unpack_pack_normalized spec u norm (model_fits_of_pack_finite spec u norm hfin)

theorem model_pack_fits_iff (spec : Format) (u : UnpackedFloat) (norm : ModelNormalized spec u) :
    (unpack spec (pack spec u)).isFinite = true ↔ ModelFits spec u :=
  ⟨model_fits_of_pack_finite spec u norm, fun hfits => by
    rw [model_unpack_pack_normalized spec u norm hfits]
    exact model_normalized_finite spec u norm⟩

private theorem binary64_binop_roundNearestEven
    (opB : Binary64 → Binary64 → Binary64) (opU : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (opR : ℝ → ℝ → ℝ) (left right : Binary64)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (finite : (opB left right).Finite)
    (hpack : decoded64 (opB left right) =
      unpack Format.binary64 (pack Format.binary64
        (opU (Float.Model.ofBits left.bits).unpack (Float.Model.ofBits right.bits).unpack)))
    (hnorm : ModelNormalized Format.binary64 (opU (decoded64 left) (decoded64 right)))
    (hval : (unpackedValue (opU (decoded64 left) (decoded64 right)) : ℝ) =
      roundNearestEven Format.binary64
        (opR (unpackedValue (decoded64 left) : ℝ) (unpackedValue (decoded64 right) : ℝ))) :
    ((numerical64 (opB left right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 (opR (numerical64 left : ℝ) (numerical64 right : ℝ)) := by
  have hdec_fin : (decoded64 (opB left right)).isFinite = true :=
    (model_decoded64_finite _).mpr finite
  have hdec_eq : decoded64 (opB left right) =
      unpack Format.binary64 (pack Format.binary64 (opU (decoded64 left) (decoded64 right))) := by
    rw [hpack, model_ofBits64_decoded left leftFinite, model_ofBits64_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary64 _ hnorm hdec_fin
  unfold numerical64
  rw [hdec_eq, hunpack]
  exact hval

private theorem binary32_binop_roundNearestEven
    (opB : Binary32 → Binary32 → Binary32) (opU : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (opR : ℝ → ℝ → ℝ) (left right : Binary32)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (finite : (opB left right).Finite)
    (hpack : decoded32 (opB left right) =
      unpack Format.binary32 (pack Format.binary32
        (opU (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack)))
    (hnorm : ModelNormalized Format.binary32 (opU (decoded32 left) (decoded32 right)))
    (hval : (unpackedValue (opU (decoded32 left) (decoded32 right)) : ℝ) =
      roundNearestEven Format.binary32
        (opR (unpackedValue (decoded32 left) : ℝ) (unpackedValue (decoded32 right) : ℝ))) :
    ((numerical32 (opB left right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 (opR (numerical32 left : ℝ) (numerical32 right : ℝ)) := by
  have hdec_fin : (decoded32 (opB left right)).isFinite = true :=
    (model_decoded32_finite _).mpr finite
  have hdec_eq : decoded32 (opB left right) =
      unpack Format.binary32 (pack Format.binary32 (opU (decoded32 left) (decoded32 right))) := by
    rw [hpack, model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary32 _ hnorm hdec_fin
  unfold numerical32
  rw [hdec_eq, hunpack]
  exact hval

theorem binary64_add_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite) :
    ((numerical64 (left.add right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) + (numerical64 right : ℝ)) :=
  let ln := (canonical64 left leftFinite).2.1
  let rn := (canonical64 right rightFinite).2.1
  binary64_binop_roundNearestEven Binary64.add (UnpackedFloat.add Format.binary64) (· + ·)
    left right leftFinite rightFinite finite rfl
    (model_add_normalized Format.binary64 _ _ ln rn)
    (unpackedValue_add_roundNearestEven Format.binary64 _ _ ln rn)

theorem binary64_sub_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite) :
    ((numerical64 (left.sub right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) - (numerical64 right : ℝ)) :=
  let ln := (canonical64 left leftFinite).2.1
  let rn := (canonical64 right rightFinite).2.1
  binary64_binop_roundNearestEven Binary64.sub (UnpackedFloat.sub Format.binary64) (· - ·)
    left right leftFinite rightFinite finite rfl
    (model_sub_normalized Format.binary64 _ _ ln rn)
    (unpackedValue_sub_roundNearestEven Format.binary64 _ _ ln rn)

theorem binary64_mul_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite) :
    ((numerical64 (left.mul right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) * (numerical64 right : ℝ)) :=
  let ln := (canonical64 left leftFinite).2.1
  let rn := (canonical64 right rightFinite).2.1
  binary64_binop_roundNearestEven Binary64.mul (UnpackedFloat.mul Format.binary64) (· * ·)
    left right leftFinite rightFinite finite rfl
    (model_mul_normalized Format.binary64 _ _ ln rn)
    (unpackedValue_mul_roundNearestEven Format.binary64 _ _ ln rn)

theorem binary64_div_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (nonzero : numerical64 right ≠ 0)
    (finite : (left.div right).Finite) :
    ((numerical64 (left.div right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) / (numerical64 right : ℝ)) :=
  let ln := (canonical64 left leftFinite).2.1
  let rn := (canonical64 right rightFinite).2.1
  binary64_binop_roundNearestEven Binary64.div (UnpackedFloat.div Format.binary64) (· / ·)
    left right leftFinite rightFinite finite rfl
    (model_div_normalized Format.binary64 _ _ ln rn nonzero)
    (unpackedValue_div_roundNearestEven Format.binary64 _ _ ln rn nonzero)

theorem binary32_add_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite) :
    ((numerical32 (left.add right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) + (numerical32 right : ℝ)) :=
  let ln := (canonical32 left leftFinite).2.1
  let rn := (canonical32 right rightFinite).2.1
  binary32_binop_roundNearestEven Binary32.add (UnpackedFloat.add Format.binary32) (· + ·)
    left right leftFinite rightFinite finite rfl
    (model_add_normalized Format.binary32 _ _ ln rn)
    (unpackedValue_add_roundNearestEven Format.binary32 _ _ ln rn)

theorem binary32_sub_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite) :
    ((numerical32 (left.sub right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) - (numerical32 right : ℝ)) :=
  let ln := (canonical32 left leftFinite).2.1
  let rn := (canonical32 right rightFinite).2.1
  binary32_binop_roundNearestEven Binary32.sub (UnpackedFloat.sub Format.binary32) (· - ·)
    left right leftFinite rightFinite finite rfl
    (model_sub_normalized Format.binary32 _ _ ln rn)
    (unpackedValue_sub_roundNearestEven Format.binary32 _ _ ln rn)

theorem binary32_mul_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite) :
    ((numerical32 (left.mul right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) * (numerical32 right : ℝ)) :=
  let ln := (canonical32 left leftFinite).2.1
  let rn := (canonical32 right rightFinite).2.1
  binary32_binop_roundNearestEven Binary32.mul (UnpackedFloat.mul Format.binary32) (· * ·)
    left right leftFinite rightFinite finite rfl
    (model_mul_normalized Format.binary32 _ _ ln rn)
    (unpackedValue_mul_roundNearestEven Format.binary32 _ _ ln rn)

theorem binary32_div_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (nonzero : numerical32 right ≠ 0)
    (finite : (left.div right).Finite) :
    ((numerical32 (left.div right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) / (numerical32 right : ℝ)) :=
  let ln := (canonical32 left leftFinite).2.1
  let rn := (canonical32 right rightFinite).2.1
  binary32_binop_roundNearestEven Binary32.div (UnpackedFloat.div Format.binary32) (· / ·)
    left right leftFinite rightFinite finite rfl
    (model_div_normalized Format.binary32 _ _ ln rn nonzero)
    (unpackedValue_div_roundNearestEven Format.binary32 _ _ ln rn nonzero)

private theorem roundAt_error_of_bound (spec : Format) (x : ℝ)
    (k m : Nat) (b u e : Nat)
    (hb : 2 ^ k = b) (hexp : spec.targetExponent ((k : Int) + 1) = -(m : Int))
    (hu : 2 ^ m = u) (he : 2 * u = e) (bound : |x| ≤ (b : ℝ)) :
    |roundNearestEven spec x - x| ≤ 1 / (e : ℝ) := by
  have half := roundNearestEven_half_ulp spec x
  have spacing : ulp spec x ≤ 1 / (u : ℝ) := by
    rw [← ulp_abs]
    have h1 := ulp_mono spec (abs_nonneg x)
      ((r_zpow_nat_eq k b hb).symm ▸ bound)
    rwa [ulp_zpow, hexp, r_zpow_neg_eq m u hu] at h1
  exact le_trans half ((div_le_div_of_nonneg_right spacing zero_le_two).trans_eq
    (r_div_two_eq u e he))

theorem roundAt64_error (x : ℝ) (bound : |x| ≤ 65536) :
    |roundNearestEven Format.binary64 x - x| ≤ 1 / 137438953472 :=
  roundAt_error_of_bound Format.binary64 x 16 36 65536 68719476736 137438953472
    rfl rfl rfl rfl bound

private theorem rat_abs_sub_le_inv (q1 q2 : ℚ) (n : Nat)
    (h : |(q1 : ℝ) - (q2 : ℝ)| ≤ 1 / (n : ℝ)) :
    |q1 - q2| ≤ 1 / (n : ℚ) := by
  refine (Rat.cast_le (K := ℝ)).mp ?_
  rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]

private theorem rat_abs_le_nat_to_real (q : ℚ) (n : Nat) (h : |q| ≤ (n : ℚ)) :
    |(q : ℝ)| ≤ (n : ℝ) := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr h
  rwa [Rat.cast_abs, Rat.cast_natCast] at h1

theorem binary64_div_half_unit_error (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (nonzero : numerical64 right ≠ 0)
    (bound : |numerical64 left / numerical64 right| ≤ 65536) :
    (left.div right).Finite ∧
      |numerical64 (left.div right) - numerical64 left / numerical64 right| ≤
        1 / 137438953472 := by
  have finite := (binary64_div_finite_error left right leftFinite rightFinite nonzero bound).1
  refine ⟨finite, rat_abs_sub_le_inv _ _ 137438953472 ?_⟩
  have rounded := binary64_div_roundNearestEven left right leftFinite rightFinite nonzero finite
  have realBound := rat_abs_le_nat_to_real _ 65536 bound
  rw [Rat.cast_div] at realBound ⊢
  rw [rounded]
  exact roundAt64_error _ realBound

theorem roundAt32_error_unit (x : ℝ) (bound : |x| ≤ 128) :
    |roundNearestEven Format.binary32 x - x| ≤ 1 / 131072 :=
  roundAt_error_of_bound Format.binary32 x 7 16 128 65536 131072
    rfl rfl rfl rfl bound

theorem roundAt32_error_sum (x : ℝ) (bound : |x| ≤ 8192) :
    |roundNearestEven Format.binary32 x - x| ≤ 1 / 2048 :=
  roundAt_error_of_bound Format.binary32 x 13 10 8192 1024 2048
    rfl rfl rfl rfl bound

theorem roundAt32_relative (x : ℝ) :
    |roundNearestEven Format.binary32 x - x| ≤ |x| / 16777216 + 1 / 2 ^ 150 := by
  by_cases zero : x = 0
  · rw [zero, roundNearestEven_zero, sub_self, abs_zero, zero_div, zero_add]
    exact div_nonneg zero_le_one (le_of_lt (r_pow_pos 150))
  have half := roundNearestEven_half_ulp Format.binary32 x
  have ulpEq : ulp Format.binary32 x = (2 : ℝ) ^ max (binade x + 1 - 24) (-149 : Int) := by
    simp only [ulp, cexp, zero, ↓reduceIte, Format.targetExponent, Format.mantissaBits,
      Format.minExponent]
    rfl
  have h149 : (2 : ℝ) ^ (-149 : Int) = 1 / 2 ^ 149 := by
    change (2 : ℝ) ^ (-(149 : Nat) : Int) = _
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
  have ulpBound : ulp Format.binary32 x ≤ |x| / 8388608 + 1 / 2 ^ 149 := by
    rw [ulpEq]
    by_cases subnormal : binade x + 1 - 24 ≤ -149
    · rw [max_eq_right subnormal, h149]
      exact le_add_of_nonneg_left (div_nonneg (abs_nonneg x) (Nat.cast_nonneg 8388608))
    · rw [max_eq_left (le_of_lt (not_le.mp subnormal))]
      have hlo := (binade_spec x zero).1
      have shift : (2 : ℝ) ^ (binade x + 1 - 24) = (2 : ℝ) ^ binade x / 8388608 := by
        rw [show binade x + 1 - 24 = binade x + (-(23 : Nat) : Int) by omega,
          zpow_add₀ r_two_ne, r_zpow_neg_eq 23 8388608 rfl, Nat.cast_ofNat, mul_one_div]
      rw [shift]
      exact le_add_of_le_of_nonneg
        (div_le_div_of_nonneg_right hlo (Nat.cast_nonneg 8388608))
        (div_nonneg zero_le_one (le_of_lt (r_pow_pos 149)))
  have hDiv := div_le_div_of_nonneg_right ulpBound zero_le_two
  rw [add_div, div_div, div_div, ← pow_succ] at hDiv
  have hMul : (8388608 : ℝ) * 2 = 16777216 := by
    change ((8388608 : Nat) : ℝ) * ((2 : Nat) : ℝ) = ((16777216 : Nat) : ℝ)
    rw [← Nat.cast_mul]
  rw [hMul] at hDiv
  exact le_trans half hDiv

private theorem rat_rel_of_real (q1 q2 : ℚ)
    (h : |(q1 : ℝ) - (q2 : ℝ)| ≤ |(q2 : ℝ)| / 16777216 + 1 / 2 ^ 150) :
    |q1 - q2| ≤ |q2| / 16777216 + 1 / 2 ^ 150 := by
  refine (Rat.cast_le (K := ℝ)).mp ?_
  rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_abs, Rat.cast_ofNat,
    Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]

theorem binary32_add_relative (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite) :
    |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤
      |numerical32 left + numerical32 right| / 16777216 + 1 / 2 ^ 150 := by
  refine rat_rel_of_real _ _ ?_
  rw [binary32_add_roundNearestEven left right leftFinite rightFinite finite, Rat.cast_add]
  exact roundAt32_relative _

theorem binary32_sub_relative (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite) :
    |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤
      |numerical32 left - numerical32 right| / 16777216 + 1 / 2 ^ 150 := by
  refine rat_rel_of_real _ _ ?_
  rw [binary32_sub_roundNearestEven left right leftFinite rightFinite finite, Rat.cast_sub]
  exact roundAt32_relative _

theorem binary32_mul_relative (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite) :
    |numerical32 (left.mul right) - numerical32 left * numerical32 right| ≤
      |numerical32 left * numerical32 right| / 16777216 + 1 / 2 ^ 150 := by
  refine rat_rel_of_real _ _ ?_
  rw [binary32_mul_roundNearestEven left right leftFinite rightFinite finite, Rat.cast_mul]
  exact roundAt32_relative _

theorem binary32_mul_unit_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite)
    (bound : |numerical32 left * numerical32 right| ≤ 128) :
    |numerical32 (left.mul right) - numerical32 left * numerical32 right| ≤ 1 / 131072 := by
  refine rat_abs_sub_le_inv _ _ 131072 ?_
  have realBound := rat_abs_le_nat_to_real _ 128 bound
  rw [Rat.cast_mul] at realBound ⊢
  rw [binary32_mul_roundNearestEven left right leftFinite rightFinite finite]
  exact roundAt32_error_unit _ realBound

theorem binary32_add_unit_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 128) :
    |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤ 1 / 131072 := by
  refine rat_abs_sub_le_inv _ _ 131072 ?_
  have realBound := rat_abs_le_nat_to_real _ 128 bound
  rw [Rat.cast_add] at realBound ⊢
  rw [binary32_add_roundNearestEven left right leftFinite rightFinite finite]
  exact roundAt32_error_unit _ realBound

theorem binary32_sub_unit_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite)
    (bound : |numerical32 left - numerical32 right| ≤ 128) :
    |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤ 1 / 131072 := by
  refine rat_abs_sub_le_inv _ _ 131072 ?_
  have realBound := rat_abs_le_nat_to_real _ 128 bound
  rw [Rat.cast_sub] at realBound ⊢
  rw [binary32_sub_roundNearestEven left right leftFinite rightFinite finite]
  exact roundAt32_error_unit _ realBound

theorem binary32_add_sum_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 8192) :
    |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤ 1 / 2048 := by
  refine rat_abs_sub_le_inv _ _ 2048 ?_
  have realBound := rat_abs_le_nat_to_real _ 8192 bound
  rw [Rat.cast_add] at realBound ⊢
  rw [binary32_add_roundNearestEven left right leftFinite rightFinite finite]
  exact roundAt32_error_sum _ realBound

private theorem mask31_toNat : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := rfl

theorem normal_pos_word32_numerical (word : UInt32)
    (hexp_lo : 1 ≤ word.toNat / 2 ^ 23) (hexp_hi : word.toNat / 2 ^ 23 ≤ 254) :
    (⟨word⟩ : Binary32).Finite ∧
      numerical32 ⟨word⟩ =
        ((2 ^ 23 + word.toNat % 2 ^ 23 : Nat) : ℚ) *
          (2 : ℚ) ^ (((word.toNat / 2 ^ 23 : Nat) : Int) - 150) := by
  have hlt31 : word.toNat < 2 ^ 31 := by omega
  have hmag : (⟨word⟩ : Binary32).magnitude = word.toNat := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and, mask31_toNat, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt31]
  have hfin : (⟨word⟩ : Binary32).Finite := by
    unfold Binary32.Finite
    rw [hmag]
    omega
  refine ⟨hfin, ?_⟩
  have hfields := model_finite_fields_value Format.binary32 word.toBitVec
    ((model_decoded32_finite ⟨word⟩).mpr hfin)
  have hsign : unpackSign (spec := Format.binary32) word.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (word.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt31]
  have hexp : (unpackExponent (spec := Format.binary32) word.toBitVec).toNat =
      word.toNat / 2 ^ 23 := by
    change (word.toNat >>> 23) % 2 ^ 8 = word.toNat / 2 ^ 23
    rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have hman : (unpackMantissa (spec := Format.binary32) word.toBitVec).toNat =
      word.toNat % 2 ^ 23 := by
    change (word.toNat >>> 0) % 2 ^ 23 = word.toNat % 2 ^ 23
    rw [Nat.shiftRight_zero]
  unfold numerical32 decoded32
  rw [hfields, hsign, hexp, hman]
  have hnz : word.toNat / 2 ^ 23 ≠ 0 := by omega
  rw [ite_eq_right hnz]
  simp only [Sign.ofBitVec, ↓reduceIte, signCoefficient, one_mul]
  rfl

theorem nearestEven_eq_nearestEvenInt (numerator denominator : Nat) (hden : 0 < denominator) :
    ((Rounding.nearestEven numerator denominator : Nat) : Int) =
      nearestEvenInt ((numerator : ℝ) / (denominator : ℝ)) := by
  have hrep := accuracyOfFraction_represents numerator denominator hden
  have hacc := accuracy_roundToNearestEven_eq (numerator / denominator)
    (accuracyOfFraction (numerator % denominator) denominator)
    ((numerator : ℝ) / (denominator : ℝ)) hrep
  rw [← hacc]
  congr 1
  unfold Rounding.nearestEven accuracyOfFraction
  by_cases hrem : numerator % denominator = 0
  · rw [ite_eq_left hrem, ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right hrem]
    cases hcmp : compare (2 * (numerator % denominator)) denominator with
    | lt =>
      have hlt : 2 * (numerator % denominator) < denominator := Nat.compare_eq_lt.mp hcmp
      rw [ite_eq_right (by omega)]
      rfl
    | eq =>
      have heq : 2 * (numerator % denominator) = denominator := Nat.compare_eq_eq.mp hcmp
      simp only [Accuracy.roundToNearestEven]
      by_cases hodd : numerator / denominator % 2 = 1
      · rw [ite_eq_left (Or.inr ⟨heq.symm, hodd⟩), hodd]
      · have heven : numerator / denominator % 2 = 0 := by omega
        rw [ite_eq_right (by omega), heven]
        rfl
    | gt =>
      have hgt : denominator < 2 * (numerator % denominator) := Nat.compare_eq_gt.mp hcmp
      rw [ite_eq_left (Or.inl hgt)]
      rfl

theorem nearest32 (word : UInt32) (numerator denominator : Nat) (value : ℝ)
    (expOk : 1 ≤ word.toNat / 2 ^ 23 ∧ word.toNat / 2 ^ 23 ≤ 126)
    (denominatorPositive : denominator ≠ 0)
    (exact : (numerator : ℝ) / (denominator : ℝ) = value)
    (inBinade : denominator ≤ numerator * 2 ^ (127 - word.toNat / 2 ^ 23) ∧
      numerator * 2 ^ (126 - word.toNat / 2 ^ 23) < denominator)
    (close : Int.natAbs (2 * (numerator : ℤ) * (2 : ℤ) ^ (150 - word.toNat / 2 ^ 23) -
      2 * ((2 ^ 23 + word.toNat % 2 ^ 23 : Nat) : ℤ) * (denominator : ℤ)) < denominator) :
    ((numerical32 (Binary32.mk word) : ℚ) : ℝ) = roundNearestEven Format.binary32 value := by
  set exp : Nat := word.toNat / 2 ^ 23
  set shift : Nat := 150 - exp
  set m : Nat := 2 ^ 23 + word.toNat % 2 ^ 23
  set e : ℤ := -(shift : ℤ)
  have hdenPos : (0 : ℝ) < denominator := Nat.cast_pos.mpr (Nat.pos_of_ne_zero denominatorPositive)
  have hdenNe : (denominator : ℝ) ≠ 0 := ne_of_gt hdenPos
  have he23 : e + 23 = -((127 - exp : Nat) : ℤ) := by omega
  have he24 : e + 24 = -((126 - exp : Nat) : ℤ) := by omega
  have hlo : (2 : ℝ) ^ (e + 23) ≤ value := by
    rw [he23, zpow_neg, zpow_natCast, ← exact, inv_eq_one_div,
      div_le_div_iff₀ (r_pow_pos _) hdenPos, one_mul,
      ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul]
    exact Nat.cast_le.mpr inBinade.1
  have hhi : value < (2 : ℝ) ^ (e + 24) := by
    rw [he24, zpow_neg, zpow_natCast, ← exact, inv_eq_one_div,
      div_lt_div_iff₀ hdenPos (r_pow_pos _), one_mul,
      ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr inBinade.2
  have hpos : 0 < value := lt_of_lt_of_le (r_zpow_pos _) hlo
  have hbin : binade value = e + 23 := by
    apply binade_eq_of_bounds
    · rw [abs_of_pos hpos]; exact hlo
    · rw [abs_of_pos hpos, show e + 23 + 1 = e + 24 by omega]; exact hhi
  have hcexp : cexp Format.binary32 value = e := by
    simp only [cexp, ne_of_gt hpos, ↓reduceIte, hbin, Format.targetExponent, Format.mantissaBits,
      Format.minExponent]
    omega
  set s : ℝ := value * (2 : ℝ) ^ (-e)
  have hsEq : s = (numerator : ℝ) * (2 : ℝ) ^ shift / (denominator : ℝ) := by
    dsimp [s]
    rw [show -e = (shift : ℤ) by omega, zpow_natCast, ← exact, div_mul_eq_mul_div]
  have hcloseReal : |s - (m : ℝ)| < 1 / 2 := by
    have hcloseInt :
        |2 * (numerator : ℝ) * (2 : ℝ) ^ shift - 2 * (m : ℝ) * (denominator : ℝ)| <
          (denominator : ℝ) := by
      have hcast : ((Int.natAbs (2 * (numerator : ℤ) * (2 : ℤ) ^ shift -
          2 * (m : ℤ) * (denominator : ℤ)) : ℕ) : ℝ) < (denominator : ℝ) :=
        Nat.cast_lt.mpr close
      rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul,
        Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast] at hcast
    have hdiff : s - (m : ℝ) =
        (2 * (numerator : ℝ) * (2 : ℝ) ^ shift - 2 * (m : ℝ) * (denominator : ℝ)) /
          (2 * (denominator : ℝ)) := by
      rw [hsEq, sub_div, mul_assoc (2 : ℝ) (numerator : ℝ),
        mul_div_mul_left _ _ r_two_ne, mul_assoc (2 : ℝ) (m : ℝ),
        mul_div_mul_left _ _ r_two_ne, mul_div_cancel_right₀ (m : ℝ) hdenNe]
    rw [hdiff, abs_div, abs_of_pos (mul_pos r_two_pos hdenPos),
      div_lt_iff₀ (mul_pos r_two_pos hdenPos)]
    rwa [← mul_assoc, one_div_mul_cancel r_two_ne, one_mul]
  have hnear : nearestEvenInt s = (m : ℤ) := by
    have hbounds := abs_lt.mp hcloseReal
    by_cases hle : (m : ℝ) ≤ s
    · have hfl : ⌊s⌋ = (m : ℤ) := Int.floor_eq_iff.mpr
        ⟨by rwa [Int.cast_natCast], by
          rw [Int.cast_natCast]
          exact lt_trans (sub_lt_iff_lt_add'.mp hbounds.2) (add_lt_add_right r_half_lt_one _)⟩
      rw [nearestEvenInt_eq_floor_of_frac_lt_half s
          (by rw [hfl, Int.cast_natCast]; exact hbounds.2), hfl]
    · have hlt := not_le.mp hle
      have hloS : (m : ℝ) - 1 / 2 < s := by
        have h1 := add_lt_add_right hbounds.1 (m : ℝ)
        rwa [← sub_eq_add_neg, add_sub_cancel] at h1
      have hfl : ⌊s⌋ = (m : ℤ) - 1 := Int.floor_eq_iff.mpr
        ⟨by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
          exact le_of_lt (lt_trans (sub_lt_sub_left r_half_lt_one (m : ℝ)) hloS),
         by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel]
          exact hlt⟩
      rw [nearestEvenInt_eq_ceil_of_frac_gt_half s (by
          rw [hfl, Int.cast_sub, Int.cast_natCast, Int.cast_one]
          have h1 := add_lt_add_right hbounds.1 (1 : ℝ)
          rw [sub_sub_eq_add_sub, add_comm s 1]
          rwa [← sub_eq_add_neg, r_one_sub_half, ← add_sub_assoc] at h1),
        hfl]
      omega
  have hround : roundNearestEven Format.binary32 value = (m : ℝ) / (2 : ℝ) ^ shift := by
    unfold roundNearestEven
    rw [hcexp]
    change (nearestEvenInt s : ℝ) * (2 : ℝ) ^ e = _
    rw [hnear, show e = -(shift : ℤ) from rfl, zpow_neg, zpow_natCast, Int.cast_natCast,
      div_eq_mul_inv]
  have hword_q := (normal_pos_word32_numerical word expOk.1 (by omega)).2
  have hwordReal :
      ((numerical32 (Binary32.mk word) : ℚ) : ℝ) = (m : ℝ) / (2 : ℝ) ^ shift := by
    rw [hword_q]
    have hexp_eq : ((exp : ℤ) - 150) = -(shift : ℤ) := by omega
    change (((m : ℚ) * (2 : ℚ) ^ ((exp : ℤ) - 150) : ℚ) : ℝ) = _
    rw [hexp_eq, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat,
      zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [hwordReal, hround]

private theorem sci_eq (m d e : Nat) (h : 10 ^ e = d) :
    (m : ℝ) / (d : ℝ) = OfScientific.ofScientific m true e := by
  rw [← Rat.cast_ofScientific (K := ℝ)]
  change _ = ((Rat.ofScientific m true e : ℚ) : ℝ)
  rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast,
    Int.cast_natCast, Rat.cast_natCast, h]

private theorem nearest32_sci (word : UInt32) (num den e : Nat)
    (h1 : Nat.ble 1 (word.toNat / 2 ^ 23) = true)
    (h2 : Nat.ble (word.toNat / 2 ^ 23) 126 = true)
    (h3 : Nat.ble 1 den = true)
    (h4 : 10 ^ e = den)
    (h5 : Nat.ble den (num * 2 ^ (127 - word.toNat / 2 ^ 23)) = true)
    (h6 : Nat.ble (num * 2 ^ (126 - word.toNat / 2 ^ 23) + 1) den = true)
    (h7 : Nat.ble (Int.natAbs (2 * (num : ℤ) * (2 : ℤ) ^ (150 - word.toNat / 2 ^ 23) -
      2 * ((2 ^ 23 + word.toNat % 2 ^ 23 : Nat) : ℤ) * (den : ℤ)) + 1) den = true) :
    ((numerical32 (Binary32.mk word) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 (OfScientific.ofScientific num true e) :=
  nearest32 word num den (OfScientific.ofScientific num true e)
    ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
    (Nat.ne_of_gt (Nat.le_of_ble_eq_true h3))
    (sci_eq num den e h4)
    ⟨Nat.le_of_ble_eq_true h5, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h6)⟩
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h7))

theorem band030_nearest :
    ((numerical32 (Binary32.mk Constants.band030Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.3 :=
  nearest32_sci Constants.band030Bits 3 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem band0335_nearest :
    ((numerical32 (Binary32.mk Constants.band0335Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.335 :=
  nearest32_sci Constants.band0335Bits 335 1000 3 rfl rfl rfl rfl rfl rfl rfl

theorem band060_nearest :
    ((numerical32 (Binary32.mk Constants.band060Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.6 :=
  nearest32_sci Constants.band060Bits 6 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem band072_nearest :
    ((numerical32 (Binary32.mk Constants.band072Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.72 :=
  nearest32_sci Constants.band072Bits 72 100 2 rfl rfl rfl rfl rfl rfl rfl

theorem band080_nearest :
    ((numerical32 (Binary32.mk Constants.band080Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.8 :=
  nearest32_sci Constants.band080Bits 8 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem moist040_nearest :
    ((numerical32 (Binary32.mk Constants.moist040Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.4 :=
  nearest32_sci Constants.moist040Bits 4 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem gamma90_nearest :
    ((numerical32 (Binary32.mk Constants.gamma90Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.9 :=
  nearest32_sci Constants.gamma90Bits 9 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem gamma95_nearest :
    ((numerical32 (Binary32.mk Constants.gamma95Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.95 :=
  nearest32_sci Constants.gamma95Bits 95 100 2 rfl rfl rfl rfl rfl rfl rfl

theorem gamma99_nearest :
    ((numerical32 (Binary32.mk Constants.gamma99Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.99 :=
  nearest32_sci Constants.gamma99Bits 99 100 2 rfl rfl rfl rfl rfl rfl rfl

theorem alphaInit5e5_nearest :
    ((numerical32 (Binary32.mk Constants.alphaInit5e5Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.00005 :=
  nearest32_sci Constants.alphaInit5e5Bits 5 100000 5 rfl rfl rfl rfl rfl rfl rfl

theorem alphaInit1e4_nearest :
    ((numerical32 (Binary32.mk Constants.alphaInit1e4Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.0001 :=
  nearest32_sci Constants.alphaInit1e4Bits 1 10000 4 rfl rfl rfl rfl rfl rfl rfl

theorem epsilon1e5_nearest :
    ((numerical32 (Binary32.mk Constants.epsilon1e5Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.00001 :=
  nearest32_sci Constants.epsilon1e5Bits 1 100000 5 rfl rfl rfl rfl rfl rfl rfl

theorem eta01_nearest :
    ((numerical32 (Binary32.mk Constants.eta01Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.1 :=
  nearest32_sci Constants.eta01Bits 1 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem eta025_nearest :
    ((numerical32 (Binary32.mk Constants.eta025Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.25 :=
  nearest32_sci Constants.eta025Bits 25 100 2 rfl rfl rfl rfl rfl rfl rfl

theorem etaMin1e10_nearest :
    ((numerical32 (Binary32.mk Constants.etaMin1e10Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.0000000001 :=
  nearest32_sci Constants.etaMin1e10Bits 1 10000000000 10 rfl rfl rfl rfl rfl rfl rfl

theorem decay0999_nearest :
    ((numerical32 (Binary32.mk Constants.decay0999Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.999 :=
  nearest32_sci Constants.decay0999Bits 999 1000 3 rfl rfl rfl rfl rfl rfl rfl

theorem meta1e3_nearest :
    ((numerical32 (Binary32.mk Constants.meta1e3Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.001 :=
  nearest32_sci Constants.meta1e3Bits 1 1000 3 rfl rfl rfl rfl rfl rfl rfl

theorem meta3e2_nearest :
    ((numerical32 (Binary32.mk Constants.meta3e2Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.03 :=
  nearest32_sci Constants.meta3e2Bits 3 100 2 rfl rfl rfl rfl rfl rfl rfl

theorem tie1e6_nearest :
    ((numerical32 (Binary32.mk Constants.tie1e6Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.000001 :=
  nearest32_sci Constants.tie1e6Bits 1 1000000 6 rfl rfl rfl rfl rfl rfl rfl

theorem epsStart_nearest :
    ((numerical32 (Binary32.mk Constants.epsStartBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.5 :=
  nearest32_sci Constants.epsStartBits 5 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem epsMin_nearest :
    ((numerical32 (Binary32.mk Constants.epsMinBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.05 :=
  nearest32_sci Constants.epsMinBits 5 100 2 rfl rfl rfl rfl rfl rfl rfl

theorem epsDecay_nearest :
    ((numerical32 (Binary32.mk Constants.epsDecayBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.99999 :=
  nearest32_sci Constants.epsDecayBits 99999 100000 5 rfl rfl rfl rfl rfl rfl rfl

theorem optionEpsilon_nearest :
    ((numerical32 (Binary32.mk Constants.optionEpsilonBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.1 :=
  nearest32_sci Constants.optionEpsilonBits 1 10 1 rfl rfl rfl rfl rfl rfl rfl

theorem exploreRate1e2_nearest :
    ((numerical32 (Binary32.mk Constants.exploreRate1e2Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.01 :=
  nearest32_sci Constants.exploreRate1e2Bits 1 100 2 rfl rfl rfl rfl rfl rfl rfl

def Rounded (source result : ℚ) : Prop :=
  ∃ mantissa exponent : Int, source = (mantissa : ℚ) * 2 ^ exponent ∧
    result = unpackedValue (normalize Format.binary32 mantissa exponent .positive)

private theorem q_round_negative_value (mantissa : Nat) (exponent : Int) :
    unpackedValue (UnpackedFloat.round Format.binary32 .negative mantissa exponent) =
      -unpackedValue (UnpackedFloat.round Format.binary32 .positive mantissa exponent) := by
  simp only [UnpackedFloat.round, model_round_exact_value, signCoefficient, one_mul, neg_one_mul]
  exact neg_mul _ _

private theorem q_normalize_positive (mantissa exponent : Int) (sign : Sign)
    (positive : 0 < mantissa) :
    unpackedValue (normalize Format.binary32 mantissa exponent sign) =
      unpackedValue (UnpackedFloat.round Format.binary32 .positive mantissa.toNat exponent) := by
  rw [UnpackedFloat.normalize, Int.compare_eq_gt.mpr positive]

private theorem q_normalize_negative (mantissa exponent : Int) (sign : Sign)
    (negative : mantissa < 0) :
    unpackedValue (normalize Format.binary32 mantissa exponent sign) =
      -unpackedValue (UnpackedFloat.round Format.binary32 .positive
        (-mantissa).toNat exponent) := by
  rw [UnpackedFloat.normalize, Int.compare_eq_lt.mpr negative]
  exact q_round_negative_value _ _

private theorem q_normalize_sign_value (sign : Sign) (mantissa : Nat) (exponent : Int)
    (positive : 0 < mantissa) :
    unpackedValue (normalize Format.binary32 (sign.apply mantissa) exponent .positive) =
      unpackedValue (UnpackedFloat.round Format.binary32 sign mantissa exponent) := by
  cases sign
  · rw [q_normalize_negative _ _ _ (by change -(mantissa : Int) < 0; omega)]
    change -unpackedValue (UnpackedFloat.round Format.binary32 .positive
      (-(-(mantissa : Int))).toNat exponent) = _
    rw [neg_neg, Int.toNat_natCast]
    exact (q_round_negative_value _ _).symm
  · rw [q_normalize_positive _ _ _ (by change (0 : Int) < mantissa; omega)]
    rfl

private theorem q_round_normalized_value (sign : Sign) (mantissa : Nat) (exponent : Int)
    (positive : 0 < mantissa)
    (normal : ModelNormalized Format.binary32 (.finite sign mantissa exponent positive)) :
    unpackedValue (UnpackedFloat.round Format.binary32 sign mantissa exponent) =
      signCoefficient sign * mantissa * (2 : ℚ) ^ exponent := by
  have target := model_normalized_target Format.binary32 sign mantissa exponent positive normal
  simp only [UnpackedFloat.round, decreaseExponent, target, sub_self, Int.toNat_zero,
    Nat.shiftLeft_zero]
  rw [model_round_exact_value]
  simp only [Nat.cast_zero, sub_zero, target, sub_self, Int.toNat_zero, Nat.pow_zero, add_zero,
    Rounding.nearestEven, Nat.mod_one, Nat.mul_zero, Nat.div_one]
  have hFalse : ¬ (1 < 0 ∨ 1 = 0 ∧ mantissa % 2 = 1) := by omega
  rw [ite_eq_right hFalse]

private theorem q_rounded_normalized (value : UnpackedFloat)
    (normal : ModelNormalized Format.binary32 value) :
    Rounded (unpackedValue value) (unpackedValue value) := by
  cases value with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign => exact ⟨0, 0, by simp only [unpackedValue, Int.cast_zero, zero_mul], rfl⟩
  | finite sign mantissa exponent positive =>
    refine ⟨sign.apply mantissa, exponent, ?_, ?_⟩
    · simp only [unpackedValue, model_sign_apply_value]
    · rw [q_normalize_sign_value _ _ _ positive, q_round_normalized_value _ _ _ positive normal]
      rfl

private theorem q_rounded_add (left right : UnpackedFloat)
    (leftNormal : ModelNormalized Format.binary32 left)
    (rightNormal : ModelNormalized Format.binary32 right) :
    Rounded (unpackedValue left + unpackedValue right)
      (unpackedValue (UnpackedFloat.add Format.binary32 left right)) := by
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right with
    | notANumber => contradiction
    | infinity s => contradiction
    | zero s =>
      cases sign <;> cases s <;>
        exact ⟨0, 0, by simp only [unpackedValue, add_zero, Int.cast_zero, zero_mul], rfl⟩
    | finite s m e hp =>
      simpa only [UnpackedFloat.add, unpackedValue, zero_add] using
        (q_rounded_normalized (.finite s m e hp) rightNormal)
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      simpa only [UnpackedFloat.add, unpackedValue, add_zero] using
        (q_rounded_normalized (.finite leftSign lm le lp) leftNormal)
    | finite rightSign rm re rp =>
      let target := min le re
      let lmantissa := (decreaseExponent lm le target).1
      let rmantissa := (decreaseExponent rm re target).1
      let sum := leftSign.apply lmantissa + rightSign.apply rmantissa
      have hl := model_decrease_dyadic_value leftSign lm le target (Int.min_le_left _ _)
      have hr := model_decrease_dyadic_value rightSign rm re target (Int.min_le_right _ _)
      refine ⟨sum, target, ?_, rfl⟩
      change _ = ((leftSign.apply lmantissa + rightSign.apply rmantissa : Int) : ℚ) *
        (2 : ℚ) ^ target
      rw [Int.cast_add, add_mul, hl, hr]
      rfl

private theorem q_rounded_mul (left right : UnpackedFloat)
    (leftNormal : ModelNormalized Format.binary32 left)
    (rightNormal : ModelNormalized Format.binary32 right) :
    Rounded (unpackedValue left * unpackedValue right)
      (unpackedValue (UnpackedFloat.mul Format.binary32 left right)) := by
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right <;> first | contradiction |
      exact ⟨0, 0, by simp only [unpackedValue, zero_mul, Int.cast_zero], rfl⟩
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      exact ⟨0, 0, by simp only [unpackedValue, mul_zero, Int.cast_zero, zero_mul], rfl⟩
    | finite rightSign rm re rp =>
      have ready := model_product_exponent_ready Format.binary32 lm rm le re leftSign
        rightSign lp rp leftNormal rightNormal
      refine ⟨(leftSign * rightSign).apply ((lm * rm : Nat) : Int), le + re, ?_, ?_⟩
      · rw [model_sign_apply_value, model_sign_product_value, zpow_add₀ two_ne_zero]
        simp only [unpackedValue, Nat.cast_mul]
        ac_rfl
      · rw [q_normalize_sign_value _ _ _ (Nat.mul_pos lp rp)]
        simp only [UnpackedFloat.mul]
        rw [← model_round_without_padding Format.binary32 _ _ _ ready]

private theorem q_nat_add_le (a b c : Nat) (h : Nat.ble (a + b) c = true) :
    (a : ℚ) + (b : ℚ) ≤ (c : ℚ) := by
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_pow2_10 : (2 : ℚ) ^ (10 : Int) = 1024 := by
  change (2 : ℚ) ^ ((10 : Nat) : Int) = ((1024 : Nat) : ℚ)
  rw [zpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]; rfl

private theorem q_pow2_34 : (2 : ℚ) ^ (34 : Int) = 17179869184 := by
  change (2 : ℚ) ^ ((34 : Nat) : Int) = ((17179869184 : Nat) : ℚ)
  rw [zpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]; rfl

private theorem q_zpow_div2_le (n v : Nat) (h : Nat.ble (2 ^ n) (2 * v) = true) :
    (2 : ℚ) ^ (n : Int) / 2 ≤ (v : ℚ) := by
  rw [div_le_iff₀ zero_lt_two, zpow_natCast, mul_comm (v : ℚ) 2,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_zpow_neg_div2_le_one (k : Nat) : (2 : ℚ) ^ (-(k : Int)) / 2 ≤ 1 := by
  refine (div_le_iff₀ zero_lt_two).mpr ?_
  rw [one_mul]
  have h1 := zpow_le_one_of_nonpos₀ (one_le_two : (1 : ℚ) ≤ 2)
    (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k))
  exact le_trans h1 one_le_two

private theorem fits10_bound :
    ((10 : Int) + Format.binary32.exponentBias +
      Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 <
      2 ^ Format.binary32.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem fits34_bound :
    ((34 : Int) + Format.binary32.exponentBias +
      Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 <
      2 ^ Format.binary32.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem binary32_rounded_add (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 8589934592) :
    (left.add right).Finite ∧
      Rounded (numerical32 left + numerical32 right) (numerical32 (left.add right)) := by
  have ln := (model_unpack_format Format.binary32 fmt32_exp left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 fmt32_exp right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_add_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 33 bound
  have error : |unpackedValue (UnpackedFloat.add Format.binary32
      (decoded32 left) (decoded32 right)) -
      (numerical32 left + numerical32 right)| ≤ 512 :=
    le_trans operation.2 (q_zpow_div2_le 10 512 rfl)
  have fits : ModelFits Format.binary32
      (UnpackedFloat.add Format.binary32 (decoded32 left) (decoded32 right)) := by
    apply model_fits_of_value_bound Format.binary32 _
      (model_normalized_finite _ _ operation.1) 34 fits34_bound
    have triangle := abs_add_le
      (unpackedValue (UnpackedFloat.add Format.binary32 (decoded32 left) (decoded32 right)) -
        (numerical32 left + numerical32 right)) (numerical32 left + numerical32 right)
    rw [sub_add_cancel] at triangle
    rw [q_pow2_34]
    exact le_trans (le_trans triangle (add_le_add error bound))
      (q_nat_add_le 512 8589934592 17179869184 rfl)
  have decoded := model_add32_decoded left right hl hr operation.1 fits
  constructor
  · apply (model_decoded32_finite _).mp
    rw [decoded]
    exact model_normalized_finite _ _ operation.1
  · simpa only [numerical32, decoded] using q_rounded_add (decoded32 left) (decoded32 right) ln rn

theorem binary32_rounded_mul (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left * numerical32 right| ≤ 512) :
    (left.mul right).Finite ∧
      Rounded (numerical32 left * numerical32 right) (numerical32 (left.mul right)) := by
  have ln := (model_unpack_format Format.binary32 fmt32_exp left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 fmt32_exp right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_mul_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 9 bound
  have error : |unpackedValue (UnpackedFloat.mul Format.binary32
      (decoded32 left) (decoded32 right)) - numerical32 left * numerical32 right| ≤ 1 :=
    le_trans operation.2 (q_zpow_neg_div2_le_one 14)
  have fits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 left) (decoded32 right)) := by
    apply model_fits_of_value_bound Format.binary32 _
      (model_normalized_finite _ _ operation.1) 10 fits10_bound
    have triangle := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 left) (decoded32 right)) -
        numerical32 left * numerical32 right) (numerical32 left * numerical32 right)
    rw [sub_add_cancel] at triangle
    rw [q_pow2_10]
    exact le_trans (le_trans triangle (add_le_add error bound))
      (q_nat_add_le 1 512 1024 rfl)
  have decoded : decoded32 (left.mul right) =
      UnpackedFloat.mul Format.binary32 (decoded32 left) (decoded32 right) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
    exact model_unpack_pack_normalized _ _ operation.1 fits
  constructor
  · apply (model_decoded32_finite _).mp
    rw [decoded]
    exact model_normalized_finite _ _ operation.1
  · simpa only [numerical32, decoded] using q_rounded_mul (decoded32 left) (decoded32 right) ln rn

end AcornVerif.CurrentRounding
