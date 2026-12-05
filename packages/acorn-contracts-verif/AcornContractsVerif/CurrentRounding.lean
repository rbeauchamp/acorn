module

public import AcornContractsVerif.CurrentDivision
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Acorn
open Float.Model (Format totalExponent UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision

namespace AcornVerif.CurrentRounding

theorem exists_binade (x : ℝ) (hx : x ≠ 0) :
    ∃ k : Int, (2 : ℝ) ^ k ≤ |x| ∧ |x| < (2 : ℝ) ^ (k + 1) := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  classical
  by_cases h1 : (1 : ℝ) ≤ |x|
  · have hex : ∃ n : Nat, |x| < (2 : ℝ) ^ n := by
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine ⟨N, lt_trans hN ?_⟩
      exact_mod_cast Nat.lt_two_pow_self
    let n := Nat.find hex
    have hlt : |x| < (2 : ℝ) ^ n := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hlt
      linarith
    have hprev : ¬ |x| < (2 : ℝ) ^ (n - 1) := Nat.find_min hex (by omega)
    refine ⟨((n - 1 : Nat) : Int), ?_, ?_⟩
    · rw [zpow_natCast]
      exact le_of_not_gt hprev
    · rw [show ((n - 1 : Nat) : Int) + 1 = (n : Int) by omega, zpow_natCast]
      exact hlt
  · have hlt1 : |x| < 1 := lt_of_not_ge h1
    have hex : ∃ n : Nat, (2 : ℝ) ^ (-(n : Int)) ≤ |x| := by
      obtain ⟨N, hN⟩ := exists_nat_gt |x|⁻¹
      have hN2 : |x|⁻¹ < (2 : ℝ) ^ N := lt_trans hN (by exact_mod_cast Nat.lt_two_pow_self)
      refine ⟨N, ?_⟩
      rw [zpow_neg, zpow_natCast]
      have hmul : 1 < |x| * (2 : ℝ) ^ N := by
        have := (inv_lt_iff_one_lt_mul₀ hpos).mp hN2
        linarith
      exact le_of_lt
        ((inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).mpr (by linarith))
    let n := Nat.find hex
    have hle : (2 : ℝ) ^ (-(n : Int)) ≤ |x| := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0] at hle
      norm_num at hle
      linarith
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
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    linarith
  have hs := binade_spec x hx
  have h1 : binade x < k + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hs.1 hhi)
  have h2 : k < binade x + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hlo hs.2)
  omega

theorem binade_neg (x : ℝ) : binade (-x) = binade x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hs := binade_spec x hx
    exact binade_eq_of_bounds (-x) (binade x) (by simpa [abs_neg] using hs.1)
      (by simpa [abs_neg] using hs.2)

theorem binade_abs (x : ℝ) : binade |x| = binade x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hs := binade_spec x hx
    exact binade_eq_of_bounds |x| (binade x) (by simpa [abs_abs] using hs.1)
      (by simpa [abs_abs] using hs.2)

theorem binade_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : binade x ≤ binade y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hsx := binade_spec x (ne_of_gt hx)
  have hsy := binade_spec y (ne_of_gt hy)
  rw [abs_of_pos hx] at hsx
  rw [abs_of_pos hy] at hsy
  have hlt : (2 : ℝ) ^ binade x < (2 : ℝ) ^ (binade y + 1) :=
    lt_of_le_of_lt (le_trans hsx.1 hxy) hsy.2
  have hi : binade x < binade y + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  omega

theorem binade_zpow (k : Int) : binade ((2 : ℝ) ^ k) = k := by
  apply binade_eq_of_bounds ((2 : ℝ) ^ k) k
  · rw [abs_of_pos (zpow_pos (by norm_num) k)]
  · rw [abs_of_pos (zpow_pos (by norm_num) k)]
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)

noncomputable def cexp (spec : Format) (x : ℝ) : Int :=
  if x = 0 then spec.minExponent else spec.targetExponent (binade x + 1)

theorem cexp_zero (spec : Format) : cexp spec 0 = spec.minExponent := by
  simp [cexp]

theorem cexp_neg (spec : Format) (x : ℝ) : cexp spec (-x) = cexp spec x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [cexp, hx, binade_neg]

theorem cexp_abs (spec : Format) (x : ℝ) : cexp spec |x| = cexp spec x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [cexp, hx, abs_eq_zero, binade_abs]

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
  have hne : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  simp [cexp, hne, binade_zpow]

noncomputable def ulp (spec : Format) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ cexp spec x

theorem ulp_pos (spec : Format) (x : ℝ) : 0 < ulp spec x :=
  zpow_pos (by norm_num) _

theorem ulp_neg (spec : Format) (x : ℝ) : ulp spec (-x) = ulp spec x := by
  simp [ulp, cexp_neg]

theorem ulp_abs (spec : Format) (x : ℝ) : ulp spec |x| = ulp spec x := by
  simp [ulp, cexp_abs]

theorem ulp_mono (spec : Format) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ulp spec x ≤ ulp spec y :=
  zpow_le_zpow_right₀ (by norm_num) (cexp_mono spec hx hxy)

theorem ulp_zpow (spec : Format) (k : Int) :
    ulp spec ((2 : ℝ) ^ k) = (2 : ℝ) ^ spec.targetExponent (k + 1) := by
  simp [ulp, cexp_zpow]

noncomputable def nearestEvenInt (s : ℝ) : Int :=
  if s - (⌊s⌋ : ℝ) < 1 / 2 then ⌊s⌋
  else if 1 / 2 < s - (⌊s⌋ : ℝ) then ⌊s⌋ + 1
  else if ⌊s⌋ % 2 = 0 then ⌊s⌋ else ⌊s⌋ + 1

theorem nearestEvenInt_int (n : Int) : nearestEvenInt (n : ℝ) = n := by
  unfold nearestEvenInt
  rw [Int.floor_intCast]
  have h : (n : ℝ) - (n : ℝ) < 1 / 2 := by norm_num
  rw [ite_eq_left h]

theorem nearestEvenInt_zero : nearestEvenInt 0 = 0 := by
  simpa using nearestEvenInt_int 0

theorem nearestEvenInt_eq_floor_of_frac_lt_half (s : ℝ) (h : s - (⌊s⌋ : ℝ) < 1 / 2) :
    nearestEvenInt s = ⌊s⌋ := by
  unfold nearestEvenInt
  rw [ite_eq_left h]

theorem nearestEvenInt_eq_ceil_of_frac_gt_half (s : ℝ) (h : 1 / 2 < s - (⌊s⌋ : ℝ)) :
    nearestEvenInt s = ⌊s⌋ + 1 := by
  unfold nearestEvenInt
  rw [ite_eq_right (by linarith), ite_eq_left h]

theorem nearestEvenInt_bounds (s : ℝ) :
    ⌊s⌋ ≤ nearestEvenInt s ∧ nearestEvenInt s ≤ ⌊s⌋ + 1 := by
  unfold nearestEvenInt
  split_ifs <;> omega

theorem nearestEvenInt_error (s : ℝ) : |(nearestEvenInt s : ℝ) - s| ≤ 1 / 2 := by
  have hlo := Int.floor_le s
  have hhi := Int.lt_floor_add_one s
  have hf0 : 0 ≤ s - (⌊s⌋ : ℝ) := sub_nonneg.mpr hlo
  have hf1 : s - (⌊s⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr hhi
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  unfold nearestEvenInt
  split_ifs with h1 h2 h3
  · rw [abs_sub_comm, abs_of_nonneg hf0]; exact h1.le
  · push_cast
    rw [show (⌊s⌋ : ℝ) + 1 - s = 1 - (s - (⌊s⌋ : ℝ)) by ring,
      abs_of_nonneg (sub_nonneg.mpr hf1.le)]
    exact (sub_le_sub_left h2.le 1).trans_eq h12
  · rw [abs_sub_comm, abs_of_nonneg hf0]; exact le_of_not_gt h2
  · push_cast
    rw [show (⌊s⌋ : ℝ) + 1 - s = 1 - (s - (⌊s⌋ : ℝ)) by ring,
      abs_of_nonneg (sub_nonneg.mpr hf1.le)]
    exact (sub_le_sub_left (le_of_not_gt h1) 1).trans_eq h12

theorem nearestEvenInt_neg (s : ℝ) : nearestEvenInt (-s) = -nearestEvenInt s := by
  by_cases hint : s = (⌊s⌋ : ℝ)
  · conv_lhs => rw [hint, ← Int.cast_neg]
    rw [nearestEvenInt_int]
    conv_rhs => rw [hint]
    rw [nearestEvenInt_int]
  · have hlo : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) (Ne.symm hint)
    have hhi : s < (⌊s⌋ : ℝ) + 1 := Int.lt_floor_add_one s
    have hfl : ⌊-s⌋ = -⌊s⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hfrac : -s - (-(⌊s⌋ : ℝ) - 1) = 1 - (s - (⌊s⌋ : ℝ)) := by ring
    unfold nearestEvenInt
    rw [hfl]
    push_cast
    rw [hfrac]
    by_cases h1 : s - (⌊s⌋ : ℝ) < 1 / 2
    · have hgt : 1 / 2 < 1 - (s - (⌊s⌋ : ℝ)) := h12 ▸ sub_lt_sub_left h1 1
      rw [ite_eq_left h1, ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt]
      omega
    · by_cases h2 : 1 / 2 < s - (⌊s⌋ : ℝ)
      · have hlt : 1 - (s - (⌊s⌋ : ℝ)) < 1 / 2 := h12 ▸ sub_lt_sub_left h2 1
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hlt]
        omega
      · have heqHalf : s - (⌊s⌋ : ℝ) = 1 / 2 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        have hcomp : 1 - (s - (⌊s⌋ : ℝ)) = 1 / 2 := by rw [heqHalf, h12]
        rw [ite_eq_right h1, ite_eq_right h2, hcomp, ite_eq_right (lt_irrefl _),
          ite_eq_right (lt_irrefl _)]
        by_cases heven : ⌊s⌋ % 2 = 0
        · rw [ite_eq_left heven, ite_eq_right (by omega)]
          omega
        · rw [ite_eq_right heven, ite_eq_left (by omega)]
          omega

theorem nearestEvenInt_mono {s t : ℝ} (h : s ≤ t) : nearestEvenInt s ≤ nearestEvenInt t := by
  have hf : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_mono h
  by_cases heq : ⌊s⌋ = ⌊t⌋
  · have hsub : s - (⌊t⌋ : ℝ) ≤ t - (⌊t⌋ : ℝ) := sub_le_sub_right h _
    unfold nearestEvenInt
    rw [heq]
    by_cases h1 : s - (⌊t⌋ : ℝ) < 1 / 2
    · rw [ite_eq_left h1]; split_ifs <;> omega
    · by_cases h2 : 1 / 2 < s - (⌊t⌋ : ℝ)
      · have htgt : 1 / 2 < t - (⌊t⌋ : ℝ) := lt_of_lt_of_le h2 hsub
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (not_lt_of_gt htgt), ite_eq_left htgt]
      · rw [ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (not_lt_of_ge (le_trans (le_of_not_gt h1) hsub))]
        split_ifs <;> omega
  · have bs := nearestEvenInt_bounds s
    have bt := nearestEvenInt_bounds t
    omega

theorem nearestEvenInt_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ nearestEvenInt s := by
  simpa [nearestEvenInt_zero] using nearestEvenInt_mono hs

noncomputable def roundNearestEven (spec : Format) (x : ℝ) : ℝ :=
  (nearestEvenInt (x * (2 : ℝ) ^ (-cexp spec x)) : ℝ) * (2 : ℝ) ^ cexp spec x

theorem roundNearestEven_zero (spec : Format) : roundNearestEven spec 0 = 0 := by
  simp [roundNearestEven, nearestEvenInt_zero]

theorem roundNearestEven_neg (spec : Format) (x : ℝ) :
    roundNearestEven spec (-x) = -roundNearestEven spec x := by
  simp only [roundNearestEven, cexp_neg, neg_mul, nearestEvenInt_neg, Int.cast_neg]

theorem roundNearestEven_nonneg (spec : Format) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ roundNearestEven spec x := by
  unfold roundNearestEven
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-cexp spec x) := le_of_lt (zpow_pos (by norm_num) _)
  have h1 : (0 : ℝ) ≤ (nearestEvenInt (x * (2 : ℝ) ^ (-cexp spec x)) : ℝ) := by
    exact_mod_cast nearestEvenInt_nonneg (mul_nonneg hx hp)
  exact mul_nonneg h1 (le_of_lt (zpow_pos (by norm_num) _))

theorem roundNearestEven_half_ulp (spec : Format) (x : ℝ) :
    |roundNearestEven spec x - x| ≤ ulp spec x / 2 := by
  unfold roundNearestEven ulp
  set e := cexp spec x
  have hp : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos zero_lt_two e
  have hrewrite :
      (nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e - x =
        ((nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) - x * (2 : ℝ) ^ (-e)) * (2 : ℝ) ^ e := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  rw [hrewrite, abs_mul, abs_of_pos hp]
  have herr := nearestEvenInt_error (x * (2 : ℝ) ^ (-e))
  exact (mul_le_mul_of_nonneg_right herr hp.le).trans_eq (by rw [one_div, inv_mul_eq_div])

private theorem roundNearestEven_le_zpow (spec : Format) {x : ℝ} {k : Int}
    (h : x ≤ (2 : ℝ) ^ k) (hk : cexp spec x ≤ k) :
    roundNearestEven spec x ≤ (2 : ℝ) ^ k := by
  unfold roundNearestEven
  set e := cexp spec x
  set d := (k - e).toNat
  have hd : e + (d : Int) = k := by dsimp [d]; omega
  have hmul : x * (2 : ℝ) ^ (-e) ≤ (((2 ^ d : Nat) : Int) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-e)))
    have h2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-e) = (((2 ^ d : Nat) : Int) : ℝ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show k + -e = (d : Int) by omega, zpow_natCast]
      push_cast
      rfl
    rwa [h2] at h1
  have hm := nearestEvenInt_mono hmul
  rw [nearestEvenInt_int] at hm
  have hmr : (nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) ≤ (((2 ^ d : Nat) : Int) : ℝ) := by
    exact_mod_cast hm
  calc
    (nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e ≤
        (((2 ^ d : Nat) : Int) : ℝ) * (2 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right hmr (le_of_lt (zpow_pos (by norm_num) e))
    _ = (2 : ℝ) ^ k := by
      push_cast
      rw [← zpow_natCast (2 : ℝ) d, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (d : Int) + e = k by omega]

private theorem zpow_le_roundNearestEven (spec : Format) {y : ℝ} {k : Int}
    (h : (2 : ℝ) ^ k ≤ y) (hk : cexp spec y ≤ k) :
    (2 : ℝ) ^ k ≤ roundNearestEven spec y := by
  unfold roundNearestEven
  set e := cexp spec y
  set d := (k - e).toNat
  have hd : e + (d : Int) = k := by dsimp [d]; omega
  have hmul : (((2 ^ d : Nat) : Int) : ℝ) ≤ y * (2 : ℝ) ^ (-e) := by
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-e)))
    have h2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-e) = (((2 ^ d : Nat) : Int) : ℝ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show k + -e = (d : Int) by omega, zpow_natCast]
      push_cast
      rfl
    rwa [h2] at h1
  have hm := nearestEvenInt_mono hmul
  rw [nearestEvenInt_int] at hm
  have hmr : (((2 ^ d : Nat) : Int) : ℝ) ≤ (nearestEvenInt (y * (2 : ℝ) ^ (-e)) : ℝ) := by
    exact_mod_cast hm
  calc
    (2 : ℝ) ^ k = (((2 ^ d : Nat) : Int) : ℝ) * (2 : ℝ) ^ e := by
      push_cast
      rw [← zpow_natCast (2 : ℝ) d, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (d : Int) + e = k by omega]
    _ ≤ (nearestEvenInt (y * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right hmr (le_of_lt (zpow_pos (by norm_num) e))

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
    have hmul : x * (2 : ℝ) ^ (-cexp spec y) ≤ y * (2 : ℝ) ^ (-cexp spec y) :=
      mul_le_mul_of_nonneg_right hxy (le_of_lt (zpow_pos (by norm_num) _))
    have hm : (nearestEvenInt (x * (2 : ℝ) ^ (-cexp spec y)) : ℝ) ≤
        (nearestEvenInt (y * (2 : ℝ) ^ (-cexp spec y)) : ℝ) := by
      exact_mod_cast nearestEvenInt_mono hmul
    exact mul_le_mul_of_nonneg_right hm (le_of_lt (zpow_pos (by norm_num) _))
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
      · rw [hx0]; exact le_of_lt (zpow_pos (by norm_num) _)
      · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hbx_lt : binade x < binade y := by
          simp only [cexp, hx0, hy_ne, ↓reduceIte, Format.targetExponent] at hlt
          omega
        have hsx := binade_spec x hx0
        rw [abs_of_pos hx_pos] at hsx
        exact le_of_lt (lt_of_lt_of_le hsx.2
          (zpow_le_zpow_right₀ (by norm_num) (by omega)))
    exact le_trans (roundNearestEven_le_zpow spec hx_le (le_trans hce hcy_le))
      (zpow_le_roundNearestEven spec hsy.1 hcy_le)

theorem roundNearestEven_mono (spec : Format) {x y : ℝ} (hxy : x ≤ y) :
    roundNearestEven spec x ≤ roundNearestEven spec y := by
  by_cases hx : 0 ≤ x
  · exact roundNearestEven_mono_nonneg spec hx hxy
  · by_cases hy : 0 ≤ y
    · have h1 : roundNearestEven spec x ≤ 0 := by
        have := roundNearestEven_nonneg spec (show 0 ≤ -x by linarith)
        rw [roundNearestEven_neg] at this
        linarith
      exact le_trans h1 (roundNearestEven_nonneg spec hy)
    · have hm := roundNearestEven_mono_nonneg spec (show 0 ≤ -y by linarith)
        (show -y ≤ -x by linarith)
      rw [roundNearestEven_neg, roundNearestEven_neg] at hm
      linarith

theorem roundNearestEven_exact (spec : Format) (u : UnpackedFloat) (norm : ModelNormalized spec u) :
    roundNearestEven spec (unpackedValue u : ℝ) = (unpackedValue u : ℝ) := by
  cases u with
  | notANumber => contradiction
  | infinity _ => contradiction
  | zero _ => simp [unpackedValue, roundNearestEven_zero]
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
        mul_pos (by exact_mod_cast positive) (zpow_pos (by norm_num) exponent)
      linarith
    have hce : cexp spec (unpackedValue (.finite sign mantissa exponent positive) : ℝ) =
        exponent := by
      simp only [cexp, hne, ↓reduceIte, hbin]
      rw [show totalExponent mantissa exponent - 1 + 1 =
          totalExponent mantissa exponent by omega]
      exact htarget
    unfold roundNearestEven
    rw [hce]
    have hval : (unpackedValue (.finite sign mantissa exponent positive) : ℝ) *
        (2 : ℝ) ^ (-exponent) = ((sign.apply mantissa : Int) : ℝ) := by
      simp only [unpackedValue, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        add_neg_cancel, zpow_zero, mul_one]
      cases sign <;> simp [signCoefficient, Sign.apply]
    rw [hval, nearestEvenInt_int]
    simp only [unpackedValue, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
    cases sign <;> simp [signCoefficient, Sign.apply]

theorem canonical64 (value : Binary64) (finite : value.Finite) :
    (decoded64 value).isFinite = true ∧ ModelNormalized Format.binary64 (decoded64 value) ∧
      ModelFits Format.binary64 (decoded64 value) :=
  ⟨(model_decoded64_finite value).mpr finite,
    model_unpack_format Format.binary64 (by decide) value.bits.toBitVec
      ((model_decoded64_finite value).mpr finite)⟩

theorem canonical32 (value : Binary32) (finite : value.Finite) :
    (decoded32 value).isFinite = true ∧ ModelNormalized Format.binary32 (decoded32 value) ∧
      ModelFits Format.binary32 (decoded32 value) :=
  ⟨(model_decoded32_finite value).mpr finite,
    model_unpack_format Format.binary32 (by decide) value.bits.toBitVec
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
  | exact => rw [AccuracyRepresents] at h; constructor <;> linarith
  | inexact ord =>
    cases ord <;> rw [AccuracyRepresents] at h <;> constructor <;> linarith

theorem accuracy_roundToNearestEven_eq (m : Nat) (acc : Accuracy) (r : ℝ)
    (h : AccuracyRepresents m acc r) :
    ((acc.roundToNearestEven m : Nat) : Int) = nearestEvenInt r := by
  have hb := accuracyRepresents_bounds m acc r h
  have hfl : ⌊r⌋ = (m : Int) := Int.floor_eq_iff.mpr (by simpa using hb)
  unfold nearestEvenInt
  rw [hfl, Int.cast_natCast]
  cases acc with
  | exact =>
    rw [AccuracyRepresents] at h
    rw [ite_eq_left (by rw [h, sub_self]; exact div_pos zero_lt_one zero_lt_two)]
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
      · rw [ite_eq_left (by omega), he]
        omega
      · rw [ite_eq_right (by omega)]
        have h1 : m % 2 = 1 := by omega
        rw [h1]
        omega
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

theorem shiftRightOne_represents (em : ExtendedMantissa) (r : ℝ)
    (h : ExtendedRepresents em r) :
    ExtendedRepresents em.shiftRightOne (r / 2) := by
  rcases em with ⟨m, rb, sb⟩
  have hdiv : (m : ℝ) = 2 * ((m / 2 : Nat) : ℝ) + ((m % 2 : Nat) : ℝ) := by
    have hnat : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
    exact_mod_cast hnat
  set q : ℝ := ((m / 2 : Nat) : ℝ)
  have hqHalf : (2 * q + 1) / 2 = q + 1 / 2 := by
    rw [add_div, mul_div_cancel_left₀ q two_ne_zero]
  have hqOne : (2 * q + 2) / 2 = q + 1 := by
    rw [add_div, mul_div_cancel_left₀ q two_ne_zero, div_self two_ne_zero]
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases hmod with h0 | h1
  · have hrb : (m % 2 != 0) = false := by simp [h0]
    have hm2 : (m : ℝ) = 2 * q := by rw [hdiv, h0, Nat.cast_zero, add_zero]
    cases rb <;> cases sb
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.or_self,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [h, hm2, mul_div_cancel_left₀ q two_ne_zero]
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.false_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [hm2] at h
      refine ⟨(lt_div_iff₀ zero_lt_two).mpr (by rw [mul_comm]; exact h.1),
        hqHalf ▸ div_lt_div_of_pos_right (lt_trans h.2 (add_lt_add_right (by norm_num) _))
          zero_lt_two⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [h, hm2]
      refine ⟨(lt_div_iff₀ zero_lt_two).mpr (by
          rw [mul_comm]; exact lt_add_of_pos_right _ (div_pos zero_lt_one zero_lt_two)),
        hqHalf ▸ div_lt_div_of_pos_right (add_lt_add_right (by norm_num) _) zero_lt_two⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [hm2] at h
      refine ⟨(lt_div_iff₀ zero_lt_two).mpr (by
          rw [mul_comm]; exact lt_trans (lt_add_of_pos_right _ (div_pos zero_lt_one zero_lt_two))
            h.1),
        hqHalf ▸ div_lt_div_of_pos_right h.2 zero_lt_two⟩
  · have hrb : (m % 2 != 0) = true := by simp [h1]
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
      refine ⟨hqHalf ▸ div_lt_div_of_pos_right h.1 zero_lt_two,
        hqOne ▸ div_lt_div_of_pos_right
          (lt_trans h.2 (by rw [add_assoc]; exact add_lt_add_right (by norm_num) _)) zero_lt_two⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [h, hm2]
      refine ⟨hqHalf ▸ div_lt_div_of_pos_right (lt_add_of_pos_right _
          (div_pos zero_lt_one zero_lt_two)) zero_lt_two,
        hqOne ▸ div_lt_div_of_pos_right
          (by rw [add_assoc]; exact add_lt_add_right (by norm_num) _) zero_lt_two⟩
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      rw [hm2] at h
      refine ⟨hqHalf ▸ div_lt_div_of_pos_right (lt_trans (lt_add_of_pos_right _
          (div_pos zero_lt_one zero_lt_two)) h.1) zero_lt_two,
        hqOne ▸ div_lt_div_of_pos_right
          (by rw [show (2 : ℝ) * q + 2 = 2 * q + 1 + 1 by ring]; exact h.2) zero_lt_two⟩

theorem shiftRight_represents (em : ExtendedMantissa) (shift : Nat) (r : ℝ)
    (h : ExtendedRepresents em r) :
    ExtendedRepresents (em >>> shift) (r / (2 : ℝ) ^ shift) := by
  induction shift with
  | zero =>
    change ExtendedRepresents em (r / (2 : ℝ) ^ 0)
    simpa using h
  | succ shift ih =>
    change ExtendedRepresents (ExtendedMantissa.shiftRightOne (em >>> shift)) _
    have hstep := shiftRightOne_represents (em >>> shift) (r / (2 : ℝ) ^ shift) ih
    have hdiv : r / (2 : ℝ) ^ shift / 2 = r / (2 : ℝ) ^ (shift + 1) := by
      rw [pow_succ, div_div]
    rwa [hdiv] at hstep

theorem accuracyOfFraction_represents (num den : Nat) (hden : 0 < den) :
    AccuracyRepresents (num / den) (accuracyOfFraction (num % den) den)
      ((num : ℝ) / (den : ℝ)) := by
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hrem_lt : num % den < den := Nat.mod_lt num hden
  have hdecomp :
      (num : ℝ) / (den : ℝ) = ((num / den : Nat) : ℝ) + (num % den : ℝ) / (den : ℝ) := by
    have hnat : num = den * (num / den) + num % den := (Nat.div_add_mod num den).symm
    have hr : (num : ℝ) = (den : ℝ) * ((num / den : Nat) : ℝ) + (num % den : ℝ) := by
      exact_mod_cast hnat
    rw [hr, add_div, mul_div_cancel_left₀ _ (ne_of_gt hden_r)]
  unfold accuracyOfFraction
  by_cases hrem : num % den = 0
  · rw [ite_eq_left hrem, AccuracyRepresents, hdecomp, hrem]
    simp
  · rw [ite_eq_right hrem]
    have hrem_pos : (0 : ℝ) < (num % den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hrem
    have hrem_lt_r : (num % den : ℝ) < (den : ℝ) := by exact_mod_cast hrem_lt
    cases hcmp : compare (2 * (num % den)) den with
    | lt =>
      have hlt : 2 * (num % den) < den := (Nat.compare_eq_lt).mp hcmp
      have hltr : 2 * (num % den : ℝ) < (den : ℝ) := by exact_mod_cast hlt
      rw [AccuracyRepresents, hdecomp]
      refine ⟨lt_add_of_pos_right _ (div_pos hrem_pos hden_r), add_lt_add_right ?_ _⟩
      exact (div_lt_div_iff₀ hden_r zero_lt_two).mpr (by rw [mul_comm, one_mul]; exact hltr)
    | eq =>
      have heq : 2 * (num % den) = den := (Nat.compare_eq_eq).mp hcmp
      have heqr : 2 * (num % den : ℝ) = (den : ℝ) := by exact_mod_cast heq
      rw [AccuracyRepresents, hdecomp]
      have hhalf : (num % den : ℝ) / (den : ℝ) = 1 / 2 :=
        (div_eq_div_iff (ne_of_gt hden_r) two_ne_zero).mpr (by rw [mul_comm, one_mul]; exact heqr)
      rw [hhalf]
    | gt =>
      have hgt : den < 2 * (num % den) := (Nat.compare_eq_gt).mp hcmp
      have hgtr : (den : ℝ) < 2 * (num % den : ℝ) := by exact_mod_cast hgt
      rw [AccuracyRepresents, hdecomp]
      refine ⟨add_lt_add_right ?_ _, add_lt_add_right ((div_lt_one hden_r).mpr hrem_lt_r) _⟩
      exact (div_lt_div_iff₀ zero_lt_two hden_r).mpr (by rw [one_mul, mul_comm]; exact hgtr)

theorem unpackedValue_roundWithAccuracy_eq (spec : Format) (sign : Sign) (m : Nat) (e : Int)
    (acc : Accuracy) (r : ℝ) (hrep : AccuracyRepresents m acc r)
    (hready :
      if m = 0 then e ≤ spec.minExponent else e ≤ spec.targetExponent (totalExponent m e)) :
    (unpackedValue (roundWithAccuracy spec sign m e acc) : ℝ) =
      roundNearestEven spec ((signCoefficient sign : ℝ) * r * (2 : ℝ) ^ e) := by
  set x : ℝ := (signCoefficient sign : ℝ) * r * (2 : ℝ) ^ e
  have hsign_abs : |(signCoefficient sign : ℝ)| = 1 := by
    cases sign <;> norm_num [signCoefficient]
  have hb := accuracyRepresents_bounds m acc r hrep
  have hr_nonneg : 0 ≤ r := le_trans (Nat.cast_nonneg m) hb.1
  have habs_x : |x| = r * (2 : ℝ) ^ e := by
    dsimp [x]
    rw [abs_mul, abs_mul, hsign_abs, one_mul, abs_of_nonneg hr_nonneg,
      abs_of_pos (zpow_pos (by norm_num) e)]
  by_cases hr0 : r = 0
  · have hm0 : m = 0 := by
      have : (m : ℝ) ≤ 0 := hr0 ▸ hb.1
      exact_mod_cast le_antisymm this (Nat.cast_nonneg m)
    have hacc : acc = .exact := by
      cases acc with
      | exact => rfl
      | inexact ord =>
        cases ord <;> rw [AccuracyRepresents] at hrep <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    subst hm0 hacc
    have hx0 : x = 0 := by simp [x, hr0]
    rw [hx0, roundNearestEven_zero, model_roundWithAccuracy_zero]
    simp [unpackedValue]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at habs_x
      have hpos : 0 < r * (2 : ℝ) ^ e := mul_pos hr_pos (zpow_pos (by norm_num) e)
      linarith
    have htarget_eq : spec.targetExponent (totalExponent m e) = cexp spec x := by
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0] at hready
        have hlt1 : r < 1 := by simpa [hm0] using hb.2
        have hx_lt : |x| < (2 : ℝ) ^ spec.minExponent := by
          rw [habs_x]
          calc
            r * (2 : ℝ) ^ e < 1 * (2 : ℝ) ^ e :=
              mul_lt_mul_of_pos_right hlt1 (zpow_pos (by norm_num) e)
            _ = (2 : ℝ) ^ e := one_mul _
            _ ≤ (2 : ℝ) ^ spec.minExponent := zpow_le_zpow_right₀ (by norm_num) hready
        have hbin_lt : binade x < spec.minExponent := by
          have hs := binade_spec x hx_ne
          exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
            (lt_of_le_of_lt hs.1 hx_lt)
        have hprec : 0 < spec.mantissaBits := by simp [Format.mantissaBits]
        simp only [cexp, hx_ne, ↓reduceIte, Format.targetExponent, totalExponent, hm0,
          Nat.log2_zero, Nat.cast_zero, zero_add]
        omega
      · have hlog := (Nat.log2_eq_iff hm0).mp rfl
        have hlo_r : (2 : ℝ) ^ ((m.log2 : Int) + e) ≤ |x| := by
          rw [habs_x, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          have h1 : (2 : ℝ) ^ m.log2 ≤ (m : ℝ) := by exact_mod_cast hlog.1
          exact mul_le_mul_of_nonneg_right (le_trans h1 hb.1)
            (le_of_lt (zpow_pos (by norm_num) e))
        have hhi_r : |x| < (2 : ℝ) ^ ((m.log2 : Int) + e + 1) := by
          rw [habs_x, show (m.log2 : Int) + e + 1 = ((m.log2 + 1 : Nat) : Int) + e by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m.log2 + 1) := by exact_mod_cast hlog.2
          exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hb.2 h2) (zpow_pos (by norm_num) e)
        have hbin : binade x = (m.log2 : Int) + e := binade_eq_of_bounds x _ hlo_r hhi_r
        simp only [cexp, hx_ne, ↓reduceIte, hbin, totalExponent]
        congr 1
        omega
    have he_le : e ≤ cexp spec x := by
      rw [← htarget_eq]
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0] at hready
        have hprec : 0 < spec.mantissaBits := by simp [Format.mantissaBits]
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
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2
      omega
    rw [hfirst_e]
    unfold roundNearestEven
    push_cast
    have hround_r :
        ((shiftToTargetExponent spec m e acc).1.roundedMantissa : ℝ) =
          (nearestEvenInt (r / (2 : ℝ) ^ shift) : ℝ) := by
      exact_mod_cast hrounded_eq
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
    simp [unpackedValue, roundNearestEven_zero]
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
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    push_cast
    calc
      (signCoefficient sign : ℝ) * ((m : ℝ) * (2 : ℝ) ^ shift) *
          (2 : ℝ) ^ (e - (shift : Int)) =
          (signCoefficient sign : ℝ) * (m : ℝ) *
            ((2 : ℝ) ^ shift * (2 : ℝ) ^ (e - (shift : Int))) := by
        ring
      _ = _ := by rw [hp]

theorem unpackedValue_normalize_eq (spec : Format) (m : Int) (e : Int) (zeroSign : Sign) :
    (unpackedValue (normalize spec m e zeroSign) : ℝ) =
      roundNearestEven spec ((m : ℝ) * (2 : ℝ) ^ e) := by
  unfold normalize
  split
  · rename_i hlt
    have hn : m < 0 := Int.compare_eq_lt.mp hlt
    rw [unpackedValue_round_eq]
    congr 1
    have hto : ((-m).toNat : Int) = -m := Int.toNat_of_nonneg (by omega)
    have hr : ((-m).toNat : ℝ) = -(m : ℝ) := by exact_mod_cast hto
    simp only [signCoefficient, Rat.cast_neg, Rat.cast_one, hr]
    ring
  · rename_i heq
    have hz : m = 0 := Int.compare_eq_eq.mp heq
    subst hz
    simp [unpackedValue, roundNearestEven_zero]
  · rename_i hgt
    have hp : 0 < m := Int.compare_eq_gt.mp hgt
    rw [unpackedValue_round_eq]
    congr 1
    have hto : (m.toNat : Int) = m := Int.toNat_of_nonneg (by omega)
    have hr : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast hto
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
      cases ls <;> cases rs <;> simp [UnpackedFloat.add, unpackedValue, roundNearestEven_zero]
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
      push_cast at hsum_r
      rw [Int.cast_add]
      exact hsum_r

theorem unpackedValue_sub_roundNearestEven (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right) :
    (unpackedValue (UnpackedFloat.sub spec left right) : ℝ) =
      roundNearestEven spec ((unpackedValue left : ℝ) - (unpackedValue right : ℝ)) := by
  rw [model_sub_add_neg, unpackedValue_add_roundNearestEven spec left (UnpackedFloat.neg right)
    leftNormal (model_neg_normalized spec right rightNormal), model_neg_value]
  push_cast
  rw [sub_eq_add_neg]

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
    | zero _ => simp [UnpackedFloat.mul, unpackedValue, roundNearestEven_zero]
    | finite _ _ _ _ => simp [UnpackedFloat.mul, unpackedValue, roundNearestEven_zero]
  | finite ls lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ => simp [UnpackedFloat.mul, unpackedValue, roundNearestEven_zero]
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
        rw [model_sign_product_value, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        simp only [unpackedValue, Nat.cast_mul]
        ring
      have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
      push_cast at hr
      rw [Nat.cast_mul]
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
      simp [UnpackedFloat.div, unpackedValue, roundNearestEven_zero]
    | finite ls lm le lp =>
      have hready := model_divCore_ready spec lm rm le re lp rp
      dsimp only at hready
      let target := min (le - re) (spec.targetExponent (totalExponent lm le - totalExponent rm re))
      let shift := (le - re - target).toNat
      let num := lm * 2 ^ shift
      have hcore :
          divCore spec lm le rm re = (num / rm, target, accuracyOfFraction (num % rm) rm) := by
        simp [divCore, Nat.shiftLeft_eq, target, shift, num]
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
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hshifted]
      have hrat_q := model_signed_ratio ls rs lm rm le re
      have hrat_r := congrArg (fun q : ℚ => (q : ℝ)) hrat_q
      push_cast at hrat_r
      have hnum_r : (num : ℝ) = (lm : ℝ) * (2 : ℝ) ^ shift := by
        dsimp [num]
        push_cast
        rfl
      rw [hnum_r]
      calc
        (signCoefficient (ls / rs) : ℝ) * ((lm : ℝ) * (2 : ℝ) ^ shift / (rm : ℝ)) *
            (2 : ℝ) ^ target =
          (signCoefficient (ls / rs) : ℝ) * ((lm : ℝ) / (rm : ℝ)) *
            ((2 : ℝ) ^ shift * (2 : ℝ) ^ target) := by ring
        _ = (signCoefficient (ls / rs) : ℝ) * ((lm : ℝ) / (rm : ℝ)) *
              (2 : ℝ) ^ (le - re) := by
          rw [hpow]
        _ = (unpackedValue (.finite ls lm le lp) : ℝ) /
              (unpackedValue (.finite rs rm re rp) : ℝ) := by
          simp only [unpackedValue]
          push_cast
          exact hrat_r.symm

theorem model_unpack_pack_of_finite (spec : Format) (u : UnpackedFloat)
    (norm : ModelNormalized spec u) (hfin : (unpack spec (pack spec u)).isFinite = true) :
    unpack spec (pack spec u) = u := by
  apply model_unpack_pack_normalized spec u norm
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
    simp [UnpackedFloat.isFinite] at hfin

theorem model_pack_fits_iff (spec : Format) (u : UnpackedFloat) (norm : ModelNormalized spec u) :
    (unpack spec (pack spec u)).isFinite = true ↔ ModelFits spec u := by
  constructor
  · intro hfin
    cases u with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ => trivial
    | finite sign mantissa exponent positive =>
      dsimp only [ModelFits]
      by_contra hnot
      have hge : 2 ^ spec.exponentBits ≤
          (exponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1 := by omega
      have hpack : pack spec (.finite sign mantissa exponent positive) =
          packedInfinity spec sign := by
        unfold pack
        exact ite_eq_left hge
      rw [hpack] at hfin
      unfold packedInfinity at hfin
      rw [model_unpack_components] at hfin
      simp [UnpackedFloat.isFinite] at hfin
  · intro hfits
    rw [model_unpack_pack_normalized spec u norm hfits]
    exact model_normalized_finite spec u norm

theorem binary64_add_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite) :
    ((numerical64 (left.add right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) + (numerical64 right : ℝ)) := by
  have ln := (canonical64 left leftFinite).2.1
  have rn := (canonical64 right rightFinite).2.1
  have hnorm := model_add_normalized Format.binary64 (decoded64 left) (decoded64 right) ln rn
  have hdec_fin : (decoded64 (left.add right)).isFinite = true :=
    (model_decoded64_finite _).mpr finite
  have hdec_eq : decoded64 (left.add right) =
      unpack Format.binary64 (pack Format.binary64
        (UnpackedFloat.add Format.binary64 (decoded64 left) (decoded64 right))) := by
    change unpack Format.binary64 (pack Format.binary64
      (UnpackedFloat.add Format.binary64 (Float.Model.ofBits left.bits).unpack
        (Float.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits64_decoded left leftFinite, model_ofBits64_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary64 _ hnorm hdec_fin
  unfold numerical64
  rw [hdec_eq, hunpack]
  exact unpackedValue_add_roundNearestEven Format.binary64 (decoded64 left) (decoded64 right) ln rn

theorem binary64_sub_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite) :
    ((numerical64 (left.sub right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) - (numerical64 right : ℝ)) := by
  have ln := (canonical64 left leftFinite).2.1
  have rn := (canonical64 right rightFinite).2.1
  have hnorm := model_sub_normalized Format.binary64 (decoded64 left) (decoded64 right) ln rn
  have hdec_fin : (decoded64 (left.sub right)).isFinite = true :=
    (model_decoded64_finite _).mpr finite
  have hdec_eq : decoded64 (left.sub right) =
      unpack Format.binary64 (pack Format.binary64
        (UnpackedFloat.sub Format.binary64 (decoded64 left) (decoded64 right))) := by
    change unpack Format.binary64 (pack Format.binary64
      (UnpackedFloat.sub Format.binary64 (Float.Model.ofBits left.bits).unpack
        (Float.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits64_decoded left leftFinite, model_ofBits64_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary64 _ hnorm hdec_fin
  unfold numerical64
  rw [hdec_eq, hunpack]
  exact unpackedValue_sub_roundNearestEven Format.binary64 (decoded64 left) (decoded64 right) ln rn

theorem binary64_mul_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite) :
    ((numerical64 (left.mul right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) * (numerical64 right : ℝ)) := by
  have ln := (canonical64 left leftFinite).2.1
  have rn := (canonical64 right rightFinite).2.1
  have hnorm := model_mul_normalized Format.binary64 (decoded64 left) (decoded64 right) ln rn
  have hdec_fin : (decoded64 (left.mul right)).isFinite = true :=
    (model_decoded64_finite _).mpr finite
  have hdec_eq : decoded64 (left.mul right) =
      unpack Format.binary64 (pack Format.binary64
        (UnpackedFloat.mul Format.binary64 (decoded64 left) (decoded64 right))) := by
    change unpack Format.binary64 (pack Format.binary64
      (UnpackedFloat.mul Format.binary64 (Float.Model.ofBits left.bits).unpack
        (Float.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits64_decoded left leftFinite, model_ofBits64_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary64 _ hnorm hdec_fin
  unfold numerical64
  rw [hdec_eq, hunpack]
  exact unpackedValue_mul_roundNearestEven Format.binary64 (decoded64 left) (decoded64 right) ln rn

theorem binary64_div_roundNearestEven (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (nonzero : numerical64 right ≠ 0)
    (finite : (left.div right).Finite) :
    ((numerical64 (left.div right) : ℚ) : ℝ) =
      roundNearestEven Format.binary64 ((numerical64 left : ℝ) / (numerical64 right : ℝ)) := by
  have ln := (canonical64 left leftFinite).2.1
  have rn := (canonical64 right rightFinite).2.1
  have hnorm :=
    model_div_normalized Format.binary64 (decoded64 left) (decoded64 right) ln rn nonzero
  have hdec_fin : (decoded64 (left.div right)).isFinite = true :=
    (model_decoded64_finite _).mpr finite
  have hdec_eq : decoded64 (left.div right) =
      unpack Format.binary64 (pack Format.binary64
        (UnpackedFloat.div Format.binary64 (decoded64 left) (decoded64 right))) := by
    change unpack Format.binary64 (pack Format.binary64
      (UnpackedFloat.div Format.binary64 (Float.Model.ofBits left.bits).unpack
        (Float.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits64_decoded left leftFinite, model_ofBits64_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary64 _ hnorm hdec_fin
  unfold numerical64
  rw [hdec_eq, hunpack]
  exact unpackedValue_div_roundNearestEven Format.binary64 (decoded64 left) (decoded64 right)
    ln rn nonzero

theorem binary32_add_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite) :
    ((numerical32 (left.add right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) + (numerical32 right : ℝ)) := by
  have ln := (canonical32 left leftFinite).2.1
  have rn := (canonical32 right rightFinite).2.1
  have hnorm := model_add_normalized Format.binary32 (decoded32 left) (decoded32 right) ln rn
  have hdec_fin : (decoded32 (left.add right)).isFinite = true :=
    (model_decoded32_finite _).mpr finite
  have hdec_eq : decoded32 (left.add right) =
      unpack Format.binary32 (pack Format.binary32
        (UnpackedFloat.add Format.binary32 (decoded32 left) (decoded32 right))) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.add Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary32 _ hnorm hdec_fin
  unfold numerical32
  rw [hdec_eq, hunpack]
  exact unpackedValue_add_roundNearestEven Format.binary32 (decoded32 left) (decoded32 right) ln rn

theorem binary32_sub_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite) :
    ((numerical32 (left.sub right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) - (numerical32 right : ℝ)) := by
  have ln := (canonical32 left leftFinite).2.1
  have rn := (canonical32 right rightFinite).2.1
  have hnorm := model_sub_normalized Format.binary32 (decoded32 left) (decoded32 right) ln rn
  have hdec_fin : (decoded32 (left.sub right)).isFinite = true :=
    (model_decoded32_finite _).mpr finite
  have hdec_eq : decoded32 (left.sub right) =
      unpack Format.binary32 (pack Format.binary32
        (UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right))) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.sub Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary32 _ hnorm hdec_fin
  unfold numerical32
  rw [hdec_eq, hunpack]
  exact unpackedValue_sub_roundNearestEven Format.binary32 (decoded32 left) (decoded32 right) ln rn

theorem binary32_mul_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite) :
    ((numerical32 (left.mul right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) * (numerical32 right : ℝ)) := by
  have ln := (canonical32 left leftFinite).2.1
  have rn := (canonical32 right rightFinite).2.1
  have hnorm := model_mul_normalized Format.binary32 (decoded32 left) (decoded32 right) ln rn
  have hdec_fin : (decoded32 (left.mul right)).isFinite = true :=
    (model_decoded32_finite _).mpr finite
  have hdec_eq : decoded32 (left.mul right) =
      unpack Format.binary32 (pack Format.binary32
        (UnpackedFloat.mul Format.binary32 (decoded32 left) (decoded32 right))) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary32 _ hnorm hdec_fin
  unfold numerical32
  rw [hdec_eq, hunpack]
  exact unpackedValue_mul_roundNearestEven Format.binary32 (decoded32 left) (decoded32 right) ln rn

theorem binary32_div_roundNearestEven (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (nonzero : numerical32 right ≠ 0)
    (finite : (left.div right).Finite) :
    ((numerical32 (left.div right) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 left : ℝ) / (numerical32 right : ℝ)) := by
  have ln := (canonical32 left leftFinite).2.1
  have rn := (canonical32 right rightFinite).2.1
  have hnorm :=
    model_div_normalized Format.binary32 (decoded32 left) (decoded32 right) ln rn nonzero
  have hdec_fin : (decoded32 (left.div right)).isFinite = true :=
    (model_decoded32_finite _).mpr finite
  have hdec_eq : decoded32 (left.div right) =
      unpack Format.binary32 (pack Format.binary32
        (UnpackedFloat.div Format.binary32 (decoded32 left) (decoded32 right))) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.div Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
  rw [hdec_eq] at hdec_fin
  have hunpack := model_unpack_pack_of_finite Format.binary32 _ hnorm hdec_fin
  unfold numerical32
  rw [hdec_eq, hunpack]
  exact unpackedValue_div_roundNearestEven Format.binary32 (decoded32 left) (decoded32 right)
    ln rn nonzero

theorem roundAt64_error (x : ℝ) (bound : |x| ≤ 65536) :
    |roundNearestEven Format.binary64 x - x| ≤ 1 / 137438953472 := by
  have half := roundNearestEven_half_ulp Format.binary64 x
  have hpower : (2 : ℝ) ^ (16 : Int) = 65536 := by norm_num
  have hexp : Format.binary64.targetExponent (16 + 1) = -36 := by decide
  have spacing : ulp Format.binary64 x ≤ 1 / 68719476736 := by
    rw [← ulp_abs]
    calc
      ulp Format.binary64 |x| ≤ ulp Format.binary64 ((2 : ℝ) ^ (16 : Int)) :=
        ulp_mono Format.binary64 (abs_nonneg x) (by rw [hpower]; exact bound)
      _ = (2 : ℝ) ^ (-36 : Int) := by rw [ulp_zpow, hexp]
      _ = 1 / 68719476736 := by norm_num
  linarith

theorem binary64_div_half_unit_error (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (nonzero : numerical64 right ≠ 0)
    (bound : |numerical64 left / numerical64 right| ≤ 65536) :
    (left.div right).Finite ∧
      |numerical64 (left.div right) - numerical64 left / numerical64 right| ≤
        1 / 137438953472 := by
  have finite := (binary64_div_finite_error left right leftFinite rightFinite nonzero bound).1
  refine ⟨finite, ?_⟩
  have rounded := binary64_div_roundNearestEven left right leftFinite rightFinite nonzero finite
  have realBound : |(numerical64 left : ℝ) / (numerical64 right : ℝ)| ≤ 65536 := by
    exact_mod_cast bound
  have error := roundAt64_error _ realBound
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem roundAt32_error_unit (x : ℝ) (bound : |x| ≤ 128) :
    |roundNearestEven Format.binary32 x - x| ≤ 1 / 131072 := by
  have half := roundNearestEven_half_ulp Format.binary32 x
  have hpower : (2 : ℝ) ^ (7 : Int) = 128 := by norm_num
  have hexp : Format.binary32.targetExponent (7 + 1) = -16 := by decide
  have spacing : ulp Format.binary32 x ≤ 1 / 65536 := by
    rw [← ulp_abs]
    calc
      ulp Format.binary32 |x| ≤ ulp Format.binary32 ((2 : ℝ) ^ (7 : Int)) :=
        ulp_mono Format.binary32 (abs_nonneg x) (by rw [hpower]; exact bound)
      _ = (2 : ℝ) ^ (-16 : Int) := by rw [ulp_zpow, hexp]
      _ = 1 / 65536 := by norm_num
  linarith

theorem roundAt32_error_sum (x : ℝ) (bound : |x| ≤ 8192) :
    |roundNearestEven Format.binary32 x - x| ≤ 1 / 2048 := by
  have half := roundNearestEven_half_ulp Format.binary32 x
  have hpower : (2 : ℝ) ^ (13 : Int) = 8192 := by norm_num
  have hexp : Format.binary32.targetExponent (13 + 1) = -10 := by decide
  have spacing : ulp Format.binary32 x ≤ 1 / 1024 := by
    rw [← ulp_abs]
    calc
      ulp Format.binary32 |x| ≤ ulp Format.binary32 ((2 : ℝ) ^ (13 : Int)) :=
        ulp_mono Format.binary32 (abs_nonneg x) (by rw [hpower]; exact bound)
      _ = (2 : ℝ) ^ (-10 : Int) := by rw [ulp_zpow, hexp]
      _ = 1 / 1024 := by norm_num
  linarith

theorem roundAt32_relative (x : ℝ) :
    |roundNearestEven Format.binary32 x - x| ≤ |x| / 16777216 + 1 / 2 ^ 150 := by
  by_cases zero : x = 0
  · rw [zero, roundNearestEven_zero]
    norm_num
  have half := roundNearestEven_half_ulp Format.binary32 x
  have ulpEq : ulp Format.binary32 x = (2 : ℝ) ^ max (binade x + 1 - 24) (-149 : Int) := by
    simp only [ulp, cexp, zero, ↓reduceIte, Format.targetExponent, Format.mantissaBits,
      Format.minExponent]
    rfl
  have ulpBound : ulp Format.binary32 x ≤ |x| / 8388608 + 1 / 2 ^ 149 := by
    rw [ulpEq]
    by_cases subnormal : binade x + 1 - 24 ≤ -149
    · rw [max_eq_right subnormal]
      have under : (2 : ℝ) ^ (-149 : Int) = 1 / 2 ^ 149 := by norm_num
      rw [under]
      linarith [abs_nonneg x]
    · have subnormal := not_le.mp subnormal
      rw [max_eq_left (le_of_lt subnormal)]
      have hlo := (binade_spec x zero).1
      have shift : (2 : ℝ) ^ (binade x + 1 - 24) = (2 : ℝ) ^ binade x / 8388608 := by
        have split : binade x + 1 - 24 = binade x + (-23 : Int) := by omega
        rw [split, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
      rw [shift]
      have pos : (0 : ℝ) ≤ 1 / 2 ^ 149 := by positivity
      linarith
  linarith

theorem binary32_add_relative (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite) :
    |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤
      |numerical32 left + numerical32 right| / 16777216 + 1 / 2 ^ 150 := by
  have rounded := binary32_add_roundNearestEven left right leftFinite rightFinite finite
  have error := roundAt32_relative ((numerical32 left : ℝ) + (numerical32 right : ℝ))
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem binary32_sub_relative (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite) :
    |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤
      |numerical32 left - numerical32 right| / 16777216 + 1 / 2 ^ 150 := by
  have rounded := binary32_sub_roundNearestEven left right leftFinite rightFinite finite
  have error := roundAt32_relative ((numerical32 left : ℝ) - (numerical32 right : ℝ))
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem binary32_mul_relative (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite) :
    |numerical32 (left.mul right) - numerical32 left * numerical32 right| ≤
      |numerical32 left * numerical32 right| / 16777216 + 1 / 2 ^ 150 := by
  have rounded := binary32_mul_roundNearestEven left right leftFinite rightFinite finite
  have error := roundAt32_relative ((numerical32 left : ℝ) * (numerical32 right : ℝ))
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem binary32_mul_unit_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.mul right).Finite)
    (bound : |numerical32 left * numerical32 right| ≤ 128) :
    |numerical32 (left.mul right) - numerical32 left * numerical32 right| ≤ 1 / 131072 := by
  have rounded := binary32_mul_roundNearestEven left right leftFinite rightFinite finite
  have realBound : |(numerical32 left : ℝ) * (numerical32 right : ℝ)| ≤ 128 := by
    exact_mod_cast bound
  have error := roundAt32_error_unit _ realBound
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem binary32_add_unit_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 128) :
    |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤ 1 / 131072 := by
  have rounded := binary32_add_roundNearestEven left right leftFinite rightFinite finite
  have realBound : |(numerical32 left : ℝ) + (numerical32 right : ℝ)| ≤ 128 := by
    exact_mod_cast bound
  have error := roundAt32_error_unit _ realBound
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem binary32_sub_unit_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.sub right).Finite)
    (bound : |numerical32 left - numerical32 right| ≤ 128) :
    |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤ 1 / 131072 := by
  have rounded := binary32_sub_roundNearestEven left right leftFinite rightFinite finite
  have realBound : |(numerical32 left : ℝ) - (numerical32 right : ℝ)| ≤ 128 := by
    exact_mod_cast bound
  have error := roundAt32_error_unit _ realBound
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem binary32_add_sum_error (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (finite : (left.add right).Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 8192) :
    |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤ 1 / 2048 := by
  have rounded := binary32_add_roundNearestEven left right leftFinite rightFinite finite
  have realBound : |(numerical32 left : ℝ) + (numerical32 right : ℝ)| ≤ 8192 := by
    exact_mod_cast bound
  have error := roundAt32_error_sum _ realBound
  rw [← rounded] at error
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact error)

theorem normal_pos_word32_numerical (word : UInt32)
    (hexp_lo : 1 ≤ word.toNat / 2 ^ 23) (hexp_hi : word.toNat / 2 ^ 23 ≤ 254) :
    (⟨word⟩ : Binary32).Finite ∧
      numerical32 ⟨word⟩ =
        ((2 ^ 23 + word.toNat % 2 ^ 23 : Nat) : ℚ) *
          (2 : ℚ) ^ (((word.toNat / 2 ^ 23 : Nat) : Int) - 150) := by
  have hlt31 : word.toNat < 2 ^ 31 := by omega
  have hmag : (⟨word⟩ : Binary32).magnitude = word.toNat := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt31]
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
  have hdenPos : (0 : ℝ) < denominator := by exact_mod_cast Nat.pos_of_ne_zero denominatorPositive
  have he23 : e + 23 = -((127 - exp : Nat) : ℤ) := by omega
  have he24 : e + 24 = -((126 - exp : Nat) : ℤ) := by omega
  have hlo : (2 : ℝ) ^ (e + 23) ≤ value := by
    rw [he23, zpow_neg, zpow_natCast, ← exact]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hdenPos, one_mul]
    exact_mod_cast inBinade.1
  have hhi : value < (2 : ℝ) ^ (e + 24) := by
    rw [he24, zpow_neg, zpow_natCast, ← exact]
    rw [inv_eq_one_div, div_lt_div_iff₀ hdenPos (by positivity), one_mul]
    exact_mod_cast inBinade.2
  have hpos : 0 < value := lt_of_lt_of_le (zpow_pos (by norm_num) _) hlo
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
    rw [show -e = (shift : ℤ) by omega, zpow_natCast, ← exact]
    ring
  have hcloseReal : |s - (m : ℝ)| < 1 / 2 := by
    have hcloseInt :
        |2 * (numerator : ℝ) * (2 : ℝ) ^ shift - 2 * (m : ℝ) * (denominator : ℝ)| <
          (denominator : ℝ) := by
      have hcast : ((Int.natAbs (2 * (numerator : ℤ) * (2 : ℤ) ^ shift -
          2 * (m : ℤ) * (denominator : ℤ)) : ℕ) : ℝ) < (denominator : ℝ) := by
        exact_mod_cast close
      rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul,
        Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast] at hcast
    have hdiff : s - (m : ℝ) =
        (2 * (numerator : ℝ) * (2 : ℝ) ^ shift - 2 * (m : ℝ) * (denominator : ℝ)) /
          (2 * (denominator : ℝ)) := by
      rw [hsEq]
      field_simp
    rw [hdiff, abs_div, abs_of_pos (mul_pos zero_lt_two hdenPos)]
    rw [div_lt_iff₀ (mul_pos zero_lt_two hdenPos)]
    rwa [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  have hnear : nearestEvenInt s = (m : ℤ) := by
    have hbounds := abs_lt.mp hcloseReal
    have hltHalf : (1 / 2 : ℝ) < 1 := by norm_num
    by_cases hle : (m : ℝ) ≤ s
    · have hfl : ⌊s⌋ = (m : ℤ) := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast hle, by
          push_cast
          exact lt_trans (sub_lt_iff_lt_add'.mp hbounds.2) (add_lt_add_right hltHalf _)⟩
      rw [nearestEvenInt_eq_floor_of_frac_lt_half s (by rw [hfl]; push_cast; exact hbounds.2), hfl]
    · have hlt := not_le.mp hle
      have hloS : (m : ℝ) - 1 / 2 < s := by
        have h1 := add_lt_add_right hbounds.1 (m : ℝ)
        rwa [← sub_eq_add_neg, add_sub_cancel] at h1
      have hfl : ⌊s⌋ = (m : ℤ) - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; exact le_of_lt (lt_trans (sub_lt_sub_left hltHalf (m : ℝ)) hloS),
         by push_cast; rwa [sub_add_cancel]⟩
      rw [nearestEvenInt_eq_ceil_of_frac_gt_half s (by
          rw [hfl]; push_cast
          have h1 := add_lt_add_right hbounds.1 (1 : ℝ)
          rw [sub_sub_eq_add_sub, add_comm s 1]
          rwa [show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num, ← add_sub_assoc] at h1),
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
    rw [hexp_eq]
    push_cast
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [hwordReal, hround]

theorem band030_nearest :
    ((numerical32 (Binary32.mk Constants.band030Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.3 :=
  nearest32 Constants.band030Bits 3 10 0.3 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem band0335_nearest :
    ((numerical32 (Binary32.mk Constants.band0335Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.335 :=
  nearest32 Constants.band0335Bits 335 1000 0.335 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem band060_nearest :
    ((numerical32 (Binary32.mk Constants.band060Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.6 :=
  nearest32 Constants.band060Bits 6 10 0.6 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem band072_nearest :
    ((numerical32 (Binary32.mk Constants.band072Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.72 :=
  nearest32 Constants.band072Bits 72 100 0.72 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem band080_nearest :
    ((numerical32 (Binary32.mk Constants.band080Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.8 :=
  nearest32 Constants.band080Bits 8 10 0.8 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem moist040_nearest :
    ((numerical32 (Binary32.mk Constants.moist040Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.4 :=
  nearest32 Constants.moist040Bits 4 10 0.4 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem gamma90_nearest :
    ((numerical32 (Binary32.mk Constants.gamma90Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.9 :=
  nearest32 Constants.gamma90Bits 9 10 0.9 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem gamma95_nearest :
    ((numerical32 (Binary32.mk Constants.gamma95Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.95 :=
  nearest32 Constants.gamma95Bits 95 100 0.95 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem gamma99_nearest :
    ((numerical32 (Binary32.mk Constants.gamma99Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.99 :=
  nearest32 Constants.gamma99Bits 99 100 0.99 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem alphaInit5e5_nearest :
    ((numerical32 (Binary32.mk Constants.alphaInit5e5Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.00005 :=
  nearest32 Constants.alphaInit5e5Bits 5 100000 0.00005 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem alphaInit1e4_nearest :
    ((numerical32 (Binary32.mk Constants.alphaInit1e4Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.0001 :=
  nearest32 Constants.alphaInit1e4Bits 1 10000 0.0001 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem epsilon1e5_nearest :
    ((numerical32 (Binary32.mk Constants.epsilon1e5Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.00001 :=
  nearest32 Constants.epsilon1e5Bits 1 100000 0.00001 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem eta01_nearest :
    ((numerical32 (Binary32.mk Constants.eta01Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.1 :=
  nearest32 Constants.eta01Bits 1 10 0.1 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem eta025_nearest :
    ((numerical32 (Binary32.mk Constants.eta025Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.25 :=
  nearest32 Constants.eta025Bits 25 100 0.25 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem etaMin1e10_nearest :
    ((numerical32 (Binary32.mk Constants.etaMin1e10Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.0000000001 :=
  nearest32 Constants.etaMin1e10Bits 1 10000000000 0.0000000001 (by decide) (by decide)
    (by norm_num) (by decide) (by decide)

theorem decay0999_nearest :
    ((numerical32 (Binary32.mk Constants.decay0999Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.999 :=
  nearest32 Constants.decay0999Bits 999 1000 0.999 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem meta1e3_nearest :
    ((numerical32 (Binary32.mk Constants.meta1e3Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.001 :=
  nearest32 Constants.meta1e3Bits 1 1000 0.001 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem meta3e2_nearest :
    ((numerical32 (Binary32.mk Constants.meta3e2Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.03 :=
  nearest32 Constants.meta3e2Bits 3 100 0.03 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem tie1e6_nearest :
    ((numerical32 (Binary32.mk Constants.tie1e6Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.000001 :=
  nearest32 Constants.tie1e6Bits 1 1000000 0.000001 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem epsStart_nearest :
    ((numerical32 (Binary32.mk Constants.epsStartBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.5 :=
  nearest32 Constants.epsStartBits 5 10 0.5 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem epsMin_nearest :
    ((numerical32 (Binary32.mk Constants.epsMinBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.05 :=
  nearest32 Constants.epsMinBits 5 100 0.05 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem epsDecay_nearest :
    ((numerical32 (Binary32.mk Constants.epsDecayBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.99999 :=
  nearest32 Constants.epsDecayBits 99999 100000 0.99999 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem optionEpsilon_nearest :
    ((numerical32 (Binary32.mk Constants.optionEpsilonBits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.1 :=
  nearest32 Constants.optionEpsilonBits 1 10 0.1 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

theorem exploreRate1e2_nearest :
    ((numerical32 (Binary32.mk Constants.exploreRate1e2Bits) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 0.01 :=
  nearest32 Constants.exploreRate1e2Bits 1 100 0.01 (by decide) (by decide) (by norm_num)
    (by decide) (by decide)

end AcornVerif.CurrentRounding
