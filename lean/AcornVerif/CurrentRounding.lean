module

public import AcornVerif.CurrentDivision
public import Acorn.Host.Geometry
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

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
  unfold nearestEvenInt
  split_ifs with h1 h2 h3
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith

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
      constructor <;> linarith
    unfold nearestEvenInt
    rw [hfl]
    push_cast
    by_cases h1 : s - (⌊s⌋ : ℝ) < 1 / 2
    · rw [ite_eq_left h1, ite_eq_right (by linarith), ite_eq_left (by linarith)]
      omega
    · by_cases h2 : 1 / 2 < s - (⌊s⌋ : ℝ)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by linarith)]
        omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by linarith),
          ite_eq_right (by linarith)]
        by_cases heven : ⌊s⌋ % 2 = 0
        · rw [ite_eq_left heven, ite_eq_right (by omega)]
          omega
        · rw [ite_eq_right heven, ite_eq_left (by omega)]
          omega

theorem nearestEvenInt_mono {s t : ℝ} (h : s ≤ t) : nearestEvenInt s ≤ nearestEvenInt t := by
  have hf : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_mono h
  by_cases heq : ⌊s⌋ = ⌊t⌋
  · unfold nearestEvenInt
    rw [heq]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first | omega | linarith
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
  have hp : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have hrewrite :
      (nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e - x =
        ((nearestEvenInt (x * (2 : ℝ) ^ (-e)) : ℝ) - x * (2 : ℝ) ^ (-e)) * (2 : ℝ) ^ e := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero, mul_one]
  rw [hrewrite, abs_mul, abs_of_pos hp]
  have herr := nearestEvenInt_error (x * (2 : ℝ) ^ (-e))
  nlinarith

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
    rw [ite_eq_left (by linarith)]
    rfl
  | inexact ord =>
    cases ord with
    | lt =>
      rw [AccuracyRepresents] at h
      rw [ite_eq_left (by linarith)]
      rfl
    | eq =>
      rw [AccuracyRepresents] at h
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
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
      rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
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
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases hmod with h0 | h1
  · have hrb : (m % 2 != 0) = false := by simp [h0]
    have hm2 : (m : ℝ) = 2 * ((m / 2 : Nat) : ℝ) := by rw [hdiv, h0]; norm_num
    cases rb <;> cases sb
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.or_self,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      linarith
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.false_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      constructor <;> linarith
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      constructor <;> linarith
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      constructor <;> linarith
  · have hrb : (m % 2 != 0) = true := by simp [h1]
    have hm2 : (m : ℝ) = 2 * ((m / 2 : Nat) : ℝ) + 1 := by rw [hdiv, h1]; norm_num
    cases rb <;> cases sb
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.or_self,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      linarith
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.false_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      constructor <;> linarith
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      constructor <;> linarith
    · simp only [ExtendedRepresents, ExtendedMantissa.accuracy, AccuracyRepresents] at h
      simp only [ExtendedRepresents, ExtendedMantissa.shiftRightOne, hrb, Bool.true_or,
        ExtendedMantissa.accuracy, AccuracyRepresents]
      constructor <;> linarith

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
      constructor
      · have : 0 < (num % den : ℝ) / (den : ℝ) := div_pos hrem_pos hden_r
        linarith
      · have : (num % den : ℝ) / (den : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hden_r (by norm_num)]
          linarith
        linarith
    | eq =>
      have heq : 2 * (num % den) = den := (Nat.compare_eq_eq).mp hcmp
      have heqr : 2 * (num % den : ℝ) = (den : ℝ) := by exact_mod_cast heq
      rw [AccuracyRepresents, hdecomp]
      have hhalf : (num % den : ℝ) / (den : ℝ) = 1 / 2 := by
        rw [div_eq_div_iff (ne_of_gt hden_r) (by norm_num)]
        linarith
      linarith
    | gt =>
      have hgt : den < 2 * (num % den) := (Nat.compare_eq_gt).mp hcmp
      have hgtr : (den : ℝ) < 2 * (num % den : ℝ) := by exact_mod_cast hgt
      rw [AccuracyRepresents, hdecomp]
      constructor
      · have : 1 / 2 < (num % den : ℝ) / (den : ℝ) := by
          rw [div_lt_div_iff₀ (by norm_num) hden_r]
          linarith
        linarith
      · have : (num % den : ℝ) / (den : ℝ) < 1 := (div_lt_one hden_r).mpr hrem_lt_r
        linarith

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

private theorem normal_pos_word32_numerical (word : UInt32)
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
    rw [hdiff, abs_div, abs_of_pos (mul_pos (by norm_num) hdenPos)]
    rw [div_lt_iff₀ (mul_pos (by norm_num) hdenPos)]
    linarith
  have hnear : nearestEvenInt s = (m : ℤ) := by
    have hbounds := abs_lt.mp hcloseReal
    by_cases hle : (m : ℝ) ≤ s
    · have hfl : ⌊s⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hle, by
        push_cast; linarith⟩
      rw [nearestEvenInt_eq_floor_of_frac_lt_half s (by rw [hfl]; push_cast; linarith), hfl]
    · have hlt := not_le.mp hle
      have hfl : ⌊s⌋ = (m : ℤ) - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by
        push_cast; linarith⟩
      rw [nearestEvenInt_eq_ceil_of_frac_gt_half s (by rw [hfl]; push_cast; linarith), hfl]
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
    ← zpow_natCast (2 : ℚ) 23, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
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
    intro s; cases s using BitVec.casesOn with | ofFin s => fin_cases s <;> rfl
  unfold unpack
  dsimp only
  simp only [hm, he, hs, hsb]
  by_cases hexp1 : unpackExponent (spec := Format.binary32) b = -1#Format.binary32.exponentBits
  · by_cases hm0 :
        unpackMantissa (spec := Format.binary32) b = 0#Format.binary32.mantissaBitsWithoutImplicit
    · simp [hexp1, hm0, UnpackedFloat.neg]
    · simp [hexp1, hm0, UnpackedFloat.neg]
  · by_cases hexp0 : unpackExponent (spec := Format.binary32) b = 0#Format.binary32.exponentBits
    · by_cases hm0 :
          unpackMantissa (spec := Format.binary32) b = 0#Format.binary32.mantissaBitsWithoutImplicit
      · simp [hexp0, hm0, UnpackedFloat.neg]
      · simp [hexp0, hm0, UnpackedFloat.neg]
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
    rw [zpow_zero, mul_one, abs_of_nonneg (by positivity)]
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
    simp only [zpow_zero, mul_one, Format.mantissaBits, Format.minExponent] at h2
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.ofNat Format.binary32 n) - (n : ℚ)) (n : ℚ)
    rw [sub_add_cancel] at htri
    have hn_q : |(n : ℚ)| ≤ (2 : ℚ) ^ 63 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hn
    norm_num at h2 ⊢
    linarith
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
  simp

theorem ofNat32_pos_of_pos (n : Nat) (hpos : 0 < n) (hn : n ≤ 2 ^ 63) :
    0 < numerical32 (Binary32.ofUInt64 n.toUInt64) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
  have hround1 : roundNearestEven Format.binary32 (1 : ℝ) = 1 := by
    simpa only [pow_zero, Nat.cast_one] using roundNearestEven32_pow2 0
  have hm := roundNearestEven_mono Format.binary32 h1
  rw [hround1, ← (ofNat32_finite_and_roundNearestEven n hn).2] at hm
  exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hm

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
          have hpos_q : (0 : ℚ) < (mv : ℚ) * (2 : ℚ) ^ ev := by positivity
          linarith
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
          positivity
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
      rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega] at h2
    have h2le : (2 : ℚ) ^ (k + 2 - 24) ≤ (2 : ℚ) ^ k :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 s)) -
        unpackedValue (decoded32 a) / unpackedValue (decoded32 s))
      (unpackedValue (decoded32 a) / unpackedValue (decoded32 s))
    rw [sub_add_cancel] at htri
    change |unpackedValue (decoded32 a) / unpackedValue (decoded32 s)| ≤ (2 : ℚ) ^ k at hbound
    rw [show (2 : ℚ) ^ (k + 1) = (2 : ℚ) ^ k + (2 : ℚ) ^ k by
      rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_two]]
    linarith [htri, h2, h2le, hbound]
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
  linarith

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
          · exact absurd h2 (zpow_ne_zero _ (by norm_num))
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
            rw [numerical32_xor_sign]; linarith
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
  have h2_val : numerical32 ⟨0x40000000⟩ = 2 := by simpa using h2_info.2
  have hc := canonical32 x hx
  have hc2 := canonical32 ⟨0x40000000⟩ h2_fin
  have hnorm_err := model_mul_dyadic_local Format.binary32
    (decoded32 x) (decoded32 ⟨0x40000000⟩)
    hc.2.1 hc2.2.1 32 (by
      change |numerical32 x * numerical32 ⟨0x40000000⟩| ≤ 2 ^ 32
      rw [h2_val, abs_of_nonneg (by linarith)]
      linarith [show (2 : ℚ) ^ 31 * 2 = 2 ^ 32 by norm_num])
  have hfits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 ⟨0x40000000⟩)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hnorm_err.1) 33
      (by decide)
    have h2 := hnorm_err.2
    simp only [Format.mantissaBits, Format.minExponent] at h2
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary32
          (decoded32 x) (decoded32 ⟨0x40000000⟩)) -
        unpackedValue (decoded32 x) * unpackedValue (decoded32 ⟨0x40000000⟩))
      (unpackedValue (decoded32 x) * unpackedValue (decoded32 ⟨0x40000000⟩))
    rw [sub_add_cancel] at htri
    change _ ≤ (2 : ℚ) ^ 33
    change |unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 x)
        (decoded32 ⟨0x40000000⟩)) - numerical32 x * numerical32 ⟨0x40000000⟩| ≤ _ at h2
    rw [h2_val] at h2
    have h2_q : numerical32 x * 2 =
        unpackedValue (decoded32 x) * unpackedValue (decoded32 ⟨0x40000000⟩) := by
      change numerical32 x * 2 = numerical32 x * numerical32 ⟨0x40000000⟩
      rw [h2_val]
    rw [← h2_q] at htri
    have h_abs : |numerical32 x * 2| ≤ 4294967296 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    norm_num at h2 ⊢
    linarith [htri, h_abs]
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
  · have hm := roundNearestEven_mono Format.binary32
        (show ((2 ^ 3 : Nat) : ℝ) ≤ (numerical32 x : ℝ) * 2 by
          have : (8 : ℝ) ≤ (numerical32 x : ℝ) := by exact_mod_cast hlo
          norm_num; linarith)
    rw [h8_round, ← hmul_round] at hm
    have hq : ((2 ^ 3 : Nat) : ℚ) ≤ numerical32 (x.mul ⟨0x40000000⟩) := by exact_mod_cast hm
    norm_num at hq; exact hq
  · have hm := roundNearestEven_mono Format.binary32
        (show (numerical32 x : ℝ) * 2 ≤ ((2 ^ 32 : Nat) : ℝ) by
          have : (numerical32 x : ℝ) ≤ 2 ^ 31 := by exact_mod_cast hhi
          norm_num; linarith)
    rw [h232_round, ← hmul_round] at hm
    have hq : numerical32 (x.mul ⟨0x40000000⟩) ≤ ((2 ^ 32 : Nat) : ℚ) := by
      exact_mod_cast hm
    norm_num at hq ⊢; exact hq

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
  have h2_val : numerical32 ⟨0x40000000⟩ = 2 := by simpa using h2_info.2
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
  have hs_pos : 0 < numerical32 s := by linarith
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
        exact le_trans hc_abs (by nlinarith [show (2 : ℚ) ^ 63 = (2 : ℚ) ^ 60 * 8 by norm_num])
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
    norm_num at hq; exact hq
  have hs0_hi28 : numerical32 (Binary32.ofUInt64 sNat.toUInt64) ≤ ((2 ^ 28 : Nat) : ℚ) := by
    have hm := roundNearestEven_mono Format.binary32
      (show (sNat : ℝ) ≤ ((2 ^ 28 : Nat) : ℝ) by exact_mod_cast hs_hi)
    rw [h228_round, ← hs_r.2] at hm
    exact_mod_cast hm
  have hs0_hi31 : numerical32 (Binary32.ofUInt64 sNat.toUInt64) ≤ 2 ^ 31 := by
    have hq : ((2 ^ 28 : Nat) : ℚ) ≤ 2 ^ 31 := by norm_num
    exact le_trans hs0_hi28 hq
  have h229 := pow2_word32_eq_rat 0x4e000000 29 (by decide) (by decide)
  have h230 := pow2_word32_eq_rat 0x4e800000 30 (by decide) (by decide)
  have h231 := pow2_word32_eq_rat 0x4f000000 31 (by decide) (by decide)
  have hs1 := binary32_mul_two_le_finite (Binary32.ofUInt64 sNat.toUInt64) ⟨0x4e000000⟩
    hs_r.1 h229.1 hs0_lo hs0_hi31 (by
      rw [h229.2]
      have hmul := mul_le_mul_of_nonneg_right hs0_hi28 (by norm_num : (0 : ℚ) ≤ 2)
      norm_num at hmul ⊢; exact hmul)
  have hs1_hi31 : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1) ≤ 2 ^ 31 := by
    change numerical32 ((Binary32.ofUInt64 sNat.toUInt64).mul ⟨0x40000000⟩) ≤ 2 ^ 31
    have hq : numerical32 ⟨0x4e000000⟩ ≤ 2 ^ 31 := by rw [h229.2]; norm_num
    exact le_trans hs1.2.2 hq
  have hs2 := binary32_mul_two_le_finite
    (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1) ⟨0x4e800000⟩
    hs1.1 h230.1 hs1.2.1 hs1_hi31 (by
      rw [h230.2]
      have h1_le : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1) ≤
          ((2 ^ 29 : Nat) : ℚ) := by rw [← h229.2]; exact hs1.2.2
      have hmul := mul_le_mul_of_nonneg_right h1_le (by norm_num : (0 : ℚ) ≤ 2)
      norm_num at hmul ⊢; exact hmul)
  have hs2_hi31 : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 2) ≤ 2 ^ 31 := by
    change numerical32 ((octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1).mul ⟨0x40000000⟩) ≤
      2 ^ 31
    have hq : numerical32 ⟨0x4e800000⟩ ≤ 2 ^ 31 := by rw [h230.2]; norm_num
    exact le_trans hs2.2.2 hq
  have hs3 := binary32_mul_two_le_finite
    (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 2) ⟨0x4f000000⟩
    hs2.1 h231.1 hs2.2.1 hs2_hi31 (by
      rw [h231.2]
      have h2_le : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 2) ≤
          ((2 ^ 30 : Nat) : ℚ) := by rw [← h230.2]; exact hs2.2.2
      have hmul := mul_le_mul_of_nonneg_right h2_le (by norm_num : (0 : ℚ) ≤ 2)
      norm_num at hmul ⊢; exact hmul)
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
