module

public import AcornContractsVerif.CurrentRounding
public import AcornVerif.CurrentReduction
public import AcornVerif.CurrentSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Acorn
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentRounding AcornVerif.CurrentReduction AcornVerif.CurrentSeries

namespace AcornVerif.PortableErrorBase

theorem roundNearestEven_dyadic_exact (spec : Format) (m e : Int)
    (hm : m.natAbs < 2 ^ spec.mantissaBits) (he : spec.minExponent ≤ e) :
    roundNearestEven spec ((m : ℝ) * (2 : ℝ) ^ e) = (m : ℝ) * (2 : ℝ) ^ e := by
  by_cases hm0 : m = 0
  · simp [hm0, roundNearestEven_zero]
  · have hm_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
    let k : Nat := m.natAbs.log2
    have hlog : 2 ^ k ≤ m.natAbs ∧ m.natAbs < 2 ^ (k + 1) :=
      (Nat.log2_eq_iff hm_ne).mp rfl
    have hk_lt : k < spec.mantissaBits := (Nat.log2_lt hm_ne).mpr hm
    set x : ℝ := (m : ℝ) * (2 : ℝ) ^ e
    have habs_m : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have habs : |x| = (m.natAbs : ℝ) * (2 : ℝ) ^ e := by
      dsimp [x]
      rw [abs_mul, habs_m, abs_of_pos (zpow_pos (zero_lt_two (α := ℝ)) e)]
    have hlo : (2 : ℝ) ^ ((k : Int) + e) ≤ |x| := by
      rw [habs, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_natCast]
      have h1 : (2 : ℝ) ^ k ≤ (m.natAbs : ℝ) := by exact_mod_cast hlog.1
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_pos (zero_lt_two (α := ℝ)) e))
    have hhi : |x| < (2 : ℝ) ^ ((k : Int) + e + 1) := by
      rw [habs, show (k : Int) + e + 1 = ((k + 1 : Nat) : Int) + e by omega,
        zpow_add₀ (two_ne_zero (α := ℝ)), zpow_natCast]
      have h2 : (m.natAbs : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlog.2
      exact mul_lt_mul_of_pos_right h2 (zpow_pos (zero_lt_two (α := ℝ)) e)
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, abs_zero] at hlo
      linarith [zpow_pos (zero_lt_two (α := ℝ)) ((k : Int) + e)]
    have hbin : binade x = (k : Int) + e := binade_eq_of_bounds x ((k : Int) + e) hlo hhi
    have hce_le : cexp spec x ≤ e := by
      simp only [cexp, hx_ne, ↓reduceIte, hbin, Format.targetExponent]
      omega
    set c : Int := cexp spec x
    set d : Nat := (e - c).toNat
    have hd : c + (d : Int) = e := by dsimp [d]; omega
    have hscaled : x * (2 : ℝ) ^ (-c) = ((m * ((2 ^ d : Nat) : Int) : Int) : ℝ) := by
      dsimp [x]
      rw [mul_assoc, ← zpow_add₀ (two_ne_zero (α := ℝ)),
        show e + -c = (d : Int) by omega, zpow_natCast]
      push_cast
      rfl
    unfold roundNearestEven
    change (nearestEvenInt (x * (2 : ℝ) ^ (-c)) : ℝ) * (2 : ℝ) ^ c = x
    rw [hscaled, nearestEvenInt_int]
    push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) d, ← zpow_add₀ (two_ne_zero (α := ℝ)),
      show (d : Int) + c = e by omega]

theorem abs_le_two_pow_mantissaBits_mul_ulp (spec : Format) (y : ℝ) :
    |y| ≤ (2 : ℝ) ^ spec.mantissaBits * ulp spec y := by
  by_cases hy : y = 0
  · rw [hy, abs_zero]
    exact mul_nonneg (by positivity) (le_of_lt (ulp_pos spec 0))
  · have hhi : |y| < (2 : ℝ) ^ (binade y + 1) := (binade_spec y hy).2
    have hce : binade y + 1 - (spec.mantissaBits : Int) ≤ cexp spec y := by
      simp only [cexp, hy, ↓reduceIte, Format.targetExponent]
      exact Int.le_max_left _ _
    have hexp : binade y + 1 ≤ (spec.mantissaBits : Int) + cexp spec y := by omega
    calc
      |y| ≤ (2 : ℝ) ^ (binade y + 1) := le_of_lt hhi
      _ ≤ (2 : ℝ) ^ ((spec.mantissaBits : Int) + cexp spec y) :=
        zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hexp
      _ = (2 : ℝ) ^ spec.mantissaBits * ulp spec y := by
        rw [zpow_add₀ (two_ne_zero (α := ℝ)), zpow_natCast, ulp]

theorem abs_le_two_pow_24_mul_ulp32 (y : ℝ) :
    |y| ≤ (2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 y :=
  abs_le_two_pow_mantissaBits_mul_ulp Format.binary32 y

theorem roundNearestEven_just_above_zpow (spec : Format) (m : Int) (w : ℝ)
    (hm : spec.minExponent + (spec.mantissaBits : Int) ≤ m)
    (hlo : (2 : ℝ) ^ m ≤ w) (hhi : w < (2 : ℝ) ^ m + (2 : ℝ) ^ (m - spec.mantissaBits)) :
    roundNearestEven spec w = (2 : ℝ) ^ m := by
  have hp1 : 1 ≤ spec.mantissaBits := by
    simp only [Format.mantissaBits]
    omega
  have hw_pos : 0 < w := lt_of_lt_of_le (zpow_pos (zero_lt_two (α := ℝ)) m) hlo
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hstep_lt : (2 : ℝ) ^ (m - spec.mantissaBits) < (2 : ℝ) ^ m :=
    (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mpr (by omega)
  have hw_lt : w < (2 : ℝ) ^ (m + 1) := by
    have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by
      rw [zpow_add₀ (two_ne_zero (α := ℝ)), zpow_one]
      ring
    rw [h2]
    exact lt_trans hhi (add_lt_add_right hstep_lt _)
  have hbin : binade w = m := by
    apply binade_eq_of_bounds w m
    · rw [abs_of_pos hw_pos]; exact hlo
    · rw [abs_of_pos hw_pos]; exact hw_lt
  have hce : cexp spec w = m + 1 - spec.mantissaBits := by
    simp only [cexp, hw_ne, ↓reduceIte, hbin, Format.targetExponent]
    omega
  set e : Int := m + 1 - spec.mantissaBits
  set q : Int := ((2 ^ (spec.mantissaBits - 1) : Nat) : Int)
  have hepos : (0 : ℝ) < (2 : ℝ) ^ (-e) := zpow_pos (zero_lt_two (α := ℝ)) (-e)
  have hq_eq : (2 : ℝ) ^ m * (2 : ℝ) ^ (-e) = (q : ℝ) := by
    rw [← zpow_add₀ (two_ne_zero (α := ℝ)),
      show m + -e = ((spec.mantissaBits - 1 : Nat) : Int) by dsimp [e]; omega, zpow_natCast]
    dsimp [q]
    push_cast
    rfl
  have hhalf_eq : (2 : ℝ) ^ (m - spec.mantissaBits) * (2 : ℝ) ^ (-e) = 1 / 2 := by
    rw [← zpow_add₀ (two_ne_zero (α := ℝ)),
      show m - spec.mantissaBits + -e = (-1 : Int) by dsimp [e]; omega]
    norm_num
  have hs_lo : (q : ℝ) ≤ w * (2 : ℝ) ^ (-e) := by
    rw [← hq_eq]
    exact mul_le_mul_of_nonneg_right hlo (le_of_lt hepos)
  have hs_hi : w * (2 : ℝ) ^ (-e) < (q : ℝ) + 1 / 2 := by
    have h1 := mul_lt_mul_of_pos_right hhi hepos
    rw [add_mul, hq_eq, hhalf_eq] at h1
    exact h1
  have hfl : ⌊w * (2 : ℝ) ^ (-e)⌋ = q :=
    Int.floor_eq_iff.mpr ⟨hs_lo, lt_trans hs_hi (by linarith only)⟩
  have hne : nearestEvenInt (w * (2 : ℝ) ^ (-e)) = q := by
    rw [← hfl]
    exact nearestEvenInt_eq_floor_of_frac_lt_half _
      (by rw [hfl]; exact sub_lt_iff_lt_add'.mpr hs_hi)
  unfold roundNearestEven
  rw [hce]
  change (nearestEvenInt (w * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ m
  rw [hne]
  dsimp [q]
  push_cast
  rw [← zpow_natCast (2 : ℝ) (spec.mantissaBits - 1),
    ← zpow_add₀ (two_ne_zero (α := ℝ)),
    show ((spec.mantissaBits - 1 : Nat) : Int) + e = m by dsimp [e]; omega]

theorem roundNearestEven_just_below_zpow (spec : Format) (k : Int) (w : ℝ)
    (hk : spec.minExponent + (spec.mantissaBits : Int) ≤ k)
    (hlo : (2 : ℝ) ^ k - (2 : ℝ) ^ (k - spec.mantissaBits) / 2 < w)
    (hhi : w < (2 : ℝ) ^ k) :
    roundNearestEven spec w = (2 : ℝ) ^ k := by
  have hp1 : 1 ≤ spec.mantissaBits := by
    simp only [Format.mantissaBits]
    omega
  have hsub : (2 : ℝ) ^ (k - spec.mantissaBits) / 2 < (2 : ℝ) ^ (k - 1) := by
    have hle : (2 : ℝ) ^ (k - spec.mantissaBits) ≤ (2 : ℝ) ^ (k - 1) :=
      zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (zero_lt_two (α := ℝ)) (k - 1)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle zero_le_two) (half_lt_self hpos)
  have hhalf_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [zpow_add₀ (two_ne_zero (α := ℝ)), zpow_one]
    ring
  have hw_lo : (2 : ℝ) ^ (k - 1) < w := by
    have h1 : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ k - (2 : ℝ) ^ (k - spec.mantissaBits) / 2 := by
      rw [hhalf_k, add_sub_assoc]
      exact lt_add_of_pos_right _ (sub_pos.mpr hsub)
    exact lt_trans h1 hlo
  have hw_pos : 0 < w := lt_trans (zpow_pos (zero_lt_two (α := ℝ)) (k - 1)) hw_lo
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hbin : binade w = k - 1 := by
    apply binade_eq_of_bounds w (k - 1)
    · rw [abs_of_pos hw_pos]; exact le_of_lt hw_lo
    · rw [abs_of_pos hw_pos, show k - 1 + 1 = k by omega]; exact hhi
  have hce : cexp spec w = k - spec.mantissaBits := by
    simp only [cexp, hw_ne, ↓reduceIte, hbin, Format.targetExponent]
    omega
  set e : Int := k - spec.mantissaBits
  set q : Int := ((2 ^ spec.mantissaBits : Nat) : Int)
  have hepos : (0 : ℝ) < (2 : ℝ) ^ (-e) := zpow_pos (zero_lt_two (α := ℝ)) (-e)
  have hq_eq : (2 : ℝ) ^ k * (2 : ℝ) ^ (-e) = (q : ℝ) := by
    rw [← zpow_add₀ (two_ne_zero (α := ℝ)),
      show k + -e = (spec.mantissaBits : Int) by dsimp [e]; omega, zpow_natCast]
    dsimp [q]
    push_cast
    rfl
  have hhalf_eq : (2 : ℝ) ^ (k - spec.mantissaBits) / 2 * (2 : ℝ) ^ (-e) = 1 / 2 := by
    rw [div_mul_eq_mul_div, ← zpow_add₀ (two_ne_zero (α := ℝ)),
      show k - spec.mantissaBits + -e = 0 by dsimp [e]; omega, zpow_zero]
  have hs_lo : (q : ℝ) - 1 / 2 < w * (2 : ℝ) ^ (-e) := by
    have h1 := mul_lt_mul_of_pos_right hlo hepos
    rw [sub_mul, hq_eq, hhalf_eq] at h1
    exact h1
  have hs_hi : w * (2 : ℝ) ^ (-e) < (q : ℝ) := by
    rw [← hq_eq]
    exact mul_lt_mul_of_pos_right hhi hepos
  have hfl : ⌊w * (2 : ℝ) ^ (-e)⌋ = q - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨le_of_lt (lt_trans (sub_lt_sub_left (by norm_num) _) hs_lo), by rwa [sub_add_cancel]⟩
  have hne : nearestEvenInt (w * (2 : ℝ) ^ (-e)) = q := by
    have hc := nearestEvenInt_eq_ceil_of_frac_gt_half (w * (2 : ℝ) ^ (-e)) (by
      rw [hfl]; push_cast; linarith only [hs_lo])
    rw [hfl] at hc
    omega
  unfold roundNearestEven
  rw [hce]
  change (nearestEvenInt (w * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ k
  rw [hne]
  dsimp [q]
  push_cast
  rw [← zpow_natCast (2 : ℝ) spec.mantissaBits,
    ← zpow_add₀ (two_ne_zero (α := ℝ)),
    show (spec.mantissaBits : Int) + e = k by dsimp [e]; omega]

private theorem cexp_eq_min_of_abs_lt (spec : Format) (x : ℝ)
    (hx : |x| < (2 : ℝ) ^ (spec.minExponent + (spec.mantissaBits : Int))) :
    cexp spec x = spec.minExponent := by
  by_cases hx0 : x = 0
  · rw [hx0, cexp_zero]
  · have hlo := (binade_spec x hx0).1
    have hlt : binade x < spec.minExponent + (spec.mantissaBits : Int) :=
      (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mp (lt_of_le_of_lt hlo hx)
    simp only [cexp, hx0, ↓reduceIte, Format.targetExponent]
    omega

private theorem roundNearestEven_perturbed_ulp_nonneg (spec : Format) (w y ε : ℝ)
    (hy : 0 ≤ y) (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hw : |w - y| ≤ ε * ulp spec y) :
    |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec y ∧
      ulp spec y ≤ ulp spec (roundNearestEven spec w) ∧
      |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec (roundNearestEven spec w) := by
  set r : ℝ := roundNearestEven spec w
  set u : ℝ := ulp spec y
  set M : Int := spec.minExponent + (spec.mantissaBits : Int)
  have hu_pos : 0 < u := ulp_pos spec y
  have hεu_lt : ε * u < u / 4 := by
    have h1 := mul_lt_mul_of_pos_right hε hu_pos
    linarith only [h1]
  have hwy := abs_le.mp hw
  have hfinal :
      |r - y| ≤ (1 / 2 + ε) * u ∧ u ≤ ulp spec r →
      |r - y| ≤ (1 / 2 + ε) * u ∧ u ≤ ulp spec r ∧ |r - y| ≤ (1 / 2 + ε) * ulp spec r := by
    rintro ⟨h1, h2⟩
    exact ⟨h1, h2, le_trans h1 (mul_le_mul_of_nonneg_left h2 (add_nonneg (by norm_num) hε0))⟩
  apply hfinal
  by_cases hsmall : y < (2 : ℝ) ^ M
  · have hcy : cexp spec y = spec.minExponent :=
      cexp_eq_min_of_abs_lt spec y (by rw [abs_of_nonneg hy]; exact hsmall)
    have hu_eq : u = (2 : ℝ) ^ spec.minExponent := by simp [u, ulp, hcy]
    have hulp_le : u ≤ ulp spec r := by
      rw [hu_eq, ulp]
      exact zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (cexp_ge_minExponent spec r)
    refine ⟨?_, hulp_le⟩
    by_cases hcross : (2 : ℝ) ^ M ≤ w
    · have hr_eq : r = (2 : ℝ) ^ M := by
        apply roundNearestEven_just_above_zpow spec M w (le_refl M) hcross
        have hstep : (2 : ℝ) ^ (M - spec.mantissaBits) = u := by
          rw [hu_eq, show M - spec.mantissaBits = spec.minExponent by dsimp [M]; omega]
        rw [hstep]
        linarith only [hsmall, hwy.2, hεu_lt, hu_pos]
      rw [hr_eq, abs_of_nonneg (by linarith only [hsmall]), add_mul]
      linarith only [hcross, hwy.2, hu_pos]
    · have hw_lt : w < (2 : ℝ) ^ M := lt_of_not_ge hcross
      have hp1 : 1 ≤ spec.mantissaBits := by simp only [Format.mantissaBits]; omega
      have hu_lt_M : u < (2 : ℝ) ^ M := by
        rw [hu_eq]
        exact (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mpr (by dsimp [M]; omega)
      have hw_abs : |w| < (2 : ℝ) ^ M := by
        rw [abs_lt]
        exact ⟨by linarith only [hy, hwy.1, hεu_lt, hu_lt_M, hu_pos], hw_lt⟩
      have hcw : cexp spec w = spec.minExponent := cexp_eq_min_of_abs_lt spec w hw_abs
      have hhalf : |r - w| ≤ u / 2 := by
        have h1 := roundNearestEven_half_ulp spec w
        have h2 : ulp spec w = u := by simp [ulp, hcw, hu_eq]
        rwa [h2] at h1
      have htri := abs_add_le (r - w) (w - y)
      have hsub : (r - w) + (w - y) = r - y := by ring
      rw [hsub] at htri
      linarith only [htri, hhalf, hw]
  · have hy_ge : (2 : ℝ) ^ M ≤ y := le_of_not_gt hsmall
    have hy_pos : 0 < y := lt_of_lt_of_le (zpow_pos (zero_lt_two (α := ℝ)) M) hy_ge
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    set k : Int := binade y
    have hsy := binade_spec y hy_ne
    rw [abs_of_pos hy_pos] at hsy
    have hk_ge : M ≤ k := by
      have h1 := binade_mono (zpow_pos (zero_lt_two (α := ℝ)) M) hy_ge
      rwa [binade_zpow] at h1
    have hcy : cexp spec y = k + 1 - spec.mantissaBits := by
      simp only [cexp, hy_ne, ↓reduceIte, Format.targetExponent]
      change max (k + 1 - spec.mantissaBits) spec.minExponent = _
      dsimp [M] at hk_ge
      omega
    have hu_eq : u = (2 : ℝ) ^ (k + 1 - spec.mantissaBits) := by simp [u, ulp, hcy]
    by_cases hlow : w < (2 : ℝ) ^ k
    · have hu_half : (2 : ℝ) ^ (k - spec.mantissaBits) / 2 = u / 4 := by
        rw [hu_eq, show k + 1 - spec.mantissaBits = (k - spec.mantissaBits) + 1 by omega,
          zpow_add₀ (two_ne_zero (α := ℝ)), zpow_one]
        ring
      have hr_eq : r = (2 : ℝ) ^ k := by
        apply roundNearestEven_just_below_zpow spec k w hk_ge
        · rw [hu_half]; linarith only [hsy.1, hwy.1, hεu_lt]
        · exact hlow
      refine ⟨?_, ?_⟩
      · rw [hr_eq, abs_of_nonpos (by linarith only [hsy.1]), add_mul]
        linarith only [hlow, hwy.1, hu_pos]
      · rw [hr_eq, ulp_zpow, hu_eq]
        have hte : spec.targetExponent (k + 1) = k + 1 - spec.mantissaBits := by
          simp only [Format.targetExponent]
          dsimp [M] at hk_ge
          omega
        rw [hte]
    · have hw_ge : (2 : ℝ) ^ k ≤ w := le_of_not_gt hlow
      by_cases hhigh : (2 : ℝ) ^ (k + 1) ≤ w
      · have hr_eq : r = (2 : ℝ) ^ (k + 1) := by
          apply roundNearestEven_just_above_zpow spec (k + 1) w (by omega) hhigh
          have hstep : (2 : ℝ) ^ (k + 1 - spec.mantissaBits) = u := hu_eq.symm
          rw [hstep]
          linarith only [hsy.2, hwy.2, hεu_lt, hu_pos]
        refine ⟨?_, ?_⟩
        · rw [hr_eq, abs_of_nonneg (by linarith only [hsy.2]), add_mul]
          linarith only [hhigh, hwy.2, hu_pos]
        · rw [hr_eq]
          exact ulp_mono spec hy (le_of_lt hsy.2)
      · have hw_lt : w < (2 : ℝ) ^ (k + 1) := lt_of_not_ge hhigh
        have hw_pos : 0 < w := lt_of_lt_of_le (zpow_pos (zero_lt_two (α := ℝ)) k) hw_ge
        have hw_ne : w ≠ 0 := ne_of_gt hw_pos
        have hbw : binade w = k := by
          apply binade_eq_of_bounds w k
          · rw [abs_of_pos hw_pos]; exact hw_ge
          · rw [abs_of_pos hw_pos]; exact hw_lt
        have hcw : cexp spec w = cexp spec y := by
          simp only [cexp, hw_ne, hy_ne, ↓reduceIte, hbw]
          rfl
        have hhalf : |r - w| ≤ u / 2 := by
          have h1 := roundNearestEven_half_ulp spec w
          have h2 : ulp spec w = u := by simp [ulp, hcw, u]
          rwa [h2] at h1
        have htri := abs_add_le (r - w) (w - y)
        have hsub : (r - w) + (w - y) = r - y := by ring
        rw [hsub] at htri
        have hr_ge : (2 : ℝ) ^ k ≤ r := by
          have hz : roundNearestEven spec ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
            roundNearestEven_zpow spec k (by dsimp [M] at hk_ge; omega)
          rw [← hz]
          exact roundNearestEven_mono spec hw_ge
        refine ⟨by linarith only [htri, hhalf, hw], ?_⟩
        have hr_pos : 0 < r := lt_of_lt_of_le (zpow_pos (zero_lt_two (α := ℝ)) k) hr_ge
        have hbr : k ≤ binade r := by
          have h1 := binade_mono (zpow_pos (zero_lt_two (α := ℝ)) k) hr_ge
          rwa [binade_zpow] at h1
        have hce_le : cexp spec y ≤ cexp spec r := by
          simp only [cexp, hy_ne, ne_of_gt hr_pos, ↓reduceIte, Format.targetExponent]
          change max (k + 1 - spec.mantissaBits) spec.minExponent ≤
            max (binade r + 1 - spec.mantissaBits) spec.minExponent
          omega
        exact zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hce_le

theorem roundNearestEven_perturbed_ulp (spec : Format) (w y ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hw : |w - y| ≤ ε * ulp spec y) :
    |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec y ∧
      ulp spec y ≤ ulp spec (roundNearestEven spec w) ∧
      |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec (roundNearestEven spec w) := by
  by_cases hy : 0 ≤ y
  · exact roundNearestEven_perturbed_ulp_nonneg spec w y ε hy hε0 hε hw
  · have hny : 0 ≤ -y := by linarith
    have hnw : |-w - -y| ≤ ε * ulp spec (-y) := by
      rw [ulp_neg, show -w - -y = -(w - y) by ring, abs_neg]
      exact hw
    have h := roundNearestEven_perturbed_ulp_nonneg spec (-w) (-y) ε hny hε0 hε hnw
    rw [roundNearestEven_neg, ulp_neg, ulp_neg] at h
    have hsub : -roundNearestEven spec w - -y = -(roundNearestEven spec w - y) := by ring
    rw [hsub, abs_neg] at h
    exact h

theorem roundAt64_local (x : ℝ) (M : Int) (hx : |x| ≤ (2 : ℝ) ^ M) (hM : -1022 ≤ M) :
    |roundNearestEven Format.binary64 x - x| ≤ (2 : ℝ) ^ (M - 52) / 2 := by
  have hhalf := roundNearestEven_half_ulp Format.binary64 x
  have hte : Format.binary64.targetExponent (M + 1) = M - 52 := by
    simp only [Format.targetExponent, Format.mantissaBits, Format.minExponent]
    change max (M + 1 - (52 + 1)) (-1074) = M - 52
    omega
  have hulp : ulp Format.binary64 x ≤ (2 : ℝ) ^ (M - 52) := by
    rw [← ulp_abs]
    calc
      ulp Format.binary64 |x| ≤ ulp Format.binary64 ((2 : ℝ) ^ M) :=
        ulp_mono Format.binary64 (abs_nonneg x) hx
      _ = (2 : ℝ) ^ (M - 52) := by rw [ulp_zpow, hte]
  linarith

theorem roundAt64_rel (x : ℝ) (hx : (2 : ℝ) ^ (-1022 : Int) ≤ |x|) :
    |roundNearestEven Format.binary64 x - x| ≤ (2 : ℝ) ^ (-53 : Int) * |x| := by
  have hx_pos : 0 < |x| := lt_of_lt_of_le (zpow_pos (zero_lt_two (α := ℝ)) (-1022 : Int)) hx
  have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
  have hb_ge : (-1022 : Int) ≤ binade x := by
    have h1 := binade_mono (zpow_pos (zero_lt_two (α := ℝ)) (-1022 : Int)) hx
    rwa [binade_zpow, binade_abs] at h1
  have hce : cexp Format.binary64 x = binade x - 52 := by
    simp only [cexp, hx_ne, ↓reduceIte, Format.targetExponent, Format.mantissaBits,
      Format.minExponent]
    change max (binade x + 1 - (52 + 1)) (-1074) = binade x - 52
    omega
  have hhalf := roundNearestEven_half_ulp Format.binary64 x
  have hbin_le : (2 : ℝ) ^ binade x ≤ |x| := (binade_spec x hx_ne).1
  have hulp : ulp Format.binary64 x / 2 = (2 : ℝ) ^ (-53 : Int) * (2 : ℝ) ^ binade x := by
    rw [ulp, hce, ← zpow_add₀ (two_ne_zero (α := ℝ)),
      show binade x - 52 = (-53 : Int) + binade x + 1 by omega,
      zpow_add₀ (two_ne_zero (α := ℝ)), zpow_one]
    ring
  calc
    |roundNearestEven Format.binary64 x - x| ≤ ulp Format.binary64 x / 2 := hhalf
    _ = (2 : ℝ) ^ (-53 : Int) * (2 : ℝ) ^ binade x := hulp
    _ ≤ (2 : ℝ) ^ (-53 : Int) * |x| :=
      mul_le_mul_of_nonneg_left hbin_le (le_of_lt (zpow_pos (zero_lt_two (α := ℝ)) (-53 : Int)))

private theorem narrow_unpackSign (y : Binary64) (hfin : y.Finite) :
    unpackSign (spec := Format.binary32) (Conversion.narrow y).bits.toBitVec =
      unpackSign (spec := Format.binary64) y.bits.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change ((Conversion.narrow y).bits.toNat >>> 31) % 2 = (y.bits.toNat >>> 63) % 2
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Conversion.narrow_sign y hfin]

private theorem narrow_magnitude_roundNearestEven (y : Binary64) (hfin : y.Finite)
    (hnfin : (Conversion.narrow y).Finite) :
    (Conversion.magnitudeUnits32 (Conversion.narrow y) : ℝ) * (2 : ℝ) ^ (-1074 : Int) =
      roundNearestEven Format.binary32
        ((Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int)) := by
  let ew : UInt64 := (y.bits >>> 52) &&& 0x7ff
  have hfields := Conversion.fields64_decomposition y
  have hewidth : ew.toNat < 2047 := by
    change y.magnitude < 0x7ff0000000000000 at hfin
    change y.magnitude = ew.toNat * 2 ^ 52 + _ at hfields
    omega
  have hexcept : (ew == 0x7ff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at hewidth
    contradiction
  have hnormexp : (Conversion.normalExponent y.bits ew).toNat ≤ 1150 :=
    (Conversion.narrow_finite_iff y hfin).mp hnfin
  have hnarrow : Conversion.narrow y =
      if ew ≥ 897 then ⟨Conversion.narrowSign y.bits ||| Conversion.normalMagnitude y.bits ew⟩
      else ⟨Conversion.narrowSign y.bits ||| Conversion.subnormalFraction y.bits ew.toNat⟩ := by
    simp only [Conversion.narrow_def, show (y.bits >>> 52 &&& 0x7ff) = ew from rfl,
      hexcept, Bool.false_eq_true, ↓reduceIte]
  set m64 : ℝ := (Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int)
  by_cases hnormal : ew ≥ 897
  · have hlo : 897 ≤ ew.toNat := hnormal
    have he_ne : ew.toNat ≠ 0 := by omega
    rw [hnarrow, ite_eq_left hnormal]
    rw [Conversion.normalMagnitude_rounded_units y.bits ew hlo hewidth hnormexp,
      Conversion.roundedNormal_eq, Rounding.wordShift_exact]
    have hsrc : Conversion.magnitudeUnits64 y =
        (Conversion.normalSignificand y.bits).toNat * 2 ^ (ew.toNat - 1) := by
      rw [Conversion.fields64_units]
      dsimp only
      change (if ew.toNat = 0 then _ else _) = _
      rw [ite_eq_right he_ne, ← Conversion.normalSignificand_value]
    have hm64_eq : m64 =
        ((Conversion.normalSignificand y.bits).toNat : ℝ) *
          (2 : ℝ) ^ ((ew.toNat : Int) - 1075) := by
      dsimp [m64]
      rw [hsrc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
        ← zpow_natCast (2 : ℝ) (ew.toNat - 1), ← zpow_add₀ (two_ne_zero (α := ℝ))]
      congr 2
      omega
    have hsb := Conversion.normalSignificand_bounds y.bits
    have hm64_lo : (2 : ℝ) ^ ((ew.toNat : Int) - 1023) ≤ m64 := by
      rw [hm64_eq]
      have h1 : (2 : ℝ) ^ (52 : Nat) ≤ ((Conversion.normalSignificand y.bits).toNat : ℝ) := by
        exact_mod_cast hsb.1
      calc
        (2 : ℝ) ^ ((ew.toNat : Int) - 1023) =
            (2 : ℝ) ^ (52 : Nat) * (2 : ℝ) ^ ((ew.toNat : Int) - 1075) := by
          rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (two_ne_zero (α := ℝ))]
          congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_pos (zero_lt_two (α := ℝ)) _))
    have hm64_hi : m64 < (2 : ℝ) ^ ((ew.toNat : Int) - 1023 + 1) := by
      rw [hm64_eq]
      have h2 : ((Conversion.normalSignificand y.bits).toNat : ℝ) < (2 : ℝ) ^ (53 : Nat) := by
        exact_mod_cast hsb.2
      calc
        _ < (2 : ℝ) ^ (53 : Nat) * (2 : ℝ) ^ ((ew.toNat : Int) - 1075) :=
          mul_lt_mul_of_pos_right h2 (zpow_pos (zero_lt_two (α := ℝ)) _)
        _ = (2 : ℝ) ^ ((ew.toNat : Int) - 1023 + 1) := by
          rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (two_ne_zero (α := ℝ))]
          congr 1; omega
    have hm64_pos : 0 < m64 := lt_of_lt_of_le (zpow_pos (zero_lt_two (α := ℝ)) _) hm64_lo
    have hm64_ne : m64 ≠ 0 := ne_of_gt hm64_pos
    have hbin : binade m64 = (ew.toNat : Int) - 1023 := by
      apply binade_eq_of_bounds
      · rw [abs_of_pos hm64_pos]; exact hm64_lo
      · rw [abs_of_pos hm64_pos]; exact hm64_hi
    have hce : cexp Format.binary32 m64 = (ew.toNat : Int) - 1046 := by
      simp only [cexp, hm64_ne, ↓reduceIte, hbin, Format.targetExponent, Format.mantissaBits,
        Format.minExponent]
      change max ((ew.toNat : Int) - 1023 + 1 - (23 + 1)) (-149) = (ew.toNat : Int) - 1046
      omega
    have harg : m64 * (2 : ℝ) ^ (-cexp Format.binary32 m64) =
        ((Conversion.normalSignificand y.bits).toNat : ℝ) / ((2 ^ 29 : Nat) : ℝ) := by
      rw [hce, hm64_eq, mul_assoc, ← zpow_add₀ (two_ne_zero (α := ℝ)),
        show (ew.toNat : Int) - 1075 + -((ew.toNat : Int) - 1046) = (-29 : Int) by omega,
        zpow_neg, ← div_eq_mul_inv]
      simp only [zpow_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    unfold roundNearestEven
    rw [harg, hce, ← nearestEven_eq_nearestEvenInt _ (2 ^ 29) (Nat.two_pow_pos 29)]
    push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) (ew.toNat + 28),
      ← zpow_add₀ (two_ne_zero (α := ℝ))]
    congr 2
    omega
  · have hsub : ew.toNat < 897 := by
      change ¬ 897 ≤ ew.toNat at hnormal
      omega
    rw [hnarrow, ite_eq_right hnormal]
    rw [Conversion.subnormalFields_units y.bits _
        (Conversion.subnormalFraction_exact y.bits ew.toNat hsub).2,
      (Conversion.subnormalFraction_exact y.bits ew.toNat hsub).1]
    have hm64_lt : m64 < (2 : ℝ) ^ (-126 : Int) := by
      dsimp [m64]
      rw [Conversion.fields64_scaled_units]
      change (((Conversion.subnormalSignificand y.bits).toNat *
        Conversion.sourceScale64 ew.toNat : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) < _
      rw [Nat.cast_mul, mul_assoc]
      have hss : ((Conversion.subnormalSignificand y.bits).toNat : ℝ) < (2 : ℝ) ^ (53 : Nat) := by
        exact_mod_cast Conversion.subnormalSignificand_upper y.bits
      have hsc_pos :
          (0 : ℝ) < (Conversion.sourceScale64 ew.toNat : ℝ) * (2 : ℝ) ^ (-1074 : Int) := by
        have hpos : 0 < Conversion.sourceScale64 ew.toNat := by
          unfold Conversion.sourceScale64
          split
          · decide
          · exact Nat.two_pow_pos _
        exact mul_pos (by exact_mod_cast hpos) (zpow_pos (zero_lt_two (α := ℝ)) _)
      have hsc_le : (Conversion.sourceScale64 ew.toNat : ℝ) * (2 : ℝ) ^ (-1074 : Int) ≤
          (2 : ℝ) ^ (-179 : Int) := by
        unfold Conversion.sourceScale64
        split
        · simp only [Nat.cast_one, one_mul]
          exact zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega)
        · rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ),
            ← zpow_add₀ (two_ne_zero (α := ℝ))]
          exact zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega)
      calc
        ((Conversion.subnormalSignificand y.bits).toNat : ℝ) *
            ((Conversion.sourceScale64 ew.toNat : ℝ) * (2 : ℝ) ^ (-1074 : Int)) <
            (2 : ℝ) ^ (53 : Nat) *
              ((Conversion.sourceScale64 ew.toNat : ℝ) * (2 : ℝ) ^ (-1074 : Int)) :=
          mul_lt_mul_of_pos_right hss hsc_pos
        _ ≤ (2 : ℝ) ^ (53 : Nat) * (2 : ℝ) ^ (-179 : Int) :=
          mul_le_mul_of_nonneg_left hsc_le (by positivity)
        _ = (2 : ℝ) ^ (-126 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (two_ne_zero (α := ℝ))]
          rfl
    have hm64_nn : 0 ≤ m64 := by
      dsimp [m64]
      exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (zero_lt_two (α := ℝ)) _))
    have hce : cexp Format.binary32 m64 = -149 := by
      have hm64_abs : |m64| < (2 : ℝ) ^ (Format.binary32.minExponent +
          (Format.binary32.mantissaBits : Int)) := by
        rw [abs_of_nonneg hm64_nn]
        have hpow : (2 : ℝ) ^ (-126 : Int) < (2 : ℝ) ^ (-125 : Int) :=
          (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mpr (by omega)
        exact lt_trans hm64_lt hpow
      exact cexp_eq_min_of_abs_lt Format.binary32 m64 hm64_abs
    have hscale : (2 : ℝ) ^ Conversion.subnormalShift ew.toNat *
        (Conversion.sourceScale64 ew.toNat : ℝ) = (2 : ℝ) ^ (925 : Nat) := by
      have h := congrArg (fun n : Nat => (n : ℝ)) (Conversion.subnormalScale_exact ew.toNat hsub)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have harg : m64 * (2 : ℝ) ^ (-cexp Format.binary32 m64) =
        ((Conversion.subnormalSignificand y.bits).toNat : ℝ) /
          ((2 ^ Conversion.subnormalShift ew.toNat : Nat) : ℝ) := by
      rw [hce]
      dsimp [m64]
      rw [Conversion.fields64_scaled_units]
      change (((Conversion.subnormalSignificand y.bits).toNat *
        Conversion.sourceScale64 ew.toNat : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) *
        (2 : ℝ) ^ (-(-149 : Int)) = _
      have hpow : (2 : ℝ) ^ (-1074 : Int) * (2 : ℝ) ^ (-(-149 : Int)) =
          ((2 : ℝ) ^ (925 : Nat))⁻¹ := by
        rw [← zpow_add₀ (two_ne_zero (α := ℝ)),
          show (-1074 : Int) + -(-149 : Int) = -((925 : Nat) : Int) by omega,
          zpow_neg, zpow_natCast]
      rw [mul_assoc, hpow, Nat.cast_mul, ← hscale]
      have h2pos : (2 : ℝ) ^ Conversion.subnormalShift ew.toNat ≠ 0 := by positivity
      have hsc_pos : (Conversion.sourceScale64 ew.toNat : ℝ) ≠ 0 := by
        have : 0 < Conversion.sourceScale64 ew.toNat := by
          unfold Conversion.sourceScale64
          split
          · decide
          · exact Nat.two_pow_pos _
        exact ne_of_gt (by exact_mod_cast this)
      push_cast
      field_simp
    unfold roundNearestEven
    rw [harg, hce, ← nearestEven_eq_nearestEvenInt _ (2 ^ Conversion.subnormalShift ew.toNat)
        (Nat.two_pow_pos _)]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast]
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 925, ← zpow_add₀ (two_ne_zero (α := ℝ))]
    rfl

theorem narrow_roundNearestEven (y : Binary64) (hfin : y.Finite)
    (hnfin : (Conversion.narrow y).Finite) :
    ((numerical32 (Conversion.narrow y) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 (numerical64 y : ℝ) := by
  have hsigns := narrow_unpackSign y hfin
  have h32 := congrArg (fun q : ℚ => (q : ℝ)) (numerical32_units (Conversion.narrow y) hnfin)
  have h64 := congrArg (fun q : ℚ => (q : ℝ)) (numerical64_units y hfin)
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at h32 h64
  rw [h32, h64, hsigns]
  have hmag := narrow_magnitude_roundNearestEven y hfin hnfin
  cases Sign.ofBitVec (unpackSign (spec := Format.binary64) y.bits.toBitVec) with
  | positive =>
    simp only [signCoefficient, Rat.cast_one, one_mul]
    exact hmag
  | negative =>
    simp only [signCoefficient, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
    rw [roundNearestEven_neg, ← hmag]

private theorem roundedNormal_carry_iff (bits : UInt64) :
    (Conversion.roundedNormal bits == ((1 : UInt64) <<< 24)) = true ↔
      2 ^ 53 - 2 ^ 28 ≤ (Conversion.normalSignificand bits).toNat := by
  have hsb := Conversion.normalSignificand_bounds bits
  have hbeq : (Conversion.roundedNormal bits == ((1 : UInt64) <<< 24)) = true ↔
      (Conversion.roundedNormal bits).toNat = 2 ^ 24 := by
    simp only [beq_iff_eq, ← UInt64.toNat_inj]
    rfl
  rw [hbeq, Conversion.roundedNormal_eq, Rounding.wordShift_exact]
  unfold Rounding.nearestEven
  dsimp only
  set n : Nat := (Conversion.normalSignificand bits).toNat
  have hq_le : n / 2 ^ 29 ≤ 2 ^ 24 - 1 := by omega
  have hr_lt : n % 2 ^ 29 < 2 ^ 29 := Nat.mod_lt n (by decide)
  have hdiv : n = 2 ^ 29 * (n / 2 ^ 29) + n % 2 ^ 29 := (Nat.div_add_mod n (2 ^ 29)).symm
  split_ifs with h <;> omega

private theorem binary64_abs_from_exp (y : Binary64) (hfin : y.Finite) :
    let e := (((y.bits >>> 52) &&& 0x7ff) : UInt64).toNat
    e < 2047 ∧
      (e < 1150 → |(numerical64 y : ℝ)| < (2 : ℝ) ^ (127 : Int)) ∧
      (e = 1150 → |(numerical64 y : ℝ)| =
        ((Conversion.normalSignificand y.bits).toNat : ℝ) * (2 : ℝ) ^ (75 : Int)) ∧
      (1151 ≤ e → (2 : ℝ) ^ (128 : Int) ≤ |(numerical64 y : ℝ)|) := by
  let e : Nat := (((y.bits >>> 52) &&& 0x7ff) : UInt64).toNat
  have hfields := Conversion.fields64_decomposition y
  have hewidth : e < 2047 := by
    change y.magnitude < 0x7ff0000000000000 at hfin
    change y.magnitude = e * 2 ^ 52 + _ at hfields
    omega
  have habs_units : |(numerical64 y : ℝ)| =
      (Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int) := by
    have hq := numerical64_units y hfin
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hr
    rw [hr]
    have hnn : (0 : ℝ) ≤ (Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int) :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (zero_lt_two (α := ℝ)) _))
    cases Sign.ofBitVec (unpackSign (spec := Format.binary64) y.bits.toBitVec) with
    | positive =>
      simp only [signCoefficient, Rat.cast_one, one_mul]
      exact abs_of_nonneg hnn
    | negative =>
      simp only [signCoefficient, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, abs_neg]
      exact abs_of_nonneg hnn
  refine ⟨hewidth, ?_, ?_, ?_⟩
  · intro he_lt
    rw [habs_units, Conversion.fields64_units]
    dsimp only
    change ((if e = 0 then _ else _ : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) < _
    split_ifs with he0
    · have hf : ((y.bits &&& 0xfffffffffffff : UInt64).toNat : ℝ) < (2 : ℝ) ^ (52 : Nat) := by
        exact_mod_cast Conversion.fraction64_bound y.bits
      calc
        _ < (2 : ℝ) ^ (52 : Nat) * (2 : ℝ) ^ (-1074 : Int) :=
          mul_lt_mul_of_pos_right hf (zpow_pos (zero_lt_two (α := ℝ)) _)
        _ = (2 : ℝ) ^ (-1022 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (two_ne_zero (α := ℝ))]; rfl
        _ < (2 : ℝ) ^ (127 : Int) :=
          (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mpr (by omega)
    · have hf : ((2 ^ 52 + ((y.bits &&& 0xfffffffffffff : UInt64).toNat) : Nat) : ℝ) <
          (2 : ℝ) ^ (53 : Nat) := by
        have hfb := Conversion.fraction64_bound y.bits
        exact_mod_cast (by omega : 2 ^ 52 + ((y.bits &&& 0xfffffffffffff : UInt64).toNat) < 2 ^ 53)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast (2 : ℝ) (e - 1),
        ← zpow_add₀ (two_ne_zero (α := ℝ))]
      have hpow_le : (2 : ℝ) ^ (((e - 1 : Nat) : Int) + -1074) ≤ (2 : ℝ) ^ (74 : Int) :=
        zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega)
      calc
        _ < (2 : ℝ) ^ (53 : Nat) * (2 : ℝ) ^ (((e - 1 : Nat) : Int) + -1074) :=
          mul_lt_mul_of_pos_right hf (zpow_pos (zero_lt_two (α := ℝ)) _)
        _ ≤ (2 : ℝ) ^ (53 : Nat) * (2 : ℝ) ^ (74 : Int) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 : ℝ) ^ (127 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (two_ne_zero (α := ℝ))]; rfl
  · intro he_eq
    rw [habs_units, Conversion.fields64_units]
    dsimp only
    change ((if e = 0 then _ else _ : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) = _
    rw [ite_eq_right (by omega : ¬ e = 0), ← Conversion.normalSignificand_value,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
      ← zpow_natCast (2 : ℝ) (e - 1), ← zpow_add₀ (two_ne_zero (α := ℝ))]
    congr 2
    omega
  · intro he_ge
    rw [habs_units, Conversion.fields64_units]
    dsimp only
    change _ ≤ ((if e = 0 then _ else _ : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int)
    rw [ite_eq_right (by omega : ¬ e = 0), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
      ← zpow_natCast (2 : ℝ) (e - 1), ← zpow_add₀ (two_ne_zero (α := ℝ))]
    have hlo1 : (2 : ℝ) ^ (52 : Nat) ≤
        ((2 ^ 52 + ((y.bits &&& 0xfffffffffffff : UInt64).toNat) : Nat) : ℝ) := by
      exact_mod_cast Nat.le_add_right (2 ^ 52) ((y.bits &&& 0xfffffffffffff : UInt64).toNat)
    have hlo2 : (2 : ℝ) ^ (76 : Int) ≤ (2 : ℝ) ^ (((e - 1 : Nat) : Int) + -1074) :=
      zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega)
    calc
      (2 : ℝ) ^ (128 : Int) = (2 : ℝ) ^ (52 : Nat) * (2 : ℝ) ^ (76 : Int) := by
        rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (two_ne_zero (α := ℝ))]; rfl
      _ ≤ _ := mul_le_mul hlo1 hlo2 (le_of_lt (zpow_pos (zero_lt_two (α := ℝ)) _))
        (Nat.cast_nonneg _)

private theorem overflow_threshold_eq :
    (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) =
      (((2 ^ 53 - 2 ^ 28 : Nat) : ℝ)) * (2 : ℝ) ^ (75 : Int) := by
  have h1 : (2 : ℝ) ^ (127 : Int) = (2 : ℝ) ^ (52 : Int) * (2 : ℝ) ^ (75 : Int) := by
    rw [← zpow_add₀ (two_ne_zero (α := ℝ))]; rfl
  rw [h1, ← mul_assoc]
  congr 1
  norm_num

theorem narrow_finite_of_abs_lt (y : Binary64) (hfin : y.Finite)
    (hlt : |(numerical64 y : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int)) :
    (Conversion.narrow y).Finite := by
  let ew : UInt64 := (y.bits >>> 52) &&& 0x7ff
  have hinfo := binary64_abs_from_exp y hfin
  have he_lt2047 : ew.toNat < 2047 := hinfo.1
  have hnot1151 : ¬ 1151 ≤ ew.toNat := by
    intro hge
    have h2 : (2 : ℝ) ^ (128 : Int) ≤ |(numerical64 y : ℝ)| := hinfo.2.2.2 hge
    have hlt2 : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) < (2 : ℝ) ^ (128 : Int) := by
      have hpow : (2 : ℝ) ^ (128 : Int) = 2 * (2 : ℝ) ^ (127 : Int) := by
        rw [show (128 : Int) = 1 + 127 by omega, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_one]
      rw [hpow]
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ (-24 : Int) := zpow_pos (zero_lt_two (α := ℝ)) _
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ (127 : Int) := zpow_pos (zero_lt_two (α := ℝ)) _
      exact mul_lt_mul_of_pos_right (by linarith only [hp1]) hp2
    linarith
  apply (Conversion.narrow_finite_iff y hfin).mpr
  rw [Conversion.normalExponent_exact y.bits ew (by omega)]
  by_cases he1150 : ew.toNat = 1150
  · have hval := hinfo.2.2.1 he1150
    rw [hval, overflow_threshold_eq] at hlt
    have hm_lt_r : ((Conversion.normalSignificand y.bits).toNat : ℝ) <
        ((2 ^ 53 - 2 ^ 28 : Nat) : ℝ) :=
      lt_of_mul_lt_mul_right hlt (le_of_lt (zpow_pos (zero_lt_two (α := ℝ)) (75 : Int)))
    have hm_lt : (Conversion.normalSignificand y.bits).toNat < 2 ^ 53 - 2 ^ 28 := by
      exact_mod_cast hm_lt_r
    have hncarry : ¬ (Conversion.roundedNormal y.bits == ((1 : UInt64) <<< 24)) = true := by
      rw [roundedNormal_carry_iff]
      omega
    rw [ite_eq_right hncarry, he1150]
  · split <;> omega

theorem narrow_overflow_pos (y : Binary64) (hfin : y.Finite)
    (hge : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤ (numerical64 y : ℝ)) :
    Conversion.narrow y = ⟨0x7f800000⟩ := by
  let ew : UInt64 := (y.bits >>> 52) &&& 0x7ff
  have hinfo := binary64_abs_from_exp y hfin
  have he_lt2047 : ew.toNat < 2047 := hinfo.1
  have hthresh_pos : (0 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    have hlt0 : (2 : ℝ) ^ (-24 : Int) < (2 : ℝ) ^ (0 : Int) :=
      (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mpr (by omega)
    have h1 : (2 : ℝ) ^ (-24 : Int) < 2 := by rw [zpow_zero] at hlt0; linarith
    exact mul_pos (by linarith) (zpow_pos (zero_lt_two (α := ℝ)) _)
  have hy_pos : (0 : ℝ) < (numerical64 y : ℝ) := lt_of_lt_of_le hthresh_pos hge
  have habs_ge : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤ |(numerical64 y : ℝ)| := by
    rwa [abs_of_pos hy_pos]
  have hnot_lt1150 : ¬ ew.toNat < 1150 := by
    intro hlt
    have h1 := hinfo.2.1 hlt
    have h2 : (2 : ℝ) ^ (127 : Int) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      have hsmall : (2 : ℝ) ^ (-24 : Int) < 1 := by norm_num
      have hp : (0 : ℝ) < (2 : ℝ) ^ (127 : Int) := zpow_pos (zero_lt_two (α := ℝ)) _
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right (show (1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int) by linarith only [hsmall])
          hp
    linarith
  have hgt1150 : 1150 < (Conversion.normalExponent y.bits ew).toNat := by
    rw [Conversion.normalExponent_exact y.bits ew (by omega)]
    by_cases he1150 : ew.toNat = 1150
    · have hval := hinfo.2.2.1 he1150
      rw [hval, overflow_threshold_eq] at habs_ge
      have hm_ge_r : ((2 ^ 53 - 2 ^ 28 : Nat) : ℝ) ≤
          ((Conversion.normalSignificand y.bits).toNat : ℝ) :=
        le_of_mul_le_mul_right habs_ge (zpow_pos (zero_lt_two (α := ℝ)) (75 : Int))
      have hm_ge : 2 ^ 53 - 2 ^ 28 ≤ (Conversion.normalSignificand y.bits).toNat := by
        exact_mod_cast hm_ge_r
      have hcarry : (Conversion.roundedNormal y.bits == ((1 : UInt64) <<< 24)) = true :=
        (roundedNormal_carry_iff y.bits).mpr hm_ge
      rw [ite_eq_left hcarry, he1150]
      omega
    · split <;> omega
  have hsign0 : y.bits.toNat / 2 ^ 63 = 0 := by
    have hbits_lt := y.bits.toNat_lt
    by_contra hne
    have hdiv1 : y.bits.toNat / 2 ^ 63 = 1 := by omega
    have hu_sign : unpackSign (spec := Format.binary64) y.bits.toBitVec = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (y.bits.toNat >>> 63) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow, hdiv1]
    have hq := numerical64_units y hfin
    rw [hu_sign] at hq
    have hnonpos : numerical64 y ≤ 0 := by
      rw [hq]
      have hs : Sign.ofBitVec 1#1 = .negative := rfl
      rw [hs]
      simp only [signCoefficient, neg_mul, one_mul]
      have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits64 y : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (zero_lt_two (α := ℚ)) _))
      linarith
    have hnonpos_r : (numerical64 y : ℝ) ≤ 0 := by exact_mod_cast hnonpos
    linarith
  have hnsign : Conversion.narrowSign y.bits = 0 := by
    apply UInt32.toNat.inj
    rw [Conversion.narrowSign_exact, hsign0]
    rfl
  have hexcept : (ew == 0x7ff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at he_lt2047
    contradiction
  have hge897 : ew ≥ 897 := by
    change 897 ≤ ew.toNat
    omega
  have hmag : Conversion.normalMagnitude y.bits ew = 0x7f800000 := by
    rw [Conversion.normalMagnitude_components]
    exact ite_eq_left (show Conversion.normalExponent y.bits ew > 1150 from hgt1150)
  simp only [Conversion.narrow_def, show (y.bits >>> 52 &&& 0x7ff) = ew from rfl,
    hexcept, Bool.false_eq_true, ↓reduceIte, hge897, hnsign, hmag]
  rfl

theorem ln2Hi_value : numerical64 Portable.ln2Hi = 2977044471 / 4294967296 := by
  change (1 : ℚ) * 6243314766446592 * (2 : ℚ) ^ (-53 : Int) = _
  norm_num

theorem ln2Lo_value :
    numerical64 Portable.ln2Lo = 7382048951581815 / 38685626227668133590597632 := by
  change (1 : ℚ) * 7382048951581815 * (2 : ℚ) ^ (-85 : Int) = _
  norm_num

theorem log2e_value : numerical64 Portable.log2e = 3248660424278399 / 2251799813685248 := by
  change (1 : ℚ) * 6497320848556798 * (2 : ℚ) ^ (-52 : Int) = _
  norm_num

private def machinScale : Nat := 79228162514264337593543950336

private theorem machinScale_eq : (machinScale : ℝ) = (2 : ℝ) ^ (96 : Nat) := by
  dsimp [machinScale]
  norm_num

private def checkMachinList (w p : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, a :: rest =>
    let d := 2 * i + 1
    let den := d * p ^ d
    let num := w * machinScale
    Nat.ble (a * den) num && Nat.ble num ((a + 1) * den) && checkMachinList w p (i + 1) rest

private theorem machin_term_bracket (w p d a : Nat) (hp : 0 < p) (hd : 0 < d)
    (hlo : a * (d * p ^ d) ≤ w * machinScale)
    (hhi : w * machinScale ≤ (a + 1) * (d * p ^ d)) :
    (a : ℝ) / (machinScale : ℝ) ≤ (w : ℝ) * ((1 / (p : ℝ)) ^ d / (d : ℝ)) ∧
      (w : ℝ) * ((1 / (p : ℝ)) ^ d / (d : ℝ)) ≤ ((a + 1 : Nat) : ℝ) / (machinScale : ℝ) := by
  have hS : (0 : ℝ) < (machinScale : ℝ) := by
    rw [machinScale_eq]; positivity
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < (d : ℝ) * (p : ℝ) ^ d := mul_pos hd_r (pow_pos hp_r d)
  have hterm : (w : ℝ) * ((1 / (p : ℝ)) ^ d / (d : ℝ)) =
      (w : ℝ) / ((d : ℝ) * (p : ℝ) ^ d) := by
    rw [one_div_pow, div_div, mul_comm ((p : ℝ) ^ d) (d : ℝ), mul_one_div]
  rw [hterm]
  have hlo_r : (a : ℝ) * ((d : ℝ) * (p : ℝ) ^ d) ≤ (w : ℝ) * (machinScale : ℝ) := by
    exact_mod_cast hlo
  have hhi_r : (w : ℝ) * (machinScale : ℝ) ≤ ((a + 1 : Nat) : ℝ) * ((d : ℝ) * (p : ℝ) ^ d) := by
    exact_mod_cast hhi
  constructor
  · exact (div_le_div_iff₀ hS hden_pos).mpr hlo_r
  · exact (div_le_div_iff₀ hden_pos hS).mpr hhi_r

private theorem machin_sum_bracket (w p i : Nat) (as : List Nat) (hp : 0 < p)
    (hcheck : checkMachinList w p i as = true) :
    (as.sum : ℝ) / (machinScale : ℝ) ≤
      (w : ℝ) * ∑ j ∈ Finset.range as.length,
        (1 / (p : ℝ)) ^ (2 * (i + j) + 1) / ((2 * (i + j) + 1 : Nat) : ℝ) ∧
    (w : ℝ) * ∑ j ∈ Finset.range as.length,
        (1 / (p : ℝ)) ^ (2 * (i + j) + 1) / ((2 * (i + j) + 1 : Nat) : ℝ) ≤
      ((as.sum + as.length : Nat) : ℝ) / (machinScale : ℝ) := by
  induction as generalizing i with
  | nil =>
    simp
  | cons a rest ih =>
    simp only [checkMachinList, Bool.and_eq_true] at hcheck
    have hlo : a * ((2 * i + 1) * p ^ (2 * i + 1)) ≤ w * machinScale :=
      Nat.le_of_ble_eq_true hcheck.1.1
    have hhi : w * machinScale ≤ (a + 1) * ((2 * i + 1) * p ^ (2 * i + 1)) :=
      Nat.le_of_ble_eq_true hcheck.1.2
    have hhead := machin_term_bracket w p (2 * i + 1) a hp (by omega) hlo hhi
    have htail := ih (i + 1) hcheck.2
    have hsum :
        ∑ j ∈ Finset.range (rest.length + 1),
          (1 / (p : ℝ)) ^ (2 * (i + j) + 1) / ((2 * (i + j) + 1 : Nat) : ℝ) =
        (1 / (p : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : Nat) : ℝ) +
          ∑ j ∈ Finset.range rest.length,
            (1 / (p : ℝ)) ^ (2 * (i + 1 + j) + 1) / ((2 * (i + 1 + j) + 1 : Nat) : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) (by simp) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : i + (j + 1) = i + 1 + j := by omega
      rw [hidx]
    simp only [List.length_cons, List.sum_cons]
    rw [hsum, mul_add]
    have hlo_cast : ((a + rest.sum : Nat) : ℝ) / (machinScale : ℝ) =
        (a : ℝ) / (machinScale : ℝ) + (rest.sum : ℝ) / (machinScale : ℝ) := by
      push_cast; ring
    have hhi_cast : ((a + rest.sum + (rest.length + 1) : Nat) : ℝ) / (machinScale : ℝ) =
        ((a + 1 : Nat) : ℝ) / (machinScale : ℝ) +
          ((rest.sum + rest.length : Nat) : ℝ) / (machinScale : ℝ) := by
      push_cast; ring
    rw [hlo_cast, hhi_cast]
    exact ⟨add_le_add hhead.1 htail.1, add_le_add hhead.2 htail.2⟩

private theorem machin_series_bracket (w p r : Nat) (as : List Nat) (hp : 2 ≤ p)
    (hne : 0 < as.length)
    (hcheck : checkMachinList w p 0 as = true)
    (hrem : w * machinScale ≤ r * (p ^ (2 * as.length - 1) * (p ^ 2 - 1))) :
    (as.sum : ℝ) / (machinScale : ℝ) ≤
      (w : ℝ) * (1 / 2 * Real.log ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)))) ∧
    (w : ℝ) * (1 / 2 * Real.log ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)))) ≤
      ((as.sum + as.length + r : Nat) : ℝ) / (machinScale : ℝ) := by
  have hp_pos : 0 < p := by omega
  have hp_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_r
  have hx0 : (0 : ℝ) ≤ 1 / (p : ℝ) := div_nonneg zero_le_one hp_pos_r.le
  have hx1 : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos_r).mpr hp_r
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hlo_log := Real.sum_range_le_log_div hx0 hx1 as.length
  have hhi_log := Real.log_div_le_sum_range_add hx0 hx1 as.length
  have hsb := machin_sum_bracket w p 0 as hp_pos hcheck
  have hsum_eq :
      ∑ j ∈ Finset.range as.length,
        (1 / (p : ℝ)) ^ (2 * (0 + j) + 1) / ((2 * (0 + j) + 1 : Nat) : ℝ) =
      ∑ j ∈ Finset.range as.length,
        (1 / (p : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hsum_eq] at hsb
  have hrem_eq :
      (1 / (p : ℝ)) ^ (2 * as.length + 1) / (1 - (1 / (p : ℝ)) ^ 2) =
        1 / ((p : ℝ) ^ (2 * as.length - 1) * ((p : ℝ) ^ 2 - 1)) := by
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos_r.ne'
    have hsplit : 2 * as.length + 1 = (2 * as.length - 1) + 2 := by omega
    rw [hsplit, pow_add]
    simp only [one_div_pow]
    field_simp
  have hrem_bound :
      (w : ℝ) * ((1 / (p : ℝ)) ^ (2 * as.length + 1) / (1 - (1 / (p : ℝ)) ^ 2)) ≤
        (r : ℝ) / (machinScale : ℝ) := by
    rw [hrem_eq, mul_one_div]
    have hS : (0 : ℝ) < (machinScale : ℝ) := by rw [machinScale_eq]; positivity
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ (2 * as.length - 1) * ((p : ℝ) ^ 2 - 1) := by
      have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := one_lt_pow₀ hp_r (by decide)
      exact mul_pos (pow_pos hp_pos_r _) (sub_pos.mpr hp2)
    apply (div_le_div_iff₀ hden_pos hS).mpr
    have hnat : ((w * machinScale : Nat) : ℝ) ≤
        ((r * (p ^ (2 * as.length - 1) * (p ^ 2 - 1)) : Nat) : ℝ) := by exact_mod_cast hrem
    have hsub_cast : (((p ^ 2 - 1 : Nat) : ℝ)) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow 2 p (by omega))]
      push_cast
      rfl
    simpa only [Nat.cast_mul, Nat.cast_pow, hsub_cast] using hnat
  constructor
  · exact le_trans hsb.1 (mul_le_mul_of_nonneg_left hlo_log hw0)
  · have hhi_mul := mul_le_mul_of_nonneg_left hhi_log hw0
    rw [mul_add] at hhi_mul
    have hcast : ((as.sum + as.length + r : Nat) : ℝ) / (machinScale : ℝ) =
        ((as.sum + as.length : Nat) : ℝ) / (machinScale : ℝ) +
          (r : ℝ) / (machinScale : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact le_trans hhi_mul (add_le_add hsb.2 hrem_bound)

private def machinList31 : List Nat :=
  [35780460490312926655148880796, 12410843042078711985830343, 7748705333243732769509,
    5759406372263812077, 4661330166013028, 3968590624739, 3494316567, 3151308, 2893]

private def machinList49 : List Nat :=
  [16169012758013130121131418435, 2244760899349316968087105, 560956492965260383528,
    166881803107413691, 54059541013091, 18421713267, 6492129, 2343]

private def machinList161 : List Nat :=
  [2952602329724136804728345975, 37969244109976940250869, 878883780177700094,
    24218746525919, 726700468, 22937]

theorem ln2_constants_error :
    |(numerical64 Portable.ln2Hi : ℝ) + (numerical64 Portable.ln2Lo : ℝ) - Real.log 2| ≤
      (2 : ℝ) ^ (-85 : Int) := by
  have hlog2 : Real.log 2 =
      14 * (1 / 2 * Real.log ((1 + 1 / (31 : ℝ)) / (1 - 1 / (31 : ℝ)))) +
      10 * (1 / 2 * Real.log ((1 + 1 / (49 : ℝ)) / (1 - 1 / (49 : ℝ)))) +
      6 * (1 / 2 * Real.log ((1 + 1 / (161 : ℝ)) / (1 - 1 / (161 : ℝ)))) := by
    have h2 : (2 : ℝ) =
        ((16 / 15 : ℝ) ^ 7) * ((25 / 24 : ℝ) ^ 5) * ((81 / 80 : ℝ) ^ 3) := by norm_num
    have h31 : (1 + 1 / (31 : ℝ)) / (1 - 1 / (31 : ℝ)) = 16 / 15 := by norm_num
    have h49 : (1 + 1 / (49 : ℝ)) / (1 - 1 / (49 : ℝ)) = 25 / 24 := by norm_num
    have h161 : (1 + 1 / (161 : ℝ)) / (1 - 1 / (161 : ℝ)) = 81 / 80 := by norm_num
    rw [h31, h49, h161]
    conv_lhs => rw [h2]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hb31 := machin_series_bracket 14 31 52 machinList31 (by decide) (by decide)
    (by decide +kernel) (Nat.le_of_ble_eq_true rfl)
  have hb49 := machin_series_bracket 10 49 15 machinList49 (by decide) (by decide)
    (by decide +kernel) (Nat.le_of_ble_eq_true rfl)
  have hb161 := machin_series_bracket 6 161 10 machinList161 (by decide) (by decide)
    (by decide +kernel) (Nat.le_of_ble_eq_true rfl)
  have hlo : (54916777467707473351141471111 : ℝ) / (machinScale : ℝ) ≤ Real.log 2 := by
    rw [hlog2]
    have hsum : machinList31.sum + machinList49.sum + machinList161.sum =
        54916777467707473351141471111 := rfl
    have hcast : (54916777467707473351141471111 : ℝ) / (machinScale : ℝ) =
        (machinList31.sum : ℝ) / (machinScale : ℝ) +
        (machinList49.sum : ℝ) / (machinScale : ℝ) +
        (machinList161.sum : ℝ) / (machinScale : ℝ) := by
      have hr : (54916777467707473351141471111 : ℝ) =
          (machinList31.sum : ℝ) + (machinList49.sum : ℝ) + (machinList161.sum : ℝ) := by
        exact_mod_cast hsum.symm
      rw [hr]
      ring
    rw [hcast]
    exact add_le_add (add_le_add hb31.1 hb49.1) hb161.1
  have hhi : Real.log 2 ≤ (54916777467707473351141471211 : ℝ) / (machinScale : ℝ) := by
    rw [hlog2]
    have hsum : (machinList31.sum + machinList31.length + 52) +
        (machinList49.sum + machinList49.length + 15) +
        (machinList161.sum + machinList161.length + 10) =
        54916777467707473351141471211 := rfl
    have hcast : (54916777467707473351141471211 : ℝ) / (machinScale : ℝ) =
        ((machinList31.sum + machinList31.length + 52 : Nat) : ℝ) / (machinScale : ℝ) +
        ((machinList49.sum + machinList49.length + 15 : Nat) : ℝ) / (machinScale : ℝ) +
        ((machinList161.sum + machinList161.length + 10 : Nat) : ℝ) / (machinScale : ℝ) := by
      have hr : (54916777467707473351141471211 : ℝ) =
          ((machinList31.sum + machinList31.length + 52 : Nat) : ℝ) +
          ((machinList49.sum + machinList49.length + 15 : Nat) : ℝ) +
          ((machinList161.sum + machinList161.length + 10 : Nat) : ℝ) := by
        exact_mod_cast hsum.symm
      rw [hr]
      ring
    rw [hcast]
    exact add_le_add (add_le_add hb31.2 hb49.2) hb161.2
  have hconst : (numerical64 Portable.ln2Hi : ℝ) + (numerical64 Portable.ln2Lo : ℝ) =
      (54916777467707473351141472256 : ℝ) / (machinScale : ℝ) := by
    rw [ln2Hi_value, ln2Lo_value, machinScale_eq]
    push_cast
    norm_num
  have hbound : (2 : ℝ) ^ (-85 : Int) = (2048 : ℝ) / (machinScale : ℝ) := by
    rw [machinScale_eq]
    norm_num
  have hS : (0 : ℝ) < (machinScale : ℝ) := by rw [machinScale_eq]; positivity
  rw [hconst, hbound, abs_le]
  constructor
  · have h1 : (-2048 : ℝ) ≤
        (54916777467707473351141472256 : ℝ) - 54916777467707473351141471211 := by
      norm_num
    have h2 : (-2048 : ℝ) / (machinScale : ℝ) ≤
        ((54916777467707473351141472256 : ℝ) - 54916777467707473351141471211) / (machinScale : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [neg_div, sub_div] at h2
    exact le_trans h2 (sub_le_sub_left hhi _)
  · have h1 : (54916777467707473351141472256 : ℝ) - 54916777467707473351141471111 ≤ 2048 := by
      norm_num
    have h2 : ((54916777467707473351141472256 : ℝ) - 54916777467707473351141471111) /
        (machinScale : ℝ) ≤ (2048 : ℝ) / (machinScale : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [sub_div] at h2
    exact le_trans (sub_le_sub_left hlo _) h2

theorem log2e_constant_error :
    |1 - (numerical64 Portable.log2e : ℝ) * Real.log 2| ≤ (2 : ℝ) ^ (-55 : Int) := by
  set s : ℝ := (numerical64 Portable.ln2Hi : ℝ) + (numerical64 Portable.ln2Lo : ℝ)
  set l : ℝ := (numerical64 Portable.log2e : ℝ)
  have hln2 : |s - Real.log 2| ≤ (2 : ℝ) ^ (-85 : Int) := ln2_constants_error
  have hl_pos : 0 < l := by
    dsimp [l]
    rw [log2e_value]
    push_cast
    norm_num
  have hl_ub : l ≤ 2 := by
    dsimp [l]
    rw [log2e_value]
    push_cast
    norm_num
  have hrat : |1 - l * s| ≤ (2 : ℝ) ^ (-55 : Int) - (2 : ℝ) ^ (-84 : Int) := by
    dsimp [l, s]
    rw [log2e_value, ln2Hi_value, ln2Lo_value]
    push_cast
    norm_num
  have hsplit : 1 - l * Real.log 2 = (1 - l * s) + l * (s - Real.log 2) := by ring
  have htri := abs_add_le (1 - l * s) (l * (s - Real.log 2))
  rw [← hsplit, abs_mul, abs_of_pos hl_pos] at htri
  have hmul : l * |s - Real.log 2| ≤ 2 * (2 : ℝ) ^ (-85 : Int) :=
    mul_le_mul hl_ub hln2 (abs_nonneg _) (by norm_num)
  have h2pow : 2 * (2 : ℝ) ^ (-85 : Int) = (2 : ℝ) ^ (-84 : Int) := by
    rw [show (-84 : Int) = 1 + (-85 : Int) by omega,
      zpow_add₀ (two_ne_zero (α := ℝ)), zpow_one]
  linarith

theorem ln2Hi_mul_exact (k : Int) (hk : k.natAbs ≤ 2097151) :
    ((Conversion.ofInt k).mul Portable.ln2Hi).Finite ∧
      numerical64 ((Conversion.ofInt k).mul Portable.ln2Hi) =
        (k : ℚ) * numerical64 Portable.ln2Hi := by
  have hk53 : k.natAbs < 2 ^ 53 := by omega
  have hkFin : (Conversion.ofInt k).Finite := ofInt_finite k hk53
  have hkVal : numerical64 (Conversion.ofInt k) = (k : ℚ) := numerical64_ofInt k hk53
  have hHiFin : Portable.ln2Hi.Finite := reduction_constants.2.1
  have hHiVal : numerical64 Portable.ln2Hi = 2977044471 / 4294967296 := ln2Hi_value
  have hbound : |numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi| ≤
      (2 : ℚ) ^ (21 : Int) := by
    rw [hkVal, hHiVal, abs_mul]
    have h1 : |(k : ℚ)| ≤ 2097151 := by
      have habs : |(k : ℚ)| = (k.natAbs : ℚ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      exact_mod_cast hk
    have h2 : |(2977044471 / 4294967296 : ℚ)| ≤ 1 := by norm_num
    calc
      |(k : ℚ)| * |(2977044471 / 4294967296 : ℚ)| ≤ 2097151 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ ≤ (2 : ℚ) ^ (21 : Int) := by norm_num
  have hln := (canonical64 (Conversion.ofInt k) hkFin).2.1
  have hrn := (canonical64 Portable.ln2Hi hHiFin).2.1
  have hloc := model_mul_dyadic_local Format.binary64
    (decoded64 (Conversion.ofInt k)) (decoded64 Portable.ln2Hi) hln hrn 21
    (by simpa only [numerical64] using hbound)
  have herr : |unpackedValue (UnpackedFloat.mul Format.binary64
      (decoded64 (Conversion.ofInt k)) (decoded64 Portable.ln2Hi)) -
      numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi| ≤ 1 := by
    apply le_trans hloc.2
    norm_num [Format.mantissaBits, Format.minExponent]
  have hfits : ModelFits Format.binary64
      (UnpackedFloat.mul Format.binary64 (decoded64 (Conversion.ofInt k))
        (decoded64 Portable.ln2Hi)) := by
    apply model_fits_of_value_bound Format.binary64 _ (model_normalized_finite _ _ hloc.1)
      22 (by decide)
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary64
          (decoded64 (Conversion.ofInt k)) (decoded64 Portable.ln2Hi)) -
        numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi)
      (numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi)
    rw [sub_add_cancel] at htri
    have hpow21 : (2 : ℚ) ^ (21 : Int) = 2097152 := by norm_num
    have hpow22 : (2 : ℚ) ^ (22 : Int) = 4194304 := by norm_num
    rw [hpow21] at hbound
    rw [hpow22]
    linarith
  have hdec := model_mul64_decoded (Conversion.ofInt k) Portable.ln2Hi hkFin hHiFin hloc.1 hfits
  have hmulFin : ((Conversion.ofInt k).mul Portable.ln2Hi).Finite := by
    apply (model_decoded64_finite _).mp
    rw [hdec]
    exact model_normalized_finite _ _ hloc.1
  refine ⟨hmulFin, ?_⟩
  have hround := binary64_mul_roundNearestEven (Conversion.ofInt k) Portable.ln2Hi
    hkFin hHiFin hmulFin
  rw [hkVal, hHiVal] at hround
  have hdyad : ((k : ℚ) : ℝ) * ((2977044471 / 4294967296 : ℚ) : ℝ) =
      (((k * 2977044471 : Int) : ℝ)) * (2 : ℝ) ^ (-32 : Int) := by
    push_cast
    norm_num
    ring
  have hmant : (k * 2977044471 : Int).natAbs < 2 ^ Format.binary64.mantissaBits := by
    rw [Int.natAbs_mul]
    change k.natAbs * 2977044471 < 2 ^ 53
    omega
  have hexp : Format.binary64.minExponent ≤ (-32 : Int) := by decide
  rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (k * 2977044471) (-32) hmant hexp,
    ← hdyad, ← hHiVal] at hround
  exact (Rat.cast_inj (α := ℝ)).mp (by push_cast; exact hround)

theorem coefficient_error (d : UInt64) (h1 : 1 ≤ d.toNat) (h2 : d.toNat < 2 ^ 53) :
    (Portable.coefficient d).Finite ∧
      |(numerical64 (Portable.coefficient d) : ℝ) - 1 / (d.toNat : ℝ)| ≤
        (2 : ℝ) ^ (-53 : Int) / (d.toNat : ℝ) := by
  have hrc := reciprocal_coefficient_bound d 1 (by decide) h1 h2
  have hfin : (Portable.coefficient d).Finite := hrc.1
  refine ⟨hfin, ?_⟩
  have honeFin : (Binary64.ofUInt64 1).Finite := by decide
  have hdFin : (Binary64.ofUInt64 d).Finite := by
    change (Binary64.ofUInt64 d).bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
    exact Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound d h2)
  have honeVal : numerical64 (Binary64.ofUInt64 1) = 1 := numerical64_ofUInt64 1 (by decide)
  have hdVal : numerical64 (Binary64.ofUInt64 d) = (d.toNat : ℚ) := numerical64_ofUInt64 d h2
  have hdPos : (0 : ℚ) < (d.toNat : ℚ) := by exact_mod_cast (by omega : 0 < d.toNat)
  have hround := binary64_div_roundNearestEven (Binary64.ofUInt64 1) (Binary64.ofUInt64 d)
    honeFin hdFin (by rw [hdVal]; exact ne_of_gt hdPos) hfin
  rw [honeVal, hdVal] at hround
  push_cast at hround
  have hd_pos_r : (0 : ℝ) < (d.toNat : ℝ) := by exact_mod_cast (by omega : 0 < d.toNat)
  have hd_lt_r : (d.toNat : ℝ) < (2 : ℝ) ^ (53 : Nat) := by exact_mod_cast h2
  have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |1 / (d.toNat : ℝ)| := by
    rw [abs_of_pos (one_div_pos.mpr hd_pos_r)]
    have h1 : (2 : ℝ) ^ (-53 : Int) < 1 / (d.toNat : ℝ) := by
      rw [zpow_neg, zpow_ofNat, ← one_div, one_div_lt_one_div (by positivity) hd_pos_r]
      exact hd_lt_r
    have h2 : (2 : ℝ) ^ (-1022 : Int) ≤ (2 : ℝ) ^ (-53 : Int) :=
      zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega)
    exact le_trans h2 (le_of_lt h1)
  have hrel := roundAt64_rel (1 / (d.toNat : ℝ)) hge_min
  change |(numerical64 ((Binary64.ofUInt64 1).div (Binary64.ofUInt64 d)) : ℝ) -
      1 / (d.toNat : ℝ)| ≤ _
  rw [hround]
  rw [abs_of_pos (one_div_pos.mpr hd_pos_r), mul_one_div] at hrel
  exact hrel

def evalHorner (x acc : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun a c => a * x + c) acc

theorem hornerFrom_error_of_stable (arg init : Binary64) (x₀ init₀ : ℝ)
    (cs : List Binary64) (rs : List ℝ)
    (R B C δx δc E : ℝ) (M_mul M_add : Int)
    (argFin : arg.Finite) (initFin : init.Finite)
    (hx : |(numerical64 arg : ℝ)| ≤ R)
    (hx₀ : |x₀| ≤ R)
    (hdx : |(numerical64 arg : ℝ) - x₀| ≤ δx)
    (hinitB : |(numerical64 init : ℝ)| ≤ B)
    (hinitE : |(numerical64 init : ℝ) - init₀| ≤ E)
    (hM_mul_lo : -1022 ≤ M_mul) (hM_mul_hi : M_mul ≤ 16)
    (hM_add_lo : -1022 ≤ M_add) (hM_add_hi : M_add ≤ 16)
    (hMulCap : B * R ≤ (2 : ℝ) ^ M_mul)
    (hAddCap : B * R + (2 : ℝ) ^ (M_mul - 52) / 2 + C ≤ (2 : ℝ) ^ M_add)
    (hBStable : B * R + C + (2 : ℝ) ^ (M_mul - 52) / 2 + (2 : ℝ) ^ (M_add - 52) / 2 ≤ B)
    (hEStable : R * E + (B * δx + δc + (2 : ℝ) ^ (M_mul - 52) / 2 +
      (2 : ℝ) ^ (M_add - 52) / 2) ≤ E)
    (hcs : List.Forall₂ (fun c r =>
      c.Finite ∧ |(numerical64 c : ℝ)| ≤ C ∧ |(numerical64 c : ℝ) - r| ≤ δc) cs rs) :
    (Binary64.hornerFrom arg init cs).Finite ∧
      |(numerical64 (Binary64.hornerFrom arg init cs) : ℝ)| ≤ B ∧
      |(numerical64 (Binary64.hornerFrom arg init cs) : ℝ) - evalHorner x₀ init₀ rs| ≤ E := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hinitB
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hinitE
  have h2M_mul : (2 : ℝ) ^ M_mul ≤ 65536 := by
    calc
      (2 : ℝ) ^ M_mul ≤ (2 : ℝ) ^ (16 : Int) := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hM_mul_hi
      _ = 65536 := by norm_num
  have h2M_add : (2 : ℝ) ^ M_add ≤ 65536 := by
    calc
      (2 : ℝ) ^ M_add ≤ (2 : ℝ) ^ (16 : Int) := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hM_add_hi
      _ = 65536 := by norm_num
  induction hcs generalizing init init₀ with
  | nil =>
    exact ⟨initFin, hinitB, hinitE⟩
  | @cons c r cs' rs' hhead _ ih =>
    obtain ⟨cFin, hcB, hcE⟩ := hhead
    have hprod_le : |(numerical64 init : ℝ) * (numerical64 arg : ℝ)| ≤ B * R := by
      rw [abs_mul]
      exact mul_le_mul hinitB hx (abs_nonneg _) hB0
    have hprod_M : |(numerical64 init : ℝ) * (numerical64 arg : ℝ)| ≤ (2 : ℝ) ^ M_mul :=
      le_trans hprod_le hMulCap
    have hprod_q : |numerical64 init * numerical64 arg| ≤ 65536 := by
      exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans hprod_M h2M_mul)
    have hmulFin : (init.mul arg).Finite :=
      (binary64_mul_finite_error init arg initFin argFin hprod_q).1
    have hmulRound := binary64_mul_roundNearestEven init arg initFin argFin hmulFin
    have hmulErr : |(numerical64 (init.mul arg) : ℝ) -
        (numerical64 init : ℝ) * (numerical64 arg : ℝ)| ≤ (2 : ℝ) ^ (M_mul - 52) / 2 := by
      rw [hmulRound]
      exact roundAt64_local _ M_mul hprod_M hM_mul_lo
    have hmulAbs : |(numerical64 (init.mul arg) : ℝ)| ≤ B * R + (2 : ℝ) ^ (M_mul - 52) / 2 := by
      have htri := abs_add_le
        ((numerical64 (init.mul arg) : ℝ) - (numerical64 init : ℝ) * (numerical64 arg : ℝ))
        ((numerical64 init : ℝ) * (numerical64 arg : ℝ))
      rw [sub_add_cancel] at htri
      linarith
    have hsum_le : |(numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ)| ≤
        B * R + (2 : ℝ) ^ (M_mul - 52) / 2 + C := by
      have htri := abs_add_le (numerical64 (init.mul arg) : ℝ) (numerical64 c : ℝ)
      linarith
    have hsum_M : |(numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ)| ≤ (2 : ℝ) ^ M_add :=
      le_trans hsum_le hAddCap
    have hsum_q : |numerical64 (init.mul arg) + numerical64 c| ≤ 65536 := by
      exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans hsum_M h2M_add)
    have haddFin : ((init.mul arg).add c).Finite :=
      (binary64_add_finite_error (init.mul arg) c hmulFin cFin hsum_q).1
    have haddRound := binary64_add_roundNearestEven (init.mul arg) c hmulFin cFin haddFin
    have haddErr : |(numerical64 ((init.mul arg).add c) : ℝ) -
        ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ))| ≤ (2 : ℝ) ^ (M_add - 52) / 2 := by
      rw [haddRound]
      exact roundAt64_local _ M_add hsum_M hM_add_lo
    have hnextB : |(numerical64 ((init.mul arg).add c) : ℝ)| ≤ B := by
      have htri := abs_add_le
        ((numerical64 ((init.mul arg).add c) : ℝ) -
          ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ)))
        ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ))
      rw [sub_add_cancel] at htri
      linarith
    have hnextE : |(numerical64 ((init.mul arg).add c) : ℝ) - (init₀ * x₀ + r)| ≤ E := by
      have hdecomp :
          (numerical64 ((init.mul arg).add c) : ℝ) - (init₀ * x₀ + r) =
            ((numerical64 ((init.mul arg).add c) : ℝ) -
              ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ))) +
            ((numerical64 (init.mul arg) : ℝ) - (numerical64 init : ℝ) * (numerical64 arg : ℝ)) +
            ((numerical64 c : ℝ) - r) +
            (((numerical64 init : ℝ) - init₀) * x₀ +
              (numerical64 init : ℝ) * ((numerical64 arg : ℝ) - x₀)) := by ring
      have ht1 := abs_add_le
        (((numerical64 ((init.mul arg).add c) : ℝ) -
            ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ))) +
          ((numerical64 (init.mul arg) : ℝ) - (numerical64 init : ℝ) * (numerical64 arg : ℝ)) +
          ((numerical64 c : ℝ) - r))
        (((numerical64 init : ℝ) - init₀) * x₀ +
          (numerical64 init : ℝ) * ((numerical64 arg : ℝ) - x₀))
      have ht2 := abs_add_le
        (((numerical64 ((init.mul arg).add c) : ℝ) -
            ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ))) +
          ((numerical64 (init.mul arg) : ℝ) - (numerical64 init : ℝ) * (numerical64 arg : ℝ)))
        ((numerical64 c : ℝ) - r)
      have ht3 := abs_add_le
        ((numerical64 ((init.mul arg).add c) : ℝ) -
          ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ)))
        ((numerical64 (init.mul arg) : ℝ) - (numerical64 init : ℝ) * (numerical64 arg : ℝ))
      have ht4 := abs_add_le
        (((numerical64 init : ℝ) - init₀) * x₀)
        ((numerical64 init : ℝ) * ((numerical64 arg : ℝ) - x₀))
      have hprop1 : |((numerical64 init : ℝ) - init₀) * x₀| ≤ R * E := by
        rw [abs_mul, mul_comm R E]
        exact mul_le_mul hinitE hx₀ (abs_nonneg _) hE0
      have hprop2 : |(numerical64 init : ℝ) * ((numerical64 arg : ℝ) - x₀)| ≤ B * δx := by
        rw [abs_mul]
        exact mul_le_mul hinitB hdx (abs_nonneg _) hB0
      rw [hdecomp]
      linarith
    exact ih ((init.mul arg).add c) (init₀ * x₀ + r) haddFin hnextB hnextE

theorem hornerFrom_error (arg : Binary64) (x₀ : ℝ)
    (cs : List Binary64) (rs : List ℝ)
    (R B C δx δc : ℝ) (M_mul M_add : Int)
    (argFin : arg.Finite)
    (hR_lt : R < 1) (hB0 : 0 ≤ B) (hδc0 : 0 ≤ δc)
    (hx : |(numerical64 arg : ℝ)| ≤ R)
    (hx₀ : |x₀| ≤ R)
    (hdx : |(numerical64 arg : ℝ) - x₀| ≤ δx)
    (hM_mul_lo : -1022 ≤ M_mul) (hM_mul_hi : M_mul ≤ 16)
    (hM_add_lo : -1022 ≤ M_add) (hM_add_hi : M_add ≤ 16)
    (hMulCap : B * R ≤ (2 : ℝ) ^ M_mul)
    (hAddCap : B * R + (2 : ℝ) ^ (M_mul - 52) / 2 + C ≤ (2 : ℝ) ^ M_add)
    (hBStable : B * R + C + (2 : ℝ) ^ (M_mul - 52) / 2 + (2 : ℝ) ^ (M_add - 52) / 2 ≤ B)
    (hcs : List.Forall₂ (fun c r =>
      c.Finite ∧ |(numerical64 c : ℝ)| ≤ C ∧ |(numerical64 c : ℝ) - r| ≤ δc) cs rs) :
    (Binary64.hornerFrom arg ⟨0⟩ cs).Finite ∧
      |(numerical64 (Binary64.hornerFrom arg ⟨0⟩ cs) : ℝ)| ≤ B ∧
      |(numerical64 (Binary64.hornerFrom arg ⟨0⟩ cs) : ℝ) - evalHorner x₀ 0 rs| ≤
        (B * δx + δc + (2 : ℝ) ^ (M_mul - 52) / 2 + (2 : ℝ) ^ (M_add - 52) / 2) / (1 - R) := by
  set stepErr : ℝ := B * δx + δc + (2 : ℝ) ^ (M_mul - 52) / 2 + (2 : ℝ) ^ (M_add - 52) / 2
  have hδx0 : 0 ≤ δx := le_trans (abs_nonneg _) hdx
  have hstep0 : 0 ≤ stepErr := by
    dsimp [stepErr]
    have h1 : 0 ≤ B * δx := mul_nonneg hB0 hδx0
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (M_mul - 52) / 2 := by positivity
    have h3 : (0 : ℝ) < (2 : ℝ) ^ (M_add - 52) / 2 := by positivity
    linarith
  have h1mR : 0 < 1 - R := by linarith
  have hzeroVal : numerical64 (⟨0⟩ : Binary64) = 0 := by decide
  have hEStable : R * (stepErr / (1 - R)) + stepErr ≤ stepErr / (1 - R) := by
    have hne : (1 - R : ℝ) ≠ 0 := ne_of_gt h1mR
    have heq : R * (stepErr / (1 - R)) + stepErr = stepErr / (1 - R) := by
      field_simp
      ring
    linarith
  exact hornerFrom_error_of_stable arg ⟨0⟩ x₀ 0 cs rs R B C δx δc (stepErr / (1 - R))
    M_mul M_add argFin (by decide) hx hx₀ hdx
    (by rw [hzeroVal]; simpa using hB0)
    (by rw [hzeroVal]; simpa using div_nonneg hstep0 (le_of_lt h1mR))
    hM_mul_lo hM_mul_hi hM_add_lo hM_add_hi hMulCap hAddCap hBStable hEStable hcs

theorem forall₂_coefficients (ds : List UInt64)
    (hds : ∀ d ∈ ds, 1 ≤ d.toNat ∧ d.toNat < 2 ^ 53) :
    List.Forall₂
      (fun (c : Binary64) (r : ℝ) =>
        c.Finite ∧ |(numerical64 c : ℝ)| ≤ 1 + (2 : ℝ) ^ (-53 : Int) ∧
          |(numerical64 c : ℝ) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      (ds.map Portable.coefficient)
      (ds.map (fun d : UInt64 => (1 : ℝ) / (d.toNat : ℝ))) := by
  induction ds with
  | nil => exact List.Forall₂.nil
  | cons d rest ih =>
    have hd := hds d (by simp)
    have hce := coefficient_error d hd.1 hd.2
    have hd1 : (1 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast hd.1
    have hdpos : (0 : ℝ) < (d.toNat : ℝ) := by linarith
    have herr : |(numerical64 (Portable.coefficient d) : ℝ) - 1 / (d.toNat : ℝ)| ≤
        (2 : ℝ) ^ (-53 : Int) := by
      refine le_trans hce.2 ?_
      rw [div_le_iff₀ hdpos]
      have hp : (0 : ℝ) < (2 : ℝ) ^ (-53 : Int) := zpow_pos (zero_lt_two (α := ℝ)) _
      exact le_mul_of_one_le_right hp.le hd1
    have hrecip : 1 / (d.toNat : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hdpos]
      linarith
    have habs : |(numerical64 (Portable.coefficient d) : ℝ)| ≤ 1 + (2 : ℝ) ^ (-53 : Int) := by
      have htri := abs_add_le
        ((numerical64 (Portable.coefficient d) : ℝ) - 1 / (d.toNat : ℝ))
        (1 / (d.toNat : ℝ))
      rw [sub_add_cancel, abs_of_pos (one_div_pos.mpr hdpos)] at htri
      exact le_trans htri (by rw [add_comm]; exact add_le_add hrecip herr)
    exact List.Forall₂.cons ⟨hce.1, habs, herr⟩
      (ih fun x hx => hds x (List.mem_cons_of_mem d hx))

end AcornVerif.PortableErrorBase
