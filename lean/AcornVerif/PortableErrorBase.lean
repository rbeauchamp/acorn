module

public import AcornContractsVerif.CurrentRounding
public import AcornVerif.CurrentReduction
public import AcornVerif.CurrentSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Acorn Float.Model.UnpackedFloat
  AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
  AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
  AcornVerif.CurrentRounding AcornVerif.CurrentReduction AcornVerif.CurrentSeries
open Float.Model (Format UnpackedFloat)

namespace AcornVerif.PortableErrorBase

private theorem two_r_ne : (2 : ℝ) ≠ 0 := two_ne_zero
private theorem two_r_pos : (0 : ℝ) < 2 := zero_lt_two
private theorem two_r_nn : (0 : ℝ) ≤ 2 := zero_le_two
private theorem two_r_one_le : (1 : ℝ) ≤ 2 := one_le_two
private theorem two_r_one_lt : (1 : ℝ) < 2 := one_lt_two
private theorem two_zpow_r_pos (n : Int) : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos two_r_pos n
private theorem two_zpow_r_nonneg (n : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ n := (two_zpow_r_pos n).le
private theorem half_lt_one_r : (1 / 2 : ℝ) < 1 := (div_lt_one two_r_pos).mpr two_r_one_lt
private theorem half_nonneg_r : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one two_r_nn
private theorem rle_trans {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem rlt_trans {a b c : ℝ} (h1 : a < b) (h2 : b < c) : a < c := lt_trans h1 h2
private theorem rlt_of_le_lt {a b c : ℝ} (h1 : a ≤ b) (h2 : b < c) : a < c := lt_of_le_of_lt h1 h2
private theorem rlt_of_lt_le {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) : a < c := lt_of_lt_of_le h1 h2
private theorem rmul_le_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private theorem rmul_le_l {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
private theorem rmul_lt_r {a b c : ℝ} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  mul_lt_mul_of_pos_right h hc
private theorem radd_le {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  add_le_add h1 h2
private theorem radd_lt {a b c d : ℝ} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  add_lt_add h1 h2
private theorem rabs_tri (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem rabs_sub_tri {a b c : ℝ} : |a - c| ≤ |a - b| + |b - c| := by
  have h := rabs_tri (a - b) (b - c); rwa [sub_add_sub_cancel] at h
private theorem rabs_add_sub_tri {a b : ℝ} : |a| ≤ |a - b| + |b| := by
  have h := rabs_tri (a - b) b; rwa [sub_add_cancel] at h
private theorem rzpow_le {a b : Int} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ two_r_one_le h
private theorem rzpow_lt {a b : Int} (h : a < b) : (2 : ℝ) ^ a < (2 : ℝ) ^ b :=
  (zpow_lt_zpow_iff_right₀ two_r_one_lt).mpr h
private theorem nat_cast_pow2_r (n : Nat) : ((2 ^ n : Nat) : ℝ) = (2 : ℝ) ^ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
private theorem nat_cast_pow2_q (n : Nat) : ((2 ^ n : Nat) : ℚ) = (2 : ℚ) ^ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
private theorem two_zpow_mul_r {a b c : Int} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ two_r_ne, h]
private theorem two_npow_mul_zpow_r {n : Nat} {b c : Int} (h : (n : Int) + b = c) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ two_r_ne, h]
private theorem format_mant_pos (spec : Format) : 1 ≤ spec.mantissaBits := by
  unfold Format.mantissaBits; exact Nat.le_add_right 1 _
private theorem cexp_of_ne (spec : Format) {x : ℝ} (hx : x ≠ 0) :
    cexp spec x = max (binade x + 1 - (spec.mantissaBits : Int)) spec.minExponent := by
  unfold cexp; rw [ite_eq_right hx]; rfl
private theorem int_max_eq_left {a b : Int} (h : b ≤ a) : max a b = a := max_eq_left h
private theorem int_max_eq_right {a b : Int} (h : a ≤ b) : max a b = b := max_eq_right h
private theorem half_sub_one_r : (1 / 2 : ℝ) - 1 = -(1 / 2) := by
  rw [← neg_sub (1 : ℝ), sub_eq_of_eq_add (add_halves (1 : ℝ)).symm]
private theorem two_div_four_r : (2 : ℝ) / 4 = 1 / 2 := by
  have h4 : (4 : ℝ) = 2 * 2 := by
    have h : (4 : Nat) = 2 * 2 := rfl
    have hr := congrArg (fun n : Nat => (n : ℝ)) h
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hr
  rw [h4, div_mul_eq_div_div, div_self two_r_ne]
private theorem one_lt_four_r : (1 : ℝ) < 4 := by
  have h := Nat.cast_lt (α := ℝ).mpr (by decide : 1 < 4)
  rwa [Nat.cast_one, Nat.cast_ofNat] at h

private theorem q_dyadic_eq {m p q k : Nat} (hq : q ≠ 0) (h : m * q = p * 2 ^ k) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(k : Int)) = (p : ℚ) / (q : ℚ) := by
  rw [one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero k two_ne_zero) (Nat.cast_ne_zero.mpr hq)]
  have h' := congrArg (fun n : Nat => (n : ℚ)) h
  rwa [Nat.cast_mul, Nat.cast_mul, nat_cast_pow2_q] at h'

theorem roundNearestEven_dyadic_exact (spec : Format) (m e : Int)
    (hm : m.natAbs < 2 ^ spec.mantissaBits) (he : spec.minExponent ≤ e) :
    roundNearestEven spec ((m : ℝ) * (2 : ℝ) ^ e) = (m : ℝ) * (2 : ℝ) ^ e := by
  by_cases hm0 : m = 0
  · rw [hm0, Int.cast_zero, zero_mul, roundNearestEven_zero]
  · have hm_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
    let k : Nat := m.natAbs.log2
    have hlog : 2 ^ k ≤ m.natAbs ∧ m.natAbs < 2 ^ (k + 1) := (Nat.log2_eq_iff hm_ne).mp rfl
    have hk_lt : k < spec.mantissaBits := (Nat.log2_lt hm_ne).mpr hm
    let x : ℝ := (m : ℝ) * (2 : ℝ) ^ e
    have habs : |x| = (m.natAbs : ℝ) * (2 : ℝ) ^ e := by
      dsimp only [x]
      rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        abs_of_pos (two_zpow_r_pos e)]
    have hlo : (2 : ℝ) ^ ((k : Int) + e) ≤ |x| := by
      rw [habs, ← two_npow_mul_zpow_r rfl, ← nat_cast_pow2_r]
      exact rmul_le_r (Nat.cast_le.mpr hlog.1) (two_zpow_r_nonneg e)
    have hhi : |x| < (2 : ℝ) ^ ((k : Int) + e + 1) := by
      rw [habs, ← two_npow_mul_zpow_r (n := k + 1) (b := e) (c := (k : Int) + e + 1)
          (by rw [Int.natCast_add, Int.natCast_one, Int.add_right_comm]),
        ← nat_cast_pow2_r]
      exact rmul_lt_r (Nat.cast_lt.mpr hlog.2) (two_zpow_r_pos e)
    have hx_ne : x ≠ 0 := fun hx0 =>
      not_lt.mpr (by rwa [hx0, abs_zero] at hlo) (two_zpow_r_pos _)
    have hbin : binade x = (k : Int) + e := binade_eq_of_bounds x ((k : Int) + e) hlo hhi
    have hce_le : cexp spec x ≤ e := by
      rw [cexp_of_ne spec hx_ne, hbin]
      have h1 : (k : Int) + 1 ≤ (spec.mantissaBits : Int) := Int.ofNat_le.mpr hk_lt
      exact max_le (sub_le_iff_le_add.mpr (by
        rw [Int.add_right_comm, Int.add_comm ((k : Int) + 1) e]
        exact Int.add_le_add_left h1 e)) he
    let c : Int := cexp spec x
    let d : Nat := (e - c).toNat
    have hd : e + -c = (d : Int) := by
      dsimp only [d]; rw [← Int.sub_eq_add_neg, Int.toNat_of_nonneg (Int.sub_nonneg.mpr hce_le)]
    have hscaled : x * (2 : ℝ) ^ (-c) = ((m * ((2 ^ d : Nat) : Int) : Int) : ℝ) := by
      dsimp only [x]
      rw [mul_assoc, two_zpow_mul_r hd, zpow_natCast, Int.cast_mul, Int.cast_natCast,
        nat_cast_pow2_r]
    unfold roundNearestEven
    change (nearestEvenInt (x * (2 : ℝ) ^ (-c)) : ℝ) * (2 : ℝ) ^ c = x
    rw [hscaled, nearestEvenInt_int, Int.cast_mul, Int.cast_natCast, nat_cast_pow2_r,
      mul_assoc, two_npow_mul_zpow_r (show (d : Int) + c = e by
        rw [← hd, Int.add_assoc, neg_add_cancel, Int.add_zero])]

theorem abs_le_two_pow_mantissaBits_mul_ulp (spec : Format) (y : ℝ) :
    |y| ≤ (2 : ℝ) ^ spec.mantissaBits * ulp spec y := by
  by_cases hy : y = 0
  · rw [hy, abs_zero]
    exact mul_nonneg (pow_nonneg two_r_nn _) (ulp_pos spec 0).le
  · have hce : binade y + 1 - (spec.mantissaBits : Int) ≤ cexp spec y := by
      rw [cexp_of_ne spec hy]; exact Int.le_max_left _ _
    have hexp : binade y + 1 ≤ (spec.mantissaBits : Int) + cexp spec y :=
      (sub_le_iff_le_add.mp hce).trans_eq (Int.add_comm _ _)
    have h1 := rle_trans (binade_spec y hy).2.le (rzpow_le hexp)
    rwa [← two_npow_mul_zpow_r rfl, ← ulp] at h1

theorem abs_le_two_pow_24_mul_ulp32 (y : ℝ) :
    |y| ≤ (2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 y :=
  abs_le_two_pow_mantissaBits_mul_ulp Format.binary32 y

theorem roundNearestEven_just_above_zpow (spec : Format) (m : Int) (w : ℝ)
    (hm : spec.minExponent + (spec.mantissaBits : Int) ≤ m)
    (hlo : (2 : ℝ) ^ m ≤ w) (hhi : w < (2 : ℝ) ^ m + (2 : ℝ) ^ (m - spec.mantissaBits)) :
    roundNearestEven spec w = (2 : ℝ) ^ m := by
  have hp1 : 1 ≤ spec.mantissaBits := format_mant_pos spec
  have hw_pos : 0 < w := rlt_of_lt_le (two_zpow_r_pos m) hlo
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hstep_lt : (2 : ℝ) ^ (m - spec.mantissaBits) < (2 : ℝ) ^ m :=
    rzpow_lt (Int.sub_lt_self m (Int.natCast_pos.mpr hp1))
  have hw_lt : w < (2 : ℝ) ^ (m + 1) := by
    rw [zpow_add₀ two_r_ne, zpow_one, mul_two]
    exact rlt_trans hhi (add_lt_add_right hstep_lt _)
  have hbin : binade w = m := binade_eq_of_bounds w m
    (by rwa [abs_of_pos hw_pos]) (by rwa [abs_of_pos hw_pos])
  have hce : cexp spec w = m + 1 - spec.mantissaBits := by
    rw [cexp_of_ne spec hw_ne, hbin]
    exact int_max_eq_left
      (le_sub_iff_add_le.mpr (Int.le_trans hm (le_add_of_nonneg_right zero_le_one)))
  let e : Int := m + 1 - spec.mantissaBits
  let q : Int := ((2 ^ (spec.mantissaBits - 1) : Nat) : Int)
  have hm_sub : ((spec.mantissaBits - 1 : Nat) : Int) = (spec.mantissaBits : Int) - 1 :=
    Int.ofNat_sub hp1
  have hepos : (0 : ℝ) < (2 : ℝ) ^ (-e) := two_zpow_r_pos (-e)
  have hq_eq : (2 : ℝ) ^ m * (2 : ℝ) ^ (-e) = (q : ℝ) := by
    rw [two_zpow_mul_r
        (show m + -e = ((spec.mantissaBits - 1 : Nat) : Int) by
          dsimp only [e]
          rw [hm_sub, ← sub_eq_add_neg, sub_sub_eq_add_sub, add_comm m, add_sub_assoc,
            sub_add_eq_sub_sub, sub_self, zero_sub, ← sub_eq_add_neg]),
      zpow_natCast, ← nat_cast_pow2_r, ← Int.cast_natCast]
  have hhalf_eq : (2 : ℝ) ^ (m - spec.mantissaBits) * (2 : ℝ) ^ (-e) = 1 / 2 := by
    rw [two_zpow_mul_r (show m - spec.mantissaBits + -e = (-1 : Int) by
          dsimp only [e]
          rw [← sub_eq_add_neg, sub_sub_eq_add_sub, sub_add_cancel, ← sub_sub, sub_self, zero_sub]),
      zpow_neg_one, one_div]
  have hs_lo : (q : ℝ) ≤ w * (2 : ℝ) ^ (-e) :=
    hq_eq ▸ rmul_le_r hlo hepos.le
  have hs_hi : w * (2 : ℝ) ^ (-e) < (q : ℝ) + 1 / 2 := by
    have h1 := rmul_lt_r hhi hepos; rwa [add_mul, hq_eq, hhalf_eq] at h1
  have hfl : ⌊w * (2 : ℝ) ^ (-e)⌋ = q :=
    Int.floor_eq_iff.mpr ⟨hs_lo, rlt_trans hs_hi (add_lt_add_right half_lt_one_r _)⟩
  have hne : nearestEvenInt (w * (2 : ℝ) ^ (-e)) = q :=
    hfl ▸ nearestEvenInt_eq_floor_of_frac_lt_half _
      (by rw [hfl]; exact sub_lt_iff_lt_add'.mpr hs_hi)
  unfold roundNearestEven
  rw [hce]
  change (nearestEvenInt (w * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ m
  rw [hne]
  dsimp only [q]
  rw [Int.cast_natCast, nat_cast_pow2_r,
    two_npow_mul_zpow_r (show ((spec.mantissaBits - 1 : Nat) : Int) + e = m by
      dsimp only [e]
      rw [hm_sub, sub_add_eq_add_sub, add_comm (spec.mantissaBits : Int),
        sub_add_cancel, add_sub_cancel_right])]

theorem roundNearestEven_just_below_zpow (spec : Format) (k : Int) (w : ℝ)
    (hk : spec.minExponent + (spec.mantissaBits : Int) ≤ k)
    (hlo : (2 : ℝ) ^ k - (2 : ℝ) ^ (k - spec.mantissaBits) / 2 < w)
    (hhi : w < (2 : ℝ) ^ k) :
    roundNearestEven spec w = (2 : ℝ) ^ k := by
  have hp1 : 1 ≤ spec.mantissaBits := format_mant_pos spec
  have hsub : (2 : ℝ) ^ (k - spec.mantissaBits) / 2 < (2 : ℝ) ^ (k - 1) :=
    rlt_of_le_lt (div_le_div_of_nonneg_right
      (rzpow_le (Int.sub_le_sub_left (Int.ofNat_le.mpr hp1) k)) two_r_nn)
      (half_lt_self (two_zpow_r_pos (k - 1)))
  have hhalf_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Int.sub_add_cancel k 1]
    rw [zpow_add₀ two_r_ne, zpow_one, mul_two]
  have hw_lo : (2 : ℝ) ^ (k - 1) < w :=
    rlt_trans (by rw [hhalf_k, add_sub_assoc]; exact lt_add_of_pos_right _ (sub_pos.mpr hsub)) hlo
  have hw_pos : 0 < w := rlt_trans (two_zpow_r_pos (k - 1)) hw_lo
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hbin : binade w = k - 1 := binade_eq_of_bounds w (k - 1)
    (by rw [abs_of_pos hw_pos]; exact hw_lo.le)
    (by rwa [abs_of_pos hw_pos, Int.sub_add_cancel])
  have hce : cexp spec w = k - spec.mantissaBits := by
    rw [cexp_of_ne spec hw_ne, hbin, Int.sub_add_cancel]
    exact int_max_eq_left (le_sub_iff_add_le.mpr hk)
  let e : Int := k - spec.mantissaBits
  let q : Int := ((2 ^ spec.mantissaBits : Nat) : Int)
  have hepos : (0 : ℝ) < (2 : ℝ) ^ (-e) := two_zpow_r_pos (-e)
  have hq_eq : (2 : ℝ) ^ k * (2 : ℝ) ^ (-e) = (q : ℝ) := by
    rw [two_zpow_mul_r (show k + -e = (spec.mantissaBits : Int) by
        dsimp only [e]; rw [← sub_eq_add_neg, sub_sub_cancel]),
      zpow_natCast, ← nat_cast_pow2_r, ← Int.cast_natCast]
  have hhalf_eq : (2 : ℝ) ^ (k - spec.mantissaBits) / 2 * (2 : ℝ) ^ (-e) = 1 / 2 := by
    rw [div_mul_eq_mul_div, two_zpow_mul_r (add_neg_cancel e), zpow_zero]
  have hs_lo : (q : ℝ) - 1 / 2 < w * (2 : ℝ) ^ (-e) := by
    have h1 := rmul_lt_r hlo hepos; rwa [sub_mul, hq_eq, hhalf_eq] at h1
  have hs_hi : w * (2 : ℝ) ^ (-e) < (q : ℝ) := hq_eq ▸ rmul_lt_r hhi hepos
  have hfl : ⌊w * (2 : ℝ) ^ (-e)⌋ = q - 1 := by
    rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
    exact ⟨(rlt_trans (sub_lt_sub_left half_lt_one_r _) hs_lo).le, by rwa [sub_add_cancel]⟩
  have hne : nearestEvenInt (w * (2 : ℝ) ^ (-e)) = q := by
    have hgt : (1 / 2 : ℝ) < w * (2 : ℝ) ^ (-e) - ((q - 1 : Int) : ℝ) := by
      rw [Int.cast_sub, Int.cast_one, lt_sub_iff_add_lt, ← add_sub_assoc, add_comm (1 / 2 : ℝ) _,
        add_sub_assoc, half_sub_one_r, ← sub_eq_add_neg]
      exact hs_lo
    have hc := nearestEvenInt_eq_ceil_of_frac_gt_half (w * (2 : ℝ) ^ (-e)) (by rwa [hfl])
    rw [hfl, Int.sub_add_cancel] at hc; exact hc
  unfold roundNearestEven
  rw [hce]
  change (nearestEvenInt (w * (2 : ℝ) ^ (-e)) : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ k
  rw [hne]
  dsimp only [q]
  rw [Int.cast_natCast, nat_cast_pow2_r,
    two_npow_mul_zpow_r (show (spec.mantissaBits : Int) + e = k by
      dsimp only [e]; rw [Int.add_comm, Int.sub_add_cancel])]

private theorem cexp_eq_min_of_abs_lt (spec : Format) (x : ℝ)
    (hx : |x| < (2 : ℝ) ^ (spec.minExponent + (spec.mantissaBits : Int))) :
    cexp spec x = spec.minExponent := by
  by_cases hx0 : x = 0
  · rw [hx0, cexp_zero]
  · have hlt : binade x < spec.minExponent + (spec.mantissaBits : Int) :=
      (zpow_lt_zpow_iff_right₀ two_r_one_lt).mp (rlt_of_le_lt (binade_spec x hx0).1 hx)
    rw [cexp_of_ne spec hx0]
    exact int_max_eq_right (sub_le_iff_le_add.mpr (Int.add_one_le_of_lt hlt))

private theorem half_add_eps_bound {r w y u ε : ℝ} (hrw : |r - w| ≤ u / 2)
    (hwy : |w - y| ≤ ε * u) : |r - y| ≤ (1 / 2 + ε) * u := by
  rw [add_mul, one_div_mul_eq_div]
  exact rle_trans rabs_sub_tri (radd_le hrw hwy)

private theorem quarter_lt_one_mul {u : ℝ} (hu : 0 < u) : u / 4 < u :=
  div_lt_self hu one_lt_four_r

private theorem roundNearestEven_perturbed_ulp_nonneg (spec : Format) (w y ε : ℝ)
    (hy : 0 ≤ y) (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hw : |w - y| ≤ ε * ulp spec y) :
    |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec y ∧
      ulp spec y ≤ ulp spec (roundNearestEven spec w) ∧
      |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec (roundNearestEven spec w) := by
  let r : ℝ := roundNearestEven spec w
  let u : ℝ := ulp spec y
  let M : Int := spec.minExponent + (spec.mantissaBits : Int)
  have hu_pos : 0 < u := ulp_pos spec y
  have hεu_lt : ε * u < u / 4 := by
    have h1 := rmul_lt_r hε hu_pos; rwa [one_div_mul_eq_div] at h1
  have hwy := abs_le.mp hw
  have hwy_le : w ≤ y + ε * u := sub_le_iff_le_add'.mp hwy.2
  have hwy_sub : y - w ≤ ε * u := by have h := neg_le.mp hwy.1; rwa [neg_sub] at h
  have hwy_ge : y - ε * u ≤ w := sub_le_comm.mp hwy_sub
  suffices hmain : |r - y| ≤ (1 / 2 + ε) * u ∧ u ≤ ulp spec r from
    ⟨hmain.1, hmain.2, rle_trans hmain.1 (rmul_le_l hmain.2 (add_nonneg half_nonneg_r hε0))⟩
  by_cases hsmall : y < (2 : ℝ) ^ M
  · have hcy : cexp spec y = spec.minExponent :=
      cexp_eq_min_of_abs_lt spec y (by rwa [abs_of_nonneg hy])
    have hu_eq : u = (2 : ℝ) ^ spec.minExponent := by dsimp only [u]; rw [ulp, hcy]
    refine ⟨?_, by rw [hu_eq, ulp]; exact rzpow_le (cexp_ge_minExponent spec r)⟩
    by_cases hcross : (2 : ℝ) ^ M ≤ w
    · have hr_eq : r = (2 : ℝ) ^ M :=
        roundNearestEven_just_above_zpow spec M w (le_refl M) hcross (by
          rw [show M - spec.mantissaBits = spec.minExponent from Int.add_sub_cancel _ _, ← hu_eq]
          exact rlt_of_le_lt hwy_le (radd_lt hsmall (rlt_trans hεu_lt (quarter_lt_one_mul hu_pos))))
      rw [hr_eq, abs_of_nonneg (sub_nonneg.mpr hsmall.le), add_mul, one_div_mul_eq_div]
      exact rle_trans (sub_le_sub_right hcross y)
        (rle_trans hwy.2 (le_add_of_nonneg_left (half_pos hu_pos).le))
    · have hu_lt_M : u < (2 : ℝ) ^ M :=
        hu_eq ▸ rzpow_lt (Int.lt_add_of_pos_right _ (Int.natCast_pos.mpr (format_mant_pos spec)))
      have hw_abs : |w| < (2 : ℝ) ^ M := abs_lt.mpr ⟨rlt_of_lt_le
        (rlt_of_lt_le
          (neg_lt_neg (rlt_trans hεu_lt (rlt_trans (quarter_lt_one_mul hu_pos) hu_lt_M)))
          (le_sub_iff_add_le.mpr (by rwa [neg_add_cancel]))) hwy_ge, lt_of_not_ge hcross⟩
      have hhalf : |r - w| ≤ u / 2 := by
        have h1 := roundNearestEven_half_ulp spec w
        rwa [show ulp spec w = u by rw [ulp, cexp_eq_min_of_abs_lt spec w hw_abs, hu_eq]] at h1
      exact half_add_eps_bound hhalf hw
  · have hy_ge : (2 : ℝ) ^ M ≤ y := le_of_not_gt hsmall
    have hy_pos : 0 < y := rlt_of_lt_le (two_zpow_r_pos M) hy_ge
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    let k : Int := binade y
    have hsy := binade_spec y hy_ne
    rw [abs_of_pos hy_pos] at hsy
    have hk_ge : M ≤ k := by
      have h1 := binade_mono (two_zpow_r_pos M) hy_ge; rwa [binade_zpow] at h1
    have hk_sub : spec.minExponent ≤ k + 1 - spec.mantissaBits :=
      le_sub_iff_add_le.mpr (Int.le_trans hk_ge (le_add_of_nonneg_right zero_le_one))
    have hcy : cexp spec y = k + 1 - spec.mantissaBits := by
      rw [cexp_of_ne spec hy_ne]; exact int_max_eq_left hk_sub
    have hu_eq : u = (2 : ℝ) ^ (k + 1 - spec.mantissaBits) := by dsimp only [u]; rw [ulp, hcy]
    by_cases hlow : w < (2 : ℝ) ^ k
    · have hu_half : (2 : ℝ) ^ (k - spec.mantissaBits) / 2 = u / 4 := by
        rw [hu_eq, add_sub_right_comm, zpow_add₀ two_r_ne, zpow_one, mul_div_assoc,
          two_div_four_r, mul_one_div]
      have hr_eq : r = (2 : ℝ) ^ k :=
        roundNearestEven_just_below_zpow spec k w hk_ge
          (hu_half ▸ rlt_of_lt_le (sub_lt_sub_left hεu_lt _)
            (rle_trans (sub_le_sub_right hsy.1 _) hwy_ge)) hlow
      refine ⟨?_, ?_⟩
      · rw [hr_eq, abs_of_nonpos (sub_nonpos.mpr hsy.1), neg_sub, add_mul, one_div_mul_eq_div]
        exact rle_trans (sub_le_sub_left hlow.le y)
          (rle_trans hwy_sub (le_add_of_nonneg_left (half_pos hu_pos).le))
      · rw [hr_eq, ulp_zpow, hu_eq, Format.targetExponent, int_max_eq_left hk_sub]
    · have hw_ge : (2 : ℝ) ^ k ≤ w := le_of_not_gt hlow
      by_cases hhigh : (2 : ℝ) ^ (k + 1) ≤ w
      · have hr_eq : r = (2 : ℝ) ^ (k + 1) :=
          roundNearestEven_just_above_zpow spec (k + 1) w
            (Int.le_trans hk_ge (le_add_of_nonneg_right zero_le_one))
            hhigh (hu_eq ▸ rlt_of_le_lt hwy_le
              (radd_lt hsy.2 (rlt_trans hεu_lt (quarter_lt_one_mul hu_pos))))
        refine ⟨?_, hr_eq ▸ ulp_mono spec hy hsy.2.le⟩
        rw [hr_eq, abs_of_nonneg (sub_nonneg.mpr hsy.2.le), add_mul, one_div_mul_eq_div]
        exact rle_trans (sub_le_sub_right hhigh y)
          (rle_trans hwy.2 (le_add_of_nonneg_left (half_pos hu_pos).le))
      · have hw_lt : w < (2 : ℝ) ^ (k + 1) := lt_of_not_ge hhigh
        have hw_pos : 0 < w := rlt_of_lt_le (two_zpow_r_pos k) hw_ge
        have hbw : binade w = k := binade_eq_of_bounds w k
          (by rwa [abs_of_pos hw_pos]) (by rwa [abs_of_pos hw_pos])
        have hcw : cexp spec w = cexp spec y := by
          rw [cexp_of_ne spec (ne_of_gt hw_pos), cexp_of_ne spec hy_ne, hbw]
        have hhalf : |r - w| ≤ u / 2 := by
          have h1 := roundNearestEven_half_ulp spec w
          rwa [show ulp spec w = u by dsimp only [u]; rw [ulp, ulp, hcw]] at h1
        have hr_ge : (2 : ℝ) ^ k ≤ r :=
          roundNearestEven_zpow spec k
            (Int.le_trans (le_add_of_nonneg_right (Int.natCast_nonneg _)) hk_ge) ▸
            roundNearestEven_mono spec hw_ge
        refine ⟨half_add_eps_bound hhalf hw, ?_⟩
        have hr_pos : 0 < r := rlt_of_lt_le (two_zpow_r_pos k) hr_ge
        have hbr : k ≤ binade r := by
          have h1 := binade_mono (two_zpow_r_pos k) hr_ge; rwa [binade_zpow] at h1
        have hce_le : cexp spec y ≤ cexp spec r := by
          rw [cexp_of_ne spec hy_ne, cexp_of_ne spec (ne_of_gt hr_pos)]
          exact max_le_max_right _ (Int.sub_le_sub_right (Int.add_le_add_right hbr 1) _)
        exact rzpow_le hce_le

theorem roundNearestEven_perturbed_ulp (spec : Format) (w y ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hw : |w - y| ≤ ε * ulp spec y) :
    |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec y ∧
      ulp spec y ≤ ulp spec (roundNearestEven spec w) ∧
      |roundNearestEven spec w - y| ≤ (1 / 2 + ε) * ulp spec (roundNearestEven spec w) := by
  by_cases hy : 0 ≤ y
  · exact roundNearestEven_perturbed_ulp_nonneg spec w y ε hy hε0 hε hw
  · have hnw : |-w - -y| ≤ ε * ulp spec (-y) := by
      rw [ulp_neg, show -w - -y = -(w - y) by rw [sub_neg_eq_add, neg_sub, sub_eq_neg_add], abs_neg]
      exact hw
    have h := roundNearestEven_perturbed_ulp_nonneg spec (-w) (-y) ε
      (neg_nonneg.mpr (le_of_not_ge hy)) hε0 hε hnw
    rw [roundNearestEven_neg, ulp_neg, ulp_neg,
      show -roundNearestEven spec w - -y = -(roundNearestEven spec w - y) by
        rw [sub_neg_eq_add, neg_sub, sub_eq_neg_add], abs_neg] at h
    exact h

theorem roundAt64_local (x : ℝ) (M : Int) (hx : |x| ≤ (2 : ℝ) ^ M) (hM : -1022 ≤ M) :
    |roundNearestEven Format.binary64 x - x| ≤ (2 : ℝ) ^ (M - 52) / 2 := by
  have hte : Format.binary64.targetExponent (M + 1) = M - 52 := by
    change max (M + 1 - 53) (-1074) = M - 52
    rw [show M + 1 - 53 = M - 52 from Int.add_sub_assoc M 1 53]
    exact int_max_eq_left (Int.sub_le_sub_right hM 52)
  have hulp : ulp Format.binary64 x ≤ (2 : ℝ) ^ (M - 52) :=
    ulp_abs Format.binary64 x ▸
      rle_trans (ulp_mono Format.binary64 (abs_nonneg x) hx) (by rw [ulp_zpow, hte])
  exact rle_trans (roundNearestEven_half_ulp Format.binary64 x)
    (div_le_div_of_nonneg_right hulp two_r_nn)

theorem roundAt64_rel (x : ℝ) (hx : (2 : ℝ) ^ (-1022 : Int) ≤ |x|) :
    |roundNearestEven Format.binary64 x - x| ≤ (2 : ℝ) ^ (-53 : Int) * |x| := by
  have hx_ne : x ≠ 0 := abs_pos.mp (rlt_of_lt_le (two_zpow_r_pos (-1022 : Int)) hx)
  have hb_ge : (-1022 : Int) ≤ binade x := by
    have h1 := binade_mono (two_zpow_r_pos (-1022 : Int)) hx
    rwa [binade_zpow, binade_abs] at h1
  have hce : cexp Format.binary64 x = binade x - 52 := by
    rw [cexp_of_ne Format.binary64 hx_ne]
    change max (binade x + 1 - 53) (-1074) = binade x - 52
    rw [show binade x + 1 - 53 = binade x - 52 from Int.add_sub_assoc (binade x) 1 53]
    exact int_max_eq_left (Int.sub_le_sub_right hb_ge 52)
  have hulp : ulp Format.binary64 x / 2 = (2 : ℝ) ^ (-53 : Int) * (2 : ℝ) ^ binade x := by
    rw [ulp, hce, div_eq_mul_inv, ← zpow_neg_one (2 : ℝ),
      two_zpow_mul_r (show binade x - 52 + -1 = (-53 : Int) + binade x by
        rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm]; rfl),
      zpow_add₀ two_r_ne]
  exact rle_trans (roundNearestEven_half_ulp Format.binary64 x)
    (rle_trans hulp.le (rmul_le_l (binade_spec x hx_ne).1 (two_zpow_r_nonneg (-53 : Int))))

private theorem narrow_unpackSign (y : Binary64) (hfin : y.Finite) :
    unpackSign (spec := Format.binary32) (Conversion.narrow y).bits.toBitVec =
      unpackSign (spec := Format.binary64) y.bits.toBitVec :=
  BitVec.eq_of_toNat_eq (by
    change ((Conversion.narrow y).bits.toNat >>> 31) % 2 = (y.bits.toNat >>> 63) % 2
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Conversion.narrow_sign y hfin])

private theorem narrow_magnitude_roundNearestEven (y : Binary64) (hfin : y.Finite)
    (hnfin : (Conversion.narrow y).Finite) :
    (Conversion.magnitudeUnits32 (Conversion.narrow y) : ℝ) * (2 : ℝ) ^ (-1074 : Int) =
      roundNearestEven Format.binary32
        ((Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int)) := by
  let ew : UInt64 := (y.bits >>> 52) &&& 0x7ff
  have hfields := Conversion.fields64_decomposition y
  have hewidth : ew.toNat < 2047 := Nat.lt_of_not_ge fun hge =>
    Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right (2 ^ 52) hge) (Nat.le_add_right _ _))
      (by change y.magnitude < _ at hfin; rw [hfields] at hfin; exact hfin)
  have hexcept : (ew == 0x7ff) = false :=
    beq_eq_false_iff_ne.mpr fun heq => by rw [heq] at hewidth; contradiction
  have hnormexp : (Conversion.normalExponent y.bits ew).toNat ≤ 1150 :=
    (Conversion.narrow_finite_iff y hfin).mp hnfin
  have hnarrow : Conversion.narrow y =
      if ew ≥ 897 then ⟨Conversion.narrowSign y.bits ||| Conversion.normalMagnitude y.bits ew⟩
      else ⟨Conversion.narrowSign y.bits ||| Conversion.subnormalFraction y.bits ew.toNat⟩ := by
    rw [Conversion.narrow_def]
    exact ite_eq_right (by change (ew == 0x7ff) ≠ true; rw [hexcept]; decide)
  let m64 : ℝ := (Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int)
  by_cases hnormal : ew ≥ 897
  · have hlo : 897 ≤ ew.toNat := hnormal
    have he_ne : ew.toNat ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hlo)
    rw [hnarrow, ite_eq_left hnormal,
      Conversion.normalMagnitude_rounded_units y.bits ew hlo hewidth hnormexp,
      Conversion.roundedNormal_eq, Rounding.wordShift_exact]
    have hsrc : Conversion.magnitudeUnits64 y =
        (Conversion.normalSignificand y.bits).toNat * 2 ^ (ew.toNat - 1) := by
      rw [Conversion.fields64_units]; dsimp only; change (if ew.toNat = 0 then _ else _) = _
      rw [ite_eq_right he_ne, ← Conversion.normalSignificand_value]
    have hm64_eq : m64 =
        ((Conversion.normalSignificand y.bits).toNat : ℝ) *
          (2 : ℝ) ^ ((ew.toNat : Int) - 1075) := by
      dsimp only [m64]
      rw [hsrc, Nat.cast_mul, nat_cast_pow2_r, mul_assoc,
        two_npow_mul_zpow_r (c := (ew.toNat : Int) - 1075) (by
          rw [Int.ofNat_sub (Nat.pos_of_ne_zero he_ne), Int.sub_eq_add_neg, Int.add_assoc]; rfl)]
    have hsb := Conversion.normalSignificand_bounds y.bits
    have hm64_lo : (2 : ℝ) ^ ((ew.toNat : Int) - 1023) ≤ m64 := by
      rw [hm64_eq, ← two_npow_mul_zpow_r (n := 52) (b := (ew.toNat : Int) - 1075)
        (c := (ew.toNat : Int) - 1023) (by
          rw [← Int.add_sub_assoc, Int.add_comm ((52 : Nat) : Int), Int.add_sub_assoc]; rfl),
        ← nat_cast_pow2_r]
      exact rmul_le_r (Nat.cast_le.mpr hsb.1) (two_zpow_r_nonneg _)
    have hm64_hi : m64 < (2 : ℝ) ^ ((ew.toNat : Int) - 1023 + 1) := by
      rw [hm64_eq, ← two_npow_mul_zpow_r (n := 53) (b := (ew.toNat : Int) - 1075)
        (c := (ew.toNat : Int) - 1023 + 1) (by
          rw [← Int.add_sub_assoc, Int.add_comm ((53 : Nat) : Int), Int.add_sub_assoc,
            sub_eq_add_neg (ew.toNat : Int) 1023, Int.add_assoc]; rfl),
        ← nat_cast_pow2_r]
      exact rmul_lt_r (Nat.cast_lt.mpr hsb.2) (two_zpow_r_pos _)
    have hm64_pos : 0 < m64 := rlt_of_lt_le (two_zpow_r_pos _) hm64_lo
    have hbin : binade m64 = (ew.toNat : Int) - 1023 := binade_eq_of_bounds _ _
      (by rwa [abs_of_pos hm64_pos]) (by rwa [abs_of_pos hm64_pos])
    have hce : cexp Format.binary32 m64 = (ew.toNat : Int) - 1046 := by
      rw [cexp_of_ne Format.binary32 (ne_of_gt hm64_pos), hbin]
      change max ((ew.toNat : Int) - 1023 + 1 - 24) (-149) = (ew.toNat : Int) - 1046
      rw [show (ew.toNat : Int) - 1023 + 1 - 24 = (ew.toNat : Int) - 1046 by
        rw [sub_add_eq_add_sub, Int.sub_sub, Int.add_sub_assoc]; rfl]
      exact int_max_eq_left (Int.sub_le_sub_right (Int.ofNat_le.mpr hlo) 1046)
    have harg : m64 * (2 : ℝ) ^ (-cexp Format.binary32 m64) =
        ((Conversion.normalSignificand y.bits).toNat : ℝ) / ((2 ^ 29 : Nat) : ℝ) := by
      rw [hce, hm64_eq, mul_assoc,
        two_zpow_mul_r
          (show (ew.toNat : Int) - 1075 + -((ew.toNat : Int) - 1046) = (-29 : Int) by
            rw [Int.neg_sub, Int.add_comm, sub_add_sub_cancel]; rfl),
        zpow_neg, ← div_eq_mul_inv, zpow_ofNat, nat_cast_pow2_r]
    unfold roundNearestEven
    rw [harg, hce, ← nearestEven_eq_nearestEvenInt _ (2 ^ 29) (Nat.two_pow_pos 29),
      Nat.cast_mul, nat_cast_pow2_r, Int.cast_natCast, mul_assoc,
      two_npow_mul_zpow_r
        (show ((ew.toNat + 28 : Nat) : Int) + -1074 = (ew.toNat : Int) - 1046 by
          rw [Int.natCast_add, Int.add_assoc]; rfl)]
  · have hsub : ew.toNat < 897 := Nat.lt_of_not_ge hnormal
    rw [hnarrow, ite_eq_right hnormal,
      Conversion.subnormalFields_units y.bits _
        (Conversion.subnormalFraction_exact y.bits ew.toNat hsub).2,
      (Conversion.subnormalFraction_exact y.bits ew.toNat hsub).1]
    have hsc_nat_pos : 0 < Conversion.sourceScale64 ew.toNat := by
      unfold Conversion.sourceScale64
      split
      · exact Nat.zero_lt_one
      · exact Nat.two_pow_pos _
    have hm64_lt : m64 < (2 : ℝ) ^ (-126 : Int) := by
      dsimp only [m64]
      rw [Conversion.fields64_scaled_units]
      change (((Conversion.subnormalSignificand y.bits).toNat *
        Conversion.sourceScale64 ew.toNat : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) < _
      rw [Nat.cast_mul, mul_assoc]
      have hss : ((Conversion.subnormalSignificand y.bits).toNat : ℝ) < (2 : ℝ) ^ (53 : Nat) := by
        rw [← nat_cast_pow2_r]; exact Nat.cast_lt.mpr (Conversion.subnormalSignificand_upper y.bits)
      have hsc_le : (Conversion.sourceScale64 ew.toNat : ℝ) * (2 : ℝ) ^ (-1074 : Int) ≤
          (2 : ℝ) ^ (-179 : Int) := by
        unfold Conversion.sourceScale64
        split
        · rw [Nat.cast_one, one_mul]; exact rzpow_le (by decide)
        · rw [nat_cast_pow2_r, two_npow_mul_zpow_r rfl]
          exact rzpow_le (Int.add_le_add_right
            (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.le_sub_one_of_lt hsub) 1)) (-1074))
      have h2 := rmul_le_l hsc_le (pow_nonneg two_r_nn 53)
      rw [two_npow_mul_zpow_r (n := 53) (b := -179) (c := -126) rfl] at h2
      exact rlt_of_lt_le
        (rmul_lt_r hss (mul_pos (Nat.cast_pos.mpr hsc_nat_pos) (two_zpow_r_pos _))) h2
    have hce : cexp Format.binary32 m64 = -149 :=
      cexp_eq_min_of_abs_lt Format.binary32 m64 (by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (two_zpow_r_nonneg _))]
        exact rlt_trans hm64_lt (rzpow_lt (by decide : (-126 : Int) < -125)))
    have hscale : (2 : ℝ) ^ Conversion.subnormalShift ew.toNat *
        (Conversion.sourceScale64 ew.toNat : ℝ) = (2 : ℝ) ^ (925 : Nat) := by
      have h := congrArg (fun n : Nat => (n : ℝ)) (Conversion.subnormalScale_exact ew.toNat hsub)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    have harg : m64 * (2 : ℝ) ^ (-cexp Format.binary32 m64) =
        ((Conversion.subnormalSignificand y.bits).toNat : ℝ) /
          ((2 ^ Conversion.subnormalShift ew.toNat : Nat) : ℝ) := by
      rw [hce]; dsimp only [m64]; rw [Conversion.fields64_scaled_units]
      change (((Conversion.subnormalSignificand y.bits).toNat *
        Conversion.sourceScale64 ew.toNat : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) *
        (2 : ℝ) ^ (-(-149 : Int)) = _
      have hpow : (2 : ℝ) ^ (-1074 : Int) * (2 : ℝ) ^ (-(-149 : Int)) =
          ((2 : ℝ) ^ (925 : Nat))⁻¹ := by
        rw [two_zpow_mul_r (show (-1074 : Int) + -(-149 : Int) = -((925 : Nat) : Int) by decide),
          zpow_neg, zpow_natCast]
      rw [mul_assoc, hpow, Nat.cast_mul, ← hscale, mul_inv, nat_cast_pow2_r,
        mul_assoc, mul_left_comm (Conversion.sourceScale64 ew.toNat : ℝ),
        mul_inv_cancel₀ (Nat.cast_pos.mpr hsc_nat_pos).ne', mul_one, div_eq_mul_inv]
    unfold roundNearestEven
    rw [harg, hce, ← nearestEven_eq_nearestEvenInt _ (2 ^ Conversion.subnormalShift ew.toNat)
        (Nat.two_pow_pos _)]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast]
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 925, ← zpow_add₀ two_r_ne]
    rfl

theorem narrow_roundNearestEven (y : Binary64) (hfin : y.Finite)
    (hnfin : (Conversion.narrow y).Finite) :
    ((numerical32 (Conversion.narrow y) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 (numerical64 y : ℝ) := by
  have h32 := congrArg (fun q : ℚ => (q : ℝ)) (numerical32_units (Conversion.narrow y) hnfin)
  have h64 := congrArg (fun q : ℚ => (q : ℝ)) (numerical64_units y hfin)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at h32 h64
  rw [h32, h64, narrow_unpackSign y hfin]
  have hmag := narrow_magnitude_roundNearestEven y hfin hnfin
  cases Sign.ofBitVec (unpackSign (spec := Format.binary64) y.bits.toBitVec) with
  | positive => rw [signCoefficient, Rat.cast_one, one_mul, one_mul]; exact hmag
  | negative =>
    rw [signCoefficient, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, neg_mul,
      neg_mul, one_mul, neg_mul, roundNearestEven_neg, ← hmag]

private theorem roundedNormal_carry_iff (bits : UInt64) :
    (Conversion.roundedNormal bits == ((1 : UInt64) <<< 24)) = true ↔
      2 ^ 53 - 2 ^ 28 ≤ (Conversion.normalSignificand bits).toNat := by
  have hsb := Conversion.normalSignificand_bounds bits
  have hbeq : (Conversion.roundedNormal bits == ((1 : UInt64) <<< 24)) = true ↔
      (Conversion.roundedNormal bits).toNat = 2 ^ 24 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj]; rfl
  rw [hbeq, Conversion.roundedNormal_eq, Rounding.wordShift_exact]
  unfold Rounding.nearestEven; dsimp only
  let n : Nat := (Conversion.normalSignificand bits).toNat
  have hq_le : n / 2 ^ 29 ≤ 2 ^ 24 - 1 :=
    Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul hsb.2)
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
  have hewidth : e < 2047 := Nat.lt_of_not_ge fun hge =>
    Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right (2 ^ 52) hge) (Nat.le_add_right _ _))
      (by change y.magnitude < _ at hfin; rw [hfields] at hfin; exact hfin)
  have habs_units : |(numerical64 y : ℝ)| =
      (Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int) := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) (numerical64_units y hfin)
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hr
    rw [hr]
    have hnn : (0 : ℝ) ≤ (Conversion.magnitudeUnits64 y : ℝ) * (2 : ℝ) ^ (-1074 : Int) :=
      mul_nonneg (Nat.cast_nonneg _) (two_zpow_r_nonneg _)
    cases Sign.ofBitVec (unpackSign (spec := Format.binary64) y.bits.toBitVec) with
    | positive => rw [signCoefficient, Rat.cast_one, one_mul]; exact abs_of_nonneg hnn
    | negative =>
      rw [signCoefficient, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, neg_mul, abs_neg]
      exact abs_of_nonneg hnn
  refine ⟨hewidth, ?_, ?_, ?_⟩
  · intro he_lt
    rw [habs_units, Conversion.fields64_units]; dsimp only
    change ((if e = 0 then _ else _ : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) < _
    by_cases he0 : e = 0
    · rw [ite_eq_left he0]
      have hf : ((y.bits &&& 0xfffffffffffff : UInt64).toNat : ℝ) < (2 : ℝ) ^ (52 : Nat) := by
        rw [← nat_cast_pow2_r]; exact Nat.cast_lt.mpr (Conversion.fraction64_bound y.bits)
      have h1 := rmul_lt_r hf (two_zpow_r_pos (-1074 : Int))
      rw [two_npow_mul_zpow_r (n := 52) (b := -1074) (c := -1022) rfl] at h1
      exact rlt_trans h1 (rzpow_lt (by decide))
    · rw [ite_eq_right he0]
      have hf : ((2 ^ 52 + ((y.bits &&& 0xfffffffffffff : UInt64).toNat) : Nat) : ℝ) <
          (2 : ℝ) ^ (53 : Nat) := by
        rw [← nat_cast_pow2_r]
        exact Nat.cast_lt.mpr (Nat.add_lt_of_lt_sub' (Conversion.fraction64_bound y.bits))
      rw [Nat.cast_mul, nat_cast_pow2_r, mul_assoc, two_npow_mul_zpow_r rfl]
      have hle : ((e - 1 : Nat) : Int) + -1074 ≤ 74 := Int.add_le_add_right
        (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.le_sub_one_of_lt he_lt) 1)) (-1074)
      have h2 := rmul_le_l (rzpow_le hle) (pow_nonneg two_r_nn 53)
      rw [two_npow_mul_zpow_r (n := 53) (b := 74) (c := 127) rfl] at h2
      exact rlt_of_lt_le (rmul_lt_r hf (two_zpow_r_pos _)) h2
  · intro he_eq
    rw [habs_units, Conversion.fields64_units]; dsimp only
    change ((if e = 0 then _ else _ : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int) = _
    have hene : ¬ e = 0 := by change e = 1150 at he_eq; rw [he_eq]; decide
    rw [ite_eq_right hene, ← Conversion.normalSignificand_value,
      Nat.cast_mul, nat_cast_pow2_r, mul_assoc,
      two_npow_mul_zpow_r (c := (75 : Int)) (by rw [he_eq]; rfl)]
  · intro he_ge
    rw [habs_units, Conversion.fields64_units]; dsimp only
    change _ ≤ ((if e = 0 then _ else _ : Nat) : ℝ) * (2 : ℝ) ^ (-1074 : Int)
    rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) he_ge)), Nat.cast_mul,
      nat_cast_pow2_r, mul_assoc, two_npow_mul_zpow_r rfl,
      ← two_npow_mul_zpow_r (n := 52) (b := 76) (c := 128) rfl]
    exact mul_le_mul
      (by rw [← nat_cast_pow2_r]; exact Nat.cast_le.mpr (Nat.le_add_right _ _))
      (rzpow_le (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right he_ge 1)) (-1074)))
      (two_zpow_r_nonneg _) (Nat.cast_nonneg _)

private theorem overflow_threshold_eq :
    (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) =
      (((2 ^ 53 - 2 ^ 28 : Nat) : ℝ)) * (2 : ℝ) ^ (75 : Int) := by
  rw [← two_zpow_mul_r (a := 52) (b := 75) (c := 127) rfl, ← mul_assoc]
  congr 1
  have h53 : (2 : ℝ) * (2 : ℝ) ^ (52 : Int) = (2 : ℝ) ^ (53 : Nat) := by
    rw [← zpow_natCast (2 : ℝ) 53, ← zpow_one_add₀ two_r_ne]; rfl
  rw [sub_mul, h53, two_zpow_mul_r (a := -24) (b := 52) (c := 28) rfl, zpow_ofNat,
    ← nat_cast_pow2_r, ← nat_cast_pow2_r, ← Nat.cast_sub (Nat.le_of_ble_eq_true rfl)]

theorem narrow_finite_of_abs_lt (y : Binary64) (hfin : y.Finite)
    (hlt : |(numerical64 y : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int)) :
    (Conversion.narrow y).Finite := by
  let ew : UInt64 := (y.bits >>> 52) &&& 0x7ff
  have hinfo := binary64_abs_from_exp y hfin
  have hnot1151 : ¬ 1151 ≤ ew.toNat := fun hge =>
    not_lt.mpr (hinfo.2.2.2 hge) (rlt_trans hlt (by
      rw [← two_zpow_mul_r (a := 1) (b := 127) (c := 128) rfl, zpow_one]
      exact rmul_lt_r (sub_lt_self 2 (two_zpow_r_pos (-24 : Int))) (two_zpow_r_pos 127)))
  apply (Conversion.narrow_finite_iff y hfin).mpr
  rw [Conversion.normalExponent_exact y.bits ew (Nat.lt_trans hinfo.1 (by decide))]
  by_cases he1150 : ew.toNat = 1150
  · rw [hinfo.2.2.1 he1150, overflow_threshold_eq] at hlt
    have hm_lt : (Conversion.normalSignificand y.bits).toNat < 2 ^ 53 - 2 ^ 28 :=
      Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt (two_zpow_r_nonneg (75 : Int)))
    have hncarry : ¬ (Conversion.roundedNormal y.bits == ((1 : UInt64) <<< 24)) = true :=
      fun hc => Nat.not_le_of_gt hm_lt ((roundedNormal_carry_iff y.bits).mp hc)
    rw [ite_eq_right hncarry, he1150]
  · have hle : ew.toNat + 1 ≤ 1150 :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot1151)) he1150
    split
    · exact hle
    · exact Nat.le_of_succ_le hle

theorem narrow_overflow_pos (y : Binary64) (hfin : y.Finite)
    (hge : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤ (numerical64 y : ℝ)) :
    Conversion.narrow y = ⟨0x7f800000⟩ := by
  let ew : UInt64 := (y.bits >>> 52) &&& 0x7ff
  have hinfo := binary64_abs_from_exp y hfin
  have hone_lt : (1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int) := lt_sub_iff_add_lt.mpr (by
    have h := add_lt_add_right
      (zpow_zero (2 : ℝ) ▸ rzpow_lt (by decide : (-24 : Int) < 0)) (1 : ℝ)
    rwa [one_add_one_eq_two] at h)
  have hy_pos : (0 : ℝ) < (numerical64 y : ℝ) :=
    rlt_of_lt_le (mul_pos (rlt_trans zero_lt_one hone_lt) (two_zpow_r_pos _)) hge
  have habs_ge : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤ |(numerical64 y : ℝ)| := by
    rwa [abs_of_pos hy_pos]
  have hnot_lt1150 : ¬ ew.toNat < 1150 := fun hlt =>
    not_lt.mpr habs_ge (rlt_trans (hinfo.2.1 hlt) (by
      have hm := rmul_lt_r hone_lt (two_zpow_r_pos 127); rwa [one_mul] at hm))
  have hgt1150 : 1150 < (Conversion.normalExponent y.bits ew).toNat := by
    rw [Conversion.normalExponent_exact y.bits ew (Nat.lt_trans hinfo.1 (by decide))]
    by_cases he1150 : ew.toNat = 1150
    · rw [hinfo.2.2.1 he1150, overflow_threshold_eq] at habs_ge
      have hcarry := (roundedNormal_carry_iff y.bits).mpr
        (Nat.cast_le.mp (le_of_mul_le_mul_right habs_ge (two_zpow_r_pos (75 : Int))))
      rw [ite_eq_left hcarry, he1150]; decide
    · have hgt : 1150 < ew.toNat :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnot_lt1150) (Ne.symm he1150)
      split
      · exact Nat.lt_succ_of_lt hgt
      · exact hgt
  have hsign0 : y.bits.toNat / 2 ^ 63 = 0 := by
    have hbits_lt := y.bits.toNat_lt
    by_contra hne
    have hdiv1 : y.bits.toNat / 2 ^ 63 = 1 :=
      Nat.le_antisymm (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul hbits_lt))
        (Nat.pos_of_ne_zero hne)
    have hu_sign : unpackSign (spec := Format.binary64) y.bits.toBitVec = 1#1 :=
      BitVec.eq_of_toNat_eq (by
        change (y.bits.toNat >>> 63) % 2 = 1; rw [Nat.shiftRight_eq_div_pow, hdiv1])
    have hnonpos : numerical64 y ≤ 0 := by
      rw [numerical64_units y hfin, hu_sign, show Sign.ofBitVec 1#1 = .negative from rfl,
        signCoefficient, neg_mul, one_mul, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (zpow_pos (zero_lt_two (α := ℚ)) _).le)
    exact not_lt.mpr (Rat.cast_zero (α := ℝ) ▸ Rat.cast_le.mpr hnonpos) hy_pos
  have hnsign : Conversion.narrowSign y.bits = 0 :=
    UInt32.toNat.inj (by rw [Conversion.narrowSign_exact, hsign0]; rfl)
  have hexcept : (ew == 0x7ff) = false :=
    beq_eq_false_iff_ne.mpr fun heq => by
      have h1 : ew.toNat < 2047 := hinfo.1
      rw [heq] at h1; exact Nat.lt_irrefl _ h1
  have hge897 : ew ≥ 897 := Nat.le_trans (by decide) (Nat.le_of_not_lt hnot_lt1150)
  have hmag : Conversion.normalMagnitude y.bits ew = 0x7f800000 :=
    Conversion.normalMagnitude_components y.bits ew ▸
      ite_eq_left (show Conversion.normalExponent y.bits ew > 1150 from hgt1150)
  rw [Conversion.narrow_def, ite_eq_right (by change (ew == 0x7ff) ≠ true; rw [hexcept]; decide),
    ite_eq_left (show ew ≥ 897 from hge897), hnsign, hmag]
  rfl

theorem ln2Hi_value : numerical64 Portable.ln2Hi = 2977044471 / 4294967296 :=
  q_dyadic_eq (m := 6243314766446592) (k := 53) (by decide) rfl

theorem ln2Lo_value :
    numerical64 Portable.ln2Lo = 7382048951581815 / 38685626227668133590597632 :=
  q_dyadic_eq (m := 7382048951581815) (k := 85) (by decide) rfl

theorem log2e_value : numerical64 Portable.log2e = 3248660424278399 / 2251799813685248 :=
  q_dyadic_eq (m := 6497320848556798) (k := 52) (by decide) rfl

private def machinScale : Nat := 79228162514264337593543950336

private theorem machinScale_eq : (machinScale : ℝ) = (2 : ℝ) ^ (96 : Nat) := by
  rw [← nat_cast_pow2_r]; exact congrArg Nat.cast (rfl : machinScale = 2 ^ 96)

private theorem machinScale_pos : (0 : ℝ) < (machinScale : ℝ) :=
  machinScale_eq ▸ pow_pos two_r_pos 96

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
  have hden_pos : (0 : ℝ) < (d : ℝ) * (p : ℝ) ^ d :=
    mul_pos (Nat.cast_pos.mpr hd) (pow_pos (Nat.cast_pos.mpr hp) d)
  rw [show (w : ℝ) * ((1 / (p : ℝ)) ^ d / (d : ℝ)) = (w : ℝ) / ((d : ℝ) * (p : ℝ) ^ d) by
    rw [one_div_pow, div_div, mul_comm ((p : ℝ) ^ d) (d : ℝ), mul_one_div]]
  have hlo_r : (a : ℝ) * ((d : ℝ) * (p : ℝ) ^ d) ≤ (w : ℝ) * (machinScale : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hlo
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h
  have hhi_r : (w : ℝ) * (machinScale : ℝ) ≤ ((a + 1 : Nat) : ℝ) * ((d : ℝ) * (p : ℝ) ^ d) := by
    have h := Nat.cast_le (α := ℝ).mpr hhi
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h
  exact ⟨(div_le_div_iff₀ machinScale_pos hden_pos).mpr hlo_r,
    (div_le_div_iff₀ hden_pos machinScale_pos).mpr hhi_r⟩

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
    rw [List.sum_nil, List.length_nil, Nat.add_zero, Nat.cast_zero, zero_div,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    exact ⟨le_refl _, le_refl _⟩
  | cons a rest ih =>
    unfold checkMachinList at hcheck
    dsimp only at hcheck
    rw [Bool.and_eq_true, Bool.and_eq_true] at hcheck
    have hhead := machin_term_bracket w p (2 * i + 1) a hp (Nat.succ_pos _)
      (Nat.le_of_ble_eq_true hcheck.1.1) (Nat.le_of_ble_eq_true hcheck.1.2)
    have htail := ih (i + 1) hcheck.2
    have hsum :
        ∑ j ∈ Finset.range (rest.length + 1),
          (1 / (p : ℝ)) ^ (2 * (i + j) + 1) / ((2 * (i + j) + 1 : Nat) : ℝ) =
        (1 / (p : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : Nat) : ℝ) +
          ∑ j ∈ Finset.range rest.length,
            (1 / (p : ℝ)) ^ (2 * (i + 1 + j) + 1) / ((2 * (i + 1 + j) + 1 : Nat) : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [show i + (j + 1) = i + 1 + j by rw [← Nat.add_assoc, Nat.add_right_comm]]
    rw [List.length_cons, List.sum_cons, hsum, mul_add]
    have hlo_c : ((a + rest.sum : Nat) : ℝ) / (machinScale : ℝ) =
        (a : ℝ) / (machinScale : ℝ) + (rest.sum : ℝ) / (machinScale : ℝ) := by
      rw [Nat.cast_add, add_div]
    have hhi_c : ((a + rest.sum + (rest.length + 1) : Nat) : ℝ) / (machinScale : ℝ) =
        ((a + 1 : Nat) : ℝ) / (machinScale : ℝ) +
          ((rest.sum + rest.length : Nat) : ℝ) / (machinScale : ℝ) := by
      rw [show a + rest.sum + (rest.length + 1) = (a + 1) + (rest.sum + rest.length) by
          rw [Nat.add_assoc a 1, Nat.add_left_comm 1, ← Nat.add_assoc a, ← Nat.add_assoc,
            Nat.add_assoc (a + rest.sum), Nat.add_comm rest.length 1],
        Nat.cast_add, add_div]
    rw [hlo_c, hhi_c]
    exact ⟨radd_le hhead.1 htail.1, radd_le hhead.2 htail.2⟩

private theorem machin_series_bracket (w p r : Nat) (as : List Nat) (hp : 2 ≤ p)
    (hne : 0 < as.length)
    (hcheck : checkMachinList w p 0 as = true)
    (hrem : w * machinScale ≤ r * (p ^ (2 * as.length - 1) * (p ^ 2 - 1))) :
    (as.sum : ℝ) / (machinScale : ℝ) ≤
      (w : ℝ) * (1 / 2 * Real.log ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)))) ∧
    (w : ℝ) * (1 / 2 * Real.log ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)))) ≤
      ((as.sum + as.length + r : Nat) : ℝ) / (machinScale : ℝ) := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  have hp_r : (1 : ℝ) < (p : ℝ) := Nat.cast_one (R := ℝ) ▸ Nat.cast_lt.mpr hp
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := rlt_trans zero_lt_one hp_r
  have hx0 : (0 : ℝ) ≤ 1 / (p : ℝ) := div_nonneg zero_le_one hp_pos_r.le
  have hx1 : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos_r).mpr hp_r
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hsb := machin_sum_bracket w p 0 as hp_pos hcheck
  have hsum_eq :
      ∑ j ∈ Finset.range as.length,
        (1 / (p : ℝ)) ^ (2 * (0 + j) + 1) / ((2 * (0 + j) + 1 : Nat) : ℝ) =
      ∑ j ∈ Finset.range as.length,
        (1 / (p : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) :=
    Finset.sum_congr rfl fun j _ => by
      rw [Nat.zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hsum_eq] at hsb
  have hrem_eq :
      (1 / (p : ℝ)) ^ (2 * as.length + 1) / (1 - (1 / (p : ℝ)) ^ 2) =
        1 / ((p : ℝ) ^ (2 * as.length - 1) * ((p : ℝ) ^ 2 - 1)) := by
    have hsplit : 2 * as.length + 1 = (2 * as.length - 1) + 2 := by
      have : 1 ≤ 2 * as.length := Nat.le_trans hne (Nat.le_mul_of_pos_left _ (by decide))
      rw [← Nat.sub_add_comm this]; rfl
    rw [hsplit, pow_add, one_div_pow, one_div_pow, one_div_mul_one_div, div_div, mul_assoc,
      mul_sub, mul_one, mul_one_div_cancel (pow_ne_zero 2 hp_pos_r.ne')]
  have hrem_bound :
      (w : ℝ) * ((1 / (p : ℝ)) ^ (2 * as.length + 1) / (1 - (1 / (p : ℝ)) ^ 2)) ≤
        (r : ℝ) / (machinScale : ℝ) := by
    rw [hrem_eq, mul_one_div]
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ (2 * as.length - 1) * ((p : ℝ) ^ 2 - 1) :=
      mul_pos (pow_pos hp_pos_r _) (sub_pos.mpr (one_lt_pow₀ hp_r (by decide)))
    apply (div_le_div_iff₀ hden_pos machinScale_pos).mpr
    have hnat : ((w * machinScale : Nat) : ℝ) ≤
        ((r * (p ^ (2 * as.length - 1) * (p ^ 2 - 1)) : Nat) : ℝ) := Nat.cast_le.mpr hrem
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Nat.one_le_pow 2 p hp_pos), Nat.cast_pow, Nat.cast_one] at hnat
  refine ⟨rle_trans hsb.1 (rmul_le_l (Real.sum_range_le_log_div hx0 hx1 as.length) hw0), ?_⟩
  have hhi_mul := rmul_le_l (Real.log_div_le_sum_range_add hx0 hx1 as.length) hw0
  rw [mul_add] at hhi_mul
  rw [show ((as.sum + as.length + r : Nat) : ℝ) / (machinScale : ℝ) =
      ((as.sum + as.length : Nat) : ℝ) / (machinScale : ℝ) + (r : ℝ) / (machinScale : ℝ) by
    rw [Nat.cast_add, add_div]]
  exact rle_trans hhi_mul (radd_le hsb.2 hrem_bound)

private def machinList31 : List Nat :=
  [35780460490312926655148880796, 12410843042078711985830343, 7748705333243732769509,
    5759406372263812077, 4661330166013028, 3968590624739, 3494316567, 3151308, 2893]

private def machinList49 : List Nat :=
  [16169012758013130121131418435, 2244760899349316968087105, 560956492965260383528,
    166881803107413691, 54059541013091, 18421713267, 6492129, 2343]

private def machinList161 : List Nat :=
  [2952602329724136804728345975, 37969244109976940250869, 878883780177700094,
    24218746525919, 726700468, 22937]

private theorem pebNorm :
    ((2 : ℝ) = ((16 / 15 : ℝ) ^ 7) * ((25 / 24 : ℝ) ^ 5) * ((81 / 80 : ℝ) ^ 3)) ∧
    ((1 + 1 / (31 : ℝ)) / (1 - 1 / (31 : ℝ)) = 16 / 15) ∧
    ((1 + 1 / (49 : ℝ)) / (1 - 1 / (49 : ℝ)) = 25 / 24) ∧
    ((1 + 1 / (161 : ℝ)) / (1 - 1 / (161 : ℝ)) = 81 / 80) ∧
    ((16 / 15 : ℝ) ^ 7 ≠ 0) ∧
    ((25 / 24 : ℝ) ^ 5 ≠ 0) ∧
    ((81 / 80 : ℝ) ^ 3 ≠ 0) ∧
    ((2977044471 : ℚ) / 4294967296 + 7382048951581815 / 38685626227668133590597632 =
      (54916777467707473351141472256 : ℚ) / (79228162514264337593543950336 : ℚ)) ∧
    ((2048 : ℝ) = (2 : ℝ) ^ (11 : Int)) ∧
    ((-2048 : ℝ) ≤ (54916777467707473351141472256 : ℝ) - 54916777467707473351141471211) ∧
    ((54916777467707473351141472256 : ℝ) - 54916777467707473351141471111 ≤ 2048) ∧
    ((0 : ℚ) < 3248660424278399 / 2251799813685248) ∧
    ((3248660424278399 : ℚ) / 2251799813685248 ≤ 2) ∧
    (|1 - (3248660424278399 : ℚ) / 2251799813685248 *
      (2977044471 / 4294967296 + 7382048951581815 / 38685626227668133590597632)| ≤
      (2 : ℚ) ^ (-55 : Int) - (2 : ℚ) ^ (-84 : Int)) := by
  norm_num

theorem ln2_constants_error :
    |(numerical64 Portable.ln2Hi : ℝ) + (numerical64 Portable.ln2Lo : ℝ) - Real.log 2| ≤
      (2 : ℝ) ^ (-85 : Int) := by
  have hlog2 : Real.log 2 =
      14 * (1 / 2 * Real.log ((1 + 1 / (31 : ℝ)) / (1 - 1 / (31 : ℝ)))) +
      10 * (1 / 2 * Real.log ((1 + 1 / (49 : ℝ)) / (1 - 1 / (49 : ℝ)))) +
      6 * (1 / 2 * Real.log ((1 + 1 / (161 : ℝ)) / (1 - 1 / (161 : ℝ)))) := by
    rw [pebNorm.2.1, pebNorm.2.2.1, pebNorm.2.2.2.1]
    conv_lhs => rw [pebNorm.1]
    rw [Real.log_mul (mul_ne_zero pebNorm.2.2.2.2.1 pebNorm.2.2.2.2.2.1) pebNorm.2.2.2.2.2.2.1,
      Real.log_mul pebNorm.2.2.2.2.1 pebNorm.2.2.2.2.2.1,
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hmul : ∀ (n m : Nat) (_ : n = 2 * m) (x : ℝ),
        (n : ℝ) * (1 / 2 * x) = (m : ℝ) * x := fun n m h x => by
      rw [h, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_assoc (2 : ℝ), mul_comm (m : ℝ),
        ← mul_assoc (2 : ℝ), mul_one_div_cancel two_r_ne, one_mul]
    rw [show (14 : ℝ) = ((14 : Nat) : ℝ) from (Nat.cast_ofNat (n := 14)).symm,
      show (10 : ℝ) = ((10 : Nat) : ℝ) from (Nat.cast_ofNat (n := 10)).symm,
      show (6 : ℝ) = ((6 : Nat) : ℝ) from (Nat.cast_ofNat (n := 6)).symm,
      hmul 14 7 rfl, hmul 10 5 rfl, hmul 6 3 rfl]
  have hb31 := machin_series_bracket 14 31 52 machinList31 (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
  have hb49 := machin_series_bracket 10 49 15 machinList49 (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
  have hb161 := machin_series_bracket 6 161 10 machinList161 (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
  have hlo : (54916777467707473351141471111 : ℝ) / (machinScale : ℝ) ≤ Real.log 2 := by
    rw [hlog2]
    have hsum : ((machinList31.sum + machinList49.sum + machinList161.sum : Nat) : ℝ) =
        (54916777467707473351141471111 : ℝ) := congrArg Nat.cast rfl
    conv_lhs => rw [← hsum, Nat.cast_add, Nat.cast_add, add_div, add_div]
    exact radd_le (radd_le hb31.1 hb49.1) hb161.1
  have hhi : Real.log 2 ≤ (54916777467707473351141471211 : ℝ) / (machinScale : ℝ) := by
    rw [hlog2]
    have hsum : (((machinList31.sum + machinList31.length + 52) +
        (machinList49.sum + machinList49.length + 15) +
        (machinList161.sum + machinList161.length + 10) : Nat) : ℝ) =
        (54916777467707473351141471211 : ℝ) := congrArg Nat.cast rfl
    conv_rhs => rw [← hsum, Nat.cast_add, Nat.cast_add, add_div, add_div]
    exact radd_le (radd_le hb31.2 hb49.2) hb161.2
  have hconst : (numerical64 Portable.ln2Hi : ℝ) + (numerical64 Portable.ln2Lo : ℝ) =
      (54916777467707473351141472256 : ℝ) / (machinScale : ℝ) := by
    have hq : numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo =
        (54916777467707473351141472256 : ℚ) / (machinScale : ℚ) := by
      rw [ln2Hi_value, ln2Lo_value]; exact pebNorm.2.2.2.2.2.2.2.1
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
    rwa [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] at hr
  have hbound : (2 : ℝ) ^ (-85 : Int) = (2048 : ℝ) / (machinScale : ℝ) := by
    rw [machinScale_eq, div_eq_mul_inv, ← zpow_natCast (2 : ℝ) 96, ← zpow_neg,
      pebNorm.2.2.2.2.2.2.2.2.1,
      two_zpow_mul_r (show (11 : Int) + -((96 : Nat) : Int) = -85 by decide)]
  rw [hconst, hbound, abs_le]
  constructor
  · have h2 := div_le_div_of_nonneg_right pebNorm.2.2.2.2.2.2.2.2.2.1 machinScale_pos.le
    rw [neg_div, sub_div] at h2
    exact rle_trans h2 (sub_le_sub_left hhi _)
  · have h2 := div_le_div_of_nonneg_right pebNorm.2.2.2.2.2.2.2.2.2.2.1 machinScale_pos.le
    rw [sub_div] at h2
    exact rle_trans (sub_le_sub_left hlo _) h2

theorem log2e_constant_error :
    |1 - (numerical64 Portable.log2e : ℝ) * Real.log 2| ≤ (2 : ℝ) ^ (-55 : Int) := by
  let s : ℝ := (numerical64 Portable.ln2Hi : ℝ) + (numerical64 Portable.ln2Lo : ℝ)
  let l : ℝ := (numerical64 Portable.log2e : ℝ)
  have hl_pos : 0 < l := by
    dsimp only [l]; rw [log2e_value, ← Rat.cast_zero (α := ℝ)]
    exact Rat.cast_lt.mpr pebNorm.2.2.2.2.2.2.2.2.2.2.2.1
  have hl_ub : l ≤ 2 := by
    dsimp only [l]; rw [log2e_value, ← Rat.cast_ofNat (α := ℝ) 2]
    exact Rat.cast_le.mpr pebNorm.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrat : |1 - l * s| ≤ (2 : ℝ) ^ (-55 : Int) - (2 : ℝ) ^ (-84 : Int) := by
    have hq : |1 - numerical64 Portable.log2e *
        (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo)| ≤
        (2 : ℚ) ^ (-55 : Int) - (2 : ℚ) ^ (-84 : Int) := by
      rw [log2e_value, ln2Hi_value, ln2Lo_value]; exact pebNorm.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hr := Rat.cast_le (K := ℝ).mpr hq
    rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_add,
      Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow, Rat.cast_ofNat] at hr
  have hsplit : 1 - l * Real.log 2 = (1 - l * s) + l * (s - Real.log 2) := by
    rw [mul_sub, add_sub_assoc', sub_add_cancel]
  have htri := rabs_tri (1 - l * s) (l * (s - Real.log 2))
  rw [← hsplit, abs_mul, abs_of_pos hl_pos] at htri
  have hmul : l * |s - Real.log 2| ≤ (2 : ℝ) ^ (-84 : Int) := by
    have h1 := mul_le_mul hl_ub ln2_constants_error (abs_nonneg _) two_r_nn
    rwa [show (2 : ℝ) * (2 : ℝ) ^ (-85 : Int) = (2 : ℝ) ^ (-84 : Int) by
      rw [← zpow_one_add₀ two_r_ne]; rfl] at h1
  have hsum := radd_le hrat hmul
  rw [sub_add_cancel] at hsum
  exact rle_trans htri hsum

theorem ln2Hi_mul_exact (k : Int) (hk : k.natAbs ≤ 2097151) :
    ((Conversion.ofInt k).mul Portable.ln2Hi).Finite ∧
      numerical64 ((Conversion.ofInt k).mul Portable.ln2Hi) =
        (k : ℚ) * numerical64 Portable.ln2Hi := by
  have hk53 : k.natAbs < 2 ^ 53 := Nat.lt_of_le_of_lt hk (by decide)
  have hkFin : (Conversion.ofInt k).Finite := ofInt_finite k hk53
  have hkVal : numerical64 (Conversion.ofInt k) = (k : ℚ) := numerical64_ofInt k hk53
  have hHiFin : Portable.ln2Hi.Finite := reduction_constants.2.1
  have hbound : |numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi| ≤
      (2 : ℚ) ^ (21 : Int) := by
    rw [hkVal, ln2Hi_value, abs_mul]
    have h1 : |(k : ℚ)| ≤ 2097151 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact Nat.cast_le.mpr hk
    have h2 : |(2977044471 / 4294967296 : ℚ)| ≤ 1 := by
      have hpos : (0 : ℚ) < (4294967296 : ℚ) := by
        have h := Nat.cast_pos (α := ℚ).mpr (by decide : 0 < 4294967296)
        rwa [Nat.cast_ofNat] at h
      have hnn : (0 : ℚ) ≤ (2977044471 : ℚ) := by
        have h := Nat.cast_nonneg (α := ℚ) 2977044471
        rwa [Nat.cast_ofNat] at h
      rw [abs_of_nonneg (div_nonneg hnn hpos.le), div_le_one hpos]
      have h := Nat.cast_le (α := ℚ).mpr (by decide : 2977044471 ≤ 4294967296)
      rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact le_trans (mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)) (by
      rw [mul_one, zpow_ofNat, ← nat_cast_pow2_q]; exact Nat.cast_le.mpr (by decide))
  have hloc := model_mul_dyadic_local Format.binary64
    (decoded64 (Conversion.ofInt k)) (decoded64 Portable.ln2Hi)
    (canonical64 (Conversion.ofInt k) hkFin).2.1 (canonical64 Portable.ln2Hi hHiFin).2.1 21 hbound
  have herr : |unpackedValue (UnpackedFloat.mul Format.binary64
      (decoded64 (Conversion.ofInt k)) (decoded64 Portable.ln2Hi)) -
      numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi| ≤ 1 := by
    refine le_trans hloc.2 ?_
    change (2 : ℚ) ^ (-31 : Int) / 2 ≤ 1
    exact le_trans (div_le_self (zpow_pos (zero_lt_two (α := ℚ)) _).le one_le_two)
      (zpow_le_one_of_nonpos₀ one_le_two (by decide))
  have hfits : ModelFits Format.binary64
      (UnpackedFloat.mul Format.binary64 (decoded64 (Conversion.ofInt k))
        (decoded64 Portable.ln2Hi)) :=
    model_fits_of_value_bound Format.binary64 _ (model_normalized_finite _ _ hloc.1) 22 (by decide)
      (by
        have htri := abs_add_le
          (unpackedValue (UnpackedFloat.mul Format.binary64
              (decoded64 (Conversion.ofInt k)) (decoded64 Portable.ln2Hi)) -
            numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi)
          (numerical64 (Conversion.ofInt k) * numerical64 Portable.ln2Hi)
        rw [sub_add_cancel] at htri
        refine le_trans htri (le_trans (add_le_add herr hbound) ?_)
        rw [zpow_ofNat, zpow_ofNat, ← nat_cast_pow2_q, ← nat_cast_pow2_q,
          ← Nat.cast_one (R := ℚ), ← Nat.cast_add]
        exact Nat.cast_le.mpr (by decide))
  have hmulFin : ((Conversion.ofInt k).mul Portable.ln2Hi).Finite :=
    (model_decoded64_finite _).mp (by
      rw [model_mul64_decoded (Conversion.ofInt k) Portable.ln2Hi hkFin hHiFin hloc.1 hfits]
      exact model_normalized_finite _ _ hloc.1)
  refine ⟨hmulFin, ?_⟩
  have hround := binary64_mul_roundNearestEven (Conversion.ofInt k) Portable.ln2Hi
    hkFin hHiFin hmulFin
  rw [hkVal, ln2Hi_value] at hround
  have hdyad : ((k : ℚ) : ℝ) * ((2977044471 / 4294967296 : ℚ) : ℝ) =
      (((k * 2977044471 : Int) : ℝ)) * (2 : ℝ) ^ (-32 : Int) := by
    rw [Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Int.cast_mul,
      Int.cast_ofNat, mul_div_assoc', div_eq_mul_inv,
      show (4294967296 : ℝ)⁻¹ = (2 : ℝ) ^ (-32 : Int) by
        rw [zpow_neg, zpow_ofNat, ← nat_cast_pow2_r]
        exact congrArg (fun n : Nat => ((n : ℝ))⁻¹) (rfl : 4294967296 = 2 ^ 32)]
  have hmant : (k * 2977044471 : Int).natAbs < 2 ^ Format.binary64.mantissaBits := by
    rw [Int.natAbs_mul]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (by decide)
  rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (k * 2977044471) (-32) hmant (by decide),
    ← hdyad, ← ln2Hi_value] at hround
  exact (Rat.cast_inj (α := ℝ)).mp (by rw [Rat.cast_mul]; exact hround)

theorem coefficient_error (d : UInt64) (h1 : 1 ≤ d.toNat) (h2 : d.toNat < 2 ^ 53) :
    (Portable.coefficient d).Finite ∧
      |(numerical64 (Portable.coefficient d) : ℝ) - 1 / (d.toNat : ℝ)| ≤
        (2 : ℝ) ^ (-53 : Int) / (d.toNat : ℝ) := by
  have hfin : (Portable.coefficient d).Finite :=
    (reciprocal_coefficient_bound d 1 (by decide) h1 h2).1
  refine ⟨hfin, ?_⟩
  have hdFin : (Binary64.ofUInt64 d).Finite :=
    Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound d h2)
  have hdVal : numerical64 (Binary64.ofUInt64 d) = (d.toNat : ℚ) := numerical64_ofUInt64 d h2
  have hdPos : 0 < d.toNat := h1
  have hround := binary64_div_roundNearestEven (Binary64.ofUInt64 1) (Binary64.ofUInt64 d)
    (by decide) hdFin (by rw [hdVal]; exact (Nat.cast_pos.mpr hdPos).ne') hfin
  rw [numerical64_ofUInt64 1 (by decide), hdVal] at hround
  rw [show ((1 : UInt64).toNat : ℚ) = 1 from rfl, Rat.cast_one, Rat.cast_natCast] at hround
  have hd_pos_r : (0 : ℝ) < (d.toNat : ℝ) := Nat.cast_pos.mpr hdPos
  have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |1 / (d.toNat : ℝ)| := by
    rw [abs_of_pos (one_div_pos.mpr hd_pos_r)]
    refine rle_trans (rzpow_le (by decide : (-1022 : Int) ≤ -53)) ?_
    rw [zpow_neg, zpow_ofNat, ← one_div]
    exact (one_div_lt_one_div (pow_pos two_r_pos 53) hd_pos_r).mpr
      (nat_cast_pow2_r 53 ▸ Nat.cast_lt.mpr h2) |>.le
  have hrel := roundAt64_rel (1 / (d.toNat : ℝ)) hge_min
  change |(numerical64 ((Binary64.ofUInt64 1).div (Binary64.ofUInt64 d)) : ℝ) -
      1 / (d.toNat : ℝ)| ≤ _
  rw [hround]
  rwa [abs_of_pos (one_div_pos.mpr hd_pos_r), mul_one_div] at hrel

def evalHorner (x acc : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun a c => a * x + c) acc

private theorem horner_step_decomp (s m c a init init₀ x₀ r : ℝ) :
    s - (init₀ * x₀ + r) =
      ((s - (m + c)) + (m - init * a) + (c - r)) +
        ((init - init₀) * x₀ + init * (a - x₀)) := by
  have h1 : (init - init₀) * x₀ + init * (a - x₀) = init * a - init₀ * x₀ := by
    rw [sub_mul, mul_sub, add_comm (init * x₀ - init₀ * x₀), sub_add_sub_cancel]
  have h2 : (s - (m + c)) + (m - init * a) + (c - r) = s - init * a - r := by
    rw [sub_add_eq_sub_sub, sub_add_eq_add_sub (s - m) c, sub_add_sub_cancel, sub_add_sub_cancel]
  rw [h1, h2, sub_add_eq_add_sub, sub_add_sub_cancel, sub_add_eq_sub_sub]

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
  have hB0 : 0 ≤ B := rle_trans (abs_nonneg _) hinitB
  have hE0 : 0 ≤ E := rle_trans (abs_nonneg _) hinitE
  have h2pow16 : (2 : ℝ) ^ (16 : Int) = 65536 := by
    rw [zpow_ofNat, ← nat_cast_pow2_r]; exact congrArg Nat.cast (rfl : 2 ^ 16 = 65536)
  have h2M_mul : (2 : ℝ) ^ M_mul ≤ 65536 := rle_trans (rzpow_le hM_mul_hi) h2pow16.le
  have h2M_add : (2 : ℝ) ^ M_add ≤ 65536 := rle_trans (rzpow_le hM_add_hi) h2pow16.le
  induction hcs generalizing init init₀ with
  | nil => exact ⟨initFin, hinitB, hinitE⟩
  | @cons c r cs' rs' hhead _ ih =>
    obtain ⟨cFin, hcB, hcE⟩ := hhead
    have hprod_le : |(numerical64 init : ℝ) * (numerical64 arg : ℝ)| ≤ B * R := by
      rw [abs_mul]; exact mul_le_mul hinitB hx (abs_nonneg _) hB0
    have hprod_M : |(numerical64 init : ℝ) * (numerical64 arg : ℝ)| ≤ (2 : ℝ) ^ M_mul :=
      rle_trans hprod_le hMulCap
    have hmulFin : (init.mul arg).Finite :=
      (binary64_mul_finite_error init arg initFin argFin ((Rat.cast_le (K := ℝ)).mp (by
        rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat]; exact rle_trans hprod_M h2M_mul))).1
    have hmulErr : |(numerical64 (init.mul arg) : ℝ) -
        (numerical64 init : ℝ) * (numerical64 arg : ℝ)| ≤ (2 : ℝ) ^ (M_mul - 52) / 2 := by
      rw [binary64_mul_roundNearestEven init arg initFin argFin hmulFin]
      exact roundAt64_local _ M_mul hprod_M hM_mul_lo
    have hmulAbs : |(numerical64 (init.mul arg) : ℝ)| ≤ B * R + (2 : ℝ) ^ (M_mul - 52) / 2 :=
      rle_trans rabs_add_sub_tri (by rw [add_comm (B * R)]; exact radd_le hmulErr hprod_le)
    have hsum_le : |(numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ)| ≤
        B * R + (2 : ℝ) ^ (M_mul - 52) / 2 + C :=
      rle_trans (rabs_tri _ _) (radd_le hmulAbs hcB)
    have hsum_M : |(numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ)| ≤ (2 : ℝ) ^ M_add :=
      rle_trans hsum_le hAddCap
    have haddFin : ((init.mul arg).add c).Finite :=
      (binary64_add_finite_error (init.mul arg) c hmulFin cFin ((Rat.cast_le (K := ℝ)).mp (by
        rw [Rat.cast_abs, Rat.cast_add, Rat.cast_ofNat]; exact rle_trans hsum_M h2M_add))).1
    have haddErr : |(numerical64 ((init.mul arg).add c) : ℝ) -
        ((numerical64 (init.mul arg) : ℝ) + (numerical64 c : ℝ))| ≤ (2 : ℝ) ^ (M_add - 52) / 2 := by
      rw [binary64_add_roundNearestEven (init.mul arg) c hmulFin cFin haddFin]
      exact roundAt64_local _ M_add hsum_M hM_add_lo
    have hnextB : |(numerical64 ((init.mul arg).add c) : ℝ)| ≤ B := by
      have h1 := rle_trans rabs_add_sub_tri (radd_le haddErr hsum_le)
      rw [add_comm ((2 : ℝ) ^ (M_add - 52) / 2), add_right_comm (B * R)] at h1
      exact rle_trans h1 hBStable
    have hnextE : |(numerical64 ((init.mul arg).add c) : ℝ) - (init₀ * x₀ + r)| ≤ E := by
      rw [horner_step_decomp (numerical64 ((init.mul arg).add c) : ℝ)
        (numerical64 (init.mul arg) : ℝ) (numerical64 c : ℝ) (numerical64 arg : ℝ)
        (numerical64 init : ℝ) init₀ x₀ r]
      have hprop1 : |((numerical64 init : ℝ) - init₀) * x₀| ≤ R * E := by
        rw [abs_mul, mul_comm R E]; exact mul_le_mul hinitE hx₀ (abs_nonneg _) hE0
      have hprop2 : |(numerical64 init : ℝ) * ((numerical64 arg : ℝ) - x₀)| ≤ B * δx := by
        rw [abs_mul]; exact mul_le_mul hinitB hdx (abs_nonneg _) hB0
      have htot := rle_trans (rabs_tri _ _) (radd_le
        (rle_trans (rabs_tri _ _) (radd_le
          (rle_trans (rabs_tri _ _) (radd_le haddErr hmulErr)) hcE))
        (rle_trans (rabs_tri _ _) (radd_le hprop1 hprop2)))
      have hrearr :
          ((2 : ℝ) ^ (M_add - 52) / 2 + (2 : ℝ) ^ (M_mul - 52) / 2 + δc) + (R * E + B * δx) =
            R * E + (B * δx + δc + (2 : ℝ) ^ (M_mul - 52) / 2 + (2 : ℝ) ^ (M_add - 52) / 2) := by
        rw [add_comm _ (R * E + B * δx), add_assoc (R * E),
          add_comm ((2 : ℝ) ^ (M_add - 52) / 2), add_comm (_ + _) δc,
          ← add_assoc (B * δx) δc, ← add_assoc (B * δx + δc)]
      exact rle_trans (hrearr ▸ htot) hEStable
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
  let stepErr : ℝ := B * δx + δc + (2 : ℝ) ^ (M_mul - 52) / 2 + (2 : ℝ) ^ (M_add - 52) / 2
  have hstep0 : 0 ≤ stepErr :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg hB0 (rle_trans (abs_nonneg _) hdx)) hδc0)
      (div_nonneg (two_zpow_r_nonneg _) two_r_nn)) (div_nonneg (two_zpow_r_nonneg _) two_r_nn)
  have h1mR : 0 < 1 - R := sub_pos.mpr hR_lt
  have hzeroVal : numerical64 (⟨0⟩ : Binary64) = 0 := by decide
  have hEStable : R * (stepErr / (1 - R)) + stepErr ≤ stepErr / (1 - R) :=
    (by
      conv_lhs => arg 2; rw [← mul_div_cancel_right₀ stepErr h1mR.ne']
      rw [mul_div_assoc', ← add_div, mul_sub, mul_one, mul_comm R stepErr, add_sub_cancel] :
      R * (stepErr / (1 - R)) + stepErr = stepErr / (1 - R)).le
  exact hornerFrom_error_of_stable arg ⟨0⟩ x₀ 0 cs rs R B C δx δc (stepErr / (1 - R))
    M_mul M_add argFin (by decide) hx hx₀ hdx
    (by rw [hzeroVal, Rat.cast_zero, abs_zero]; exact hB0)
    (by rw [hzeroVal, Rat.cast_zero, sub_zero, abs_zero]; exact div_nonneg hstep0 h1mR.le)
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
    have hd := hds d List.mem_cons_self
    have hce := coefficient_error d hd.1 hd.2
    have hd1 : (1 : ℝ) ≤ (d.toNat : ℝ) := Nat.cast_one (R := ℝ) ▸ Nat.cast_le.mpr hd.1
    have hdpos : (0 : ℝ) < (d.toNat : ℝ) := rlt_of_lt_le zero_lt_one hd1
    have herr : |(numerical64 (Portable.coefficient d) : ℝ) - 1 / (d.toNat : ℝ)| ≤
        (2 : ℝ) ^ (-53 : Int) :=
      rle_trans hce.2 ((div_le_iff₀ hdpos).mpr (le_mul_of_one_le_right (two_zpow_r_nonneg _) hd1))
    have hrecip : 1 / (d.toNat : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hdpos, one_mul]; exact hd1
    have habs : |(numerical64 (Portable.coefficient d) : ℝ)| ≤ 1 + (2 : ℝ) ^ (-53 : Int) := by
      have htri : |(numerical64 (Portable.coefficient d) : ℝ)| ≤
          |(numerical64 (Portable.coefficient d) : ℝ) - 1 / (d.toNat : ℝ)| + |1 / (d.toNat : ℝ)| :=
        rabs_add_sub_tri
      rw [abs_of_pos (one_div_pos.mpr hdpos)] at htri
      rw [add_comm (1 : ℝ)]
      exact rle_trans htri (radd_le herr hrecip)
    exact List.Forall₂.cons ⟨hce.1, habs, herr⟩
      (ih fun x hx => hds x (List.mem_cons_of_mem d hx))

end AcornVerif.PortableErrorBase
