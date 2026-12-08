module

public import AcornVerif.PortableErrorBase
public import AcornVerif.CurrentPortable
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

open Float.Model (Format UnpackedFloat)
open Acorn Float.Model.UnpackedFloat
  AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
  AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
  AcornVerif.CurrentIntervals AcornVerif.CurrentExponential
  AcornVerif.CurrentReduction AcornVerif.CurrentSeries AcornVerif.CurrentRounding
  AcornVerif.CurrentPortable AcornVerif.PortableErrorBase

namespace AcornVerif.PortableExpError

private theorem r_le_t {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem r_lt_t {a b c : ℝ} (h1 : a < b) (h2 : b < c) : a < c := lt_trans h1 h2
private theorem r_add_le {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem r_mul_l {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
private theorem r_mul_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private theorem r_abs_tri {a b c e1 e2 : ℝ} (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - c| ≤ e1 + e2 :=
  r_le_t (sub_add_sub_cancel a b c ▸ abs_add_le (a - b) (b - c)) (r_add_le h1 h2)
private theorem r_abs_add_sub {a b e1 e2 : ℝ} (h1 : |a - b| ≤ e1) (h2 : |b| ≤ e2) :
    |a| ≤ e1 + e2 := by
  have h := abs_add_le (a - b) b
  rw [sub_add_cancel] at h
  exact r_le_t h (r_add_le h1 h2)
private theorem r_abs_sub_le {a b e1 e2 : ℝ} (h1 : |a| ≤ e1) (h2 : |b| ≤ e2) :
    |a - b| ≤ e1 + e2 :=
  r_le_t (abs_sub a b) (r_add_le h1 h2)
private theorem q_abs_sub_le {a b e1 e2 : ℚ} (h1 : |a| ≤ e1) (h2 : |b| ≤ e2) :
    |a - b| ≤ e1 + e2 :=
  (abs_sub a b).trans (add_le_add h1 h2)
private theorem q_cast_abs {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ (c : ℝ) := by
  rw [← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr h
private theorem ble_lt {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
private theorem ile {a b : Int} (h : decide (a ≤ b) = true) : a ≤ b := of_decide_eq_true h
private theorem r2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
private theorem r2_pos : (0 : ℝ) < 2 := zero_lt_two
private theorem r2_nn : (0 : ℝ) ≤ 2 := zero_le_two
private theorem r_zpow_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos r2_pos k
private theorem r_zpow_nn (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k := (r_zpow_pos k).le
private theorem r_zpow_128 : (2 : ℝ) ^ (128 : Int) = 2 * (2 : ℝ) ^ (127 : Int) := by
  rw [← zpow_one_add₀ r2_ne]; rfl

private theorem expC :
    ((6931471805 : ℝ) / 10000000000 <
      2977044471 / 4294967296 + 7382048951581815 / 38685626227668133590597632 -
        (2 : ℝ) ^ (-85 : Int)) ∧
    ((2977044471 : ℝ) / 4294967296 + 7382048951581815 / 38685626227668133590597632 +
      (2 : ℝ) ^ (-85 : Int) < 6931471806 / 10000000000) ∧
    ((1 : ℚ) * 11629079 * (2 : ℚ) ^ (-17 : Int) = 11629079 / 131072) ∧
    ((1 : ℚ) * 11629080 * (2 : ℚ) ^ (-17 : Int) = 11629080 / 131072) ∧
    ((1 : ℚ) * 11665408 * (2 : ℚ) ^ (-17 : Int) = 89) ∧
    ((-1 : ℚ) * 13631488 * (2 : ℚ) ^ (-17 : Int) = -104) ∧
    ((0 : ℚ) ≤ 7382048951581815 / 38685626227668133590597632) ∧
    ((7382048951581815 : ℚ) / 38685626227668133590597632 ≤ 1 / 4294967296) ∧
    ((0 : ℚ) ≤ 151) ∧
    ((151 : ℚ) * (1 / 4294967296) ≤ 1 / 16777216) ∧
    ((1 : ℚ) / 16777216 ≤ 65536) ∧
    ((1 : ℝ) / 16777216 ≤ (2 : ℝ) ^ (-24 : Int)) ∧
    ((2 : ℝ) ^ (-76 : Int) / 2 + (2 : ℝ) ^ (-24 : Int) ≤ 1 / 1000) ∧
    ((89 : ℚ) ≤ 104) ∧
    ((0 : ℚ) ≤ 2977044471 / 4294967296) ∧
    ((2977044471 : ℚ) / 4294967296 ≤ 1) ∧
    ((104 : ℚ) + 151 ≤ 256) ∧
    ((256 : ℚ) ≤ 65536) ∧
    ((1 : ℚ) / 137438953472 ≤ 1 / 1000) ∧
    ((1 : ℚ) / 137438953472 ≤ 1) ∧
    ((1 : ℚ) + 256 ≤ 257) ∧
    ((1 : ℝ) / 1000 ≤ 1) ∧
    ((257 : ℚ) + 1 ≤ 258) ∧
    ((258 : ℚ) ≤ 65536) ∧
    ((1 : ℝ) / 1000 + 349 / 1000 + 1 / 1000 ≤ 351 / 1000) ∧
    ((1 : ℝ) / 1000 + 351 / 1000 ≤ (2 : ℝ) ^ (-1 : Int)) ∧
    ((351 : ℝ) / 1000 + 1 / 1000 ≤ (2 : ℝ) ^ (-1 : Int)) ∧
    ((2 : ℝ) ^ (-53 : Int) / 2 + ((2 : ℝ) ^ (-53 : Int) / 2 + (2 : ℝ) ^ (-76 : Int) / 2) +
      151 * (2 : ℝ) ^ (-85 : Int) ≤ (2 : ℝ) ^ (-52 : Int)) := by
  norm_num

private theorem expC2 :
    ((349 : ℝ) / 1000 < 1) ∧
    ((0 : ℝ) ≤ 8 / 5) ∧
    ((8 : ℝ) / 5 * (349 / 1000) ≤ (2 : ℝ) ^ (0 : Int)) ∧
    ((8 : ℝ) / 5 * (349 / 1000) + (2 : ℝ) ^ (0 - 52 : Int) / 2 + (1 + (2 : ℝ) ^ (-53 : Int)) ≤
      (2 : ℝ) ^ (1 : Int)) ∧
    ((8 : ℝ) / 5 * (349 / 1000) + (1 + (2 : ℝ) ^ (-53 : Int)) + (2 : ℝ) ^ (0 - 52 : Int) / 2 +
      (2 : ℝ) ^ (1 - 52 : Int) / 2 ≤ 8 / 5) ∧
    ((0 : ℝ) ≤ 12 / (39916800 * 11)) ∧
    (((349 : ℝ) / 1000) ^ 11 * (12 / (39916800 * 11)) ≤ 256 / 1000000000000000) ∧
    (((2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ (-52 : Int) / 2 + (2 : ℝ) ^ (-51 : Int) / 2) /
      (1 - 349 / 1000) ≤ (2 : ℝ) ^ (-50 : Int)) ∧
    ((2 : ℝ) ^ (-50 : Int) + 256 / 1000000000000000 ≤ 26 / 100000000000000) ∧
    ((349 : ℚ) / 1000 ≤ 7 / 20) ∧
    ((2 : ℝ) ^ (-52 : Int) ≤ 1) ∧
    ((2 : ℝ) * (2 : ℝ) ^ (-52 : Int) ≤ (2 : ℝ) ^ (-51 : Int)) ∧
    ((2 : ℝ) ^ (-52 : Int) ≤ 1 / 1000) ∧
    ((-35 : ℝ) / 100 ≤ -(349 / 1000) - 1 / 1000) ∧
    ((65 : ℝ) / 100 ≤ -35 / 100 + 1) ∧
    ((26 : ℝ) / 100000000000000 ≤ ((2 : ℝ) ^ (-41 : Int) - (2 : ℝ) ^ (-51 : Int)) * (65 / 100)) ∧
    ((0 : ℝ) ≤ (2 : ℝ) ^ (-41 : Int) - (2 : ℝ) ^ (-51 : Int)) ∧
    ((0 : ℝ) < 128) ∧
    ((7 : ℝ) / 1000000 < 128 * (6931471805 / 10000000000) - 11629079 / 131072) ∧
    ((0 : ℝ) < 1 + 7 / 1000000) ∧
    ((1 + (7 : ℝ) / 1000000)⁻¹ < 1 - 6 / 1000000) ∧
    ((2 : ℝ) / 10000000 < 11629080 / 131072 - 128 * (6931471806 / 10000000000)) ∧
    ((11629079 : ℚ) / 131072 < 89) ∧
    ((0 : ℝ) < 150) ∧
    ((150 : ℝ) * (6931471806 / 10000000000) ≤ 104) ∧
    ((1 + (2 : ℝ) ^ (-41 : Int)) * (1 - 6 / 1000000) * 2 ≤ 2 - (2 : ℝ) ^ (-24 : Int)) ∧
    ((2 : ℝ) ^ (-41 : Int) * 2 ^ 24 ≤ (2 : ℝ) ^ (-15 : Int)) ∧
    ((2 : ℝ) ^ (-15 : Int) < 1 / 4) ∧
    ((2 : ℝ) - (2 : ℝ) ^ (-24 : Int) ≤ (1 + 2 / 10000000) * 2) ∧
    ((-104 : ℚ) < 11629080 / 131072) ∧
    ((0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-41 : Int)) ∧
    ((2 : ℝ) - (2 : ℝ) ^ (-24 : Int) ≤ (1 - (2 : ℝ) ^ (-41 : Int)) * (1 + 2 / 10000000) * 2) ∧
    ((1 : ℝ) / 2 + (2 : ℝ) ^ (-15 : Int) ≤ 1) ∧
    ((0 : ℚ) ≤ 11629079 / 131072) := by
  norm_num

theorem log2_bounds :
    (6931471805 : ℝ) / 10000000000 < Real.log 2 ∧
      Real.log 2 < (6931471806 : ℝ) / 10000000000 := by
  have herr := abs_le.mp ln2_constants_error
  rw [ln2Hi_value, ln2Lo_value, Rat.cast_div, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat] at herr
  exact ⟨lt_of_lt_of_le expC.1 (sub_le_comm.mp herr.2),
    lt_of_le_of_lt (neg_le_sub_iff_le_add.mp herr.1) expC.2.1⟩

theorem exp_zpow_log2 (k : Int) : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, Real.exp_nat_mul,
      Real.exp_log r2_pos]
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log r2_pos, zpow_negSucc]

private theorem exp_below_word_val :
    (⟨0x42b17217⟩ : Binary32).Finite ∧
      (⟨0x42b17217⟩ : Binary32).key = 0x42b17217 ∧
      numerical32 ⟨0x42b17217⟩ = 11629079 / 131072 :=
  ⟨ble_lt rfl, rfl, expC.2.2.1⟩

private theorem exp_above_word_val :
    (⟨0x42b17218⟩ : Binary32).Finite ∧
      (⟨0x42b17218⟩ : Binary32).key = 0x42b17218 ∧
      numerical32 ⟨0x42b17218⟩ = 11629080 / 131072 :=
  ⟨ble_lt rfl, rfl, expC.2.2.2.1⟩

private theorem exp_overflow_word_val :
    (⟨Acorn.Constants.expOverflowBits⟩ : Binary32).Finite ∧
      (⟨Acorn.Constants.expOverflowBits⟩ : Binary32).key = 0x42b20000 ∧
      numerical32 ⟨Acorn.Constants.expOverflowBits⟩ = 89 :=
  ⟨ble_lt rfl, rfl, expC.2.2.2.2.1⟩

private theorem exp_underflow_word_val :
    (⟨Acorn.Constants.expUnderflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expUnderflowBits⟩ = -104 :=
  ⟨ble_lt rfl, expC.2.2.2.2.2.1⟩

theorem expReduce_error (value : Binary32) (admitted : Portable.expSaturation value = none) :
    let reduced := Portable.expReduce (Conversion.widen value)
    |(numerical64 reduced.2 : ℝ) - ((numerical32 value : ℝ) - (reduced.1 : ℝ) * Real.log 2)| ≤
      (2 : ℝ) ^ (-52 : Int) := by
  have hred := exp_admitted_reduction value admitted
  have hends := expSaturation_ends value
  rw [admitted] at hends
  have hvalFin : value.Finite := hred.1
  have hwideFin : (Conversion.widen value).Finite := Conversion.widen_finite value hvalFin
  have hwideVal : numerical64 (Conversion.widen value) = numerical32 value :=
    numerical_widen_exact value hvalFin
  have hxLo_q : (-104 : ℚ) < numerical32 value := by
    have h := hends.2.1
    rwa [numerical32_less _ _ exp_underflow_word_val.1 hvalFin, decide_eq_true_eq,
      exp_underflow_word_val.2] at h
  have hxHi_q : numerical32 value < 89 := by
    have h := hends.2.2
    rwa [numerical32_less _ _ hvalFin exp_overflow_word_val.1, decide_eq_true_eq,
      exp_overflow_word_val.2.2] at h
  let wide : Binary64 := Conversion.widen value
  let k : Int := (Portable.expReduce wide).1
  let r : Binary64 := (Portable.expReduce wide).2
  have hkLo : -151 ≤ k := hred.2.1
  have hkHi : k ≤ 129 := hred.2.2.1
  have hrFin : r.Finite := hred.2.2.2.1
  have hrBound_q : |numerical64 r| ≤ 349 / 1000 := hred.2.2.2.2.1
  have hrBound : |(numerical64 r : ℝ)| ≤ 349 / 1000 := by
    have h := q_cast_abs hrBound_q
    rwa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  let scaled : Binary64 := Conversion.ofInt k
  let highProd : Binary64 := scaled.mul Portable.ln2Hi
  let inter : Binary64 := wide.sub highProd
  let lowProd : Binary64 := scaled.mul Portable.ln2Lo
  have hr_eq : r = inter.sub lowProd := by
    change (Portable.expReduce wide).2 = _
    simp only [Portable.expReduce, Portable.expReduceWord, Portable.expRemainder,
      Conversion.ofI32Word_eq, inter, highProd, lowProd, scaled, k]
  have hk_abs_nat : k.natAbs ≤ 151 := by omega
  have hk_abs_q : |(k : ℚ)| ≤ 151 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact Nat.cast_le.mpr hk_abs_nat
  have hk_abs_r : |(k : ℝ)| ≤ 151 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact Nat.cast_le.mpr hk_abs_nat
  have hk_small : k.natAbs < 2 ^ 53 := Nat.lt_of_le_of_lt hk_abs_nat (ble_lt rfl)
  have hscaledFin : scaled.Finite := ofInt_finite k hk_small
  have hscaledVal : numerical64 scaled = (k : ℚ) := numerical64_ofInt k hk_small
  have hHiExact := ln2Hi_mul_exact k (Nat.le_trans hk_abs_nat (Nat.le_of_ble_eq_true rfl))
  have hHiFin : highProd.Finite := hHiExact.1
  have hHiVal : numerical64 highProd = (k : ℚ) * numerical64 Portable.ln2Hi := hHiExact.2
  have hLoFin_c : Portable.ln2Lo.Finite := reduction_constants.2.2.1
  have hLoBound_q : |numerical64 scaled * numerical64 Portable.ln2Lo| ≤ 1 / 16777216 := by
    rw [hscaledVal, ln2Lo_value, abs_mul]
    have hnn := expC.2.2.2.2.2.2.1
    rw [abs_of_nonneg hnn]
    exact (mul_le_mul hk_abs_q expC.2.2.2.2.2.2.2.1 hnn expC.2.2.2.2.2.2.2.2.1).trans
      expC.2.2.2.2.2.2.2.2.2.1
  have hLowProof := binary64_mul_finite_error scaled Portable.ln2Lo hscaledFin hLoFin_c
    (hLoBound_q.trans expC.2.2.2.2.2.2.2.2.2.2.1)
  have hLowFin : lowProd.Finite := hLowProof.1
  have hLowRound := binary64_mul_roundNearestEven scaled Portable.ln2Lo hscaledFin hLoFin_c hLowFin
  have hLowBound_r : |(numerical64 scaled : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤
      (2 : ℝ) ^ (-24 : Int) := by
    have hq := q_cast_abs hLoBound_q
    rw [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hq
    exact r_le_t hq expC.2.2.2.2.2.2.2.2.2.2.2.1
  have hLowErr : |(numerical64 lowProd : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤
      (2 : ℝ) ^ (-76 : Int) / 2 := by
    rw [hLowRound]
    have h := roundAt64_local _ (-24) hLowBound_r (ile rfl)
    rw [hscaledVal, Rat.cast_intCast] at h ⊢
    exact h
  have hLowAbs : |(numerical64 lowProd : ℝ)| ≤ 1 / 1000 := by
    have hklo : |(k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤ (2 : ℝ) ^ (-24 : Int) := by
      rwa [hscaledVal, Rat.cast_intCast] at hLowBound_r
    exact r_le_t (r_abs_add_sub hLowErr hklo) expC.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInterMag_q : |numerical64 wide - numerical64 highProd| ≤ 256 := by
    rw [hwideVal, hHiVal, ln2Hi_value]
    have hx_abs : |numerical32 value| ≤ 104 :=
      abs_le.mpr ⟨le_of_lt hxLo_q, (le_of_lt hxHi_q).trans expC.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hhi_abs : |(k : ℚ) * (2977044471 / 4294967296)| ≤ 151 := by
      have hnn := expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [abs_mul, abs_of_nonneg hnn]
      exact (mul_le_mul hk_abs_q expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnn
        expC.2.2.2.2.2.2.2.2.1).trans_eq (mul_one _)
    exact (q_abs_sub_le hx_abs hhi_abs).trans expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInterProof := binary64_sub_finite_error wide highProd hwideFin hHiFin
    (hInterMag_q.trans expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hInterFin : inter.Finite := hInterProof.1
  have h2m35_q := expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2m35_1 := expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInterCoarse_q : |numerical64 inter| ≤ 257 := by
    have htri := abs_add_le
      (numerical64 inter - (numerical64 wide - numerical64 highProd))
      (numerical64 wide - numerical64 highProd)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add (hInterProof.2.trans h2m35_1) hInterMag_q).trans
      expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hSubMag_q : |numerical64 inter - numerical64 lowProd| ≤ 258 := by
    have hlow_q : |numerical64 lowProd| ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_one]
      exact r_le_t hLowAbs expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    exact (q_abs_sub_le hInterCoarse_q hlow_q).trans
      expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRemCoarse := binary64_sub_finite_error inter lowProd hInterFin hLowFin
    (hSubMag_q.trans expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hRemCoarse_r : |(numerical64 r : ℝ) -
      ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))| ≤ 1 / 1000 := by
    rw [hr_eq]
    have h := q_cast_abs (hRemCoarse.2.trans h2m35_q)
    rwa [Rat.cast_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  have hInterSmall : |(numerical64 inter : ℝ)| ≤ 351 / 1000 := by
    have h1 : |(numerical64 inter : ℝ) - (numerical64 lowProd : ℝ)| ≤
        1 / 1000 + 349 / 1000 := by
      rw [abs_sub_comm] at hRemCoarse_r
      exact r_abs_add_sub hRemCoarse_r hrBound
    exact r_le_t (r_abs_add_sub h1 hLowAbs)
      expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInterExactSmall : |(numerical64 wide : ℝ) - (numerical64 highProd : ℝ)| ≤
      (2 : ℝ) ^ (-1 : Int) := by
    have hco : |(numerical64 inter : ℝ) -
        ((numerical64 wide : ℝ) - (numerical64 highProd : ℝ))| ≤ 1 / 1000 := by
      have h := q_cast_abs (hInterProof.2.trans h2m35_q)
      rwa [Rat.cast_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    rw [abs_sub_comm] at hco
    exact r_le_t (r_abs_add_sub hco hInterSmall)
      expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInterRound := binary64_sub_roundNearestEven wide highProd hwideFin hHiFin hInterFin
  have hInterErr : |(numerical64 inter : ℝ) -
      ((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ))| ≤
      (2 : ℝ) ^ (-53 : Int) / 2 := by
    have h := roundAt64_local _ (-1) hInterExactSmall (ile rfl)
    rwa [← hInterRound, hwideVal, hHiVal, Rat.cast_mul, Rat.cast_intCast] at h
  have hSubSmall :
      |(numerical64 inter : ℝ) - (numerical64 lowProd : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) :=
    r_le_t (r_abs_sub_le hInterSmall hLowAbs)
      expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRemRound := binary64_sub_roundNearestEven inter lowProd hInterFin hLowFin (hr_eq ▸ hrFin)
  have hRemErr : |(numerical64 r : ℝ) -
      ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))| ≤ (2 : ℝ) ^ (-53 : Int) / 2 := by
    rw [hr_eq, hRemRound]
    exact roundAt64_local _ (-1) hSubSmall (ile rfl)
  have hConstErr : |(k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ) +
      (numerical64 Portable.ln2Lo : ℝ) - Real.log 2)| ≤ 151 * (2 : ℝ) ^ (-85 : Int) := by
    rw [abs_mul]
    exact mul_le_mul hk_abs_r ln2_constants_error (abs_nonneg _) (Nat.cast_nonneg 151)
  have hmid1 :
      |((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ)) -
        (((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ)) -
          (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ))| ≤
        (2 : ℝ) ^ (-53 : Int) / 2 + (2 : ℝ) ^ (-76 : Int) / 2 := by
    rw [sub_sub_sub_comm]
    exact r_abs_sub_le hInterErr hLowErr
  have hmid2 :
      |(((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ)) -
          (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)) -
        ((numerical32 value : ℝ) - (k : ℝ) * Real.log 2)| ≤
        151 * (2 : ℝ) ^ (-85 : Int) := by
    have heq :
        (((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ)) -
            (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)) -
          ((numerical32 value : ℝ) - (k : ℝ) * Real.log 2) =
        -((k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ) +
          (numerical64 Portable.ln2Lo : ℝ) - Real.log 2)) := by
      rw [sub_sub (numerical32 value : ℝ), ← mul_add, sub_sub_sub_cancel_left, ← mul_sub,
        ← neg_sub ((numerical64 Portable.ln2Hi : ℝ) + _), mul_neg]
    rw [heq, abs_neg]
    exact hConstErr
  exact r_le_t (r_abs_tri (r_abs_tri hRemErr hmid1) hmid2)
    expC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private def expDenoms : List UInt64 :=
  [3628800, 362880, 40320, 5040, 720, 120, 24, 6, 2, 1, 1]

private theorem expCoefficients_eq_map :
    Portable.expCoefficients = expDenoms.map Portable.coefficient := rfl

private theorem evalHorner_add_acc (u : ℝ) : ∀ (cs : List ℝ) (a b : ℝ),
    evalHorner u (a + b) cs = evalHorner u a cs + b * u ^ cs.length
  | [], a, b => by
    change a + b = a + b * u ^ 0
    rw [pow_zero, mul_one]
  | c :: cs, a, b => by
    change evalHorner u ((a + b) * u + c) cs = evalHorner u (a * u + c) cs + b * u ^ (cs.length + 1)
    rw [add_mul, add_right_comm, evalHorner_add_acc u cs (a * u + c) (b * u), mul_assoc,
      ← pow_succ']

private theorem evalHorner_cons_zero (u c : ℝ) (cs : List ℝ) :
    evalHorner u 0 (c :: cs) = evalHorner u 0 cs + c * u ^ cs.length := by
  change evalHorner u (0 * u + c) cs = _
  rw [zero_mul, evalHorner_add_acc]

private theorem evalHorner_range_fac (u : ℝ) : ∀ n : Nat,
    evalHorner u 0 ((List.range n).reverse.map (fun m => (1 : ℝ) / ((m.factorial : Nat) : ℝ))) =
      ∑ m ∈ Finset.range n, u ^ m / (m.factorial : ℝ)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, evalHorner_cons_zero,
      List.length_map, List.length_reverse, List.length_range, evalHorner_range_fac u n,
      Finset.sum_range_succ, one_div_mul_eq_div]

private theorem evalHorner_exp_eq (u : ℝ) :
    evalHorner u 0 (expDenoms.map (fun d : UInt64 => (1 : ℝ) / (d.toNat : ℝ))) =
      ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ) :=
  evalHorner_range_fac u 11

theorem expSeries_error (r : Binary64) (rFin : r.Finite)
    (rBound : |(numerical64 r : ℝ)| ≤ 349 / 1000) :
    (Portable.expSeries r).Finite ∧
      |(numerical64 (Portable.expSeries r) : ℝ) - Real.exp (numerical64 r : ℝ)| ≤
        26 / 100000000000000 := by
  let u : ℝ := (numerical64 r : ℝ)
  have hdenoms : ∀ d ∈ expDenoms, 1 ≤ d.toNat ∧ d.toNat < 2 ^ 53 := by
    intro d hd
    simp only [expDenoms, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Nat.le_of_ble_eq_true rfl, ble_lt rfl⟩
  have hcs := forall₂_coefficients expDenoms hdenoms
  rw [← expCoefficients_eq_map] at hcs
  have h349_lt1 := expC2.1
  have hhorner := hornerFrom_error r u Portable.expCoefficients
    (expDenoms.map (fun d : UInt64 => (1 : ℝ) / (d.toNat : ℝ)))
    (349 / 1000) (8 / 5) (1 + (2 : ℝ) ^ (-53 : Int)) 0 ((2 : ℝ) ^ (-53 : Int)) 0 1
    rFin h349_lt1 expC2.2.1 (r_zpow_nn (-53)) rBound rBound
    (by rw [sub_self, abs_zero]) (ile rfl) (ile rfl) (ile rfl) (ile rfl)
    expC2.2.2.1 expC2.2.2.2.1 expC2.2.2.2.2.1 hcs
  rw [← Portable.expSeries_eq, evalHorner_exp_eq] at hhorner
  have htrunc := Real.exp_bound (r_le_t rBound h349_lt1.le) (ble_lt rfl : 0 < 11)
  have hu11 : |u| ^ 11 ≤ (349 / 1000 : ℝ) ^ 11 := pow_le_pow_left₀ (abs_nonneg u) rBound 11
  have htrunc_num : |Real.exp u - ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)| ≤
      256 / 1000000000000000 := by
    refine r_le_t htrunc ?_
    have hfac : ((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ)) =
        (12 : ℝ) / (39916800 * 11) := by
      have h11 : Nat.factorial 11 = 39916800 := rfl
      rw [h11]; rfl
    rw [hfac]
    exact r_le_t (r_mul_r hu11 expC2.2.2.2.2.2.1) expC2.2.2.2.2.2.2.1
  have hhorner_num : |(numerical64 (Portable.expSeries r) : ℝ) -
      ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)| ≤ (2 : ℝ) ^ (-50 : Int) := by
    refine r_le_t hhorner.2.2 ?_
    rw [mul_zero, zero_add]
    exact expC2.2.2.2.2.2.2.2.1
  refine ⟨hhorner.1, ?_⟩
  rw [abs_sub_comm (Real.exp u)] at htrunc_num
  exact r_le_t (r_abs_tri hhorner_num htrunc_num) expC2.2.2.2.2.2.2.2.2.1

theorem expScale_wide_exact (polynomial : Binary64) (exponent : Int)
    (lo : 0x3fe0000000000000 ≤ polynomial.bits.toNat)
    (hi : polynomial.bits.toNat ≤ 0x3ff8000000000000)
    (hk : -151 ≤ exponent) (hk' : exponent ≤ 129) :
    (polynomial.mul (Portable.powerOfTwo exponent)).Finite ∧
      numerical64 (polynomial.mul (Portable.powerOfTwo exponent)) =
        numerical64 polynomial * (2 : ℚ) ^ exponent := by
  let ev : UInt64 := (polynomial.bits >>> 52) &&& 0x7ff
  let fv : UInt64 := polynomial.bits &&& 0xfffffffffffff
  have hbits_lt63 : polynomial.bits.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hi (by decide)
  have hmag : polynomial.magnitude = polynomial.bits.toNat := by
    change polynomial.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbits_lt63]
  have hd : polynomial.bits.toNat = ev.toNat * 2 ^ 52 + fv.toNat := by
    have h := Conversion.fields64_decomposition polynomial
    rwa [hmag] at h
  have hf : fv.toNat < 2 ^ 52 := Conversion.fraction64_bound polynomial.bits
  have hev_lo : 1022 ≤ ev.toNat := Nat.le_of_not_lt fun hlt =>
    Nat.not_lt.mpr lo (hd ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hlt)) _)
        (by decide)))
  have hev_hi : ev.toNat ≤ 1023 := Nat.le_of_not_lt fun hlt =>
    Nat.not_lt.mpr hi (hd ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide)
      (Nat.mul_le_mul_right (2 ^ 52) hlt)) (Nat.le_add_right _ _))
  have hpoly := model_positive_normal_word polynomial hbits_lt63
    (Nat.lt_of_lt_of_le (by decide) hev_lo) (Nat.lt_of_le_of_lt hev_hi (by decide))
  let m : Nat := 2 ^ 52 + fv.toNat
  let e : Int := (ev.toNat : Int) - 1075
  have hm_lo : 2 ^ 52 ≤ m := Nat.le_add_right _ _
  have hm_hi : m < 2 ^ 53 := Nat.add_lt_add_left hf (2 ^ 52)
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by decide) hm_lo
  have he_lo : -53 ≤ e := Int.sub_le_sub_right (Int.ofNat_le.mpr hev_lo) 1075
  have he_hi : e ≤ -52 := Int.sub_le_sub_right (Int.ofNat_le.mpr hev_hi) 1075
  have hmin_le : -1074 ≤ e := Int.le_trans (by decide) he_lo
  have hmax_le : e ≤ 971 := Int.le_trans he_hi (by decide)
  have hsum_lo : -1074 ≤ e + exponent :=
    Int.le_trans (by decide) (Int.add_le_add he_lo hk)
  have hsum_hi : e + exponent ≤ 971 :=
    Int.le_trans (Int.add_le_add he_hi hk') (by decide)
  have hmul_eq : polynomial.mul (Portable.powerOfTwo exponent) =
      ⟨(Float.Model.pack (.finite .positive m (e + exponent) hm_pos)).toBits⟩ := by
    conv_lhs => rw [hpoly]
    exact binary64_scale_normal_model m e exponent hm_lo hm_hi hmin_le hmax_le
      (Int.le_trans (by decide) hk) (Int.le_trans hk' (by decide)) hsum_lo
  have hdec_poly : decoded64 polynomial = .finite .positive m e hm_pos := by
    conv_lhs => rw [hpoly]
    exact model_unpack_pack_normal .positive m e hm_lo hm_hi hmin_le hmax_le
  have hdec_mul : decoded64 (polynomial.mul (Portable.powerOfTwo exponent)) =
      .finite .positive m (e + exponent) hm_pos := by
    rw [hmul_eq]
    exact model_unpack_pack_normal .positive m (e + exponent) hm_lo hm_hi hsum_lo hsum_hi
  refine ⟨(model_decoded64_finite _).mp (by rw [hdec_mul]; rfl), ?_⟩
  unfold numerical64
  rw [hdec_mul, hdec_poly]
  simp only [unpackedValue, signCoefficient, one_mul, zpow_add₀ (two_ne_zero (α := ℚ)), mul_assoc]

theorem exp_admitted_wide_rel_error (value : Binary32)
    (admitted : Portable.expSaturation value = none) :
    let reduced := Portable.expReduce (Conversion.widen value)
    let wideResult := (Portable.expSeries reduced.2).mul (Portable.powerOfTwo reduced.1)
    wideResult.Finite ∧
      Portable.exp value = Conversion.narrow wideResult ∧
      |(numerical64 wideResult : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 value : ℝ) := by
  let reduced := Portable.expReduce (Conversion.widen value)
  let k : Int := reduced.1
  let r : Binary64 := reduced.2
  let poly : Binary64 := Portable.expSeries r
  let wideResult : Binary64 := poly.mul (Portable.powerOfTwo k)
  have hred := exp_admitted_reduction value admitted
  have hkLo : -151 ≤ k := hred.2.1
  have hkHi : k ≤ 129 := hred.2.2.1
  have hrFin : r.Finite := hred.2.2.2.1
  have hrBound_q : |numerical64 r| ≤ 349 / 1000 := hred.2.2.2.2.1
  have hrBound : |(numerical64 r : ℝ)| ≤ 349 / 1000 := by
    have h := q_cast_abs hrBound_q
    rwa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  have hredErr : |(numerical64 r : ℝ) - ((numerical32 value : ℝ) - (k : ℝ) * Real.log 2)| ≤
      (2 : ℝ) ^ (-52 : Int) := expReduce_error value admitted
  have hserContract := expSeries_contract r hrFin
    (hrBound_q.trans expC2.2.2.2.2.2.2.2.2.2.1)
  have hwords := exp_polynomial_words poly hserContract.1 hserContract.2.1 hserContract.2.2.1
  have hserErr := expSeries_error r hrFin hrBound
  have hscale := expScale_wide_exact poly k hwords.1 hwords.2.1 hkLo hkHi
  have hexp_eq : Portable.exp value = Conversion.narrow wideResult := by
    simp only [Portable.exp_eq_spec, admitted, Portable.expScale, wideResult, poly, k, r, reduced]
  refine ⟨hscale.1, hexp_eq, ?_⟩
  let rExact : ℝ := (numerical32 value : ℝ) - (k : ℝ) * Real.log 2
  let δ : ℝ := (numerical64 r : ℝ) - rExact
  have hcont : |Real.exp (numerical64 r : ℝ) - Real.exp rExact| ≤
      (2 : ℝ) ^ (-51 : Int) * Real.exp rExact := by
    have hsplit : Real.exp (numerical64 r : ℝ) - Real.exp rExact =
        Real.exp rExact * (Real.exp δ - 1) := by
      dsimp only [δ]; rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos rExact), mul_comm]
    have h2 : |Real.exp δ - 1| ≤ (2 : ℝ) ^ (-51 : Int) :=
      r_le_t (Real.abs_exp_sub_one_le (r_le_t hredErr expC2.2.2.2.2.2.2.2.2.2.2.1))
        (r_le_t (r_mul_l hredErr r2_nn) expC2.2.2.2.2.2.2.2.2.2.2.2.1)
    exact r_mul_r h2 (Real.exp_pos rExact).le
  have hrExact_lo : -35 / 100 ≤ rExact := by
    have h1 := (abs_le.mp hrBound).1
    have h2 : (numerical64 r : ℝ) - rExact ≤ 1 / 1000 :=
      r_le_t (abs_le.mp hredErr).2 expC2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 : -(349 / 1000 : ℝ) - 1 / 1000 ≤ rExact := by
      rw [sub_le_iff_le_add]
      exact r_le_t h1 (sub_le_iff_le_add'.mp h2)
    exact r_le_t expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3
  have hexp_rExact_lo : (65 / 100 : ℝ) ≤ Real.exp rExact :=
    r_le_t (r_le_t expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (r_add_le hrExact_lo le_rfl)) (Real.add_one_le_exp rExact)
  have hpoly_rel : |(numerical64 poly : ℝ) - Real.exp rExact| ≤
      (2 : ℝ) ^ (-41 : Int) * Real.exp rExact := by
    have hser_le : 26 / 100000000000000 ≤
        ((2 : ℝ) ^ (-41 : Int) - (2 : ℝ) ^ (-51 : Int)) * Real.exp rExact :=
      r_le_t expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (r_mul_l hexp_rExact_lo expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    rw [sub_mul] at hser_le
    exact (r_abs_tri (r_le_t hserErr.2 hser_le) hcont).trans_eq (sub_add_cancel _ _)
  have hwide_val : (numerical64 wideResult : ℝ) = (numerical64 poly : ℝ) * (2 : ℝ) ^ k := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hscale.2
    rwa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at h
  have hexp_x : Real.exp (numerical32 value : ℝ) = Real.exp rExact * (2 : ℝ) ^ k := by
    rw [← exp_zpow_log2 k, ← Real.exp_add, sub_add_cancel]
  rw [hwide_val, hexp_x, ← sub_mul, abs_mul, abs_of_pos (r_zpow_pos k)]
  have hmul := r_mul_r hpoly_rel (r_zpow_nn k)
  rwa [mul_assoc] at hmul

private theorem exp_below_upper_bound (x : ℝ) (hx : x ≤ 11629079 / 131072) :
    Real.exp x < (1 - 6 / 1000000) * (2 : ℝ) ^ (128 : Int) := by
  have h128 : (128 : ℝ) * ((6931471805 : ℝ) / 10000000000) < 128 * Real.log 2 :=
    mul_lt_mul_of_pos_left log2_bounds.1 expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpos_arg : 7 / 1000000 < -(x - 128 * Real.log 2) := by
    rw [neg_sub]
    have h1 := r_lt_t expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sub_lt_sub_right h128 _)
    exact lt_of_lt_of_le h1 (sub_le_sub_left hx _)
  have hexp_pos : 1 + 7 / 1000000 < Real.exp (-(x - 128 * Real.log 2)) :=
    lt_of_lt_of_le (add_lt_add_right hpos_arg 1)
      ((add_comm (-(x - 128 * Real.log 2)) 1) ▸ Real.add_one_le_exp _)
  have hexp_neg : Real.exp (x - 128 * Real.log 2) < 1 - 6 / 1000000 := by
    rw [show Real.exp (x - 128 * Real.log 2) = (Real.exp (-(x - 128 * Real.log 2)))⁻¹ by
      rw [Real.exp_neg, inv_inv]]
    exact r_lt_t (inv_strictAnti₀ expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hexp_pos)
      expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hexp_split : Real.exp x = Real.exp (x - 128 * Real.log 2) * (2 : ℝ) ^ (128 : Int) := by
    rw [← exp_zpow_log2 128, ← Real.exp_add, Int.cast_ofNat, sub_add_cancel]
  rw [hexp_split]
  exact mul_lt_mul_of_pos_right hexp_neg (r_zpow_pos 128)

private theorem exp_above_lower_bound (x : ℝ) (hx : 11629080 / 131072 ≤ x) :
    (1 + 2 / 10000000) * (2 : ℝ) ^ (128 : Int) < Real.exp x := by
  have h128 : 128 * Real.log 2 < (128 : ℝ) * ((6931471806 : ℝ) / 10000000000) :=
    mul_lt_mul_of_pos_left log2_bounds.2 expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiff : 2 / 10000000 < x - 128 * Real.log 2 :=
    lt_of_lt_of_le (r_lt_t expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (sub_lt_sub_left h128 _)) (sub_le_sub_right hx _)
  have hexp_gt : 1 + 2 / 10000000 < Real.exp (x - 128 * Real.log 2) :=
    lt_of_lt_of_le (add_lt_add_right hdiff 1)
      ((add_comm (x - 128 * Real.log 2) 1) ▸ Real.add_one_le_exp _)
  have hexp_split : Real.exp x = Real.exp (x - 128 * Real.log 2) * (2 : ℝ) ^ (128 : Int) := by
    rw [← exp_zpow_log2 128, ← Real.exp_add, Int.cast_ofNat, sub_add_cancel]
  rw [hexp_split]
  exact mul_lt_mul_of_pos_right hexp_gt (r_zpow_pos 128)

theorem exp_error (value : Binary32) (finite : value.Finite)
    (belowOverflow : value.key ≤ 0x42b17217) :
    (Portable.exp value).Finite ∧
      |(numerical32 (Portable.exp value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.exp value) : ℝ) ∧
      |(numerical32 (Portable.exp value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.exp value) : ℝ) := by
  have hx_le_q : numerical32 value ≤ 11629079 / 131072 := by
    rw [← exp_below_word_val.2.2]
    exact (numerical32_order value ⟨0x42b17217⟩ finite exp_below_word_val.1).mpr belowOverflow
  have hx_le : (numerical32 value : ℝ) ≤ 11629079 / 131072 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hx_le_q
    rwa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  cases hsat : Portable.expSaturation value with
  | some result =>
    have hnotNaN := Binary32.finite_not_nan value finite
    have hends := expSaturation_ends value
    rw [hsat] at hends
    simp only [hnotNaN, Bool.false_eq_true, ↓reduceIte] at hends
    have hlt_ovf : value.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
      rw [numerical32_less _ _ finite exp_overflow_word_val.1, decide_eq_true_eq,
        exp_overflow_word_val.2.2]
      exact lt_of_le_of_lt hx_le_q expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [hlt_ovf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hends
    have hexp_zero : Portable.exp value = .zero := by
      simp only [Portable.exp_eq_spec, hsat, hends.2]
    have hx_under_q : numerical32 value ≤ -104 := by
      have hnot := hends.1
      rw [Bool.not_eq_true', numerical32_less _ _ exp_underflow_word_val.1 finite,
        decide_eq_false_iff_not, exp_underflow_word_val.2] at hnot
      exact not_lt.mp hnot
    have hx_under : (numerical32 value : ℝ) ≤ -104 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hx_under_q
      rwa [Rat.cast_neg, Rat.cast_ofNat] at h
    have hexp_lt : Real.exp (numerical32 value : ℝ) < (2 : ℝ) ^ (-150 : Int) := by
      have h150 : (150 : ℝ) * Real.log 2 < (150 : ℝ) * ((6931471806 : ℝ) / 10000000000) :=
        mul_lt_mul_of_pos_left log2_bounds.2
          expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hlt_arg : (numerical32 value : ℝ) < ((-150 : Int) : ℝ) * Real.log 2 := by
        rw [Int.cast_neg, Int.cast_ofNat, neg_mul, lt_neg]
        have hneg := neg_le_neg hx_under
        rw [neg_neg] at hneg
        exact lt_of_lt_of_le h150
          (r_le_t expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hneg)
      exact (Real.exp_lt_exp.mpr hlt_arg).trans_eq (exp_zpow_log2 (-150))
    have hpos : 0 < Real.exp (numerical32 value : ℝ) := Real.exp_pos _
    have hce_exp : cexp Format.binary32 (Real.exp (numerical32 value : ℝ)) = -149 := by
      have hne : Real.exp (numerical32 value : ℝ) ≠ 0 := hpos.ne'
      have hbin_lt : binade (Real.exp (numerical32 value : ℝ)) < -150 := by
        have hlo := (binade_spec (Real.exp (numerical32 value : ℝ)) hne).1
        rw [abs_of_pos hpos] at hlo
        exact (zpow_lt_zpow_iff_right₀ one_lt_two).mp (lt_of_le_of_lt hlo hexp_lt)
      simp only [cexp, hne, ↓reduceIte, Format.targetExponent, Format.mantissaBits,
        Format.minExponent]
      change max (binade (Real.exp (numerical32 value : ℝ)) + 1 - (23 + 1)) (-149) = -149
      omega
    have hulp_exp : ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) =
        (2 : ℝ) ^ (-149 : Int) := by rw [ulp, hce_exp]
    have hzero_val : numerical32 (.zero : Binary32) = 0 := by decide
    have hulp_zero : ulp Format.binary32 (0 : ℝ) = (2 : ℝ) ^ (-149 : Int) := by
      rw [ulp, cexp_zero]; rfl
    have hhalf : (2 : ℝ) ^ (-150 : Int) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-149 : Int) := by
      rw [show (-150 : Int) = -1 + -149 from rfl, zpow_add₀ r2_ne, zpow_neg_one, one_div]
    have hErrBound : Real.exp (numerical32 value : ℝ) ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-149 : Int) := by
      rw [add_mul, ← hhalf]
      exact (lt_add_of_lt_of_pos hexp_lt (mul_pos (r_zpow_pos (-15)) (r_zpow_pos (-149)))).le
    rw [hexp_zero, hzero_val, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos hpos,
      hulp_exp, hulp_zero]
    exact ⟨ble_lt rfl, hErrBound, le_rfl, hErrBound⟩
  | none =>
    have hwide := exp_admitted_wide_rel_error value hsat
    let reduced := Portable.expReduce (Conversion.widen value)
    let wideResult := (Portable.expSeries reduced.2).mul (Portable.powerOfTwo reduced.1)
    have hwideFin : wideResult.Finite := hwide.1
    have hrel := hwide.2.2
    have hexp_ub := exp_below_upper_bound (numerical32 value : ℝ) hx_le
    have hwide_abs_lt : |(numerical64 wideResult : ℝ)| <
        (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      have hle1 : |(numerical64 wideResult : ℝ)| ≤
          (1 + (2 : ℝ) ^ (-41 : Int)) * Real.exp (numerical32 value : ℝ) := by
        rw [add_mul, one_mul, add_comm]
        exact r_abs_add_sub hrel (by rw [abs_of_pos (Real.exp_pos _)])
      have hlt2 := mul_lt_mul_of_pos_left hexp_ub (add_pos zero_lt_one (r_zpow_pos (-41)))
      have hle3 : (1 + (2 : ℝ) ^ (-41 : Int)) * ((1 - 6 / 1000000) * (2 : ℝ) ^ (128 : Int)) ≤
          (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
        rw [r_zpow_128, ← mul_assoc, ← mul_assoc]
        exact r_mul_r expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r_zpow_nn 127)
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt2 hle3)
    have hresFin := narrow_finite_of_abs_lt wideResult hwideFin hwide_abs_lt
    have hulp_pert : |(numerical64 wideResult : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) := by
      have habs := abs_le_two_pow_24_mul_ulp32 (Real.exp (numerical32 value : ℝ))
      rw [abs_of_pos (Real.exp_pos _)] at habs
      have h1 := r_le_t hrel (r_mul_l habs (r_zpow_nn (-41)))
      rw [← mul_assoc] at h1
      exact r_le_t h1 (r_mul_r
        expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (ulp_pos _ _).le)
    rw [hwide.2.1]
    refine ⟨hresFin, ?_⟩
    rw [narrow_roundNearestEven wideResult hwideFin hresFin]
    exact roundNearestEven_perturbed_ulp Format.binary32
      (numerical64 wideResult : ℝ) (Real.exp (numerical32 value : ℝ))
      ((2 : ℝ) ^ (-15 : Int)) (r_zpow_nn (-15))
      expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hulp_pert

theorem exp_overflow_exact (value : Binary32) (finite : value.Finite)
    (atOverflow : 0x42b17218 ≤ value.key) :
    Portable.exp value = ⟨0x7f800000⟩ ∧
      (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) <
        Real.exp (numerical32 value : ℝ) := by
  have hx_ge_q : 11629080 / 131072 ≤ numerical32 value := by
    rw [← exp_above_word_val.2.2]
    exact (numerical32_order ⟨0x42b17218⟩ value exp_above_word_val.1 finite).mpr atOverflow
  have hx_ge : (11629080 / 131072 : ℝ) ≤ (numerical32 value : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hx_ge_q
    rwa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  have hexp_lb := exp_above_lower_bound (numerical32 value : ℝ) hx_ge
  have hexp_gt_thresh : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) <
      Real.exp (numerical32 value : ℝ) := by
    have hle : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤
        (1 + 2 / 10000000) * (2 : ℝ) ^ (128 : Int) := by
      rw [r_zpow_128, ← mul_assoc]
      exact r_mul_r
        expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (r_zpow_nn 127)
    exact lt_of_le_of_lt hle hexp_lb
  refine ⟨?_, hexp_gt_thresh⟩
  cases hsat : Portable.expSaturation value with
  | some result =>
    have hnotNaN := Binary32.finite_not_nan value finite
    have hends := expSaturation_ends value
    rw [hsat] at hends
    simp only [hnotNaN, Bool.false_eq_true, ↓reduceIte] at hends
    have hgt_under : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = true := by
      rw [numerical32_less _ _ exp_underflow_word_val.1 finite, decide_eq_true_eq,
        exp_underflow_word_val.2]
      exact lt_of_lt_of_le
        expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx_ge_q
    rw [show Portable.exp value = result by simp only [Portable.exp_eq_spec, hsat]]
    split at hends
    · exact hends
    · rw [hgt_under] at hends
      exact False.elim (Bool.noConfusion hends.1)
  | none =>
    have hwide := exp_admitted_wide_rel_error value hsat
    let reduced := Portable.expReduce (Conversion.widen value)
    let wideResult := (Portable.expSeries reduced.2).mul (Portable.powerOfTwo reduced.1)
    have hwide_ge : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤
        (numerical64 wideResult : ℝ) := by
      have h1 : (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp (numerical32 value : ℝ) ≤
          (numerical64 wideResult : ℝ) := by
        rw [sub_mul, one_mul]
        have hadd := add_le_add_right (abs_le.mp hwide.2.2).1 (Real.exp (numerical32 value : ℝ))
        rwa [← sub_eq_add_neg, add_sub_cancel] at hadd
      have h2 := r_mul_l hexp_lb.le
        expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h3 : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤
          (1 - (2 : ℝ) ^ (-41 : Int)) * ((1 + 2 / 10000000) * (2 : ℝ) ^ (128 : Int)) := by
        rw [r_zpow_128, ← mul_assoc, ← mul_assoc]
        exact r_mul_r
          expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (r_zpow_nn 127)
      exact r_le_t h3 (r_le_t h2 h1)
    rw [hwide.2.1]
    exact narrow_overflow_pos wideResult hwide.1 hwide_ge

theorem exp_error_one_ulp (value : Binary32) (finite : value.Finite)
    (belowOverflow : value.key ≤ 0x42b17217) :
    (Portable.exp value).Finite ∧
      |(numerical32 (Portable.exp value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.exp value) : ℝ) :=
  have h := exp_error value finite belowOverflow
  ⟨h.1, r_le_t h.2.2.2 (mul_le_of_le_one_left (ulp_pos _ _).le
    expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩

theorem exp_admitted_error (value : Binary32) (finite : value.Finite)
    (nonpositive : numerical32 value ≤ 0) :
    (Portable.exp value).Finite ∧
      |(numerical32 (Portable.exp value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.exp value) : ℝ) ∧
      |(numerical32 (Portable.exp value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.exp value) : ℝ) :=
  exp_error value finite ((numerical32_order value ⟨0x42b17217⟩ finite exp_below_word_val.1).mp
    (exp_below_word_val.2.2 ▸ nonpositive.trans
      expC2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))

end AcornVerif.PortableExpError
