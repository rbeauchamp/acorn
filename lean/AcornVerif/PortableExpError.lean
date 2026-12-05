module

public import AcornVerif.PortableErrorBase
public import AcornVerif.CurrentPortable
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

open Acorn
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentIntervals AcornVerif.CurrentExponential
open AcornVerif.CurrentReduction AcornVerif.CurrentSeries AcornVerif.CurrentRounding
open AcornVerif.CurrentPortable AcornVerif.PortableErrorBase

namespace AcornVerif.PortableExpError

theorem log2_bounds :
    (6931471805 : ℝ) / 10000000000 < Real.log 2 ∧
      Real.log 2 < (6931471806 : ℝ) / 10000000000 := by
  have herr := ln2_constants_error
  rw [ln2Hi_value, ln2Lo_value, abs_le] at herr
  have hloR : (6931471805 : ℝ) / 10000000000 <
      ((2977044471 / 4294967296 : ℚ) : ℝ) +
        ((7382048951581815 / 38685626227668133590597632 : ℚ) : ℝ) -
        (2 : ℝ) ^ (-85 : Int) := by
    push_cast; norm_num
  have hhiR :
      ((2977044471 / 4294967296 : ℚ) : ℝ) +
        ((7382048951581815 / 38685626227668133590597632 : ℚ) : ℝ) + (2 : ℝ) ^ (-85 : Int) <
        (6931471806 : ℝ) / 10000000000 := by
    push_cast; norm_num
  exact ⟨lt_of_lt_of_le hloR (sub_le_comm.mp herr.2),
    lt_of_le_of_lt (neg_le_sub_iff_le_add.mp herr.1) hhiR⟩

theorem exp_zpow_log2 (k : Int) : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log zero_lt_two, zpow_negSucc]

private theorem exp_below_word_val :
    (⟨0x42b17217⟩ : Binary32).Finite ∧
      (⟨0x42b17217⟩ : Binary32).key = 0x42b17217 ∧
      numerical32 ⟨0x42b17217⟩ = 11629079 / 131072 := by
  refine ⟨by decide, rfl, ?_⟩
  change (1 : ℚ) * 11629079 * (2 : ℚ) ^ (-17 : Int) = _
  norm_num

private theorem exp_above_word_val :
    (⟨0x42b17218⟩ : Binary32).Finite ∧
      (⟨0x42b17218⟩ : Binary32).key = 0x42b17218 ∧
      numerical32 ⟨0x42b17218⟩ = 11629080 / 131072 := by
  refine ⟨by decide, rfl, ?_⟩
  change (1 : ℚ) * 11629080 * (2 : ℚ) ^ (-17 : Int) = _
  norm_num

private theorem exp_overflow_word_val :
    (⟨Acorn.Constants.expOverflowBits⟩ : Binary32).Finite ∧
      (⟨Acorn.Constants.expOverflowBits⟩ : Binary32).key = 0x42b20000 ∧
      numerical32 ⟨Acorn.Constants.expOverflowBits⟩ = 89 := by
  refine ⟨by decide, rfl, ?_⟩
  change (1 : ℚ) * 11665408 * (2 : ℚ) ^ (-17 : Int) = _
  norm_num

private theorem exp_underflow_word_val :
    (⟨Acorn.Constants.expUnderflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expUnderflowBits⟩ = -104 := by
  refine ⟨by decide, ?_⟩
  change (-1 : ℚ) * 13631488 * (2 : ℚ) ^ (-17 : Int) = _
  norm_num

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
    rw [numerical32_less _ _ exp_underflow_word_val.1 hvalFin, decide_eq_true_eq,
      exp_underflow_word_val.2] at h
    exact h
  have hxHi_q : numerical32 value < 89 := by
    have h := hends.2.2
    rw [numerical32_less _ _ hvalFin exp_overflow_word_val.1, decide_eq_true_eq,
      exp_overflow_word_val.2.2] at h
    exact h
  let wide : Binary64 := Conversion.widen value
  let k : Int := (Portable.expReduce wide).1
  let r : Binary64 := (Portable.expReduce wide).2
  have hkLo : -151 ≤ k := hred.2.1
  have hkHi : k ≤ 129 := hred.2.2.1
  have hrFin : r.Finite := hred.2.2.2.1
  have hrBound_q : |numerical64 r| ≤ 349 / 1000 := hred.2.2.2.2.1
  have hrBound : |(numerical64 r : ℝ)| ≤ 349 / 1000 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hrBound_q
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
    rw [abs_le]
    exact ⟨by exact_mod_cast hkLo, by exact_mod_cast (by omega : k ≤ 151)⟩
  have hk_abs_r : |(k : ℝ)| ≤ 151 := by exact_mod_cast hk_abs_q
  have hscaledFin : scaled.Finite := ofInt_finite k (by omega)
  have hscaledVal : numerical64 scaled = (k : ℚ) := numerical64_ofInt k (by omega)
  have hHiExact := ln2Hi_mul_exact k (by omega)
  have hHiFin : highProd.Finite := hHiExact.1
  have hHiVal : numerical64 highProd = (k : ℚ) * numerical64 Portable.ln2Hi := hHiExact.2
  have hLoFin_c : Portable.ln2Lo.Finite := reduction_constants.2.2.1
  have hLoBound_q : |numerical64 scaled * numerical64 Portable.ln2Lo| ≤ 1 / 16777216 := by
    rw [hscaledVal, ln2Lo_value, abs_mul]
    have h1 : |(7382048951581815 / 38685626227668133590597632 : ℚ)| ≤ 1 / 4294967296 := by
      norm_num
    calc
      _ ≤ 151 * (1 / 4294967296) := mul_le_mul hk_abs_q h1 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 16777216 := by norm_num
  have hLowProof := binary64_mul_finite_error scaled Portable.ln2Lo hscaledFin hLoFin_c
    (le_trans hLoBound_q (by norm_num))
  have hLowFin : lowProd.Finite := hLowProof.1
  have hLowRound := binary64_mul_roundNearestEven scaled Portable.ln2Lo hscaledFin hLoFin_c hLowFin
  have hLowBound_r : |(numerical64 scaled : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤
      (2 : ℝ) ^ (-24 : Int) := by
    have hq : |(numerical64 scaled : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤ 1 / 16777216 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hLoBound_q
    rw [show (2 : ℝ) ^ (-24 : Int) = 1 / 16777216 by norm_num]
    exact hq
  have hLowErr : |(numerical64 lowProd : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤
      (2 : ℝ) ^ (-76 : Int) / 2 := by
    rw [hLowRound]
    have h := roundAt64_local _ (-24) hLowBound_r (by omega)
    rw [hscaledVal, Rat.cast_intCast] at h ⊢
    simpa only [show (-24 : Int) - 52 = -76 by omega] using h
  have hLowAbs : |(numerical64 lowProd : ℝ)| ≤ 1 / 1000 := by
    have htri := abs_add_le
      ((numerical64 lowProd : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ))
      ((k : ℝ) * (numerical64 Portable.ln2Lo : ℝ))
    rw [sub_add_cancel] at htri
    have hklo : |(k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤ (2 : ℝ) ^ (-24 : Int) := by
      rw [hscaledVal, Rat.cast_intCast] at hLowBound_r
      exact hLowBound_r
    have h76 : (2 : ℝ) ^ (-76 : Int) / 2 ≤ (2 : ℝ) ^ (-24 : Int) :=
      le_trans (half_le_self (zpow_nonneg zero_le_two _))
        (zpow_le_zpow_right₀ one_le_two (by decide))
    have hnum : (2 : ℝ) ^ (-24 : Int) + (2 : ℝ) ^ (-24 : Int) ≤ 1 / 1000 := by norm_num
    exact le_trans htri (le_trans (add_le_add (le_trans hLowErr h76) hklo) hnum)
  have hInterMag_q : |numerical64 wide - numerical64 highProd| ≤ 256 := by
    rw [hwideVal, hHiVal, ln2Hi_value]
    have hx_abs : |numerical32 value| ≤ 104 :=
      abs_le.mpr ⟨le_of_lt hxLo_q, by linarith only [hxHi_q]⟩
    have hhi_abs : |(k : ℚ) * (2977044471 / 4294967296)| ≤ 151 := by
      rw [abs_mul]
      calc
        _ ≤ 151 * 1 := mul_le_mul hk_abs_q (by norm_num) (abs_nonneg _) (by norm_num)
        _ = 151 := mul_one _
    have htri := abs_add_le (numerical32 value) (-((k : ℚ) * (2977044471 / 4294967296)))
    rw [← sub_eq_add_neg, abs_neg] at htri
    linarith only [htri, hx_abs, hhi_abs]
  have hInterProof := binary64_sub_finite_error wide highProd hwideFin hHiFin
    (le_trans hInterMag_q (by norm_num))
  have hInterFin : inter.Finite := hInterProof.1
  have hInterCoarse_q : |numerical64 inter| ≤ 257 := by
    have htri := abs_add_le
      (numerical64 inter - (numerical64 wide - numerical64 highProd))
      (numerical64 wide - numerical64 highProd)
    rw [sub_add_cancel] at htri
    have hErr1 : |numerical64 inter - (numerical64 wide - numerical64 highProd)| ≤ 1 :=
      le_trans hInterProof.2 (by norm_num)
    linarith only [htri, hErr1, hInterMag_q]
  have hSubMag_q : |numerical64 inter - numerical64 lowProd| ≤ 258 := by
    have hlow_q : |numerical64 lowProd| ≤ 1 := by
      have h : |(numerical64 lowProd : ℝ)| ≤ 1 := le_trans hLowAbs (by norm_num)
      exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact h)
    have htri := abs_add_le (numerical64 inter) (-numerical64 lowProd)
    rw [← sub_eq_add_neg, abs_neg] at htri
    linarith only [htri, hInterCoarse_q, hlow_q]
  have hRemCoarse := binary64_sub_finite_error inter lowProd hInterFin hLowFin
    (le_trans hSubMag_q (by norm_num))
  have hRemCoarse_r : |(numerical64 r : ℝ) -
      ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))| ≤ 1 / 1000 := by
    rw [hr_eq]
    have hq : |numerical64 (inter.sub lowProd) - (numerical64 inter - numerical64 lowProd)| ≤
        1 / 1000 := le_trans hRemCoarse.2 (by norm_num)
    simpa using (Rat.cast_le (K := ℝ)).mpr hq
  have hInterSmall : |(numerical64 inter : ℝ)| ≤ 351 / 1000 := by
    have hdecomp : (numerical64 inter : ℝ) =
        (numerical64 r : ℝ) -
        ((numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))) +
        (numerical64 lowProd : ℝ) := by ring
    have ht1 := abs_add_le
      ((numerical64 r : ℝ) -
        ((numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))))
      (numerical64 lowProd : ℝ)
    have ht2 := abs_add_le (numerical64 r : ℝ)
      (-((numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))))
    rw [← sub_eq_add_neg, abs_neg] at ht2
    rw [hdecomp]
    linarith only [ht1, ht2, hrBound, hRemCoarse_r, hLowAbs]
  have hInterExactSmall : |(numerical64 wide : ℝ) - (numerical64 highProd : ℝ)| ≤
      (2 : ℝ) ^ (-1 : Int) := by
    have hco : |(numerical64 inter : ℝ) -
        ((numerical64 wide : ℝ) - (numerical64 highProd : ℝ))| ≤ 1 / 1000 := by
      have hq : |numerical64 inter - (numerical64 wide - numerical64 highProd)| ≤ 1 / 1000 :=
        le_trans hInterProof.2 (by norm_num)
      simpa using (Rat.cast_le (K := ℝ)).mpr hq
    have htri := abs_add_le (numerical64 inter : ℝ)
      (-((numerical64 inter : ℝ) - ((numerical64 wide : ℝ) - (numerical64 highProd : ℝ))))
    have hsub : (numerical64 inter : ℝ) +
        -((numerical64 inter : ℝ) - ((numerical64 wide : ℝ) - (numerical64 highProd : ℝ))) =
        (numerical64 wide : ℝ) - (numerical64 highProd : ℝ) := by ring
    rw [hsub, abs_neg] at htri
    rw [show (2 : ℝ) ^ (-1 : Int) = 1 / 2 by norm_num]
    linarith only [htri, hInterSmall, hco]
  have hInterRound := binary64_sub_roundNearestEven wide highProd hwideFin hHiFin hInterFin
  have hInterErr : |(numerical64 inter : ℝ) -
      ((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ))| ≤
      (2 : ℝ) ^ (-53 : Int) / 2 := by
    have h := roundAt64_local _ (-1) hInterExactSmall (by omega)
    rw [← hInterRound, hwideVal, hHiVal] at h
    push_cast at h
    exact h
  have hSubSmall :
      |(numerical64 inter : ℝ) - (numerical64 lowProd : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) := by
    have htri := abs_add_le (numerical64 inter : ℝ) (-(numerical64 lowProd : ℝ))
    rw [← sub_eq_add_neg, abs_neg] at htri
    rw [show (2 : ℝ) ^ (-1 : Int) = 1 / 2 by norm_num]
    linarith only [htri, hInterSmall, hLowAbs]
  have hRemRound := binary64_sub_roundNearestEven inter lowProd hInterFin hLowFin
    (hr_eq ▸ hrFin)
  have hRemErr : |(numerical64 r : ℝ) -
      ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))| ≤ (2 : ℝ) ^ (-53 : Int) / 2 := by
    rw [hr_eq, hRemRound]
    exact roundAt64_local _ (-1) hSubSmall (by omega)
  have hConstErr : |(k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ) +
      (numerical64 Portable.ln2Lo : ℝ) - Real.log 2)| ≤ 151 * (2 : ℝ) ^ (-85 : Int) := by
    rw [abs_mul]
    exact mul_le_mul hk_abs_r ln2_constants_error (abs_nonneg _) (by norm_num)
  have hdecomp :
      (numerical64 r : ℝ) - ((numerical32 value : ℝ) - (k : ℝ) * Real.log 2) =
        ((numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))) +
        ((numerical64 inter : ℝ) -
          ((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ))) +
        (-((numerical64 lowProd : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ))) +
        (-((k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ) +
          (numerical64 Portable.ln2Lo : ℝ) - Real.log 2))) := by ring
  have ht1 := abs_add_le
    (((numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))) +
      ((numerical64 inter : ℝ) -
        ((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ))) +
      (-((numerical64 lowProd : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ))))
    (-((k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ) +
      (numerical64 Portable.ln2Lo : ℝ) - Real.log 2)))
  have ht2 := abs_add_le
    (((numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))) +
      ((numerical64 inter : ℝ) -
        ((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ))))
    (-((numerical64 lowProd : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)))
  have ht3 := abs_add_le
    ((numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ)))
    ((numerical64 inter : ℝ) -
      ((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ)))
  rw [abs_neg] at ht1 ht2
  change |(numerical64 r : ℝ) - ((numerical32 value : ℝ) - (k : ℝ) * Real.log 2)| ≤ _
  rw [hdecomp]
  have hsum_num : (2 : ℝ) ^ (-53 : Int) / 2 + (2 : ℝ) ^ (-53 : Int) / 2 +
      (2 : ℝ) ^ (-76 : Int) / 2 + 151 * (2 : ℝ) ^ (-85 : Int) ≤ (2 : ℝ) ^ (-52 : Int) := by
    have h1 : (2 : ℝ) ^ (-53 : Int) / 2 + (2 : ℝ) ^ (-53 : Int) / 2 = (2 : ℝ) ^ (-53 : Int) :=
      add_halves _
    have h2 : (2 : ℝ) ^ (-76 : Int) / 2 ≤ (2 : ℝ) ^ (-54 : Int) :=
      le_trans (half_le_self (zpow_nonneg zero_le_two _))
        (zpow_le_zpow_right₀ one_le_two (by decide))
    have h3 : 151 * (2 : ℝ) ^ (-85 : Int) ≤ (2 : ℝ) ^ (-54 : Int) := by
      calc 151 * (2 : ℝ) ^ (-85 : Int)
          ≤ (2 : ℝ) ^ (8 : Int) * (2 : ℝ) ^ (-85 : Int) :=
            mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_two _)
        _ = (2 : ℝ) ^ (-77 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
        _ ≤ (2 : ℝ) ^ (-54 : Int) := zpow_le_zpow_right₀ one_le_two (by decide)
    have h4 : (2 : ℝ) ^ (-54 : Int) + (2 : ℝ) ^ (-54 : Int) = (2 : ℝ) ^ (-53 : Int) := by
      rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; rfl
    have h5 : (2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ (-53 : Int) = (2 : ℝ) ^ (-52 : Int) := by
      rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; rfl
    rw [h1, add_assoc]
    exact le_trans (add_le_add le_rfl (add_le_add h2 h3)) (by rw [h4, h5])
  have htot :
      |(numerical64 r : ℝ) - ((numerical64 inter : ℝ) - (numerical64 lowProd : ℝ))| +
      |(numerical64 inter : ℝ) -
        ((numerical32 value : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ))| +
      |(numerical64 lowProd : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| +
      |(k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ) +
        (numerical64 Portable.ln2Lo : ℝ) - Real.log 2)| ≤
      (2 : ℝ) ^ (-53 : Int) / 2 + (2 : ℝ) ^ (-53 : Int) / 2 +
      (2 : ℝ) ^ (-76 : Int) / 2 + 151 * (2 : ℝ) ^ (-85 : Int) :=
    add_le_add (add_le_add (add_le_add hRemErr hInterErr) hLowErr) hConstErr
  exact le_trans ht1 (le_trans (add_le_add ht2 le_rfl)
    (le_trans (add_le_add (add_le_add ht3 le_rfl) le_rfl) (le_trans htot hsum_num)))

private def expDenoms : List UInt64 :=
  [3628800, 362880, 40320, 5040, 720, 120, 24, 6, 2, 1, 1]

private theorem expCoefficients_eq_map :
    Portable.expCoefficients = expDenoms.map Portable.coefficient := rfl

private theorem evalHorner_exp_eq (u : ℝ) :
    evalHorner u 0 (expDenoms.map (fun d : UInt64 => (1 : ℝ) / (d.toNat : ℝ))) =
      ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ) := by
  simp only [evalHorner, expDenoms, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num
  ring

theorem expSeries_error (r : Binary64) (rFin : r.Finite)
    (rBound : |(numerical64 r : ℝ)| ≤ 349 / 1000) :
    (Portable.expSeries r).Finite ∧
      |(numerical64 (Portable.expSeries r) : ℝ) - Real.exp (numerical64 r : ℝ)| ≤
        26 / 100000000000000 := by
  set u : ℝ := (numerical64 r : ℝ)
  have hdenoms : ∀ d ∈ expDenoms, 1 ≤ d.toNat ∧ d.toNat < 2 ^ 53 := by
    intro d hd
    simp only [expDenoms, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcs := forall₂_coefficients expDenoms hdenoms
  rw [← expCoefficients_eq_map] at hcs
  have hhorner := hornerFrom_error r u Portable.expCoefficients
    (expDenoms.map (fun d : UInt64 => (1 : ℝ) / (d.toNat : ℝ)))
    (349 / 1000) (8 / 5) (1 + (2 : ℝ) ^ (-53 : Int)) 0 ((2 : ℝ) ^ (-53 : Int)) 0 1
    rFin (by norm_num) (by norm_num) (by positivity) rBound rBound
    (by simp [u]) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hcs
  rw [← Portable.expSeries_eq, evalHorner_exp_eq] at hhorner
  have htrunc := Real.exp_bound (le_trans rBound (by norm_num : (349 / 1000 : ℝ) ≤ 1))
    (by decide : 0 < 11)
  have hu11 : |u| ^ 11 ≤ (349 / 1000 : ℝ) ^ 11 :=
    pow_le_pow_left₀ (abs_nonneg u) rBound 11
  have htrunc_num : |Real.exp u - ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)| ≤
      256 / 1000000000000000 := by
    refine le_trans htrunc ?_
    have hfac : ((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ)) =
        12 / (39916800 * 11) := by
      have h11 : Nat.factorial 11 = 39916800 := by decide
      rw [h11]
      norm_num
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_right hu11 (by norm_num : (0 : ℝ) ≤ 12 / (39916800 * 11))
    exact le_trans hmul (by norm_num)
  have hhorner_num : |(numerical64 (Portable.expSeries r) : ℝ) -
      ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)| ≤ (2 : ℝ) ^ (-50 : Int) :=
    le_trans hhorner.2.2 (by norm_num)
  refine ⟨hhorner.1, ?_⟩
  have htri := abs_add_le
    ((numerical64 (Portable.expSeries r) : ℝ) - ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ))
    (-(Real.exp u - ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)))
  have hsub :
      ((numerical64 (Portable.expSeries r) : ℝ) -
          ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)) +
        (-(Real.exp u - ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ))) =
        (numerical64 (Portable.expSeries r) : ℝ) - Real.exp u := by ring
  rw [hsub, abs_neg] at htri
  have htot : (2 : ℝ) ^ (-50 : Int) + 256 / 1000000000000000 ≤ 26 / 100000000000000 := by
    norm_num
  exact le_trans htri (le_trans (add_le_add hhorner_num htrunc_num) htot)

theorem expScale_wide_exact (polynomial : Binary64) (exponent : Int)
    (lo : 0x3fe0000000000000 ≤ polynomial.bits.toNat)
    (hi : polynomial.bits.toNat ≤ 0x3ff8000000000000)
    (hk : -151 ≤ exponent) (hk' : exponent ≤ 129) :
    (polynomial.mul (Portable.powerOfTwo exponent)).Finite ∧
      numerical64 (polynomial.mul (Portable.powerOfTwo exponent)) =
        numerical64 polynomial * (2 : ℚ) ^ exponent := by
  let ev : UInt64 := (polynomial.bits >>> 52) &&& 0x7ff
  let fv : UInt64 := polynomial.bits &&& 0xfffffffffffff
  have hmag : polynomial.magnitude = polynomial.bits.toNat := by
    change polynomial.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : polynomial.bits.toNat = ev.toNat * 2 ^ 52 + fv.toNat := by
    have h := Conversion.fields64_decomposition polynomial
    rw [hmag] at h
    exact h
  have hf : fv.toNat < 2 ^ 52 := Conversion.fraction64_bound polynomial.bits
  have hev : 1022 ≤ ev.toNat ∧ ev.toNat ≤ 1023 := by omega
  have hpoly := model_positive_normal_word polynomial (by omega)
    (by change 0 < ev.toNat; omega) (by change ev.toNat < 2047; omega)
  let m : Nat := 2 ^ 52 + fv.toNat
  let e : Int := (ev.toNat : Int) - 1075
  have hpoly_eq : polynomial = ⟨(Float.Model.pack (.finite .positive m e (by omega))).toBits⟩ :=
    hpoly
  have hmul_eq : polynomial.mul (Portable.powerOfTwo exponent) =
      ⟨(Float.Model.pack (.finite .positive m (e + exponent) (by omega))).toBits⟩ := by
    conv_lhs => rw [hpoly_eq]
    exact binary64_scale_normal_model m e exponent (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hdec_poly : decoded64 polynomial = .finite .positive m e (by omega) := by
    conv_lhs => rw [hpoly_eq]
    exact model_unpack_pack_normal .positive m e (by omega) (by omega) (by omega) (by omega)
  have hdec_mul : decoded64 (polynomial.mul (Portable.powerOfTwo exponent)) =
      .finite .positive m (e + exponent) (by omega) := by
    rw [hmul_eq]
    exact model_unpack_pack_normal .positive m (e + exponent) (by omega) (by omega)
      (by omega) (by omega)
  have hmulFin : (polynomial.mul (Portable.powerOfTwo exponent)).Finite := by
    apply (model_decoded64_finite _).mp
    rw [hdec_mul]
    rfl
  refine ⟨hmulFin, ?_⟩
  unfold numerical64
  rw [hdec_mul, hdec_poly]
  simp only [unpackedValue, signCoefficient, one_mul, zpow_add₀ (two_ne_zero (α := ℚ))]
  ring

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
    simpa using (Rat.cast_le (K := ℝ)).mpr hrBound_q
  have hredErr : |(numerical64 r : ℝ) - ((numerical32 value : ℝ) - (k : ℝ) * Real.log 2)| ≤
      (2 : ℝ) ^ (-52 : Int) := expReduce_error value admitted
  have hserContract := expSeries_contract r hrFin (le_trans hrBound_q (by norm_num))
  have hwords := exp_polynomial_words poly hserContract.1 hserContract.2.1 hserContract.2.2.1
  have hserErr := expSeries_error r hrFin hrBound
  have hscale := expScale_wide_exact poly k hwords.1 hwords.2.1 hkLo hkHi
  have hexp_eq : Portable.exp value = Conversion.narrow wideResult := by
    simp only [Portable.exp_eq_spec, admitted, Portable.expScale, wideResult, poly, k, r, reduced]
  refine ⟨hscale.1, hexp_eq, ?_⟩
  set rExact : ℝ := (numerical32 value : ℝ) - (k : ℝ) * Real.log 2
  set δ : ℝ := (numerical64 r : ℝ) - rExact
  have hδ_le1 : |δ| ≤ 1 := le_trans hredErr (by norm_num)
  have hcont_one := Real.abs_exp_sub_one_le hδ_le1
  have hcont : |Real.exp (numerical64 r : ℝ) - Real.exp rExact| ≤
      (2 : ℝ) ^ (-51 : Int) * Real.exp rExact := by
    have hsplit : Real.exp (numerical64 r : ℝ) - Real.exp rExact =
        Real.exp rExact * (Real.exp δ - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      dsimp [δ]
      ring
    rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos rExact), mul_comm]
    have h2 : |Real.exp δ - 1| ≤ (2 : ℝ) ^ (-51 : Int) := by
      calc
        |Real.exp δ - 1| ≤ 2 * |δ| := hcont_one
        _ ≤ 2 * (2 : ℝ) ^ (-52 : Int) := mul_le_mul_of_nonneg_left hredErr zero_le_two
        _ = (2 : ℝ) ^ (-51 : Int) := by rw [← zpow_one_add₀ two_ne_zero]; rfl
    exact mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos rExact))
  have hrExact_lo : -35 / 100 ≤ rExact := by
    have h1 := (abs_le.mp hrBound).1
    have h2 : (numerical64 r : ℝ) - rExact ≤ 1 / 1000 :=
      le_trans (abs_le.mp hredErr).2 (by norm_num)
    linarith only [h1, h2]
  have hexp_rExact_lo : (65 / 100 : ℝ) ≤ Real.exp rExact := by
    have h1 := Real.add_one_le_exp rExact
    linarith only [h1, hrExact_lo]
  have hpoly_rel : |(numerical64 poly : ℝ) - Real.exp rExact| ≤
      (2 : ℝ) ^ (-41 : Int) * Real.exp rExact := by
    have htri := abs_add_le
      ((numerical64 poly : ℝ) - Real.exp (numerical64 r : ℝ))
      (Real.exp (numerical64 r : ℝ) - Real.exp rExact)
    have hsub : ((numerical64 poly : ℝ) - Real.exp (numerical64 r : ℝ)) +
        (Real.exp (numerical64 r : ℝ) - Real.exp rExact) =
        (numerical64 poly : ℝ) - Real.exp rExact := by ring
    rw [hsub] at htri
    have hser_le : 26 / 100000000000000 ≤
        ((2 : ℝ) ^ (-41 : Int) - (2 : ℝ) ^ (-51 : Int)) * Real.exp rExact := by
      have hnum : (26 / 100000000000000 : ℝ) ≤
          ((2 : ℝ) ^ (-41 : Int) - (2 : ℝ) ^ (-51 : Int)) * (65 / 100) := by norm_num
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-41 : Int) - (2 : ℝ) ^ (-51 : Int) := by norm_num
      exact le_trans hnum (mul_le_mul_of_nonneg_left hexp_rExact_lo hpos)
    rw [sub_mul] at hser_le
    calc
      |(numerical64 poly : ℝ) - Real.exp rExact| ≤
          |(numerical64 poly : ℝ) - Real.exp (numerical64 r : ℝ)| +
            |Real.exp (numerical64 r : ℝ) - Real.exp rExact| := htri
      _ ≤ ((2 : ℝ) ^ (-41 : Int) * Real.exp rExact -
            (2 : ℝ) ^ (-51 : Int) * Real.exp rExact) +
            (2 : ℝ) ^ (-51 : Int) * Real.exp rExact :=
        add_le_add (le_trans hserErr.2 hser_le) hcont
      _ = (2 : ℝ) ^ (-41 : Int) * Real.exp rExact := sub_add_cancel _ _
  have hwide_val : (numerical64 wideResult : ℝ) = (numerical64 poly : ℝ) * (2 : ℝ) ^ k := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hscale.2
    simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] using h
  have hexp_x : Real.exp (numerical32 value : ℝ) = Real.exp rExact * (2 : ℝ) ^ k := by
    rw [← exp_zpow_log2 k, ← Real.exp_add]
    congr 1
    dsimp [rExact]
    ring
  rw [hwide_val, hexp_x, ← sub_mul, abs_mul, abs_of_pos (zpow_pos (zero_lt_two (α := ℝ)) k)]
  have hmul := mul_le_mul_of_nonneg_right hpoly_rel (zpow_nonneg zero_le_two k)
  rwa [mul_assoc] at hmul

private theorem exp_below_upper_bound (x : ℝ) (hx : x ≤ 11629079 / 131072) :
    Real.exp x < (1 - 6 / 1000000) * (2 : ℝ) ^ (128 : Int) := by
  have hlog2_lo := log2_bounds.1
  have hdiff : x - 128 * Real.log 2 < -7 / 1000000 := by linarith only [hx, hlog2_lo]
  have hpos_arg : 7 / 1000000 < -(x - 128 * Real.log 2) := by linarith only [hdiff]
  have hexp_pos : 1 + 7 / 1000000 < Real.exp (-(x - 128 * Real.log 2)) := by
    have h1 := Real.add_one_le_exp (-(x - 128 * Real.log 2))
    linarith only [h1, hpos_arg]
  have hexp_neg : Real.exp (x - 128 * Real.log 2) < 1 - 6 / 1000000 := by
    have hinv : Real.exp (x - 128 * Real.log 2) = (Real.exp (-(x - 128 * Real.log 2)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [hinv]
    have h1 : (Real.exp (-(x - 128 * Real.log 2)))⁻¹ < (1 + 7 / 1000000)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hexp_pos
    exact lt_trans h1 (by norm_num)
  have hexp_split : Real.exp x = Real.exp (x - 128 * Real.log 2) * (2 : ℝ) ^ (128 : Int) := by
    rw [← exp_zpow_log2 128, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_split]
  exact mul_lt_mul_of_pos_right hexp_neg (zpow_pos zero_lt_two 128)

private theorem exp_above_lower_bound (x : ℝ) (hx : 11629080 / 131072 ≤ x) :
    (1 + 2 / 10000000) * (2 : ℝ) ^ (128 : Int) < Real.exp x := by
  have hlog2_hi := log2_bounds.2
  have hdiff : 2 / 10000000 < x - 128 * Real.log 2 := by linarith only [hx, hlog2_hi]
  have hexp_gt : 1 + 2 / 10000000 < Real.exp (x - 128 * Real.log 2) := by
    have h1 := Real.add_one_le_exp (x - 128 * Real.log 2)
    linarith only [h1, hdiff]
  have hexp_split : Real.exp x = Real.exp (x - 128 * Real.log 2) * (2 : ℝ) ^ (128 : Int) := by
    rw [← exp_zpow_log2 128, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_split]
  exact mul_lt_mul_of_pos_right hexp_gt (zpow_pos zero_lt_two 128)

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
    exact (numerical32_order value ⟨0x42b17217⟩ finite exp_below_word_val.1).mpr
      (by rw [exp_below_word_val.2.1]; exact belowOverflow)
  have hx_le : (numerical32 value : ℝ) ≤ 11629079 / 131072 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hx_le_q
  cases hsat : Portable.expSaturation value with
  | some result =>
    have hnotNaN := Binary32.finite_not_nan value finite
    have hends := expSaturation_ends value
    rw [hsat] at hends
    simp only [hnotNaN, Bool.false_eq_true, ↓reduceIte] at hends
    have hlt_ovf : value.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
      rw [numerical32_less _ _ finite exp_overflow_word_val.1, decide_eq_true_eq,
        exp_overflow_word_val.2.2]
      linarith only [hx_le_q]
    simp only [hlt_ovf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hends
    have hexp_zero : Portable.exp value = .zero := by
      simp only [Portable.exp_eq_spec, hsat, hends.2]
    have hx_under_q : numerical32 value ≤ -104 := by
      have hnot := hends.1
      rw [Bool.not_eq_true'] at hnot
      rw [numerical32_less _ _ exp_underflow_word_val.1 finite, decide_eq_false_iff_not,
        exp_underflow_word_val.2] at hnot
      exact not_lt.mp hnot
    have hx_under : (numerical32 value : ℝ) ≤ -104 := by exact_mod_cast hx_under_q
    have hexp_lt : Real.exp (numerical32 value : ℝ) < (2 : ℝ) ^ (-150 : Int) := by
      have hlog2_hi := log2_bounds.2
      have hlt_arg : (numerical32 value : ℝ) < (-150 : Int) * Real.log 2 := by
        push_cast; linarith only [hx_under, hlog2_hi]
      calc
        Real.exp (numerical32 value : ℝ) < Real.exp (((-150 : Int) : ℝ) * Real.log 2) :=
          Real.exp_lt_exp.mpr hlt_arg
        _ = (2 : ℝ) ^ (-150 : Int) := exp_zpow_log2 (-150)
    have hpos : 0 < Real.exp (numerical32 value : ℝ) := Real.exp_pos _
    have hce_exp : cexp Format.binary32 (Real.exp (numerical32 value : ℝ)) = -149 := by
      have hne : Real.exp (numerical32 value : ℝ) ≠ 0 := ne_of_gt hpos
      have hbin_lt : binade (Real.exp (numerical32 value : ℝ)) < -150 := by
        have hlo := (binade_spec (Real.exp (numerical32 value : ℝ)) hne).1
        rw [abs_of_pos hpos] at hlo
        exact (zpow_lt_zpow_iff_right₀ one_lt_two).mp (lt_of_le_of_lt hlo hexp_lt)
      simp only [cexp, hne, ↓reduceIte, Format.targetExponent, Format.mantissaBits,
        Format.minExponent]
      change max (binade (Real.exp (numerical32 value : ℝ)) + 1 - (23 + 1)) (-149) = -149
      omega
    have hulp_exp : ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) =
        (2 : ℝ) ^ (-149 : Int) := by
      simp [ulp, hce_exp]
    have hzero_val : numerical32 (.zero : Binary32) = 0 := by decide
    have hulp_zero : ulp Format.binary32 (0 : ℝ) = (2 : ℝ) ^ (-149 : Int) := by
      unfold ulp
      rw [cexp_zero]
      rfl
    have hhalf : (2 : ℝ) ^ (-150 : Int) = (1 / 2) * (2 : ℝ) ^ (-149 : Int) := by
      rw [show (-150 : Int) = (-1 : Int) + (-149 : Int) by rfl, zpow_add₀ two_ne_zero]
      norm_num
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-15 : Int) * (2 : ℝ) ^ (-149 : Int) :=
      mul_pos (zpow_pos zero_lt_two _) (zpow_pos zero_lt_two _)
    have hErrBound : Real.exp (numerical32 value : ℝ) ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-149 : Int) := by
      rw [add_mul]
      rw [hhalf] at hexp_lt
      exact le_of_lt (lt_add_of_lt_of_pos hexp_lt hpos2)
    rw [hexp_zero]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [hzero_val, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos hpos, hulp_exp]
      exact hErrBound
    · rw [hzero_val, Rat.cast_zero, hulp_exp, hulp_zero]
    · rw [hzero_val, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos hpos, hulp_zero]
      exact hErrBound
  | none =>
    have hwide := exp_admitted_wide_rel_error value hsat
    let reduced := Portable.expReduce (Conversion.widen value)
    let wideResult := (Portable.expSeries reduced.2).mul (Portable.powerOfTwo reduced.1)
    have hwideFin : wideResult.Finite := hwide.1
    have hexp_eq : Portable.exp value = Conversion.narrow wideResult := hwide.2.1
    have hrel : |(numerical64 wideResult : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 value : ℝ) := hwide.2.2
    have hexp_ub := exp_below_upper_bound (numerical32 value : ℝ) hx_le
    have hwide_abs_lt : |(numerical64 wideResult : ℝ)| <
        (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      have htri := abs_add_le
        ((numerical64 wideResult : ℝ) - Real.exp (numerical32 value : ℝ))
        (Real.exp (numerical32 value : ℝ))
      rw [sub_add_cancel, abs_of_pos (Real.exp_pos _)] at htri
      have hle1 : |(numerical64 wideResult : ℝ)| ≤
          (1 + (2 : ℝ) ^ (-41 : Int)) * Real.exp (numerical32 value : ℝ) := by
        rw [add_mul, one_mul, add_comm]
        exact le_trans htri (add_le_add hrel le_rfl)
      have hlt2 : (1 + (2 : ℝ) ^ (-41 : Int)) * Real.exp (numerical32 value : ℝ) <
          (1 + (2 : ℝ) ^ (-41 : Int)) * ((1 - 6 / 1000000) * (2 : ℝ) ^ (128 : Int)) :=
        mul_lt_mul_of_pos_left hexp_ub (add_pos zero_lt_one (zpow_pos zero_lt_two _))
      have h2_128 : (2 : ℝ) ^ (128 : Int) = 2 * (2 : ℝ) ^ (127 : Int) := by
        rw [show (128 : Int) = 1 + 127 by rfl, zpow_add₀ two_ne_zero, zpow_one]
      have hcoeff : (1 + (2 : ℝ) ^ (-41 : Int)) * (1 - 6 / 1000000) * 2 ≤
          2 - (2 : ℝ) ^ (-24 : Int) := by norm_num
      have hle3 : (1 + (2 : ℝ) ^ (-41 : Int)) * ((1 - 6 / 1000000) * (2 : ℝ) ^ (128 : Int)) ≤
          (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
        rw [h2_128]
        have hpos127 : (0 : ℝ) ≤ (2 : ℝ) ^ (127 : Int) := zpow_nonneg zero_le_two 127
        calc
          _ = ((1 + (2 : ℝ) ^ (-41 : Int)) * (1 - 6 / 1000000) * 2) * (2 : ℝ) ^ (127 : Int) := by
            ring
          _ ≤ (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
            mul_le_mul_of_nonneg_right hcoeff hpos127
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt2 hle3)
    have hresFin : (Conversion.narrow wideResult).Finite :=
      narrow_finite_of_abs_lt wideResult hwideFin hwide_abs_lt
    have hround := narrow_roundNearestEven wideResult hwideFin hresFin
    have hulp_pert : |(numerical64 wideResult : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) := by
      have habs := abs_le_two_pow_24_mul_ulp32 (Real.exp (numerical32 value : ℝ))
      rw [abs_of_pos (Real.exp_pos _)] at habs
      calc
        |(numerical64 wideResult : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
            (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 value : ℝ) := hrel
        _ ≤ (2 : ℝ) ^ (-41 : Int) *
              ((2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 (Real.exp (numerical32 value : ℝ))) :=
          mul_le_mul_of_nonneg_left habs (zpow_nonneg zero_le_two _)
        _ = (2 : ℝ) ^ (-17 : Int) * ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) := by
          rw [← mul_assoc, ← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ two_ne_zero]
          rfl
        _ ≤ (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (Real.exp (numerical32 value : ℝ)) := by
          have hpow : (2 : ℝ) ^ (-17 : Int) ≤ (2 : ℝ) ^ (-15 : Int) :=
            zpow_le_zpow_right₀ one_le_two (by decide)
          exact mul_le_mul_of_nonneg_right hpow (le_of_lt (ulp_pos _ _))
    have hpert := roundNearestEven_perturbed_ulp Format.binary32
      (numerical64 wideResult : ℝ) (Real.exp (numerical32 value : ℝ))
      ((2 : ℝ) ^ (-15 : Int)) (zpow_nonneg zero_le_two _) (by norm_num) hulp_pert
    rw [hexp_eq]
    refine ⟨hresFin, ?_⟩
    rw [hround]
    exact hpert

theorem exp_overflow_exact (value : Binary32) (finite : value.Finite)
    (atOverflow : 0x42b17218 ≤ value.key) :
    Portable.exp value = ⟨0x7f800000⟩ ∧
      (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) <
        Real.exp (numerical32 value : ℝ) := by
  have hx_ge_q : 11629080 / 131072 ≤ numerical32 value := by
    rw [← exp_above_word_val.2.2]
    exact (numerical32_order ⟨0x42b17218⟩ value exp_above_word_val.1 finite).mpr
      (by rw [exp_above_word_val.2.1]; exact atOverflow)
  have hx_ge : (11629080 / 131072 : ℝ) ≤ (numerical32 value : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hx_ge_q
  have hexp_lb := exp_above_lower_bound (numerical32 value : ℝ) hx_ge
  have h2_128 : (2 : ℝ) ^ (128 : Int) = 2 * (2 : ℝ) ^ (127 : Int) := by
    rw [show (128 : Int) = 1 + 127 by rfl, zpow_add₀ two_ne_zero, zpow_one]
  have hexp_gt_thresh : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) <
      Real.exp (numerical32 value : ℝ) := by
    have hle : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤
        (1 + 2 / 10000000) * (2 : ℝ) ^ (128 : Int) := by
      rw [h2_128]
      have hcoeff : 2 - (2 : ℝ) ^ (-24 : Int) ≤ (1 + 2 / 10000000) * 2 := by norm_num
      have hpos127 : (0 : ℝ) ≤ (2 : ℝ) ^ (127 : Int) := zpow_nonneg zero_le_two 127
      calc
        _ ≤ ((1 + 2 / 10000000) * 2) * (2 : ℝ) ^ (127 : Int) :=
          mul_le_mul_of_nonneg_right hcoeff hpos127
        _ = (1 + 2 / 10000000) * (2 * (2 : ℝ) ^ (127 : Int)) := by ring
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
      linarith only [hx_ge_q]
    have hexp_res : Portable.exp value = result := by
      simp only [Portable.exp_eq_spec, hsat]
    rw [hexp_res]
    split at hends
    · exact hends
    · rw [hgt_under] at hends
      simp at hends
  | none =>
    have hwide := exp_admitted_wide_rel_error value hsat
    let reduced := Portable.expReduce (Conversion.widen value)
    let wideResult := (Portable.expSeries reduced.2).mul (Portable.powerOfTwo reduced.1)
    have hwideFin : wideResult.Finite := hwide.1
    have hexp_eq : Portable.exp value = Conversion.narrow wideResult := hwide.2.1
    have hrel : |(numerical64 wideResult : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 value : ℝ) := hwide.2.2
    have hwide_ge : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤
        (numerical64 wideResult : ℝ) := by
      have hlo := (abs_le.mp hrel).1
      have h1 : (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp (numerical32 value : ℝ) ≤
          (numerical64 wideResult : ℝ) := by
        rw [sub_mul, one_mul]
        have hadd := add_le_add_right hlo (Real.exp (numerical32 value : ℝ))
        rwa [← sub_eq_add_neg, add_sub_cancel] at hadd
      have h2 : (1 - (2 : ℝ) ^ (-41 : Int)) * ((1 + 2 / 10000000) * (2 : ℝ) ^ (128 : Int)) ≤
          (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp (numerical32 value : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hexp_lb) (by norm_num)
      have h3 : (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) ≤
          (1 - (2 : ℝ) ^ (-41 : Int)) * ((1 + 2 / 10000000) * (2 : ℝ) ^ (128 : Int)) := by
        rw [h2_128]
        have hcoeff : 2 - (2 : ℝ) ^ (-24 : Int) ≤
            (1 - (2 : ℝ) ^ (-41 : Int)) * (1 + 2 / 10000000) * 2 := by norm_num
        have hpos127 : (0 : ℝ) ≤ (2 : ℝ) ^ (127 : Int) := zpow_nonneg zero_le_two 127
        calc
          _ ≤ ((1 - (2 : ℝ) ^ (-41 : Int)) * (1 + 2 / 10000000) * 2) * (2 : ℝ) ^ (127 : Int) :=
            mul_le_mul_of_nonneg_right hcoeff hpos127
          _ = (1 - (2 : ℝ) ^ (-41 : Int)) * ((1 + 2 / 10000000) * (2 * (2 : ℝ) ^ (127 : Int))) := by
            ring
      exact le_trans h3 (le_trans h2 h1)
    rw [hexp_eq]
    exact narrow_overflow_pos wideResult hwideFin hwide_ge

theorem exp_error_one_ulp (value : Binary32) (finite : value.Finite)
    (belowOverflow : value.key ≤ 0x42b17217) :
    (Portable.exp value).Finite ∧
      |(numerical32 (Portable.exp value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.exp value) : ℝ) := by
  have h := exp_error value finite belowOverflow
  refine ⟨h.1, le_trans h.2.2.2 ?_⟩
  have hcoeff : (1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int) ≤ 1 := by norm_num
  have hpos := ulp_pos Format.binary32 (numerical32 (Portable.exp value) : ℝ)
  exact mul_le_of_le_one_left hpos.le hcoeff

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
          ulp Format.binary32 (numerical32 (Portable.exp value) : ℝ) := by
  have hkey : value.key ≤ 0x42b17217 := by
    rw [← exp_below_word_val.2.1]
    apply (numerical32_order value ⟨0x42b17217⟩ finite exp_below_word_val.1).mp
    rw [exp_below_word_val.2.2]
    linarith only [nonpositive]
  exact exp_error value finite hkey

end AcornVerif.PortableExpError
