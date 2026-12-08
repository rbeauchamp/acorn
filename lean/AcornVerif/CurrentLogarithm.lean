module

public import AcornVerif.CurrentReduction
public import AcornVerif.CurrentSeries

@[expose] public section

open Acorn
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentIntervals AcornVerif.CurrentReduction AcornVerif.CurrentSeries
namespace AcornVerif.CurrentLogarithm

private theorem q_sub_le_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : y - e ≤ x := by
  rw [← neg_add_eq_sub]
  exact le_sub_iff_add_le.mp (abs_le.mp h).1

private theorem q_le_add_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : x ≤ y + e := by
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

private theorem q_add_le_of_le {a b c d e : ℚ} (h1 : a ≤ c) (h2 : b ≤ d) (h3 : c + d ≤ e) :
    a + b ≤ e :=
  (add_le_add h1 h2).trans h3

private theorem q_sub_le_of_le {a b c d e : ℚ} (h1 : a ≤ c) (h2 : d ≤ b) (h3 : c - d ≤ e) :
    a - b ≤ e :=
  (sub_le_sub h1 h2).trans h3

private theorem q_le_sub_of_le {a b c d e : ℚ} (h1 : c ≤ a) (h2 : b ≤ d) (h3 : e ≤ c - d) :
    e ≤ a - b :=
  h3.trans (sub_le_sub h1 h2)

theorem approximation_magnitude (actual expected bound error : ℚ)
    (close : |actual - expected| ≤ error) (bounded : |expected| ≤ bound) :
    |actual| ≤ bound + error := by
  have triangle := abs_add_le (actual - expected) expected
  rw [sub_add_cancel] at triangle
  exact triangle.trans ((add_le_add close bounded).trans (add_comm error bound).le)

private theorem b64_one_fin : (⟨0x3ff0000000000000⟩ : Binary64).Finite := by decide +kernel
private theorem b64_two_fin : (⟨0x4000000000000000⟩ : Binary64).Finite := by decide +kernel
private theorem b64_half_fin : (⟨0x3fe0000000000000⟩ : Binary64).Finite := by decide +kernel
private theorem b64_of1_fin : (Binary64.ofUInt64 1).Finite := by decide +kernel
private theorem b64_of2_fin : (Binary64.ofUInt64 2).Finite := by decide +kernel
private theorem b64_zero_fin : (⟨0⟩ : Binary64).Finite := by decide +kernel

private theorem b64_one_val : numerical64 ⟨0x3ff0000000000000⟩ = 1 := by
  change (1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int) = 1
  rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  exact zpow_zero 2

private theorem b64_two_val : numerical64 ⟨0x4000000000000000⟩ = 2 := by
  change (1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-51 : Int) = 2
  rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  exact zpow_one 2

private theorem b64_half_val : numerical64 ⟨0x3fe0000000000000⟩ = 1 / 2 := by
  change (1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-53 : Int) = 1 / 2
  rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
    show ((52 : Nat) : Int) + -53 = -1 from rfl, zpow_neg_one, one_div]

theorem ln_mantissa_fields (bits : UInt64) :
    let mantissa : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
    mantissa.Finite ∧ 1 ≤ numerical64 mantissa ∧ numerical64 mantissa ≤ 2 := by
  let mantissa : Binary64 :=
    ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
  have fraction := Conversion.fraction64_bound bits
  have word := Conversion.wideFields_exact 1023 (bits &&& 0xfffffffffffff) (by decide) fraction
  rw [UInt64.or_comm] at word
  change mantissa.bits.toNat = 1023 * 2 ^ 52 + (bits &&& (0xfffffffffffff : UInt64)).toNat at word
  have finite : mantissa.Finite := by
    change mantissa.bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  have key := binary64_key_nonnegative_word mantissa (by omega)
  let one : Binary64 := ⟨0x3ff0000000000000⟩
  let two : Binary64 := ⟨0x4000000000000000⟩
  have oneKey : one.key = 0x3ff0000000000000 := by decide +kernel
  have twoKey : two.key = 0x4000000000000000 := by decide +kernel
  have lower := (numerical64_order one mantissa b64_one_fin finite).mpr
    (by rw [oneKey, key]; omega)
  have upper := (numerical64_order mantissa two finite b64_two_fin).mpr
    (by rw [twoKey, key]; omega)
  rw [b64_one_val] at lower
  rw [b64_two_val] at upper
  exact ⟨finite, lower, upper⟩

private theorem ln_body_core (mantissa exponent : Binary64)
    (mantissaProof : mantissa.Finite ∧ 49 / 100 ≤ numerical64 mantissa ∧
      numerical64 mantissa ≤ 201 / 100)
    (exponentProof : exponent.Finite ∧ |numerical64 exponent| ≤ 1026) :
    let ratio := (mantissa.sub (Binary64.ofUInt64 1)).div
      (mantissa.add (Binary64.ofUInt64 1))
    let ratioSq := ratio.mul ratio
    let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
    let lnMantissa := ((Binary64.ofUInt64 2).mul ratio).mul polynomial
    (Conversion.narrow ((exponent.mul Portable.ln2Hi).add
      ((exponent.mul Portable.ln2Lo).add lnMantissa))).Finite := by
  dsimp only
  have oneValue : numerical64 (Binary64.ofUInt64 1) = 1 := numerical64_ofUInt64 1 (by decide)
  have twoValue : numerical64 (Binary64.ofUInt64 2) = 2 := numerical64_ofUInt64 2 (by decide)
  have numeratorExact : |numerical64 mantissa - numerical64 (Binary64.ofUInt64 1)| ≤ 101 / 100 := by
    rw [oneValue, abs_le]
    exact ⟨q_le_sub_of_le mantissaProof.2.1 le_rfl (by decide +kernel),
      q_sub_le_of_le mantissaProof.2.2 le_rfl (by decide +kernel)⟩
  have numeratorProof := binary64_sub_finite_error mantissa (Binary64.ofUInt64 1)
    mantissaProof.1 b64_of1_fin (numeratorExact.trans (by decide +kernel))
  generalize hNum : mantissa.sub (Binary64.ofUInt64 1) = numerator at numeratorProof ⊢
  have numeratorBound : |numerical64 numerator| ≤ 102 / 100 :=
    (approximation_magnitude _ _ _ _ numeratorProof.2 numeratorExact).trans (by decide +kernel)
  have denominatorExact :
      |numerical64 mantissa + numerical64 (Binary64.ofUInt64 1)| ≤ 301 / 100 := by
    rw [oneValue, abs_le]
    exact ⟨(by decide +kernel : -(301 / 100 : ℚ) ≤ 49 / 100 + 1).trans
        (add_le_add mantissaProof.2.1 le_rfl),
      q_add_le_of_le mantissaProof.2.2 le_rfl (by decide +kernel)⟩
  have denominatorProof := binary64_add_finite_error mantissa (Binary64.ofUInt64 1)
    mantissaProof.1 b64_of1_fin (denominatorExact.trans (by decide +kernel))
  generalize hDen : mantissa.add (Binary64.ofUInt64 1) = denominator at denominatorProof ⊢
  have denominatorLo : 148 / 100 ≤ numerical64 denominator := by
    have h1 := q_sub_le_of_abs denominatorProof.2
    rw [oneValue] at h1
    exact ((by decide +kernel : (148 / 100 : ℚ) ≤ 49 / 100 + 1 - 1 / 137438953472).trans
      (sub_le_sub_right (add_le_add mantissaProof.2.1 le_rfl) _)).trans h1
  have denominatorPositive : 0 < numerical64 denominator :=
    lt_of_lt_of_le (by decide +kernel) denominatorLo
  have ratioExact : |numerical64 numerator / numerical64 denominator| ≤ 51 / 74 := by
    rw [abs_div, abs_of_pos denominatorPositive, div_le_iff₀ denominatorPositive]
    exact numeratorBound.trans
      ((by decide +kernel : (102 / 100 : ℚ) ≤ 51 / 74 * (148 / 100)).trans
        (mul_le_mul_of_nonneg_left denominatorLo (by decide +kernel)))
  have ratioProof := binary64_div_finite_error numerator denominator numeratorProof.1
    denominatorProof.1 (ne_of_gt denominatorPositive) (ratioExact.trans (by decide +kernel))
  generalize hRat : numerator.div denominator = ratio at ratioProof ⊢
  have ratioBound : |numerical64 ratio| ≤ 7 / 10 :=
    (approximation_magnitude _ _ _ _ ratioProof.2 ratioExact).trans (by decide +kernel)
  have squareExact : |numerical64 ratio * numerical64 ratio| ≤ 49 / 100 := by
    rw [abs_mul]
    exact (mul_le_mul ratioBound ratioBound (abs_nonneg _) (by decide +kernel)).trans
      (by decide +kernel)
  have squareProof := binary64_mul_finite_error ratio ratio ratioProof.1 ratioProof.1
    (squareExact.trans (by decide +kernel))
  generalize hSq : ratio.mul ratio = ratioSq at squareProof ⊢
  have squareBound : |numerical64 ratioSq| ≤ 1 / 2 :=
    (approximation_magnitude _ _ _ _ squareProof.2 squareExact).trans (by decide +kernel)
  have coefficientBounds : ∀ coefficient ∈ Portable.lnCoefficients,
      coefficient.Finite ∧ |numerical64 coefficient| ≤ 1 + 1 / 34359738368 := by
    intro coefficient member
    change coefficient ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List UInt64).map
      (fun d => (Binary64.ofUInt64 1).div (Binary64.ofUInt64 d)) at member
    obtain ⟨d, dMem, rfl⟩ := List.mem_map.mp member
    have small : 1 ≤ d.toNat ∧ d.toNat < 2 ^ 53 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at dMem
      rcases dMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hR := reciprocal_coefficient_bound d 1 (by decide) small.1 small.2
    rw [Nat.cast_one, div_one] at hR
    exact hR
  have polynomialProof := hornerFrom_envelope ratioSq ⟨0⟩ Portable.lnCoefficients
    (1 / 2) 3 (1 + 1 / 34359738368) squareProof.1 b64_zero_fin squareBound
    (by change |(0 : ℚ)| ≤ 3; decide +kernel) coefficientBounds (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  generalize hPoly : Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients =
    polynomial at polynomialProof ⊢
  have twiceExact : |numerical64 (Binary64.ofUInt64 2) * numerical64 ratio| ≤ 14 / 10 := by
    rw [twoValue, abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left ratioBound zero_le_two).trans (by decide +kernel)
  have twiceProof := binary64_mul_finite_error (Binary64.ofUInt64 2) ratio b64_of2_fin
    ratioProof.1 (twiceExact.trans (by decide +kernel))
  generalize hTw : (Binary64.ofUInt64 2).mul ratio = twiceRatio at twiceProof ⊢
  have twiceBound : |numerical64 twiceRatio| ≤ 3 / 2 :=
    (approximation_magnitude _ _ _ _ twiceProof.2 twiceExact).trans (by decide +kernel)
  have lnExact : |numerical64 twiceRatio * numerical64 polynomial| ≤ 9 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul twiceBound polynomialProof.2 (abs_nonneg _) (by decide +kernel)).trans
      (by decide +kernel)
  have lnProof := binary64_mul_finite_error twiceRatio polynomial twiceProof.1 polynomialProof.1
    (lnExact.trans (by decide +kernel))
  generalize hLn : twiceRatio.mul polynomial = lnMantissa at lnProof ⊢
  have lnBound : |numerical64 lnMantissa| ≤ 5 :=
    (approximation_magnitude _ _ _ _ lnProof.2 lnExact).trans (by decide +kernel)
  obtain ⟨_, hiFinite, loFinite, _, _, hiLo, hiHi, loLo, loHi, _⟩ := reduction_constants
  have highExact : |numerical64 exponent * numerical64 Portable.ln2Hi| ≤ 1026 := by
    rw [abs_mul, abs_of_nonneg hiLo]
    exact (mul_le_mul exponentProof.2 hiHi hiLo (by decide +kernel)).trans (by decide +kernel)
  have highProof := binary64_mul_finite_error exponent Portable.ln2Hi exponentProof.1 hiFinite
    (highExact.trans (by decide +kernel))
  generalize hHi : exponent.mul Portable.ln2Hi = high at highProof ⊢
  have highBound : |numerical64 high| ≤ 1027 :=
    (approximation_magnitude _ _ _ _ highProof.2 highExact).trans (by decide +kernel)
  have lowExact : |numerical64 exponent * numerical64 Portable.ln2Lo| ≤ 1026 / 1000000000 := by
    rw [abs_mul, abs_of_nonneg loLo]
    exact (mul_le_mul exponentProof.2 loHi loLo (by decide +kernel)).trans (by decide +kernel)
  have lowProof := binary64_mul_finite_error exponent Portable.ln2Lo exponentProof.1 loFinite
    (lowExact.trans (by decide +kernel))
  generalize hLo : exponent.mul Portable.ln2Lo = low at lowProof ⊢
  have lowBound : |numerical64 low| ≤ 1 :=
    (approximation_magnitude _ _ _ _ lowProof.2 lowExact).trans (by decide +kernel)
  have tailExact : |numerical64 low + numerical64 lnMantissa| ≤ 6 :=
    (abs_add_le _ _).trans (q_add_le_of_le lowBound lnBound (by decide +kernel))
  have tailProof := binary64_add_finite_error low lnMantissa lowProof.1 lnProof.1
    (tailExact.trans (by decide +kernel))
  generalize hTail : low.add lnMantissa = tailValue at tailProof ⊢
  have tailBound : |numerical64 tailValue| ≤ 7 :=
    (approximation_magnitude _ _ _ _ tailProof.2 tailExact).trans (by decide +kernel)
  have resultExact : |numerical64 high + numerical64 tailValue| ≤ 1034 :=
    (abs_add_le _ _).trans (q_add_le_of_le highBound tailBound (by decide +kernel))
  have resultProof := binary64_add_finite_error high tailValue highProof.1 tailProof.1
    (resultExact.trans (by decide +kernel))
  generalize hRes : high.add tailValue = result at resultProof ⊢
  have resultBound : |numerical64 result| ≤ 1035 :=
    (approximation_magnitude _ _ _ _ resultProof.2 resultExact).trans (by decide +kernel)
  exact narrow_finite_local result resultProof.1 (resultBound.trans (by decide +kernel))

theorem ln_body_finite (bits : UInt64) :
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
    (Conversion.narrow ((exponent.mul Portable.ln2Hi).add
      ((exponent.mul Portable.ln2Lo).add lnMantissa))).Finite := by
  let integer := ((((bits >>> 52) &&& 0x7ff).toNat : Int) - 1023)
  let exponent₀ := Conversion.ofInt integer
  let mantissa₀ : Binary64 :=
    ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
  let centered := Portable.sqrt2.less mantissa₀
  let mantissa := if centered then mantissa₀.mul ⟨0x3fe0000000000000⟩ else mantissa₀
  let exponent := if centered then exponent₀.add (Binary64.ofUInt64 1) else exponent₀
  have oneValue : numerical64 (Binary64.ofUInt64 1) = 1 := numerical64_ofUInt64 1 (by decide)
  have fields : mantissa₀.Finite ∧ 1 ≤ numerical64 mantissa₀ ∧ numerical64 mantissa₀ ≤ 2 :=
    ln_mantissa_fields bits
  have mantissaProof : mantissa.Finite ∧ 49 / 100 ≤ numerical64 mantissa ∧
      numerical64 mantissa ≤ 201 / 100 := by
    dsimp only [mantissa]
    cases hC : centered
    · exact ⟨fields.1, (by decide +kernel : (49 / 100 : ℚ) ≤ 1).trans fields.2.1,
        fields.2.2.trans (by decide +kernel)⟩
    · have hProdB : |numerical64 mantissa₀ * numerical64 ⟨0x3fe0000000000000⟩| ≤ 65536 := by
        rw [b64_half_val, abs_le]
        exact ⟨(by decide +kernel : -(65536 : ℚ) ≤ 1 * (1 / 2)).trans
            (mul_le_mul_of_nonneg_right fields.2.1 (by decide +kernel)),
          (mul_le_mul_of_nonneg_right fields.2.2 (by decide +kernel)).trans (by decide +kernel)⟩
      have product := binary64_mul_finite_error mantissa₀ ⟨0x3fe0000000000000⟩
        fields.1 b64_half_fin hProdB
      rw [b64_half_val] at product
      have hLo : 49 / 100 ≤ numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) :=
        ((by decide +kernel : (49 / 100 : ℚ) ≤ 1 * (1 / 2) - 1 / 137438953472).trans
          (sub_le_sub_right (mul_le_mul_of_nonneg_right fields.2.1 (by decide +kernel)) _)).trans
          (q_sub_le_of_abs product.2)
      have hHi : numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) ≤ 201 / 100 :=
        (q_le_add_of_abs product.2).trans
          ((add_le_add (mul_le_mul_of_nonneg_right fields.2.2 (by decide +kernel)) le_rfl).trans
            (by decide +kernel))
      exact ⟨product.1, hLo, hHi⟩
  have fieldBound : (((bits >>> 52) &&& 0x7ff) : UInt64).toNat ≤ 2047 := by
    change ((bits >>> 52).toNat &&& 2047) ≤ 2047
    exact Nat.and_le_right
  have integerSmall : integer.natAbs < 2 ^ 53 := by dsimp only [integer]; omega
  have exponentFinite := ofInt_finite integer integerSmall
  have exponentValue := numerical64_ofInt integer integerSmall
  change numerical64 exponent₀ = (integer : ℚ) at exponentValue
  have initialBound : |numerical64 exponent₀| ≤ 1024 := by
    rw [exponentValue, abs_le]
    exact ⟨by exact_mod_cast (show -1024 ≤ integer by dsimp only [integer]; omega),
      by exact_mod_cast (show integer ≤ 1024 by dsimp only [integer]; omega)⟩
  have exponentProof : exponent.Finite ∧ |numerical64 exponent| ≤ 1026 := by
    dsimp only [exponent]
    cases hC : centered
    · exact ⟨exponentFinite, initialBound.trans (by decide +kernel)⟩
    · have exactBound : |numerical64 exponent₀ + numerical64 (Binary64.ofUInt64 1)| ≤ 1025 := by
        rw [oneValue]
        exact (abs_add_le (numerical64 exponent₀) 1).trans
          (by rw [abs_one]; exact q_add_le_of_le initialBound le_rfl (by decide +kernel))
      have addition := binary64_add_finite_error exponent₀ (Binary64.ofUInt64 1)
        exponentFinite b64_of1_fin (exactBound.trans (by decide +kernel))
      exact ⟨addition.1, (approximation_magnitude _ _ _ _ addition.2 exactBound).trans
        (by decide +kernel)⟩
  exact ln_body_core mantissa exponent mantissaProof exponentProof

theorem ln_total_contract (value : Binary32) :
    if value.isNaN || value.less .zero then Portable.ln value = ⟨0x7fc00000⟩
    else if value.magnitude == 0 then Portable.ln value = ⟨0xff800000⟩
    else if value.magnitude == 0x7f800000 then Portable.ln value = ⟨0x7f800000⟩
    else (Portable.ln value).Finite := by
  by_cases h1 : (value.isNaN || value.less .zero) = true
  · rw [ite_eq_left h1]; unfold Portable.ln; rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : (value.magnitude == 0) = true
    · rw [ite_eq_left h2]; unfold Portable.ln
      rw [ite_eq_right h1, Binary32.magnitudeEq_exact, UInt32.toNat_ofNat, ite_eq_left h2]
    · rw [ite_eq_right h2]
      by_cases h3 : (value.magnitude == 0x7f800000) = true
      · rw [ite_eq_left h3]; unfold Portable.ln
        rw [ite_eq_right h1, Binary32.magnitudeEq_exact, Binary32.magnitudeEq_exact,
          UInt32.toNat_ofNat, UInt32.toNat_ofNat, ite_eq_right h2, ite_eq_left h3]
      · rw [ite_eq_right h3]; unfold Portable.ln
        rw [ite_eq_right h1, Binary32.magnitudeEq_exact, Binary32.magnitudeEq_exact,
          UInt32.toNat_ofNat, UInt32.toNat_ofNat, ite_eq_right h2, ite_eq_right h3]
        simp only [Portable.lnSeries_eq, Conversion.ofI32Word_eq, Portable.logarithmExponent_exact]
        exact ln_body_finite (Conversion.widen value).bits

end AcornVerif.CurrentLogarithm
