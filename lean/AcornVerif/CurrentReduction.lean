module

public import AcornVerif.CurrentIntervals
public import AcornVerif.CurrentExponential

@[expose] public section

open Acorn
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentIntervals
namespace AcornVerif.CurrentReduction

private theorem b64_neg_half_val : numerical64 ⟨0xbfe0000000000000⟩ = -(1 / 2 : ℚ) := by
  change (-1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-53 : Int) = -(1 / 2 : ℚ)
  rw [neg_one_mul, neg_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    ← zpow_add₀ two_ne_zero, show ((52 : Nat) : Int) + -53 = -1 from rfl, zpow_neg_one, one_div]

private theorem b64_pos_half_val : numerical64 ⟨0x3fe0000000000000⟩ = 1 / 2 := by
  change (1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-53 : Int) = 1 / 2
  rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    ← zpow_add₀ two_ne_zero, show ((52 : Nat) : Int) + -53 = -1 from rfl, zpow_neg_one, one_div]

private theorem q_sub_le_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : y - e ≤ x := by
  rw [← neg_add_eq_sub]
  exact le_sub_iff_add_le.mp (abs_le.mp h).1

private theorem q_le_add_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : x ≤ y + e := by
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

private theorem q_abs_le_of_sub {x y b e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ b) : |x| ≤ e + b := by
  have ht := abs_add_le (x - y) y
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add h hy)

private theorem q_abs_mul (a b : ℚ) : |a * b| = |a| * |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb), mul_neg]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb,
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb), neg_mul]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb,
      abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb), neg_mul_neg]

theorem reduction_constants :
    Portable.log2e.Finite ∧ Portable.ln2Hi.Finite ∧ Portable.ln2Lo.Finite ∧
    1 < numerical64 Portable.log2e ∧ numerical64 Portable.log2e < 29 / 20 ∧
    0 ≤ numerical64 Portable.ln2Hi ∧ numerical64 Portable.ln2Hi ≤ 1 ∧
    0 ≤ numerical64 Portable.ln2Lo ∧ numerical64 Portable.ln2Lo ≤ 1 / 1000000000 ∧
    0 ≤ numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo ∧
    numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo ≤ 347 / 500 ∧
    |1 - numerical64 Portable.log2e * (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo)| ≤
      1 / 1000000000000 := by
  have logValue : numerical64 Portable.log2e = 3248660424278399 / 2251799813685248 := by
    change (1 : ℚ) * 6497320848556798 * (2 : ℚ) ^ (-52 : Int) = _
    decide +kernel
  have highValue : numerical64 Portable.ln2Hi = 2977044471 / 4294967296 := by
    change (1 : ℚ) * 6243314766446592 * (2 : ℚ) ^ (-53 : Int) = _
    decide +kernel
  have lowValue : numerical64 Portable.ln2Lo = 7382048951581815 / 38685626227668133590597632 := by
    change (1 : ℚ) * 7382048951581815 * (2 : ℚ) ^ (-85 : Int) = _
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [logValue, highValue, lowValue]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem trunc_selection_band (product selected : ℚ) (integer : Int) (error : ℚ)
    (errorSmall : error < 1 / 2)
    (near : |selected - (product + (if product < 0 then -(1 / 2 : ℚ) else 1 / 2))| ≤ error)
    (trunc : if selected < 0 then (integer : ℚ) - 1 < selected ∧ selected ≤ integer
      else (integer : ℚ) ≤ selected ∧ selected < (integer : ℚ) + 1) :
    |product - (integer : ℚ)| ≤ 1 / 2 + error := by
  by_cases negative : product < 0
  · rw [ite_eq_left negative] at near
    have hLo := q_sub_le_of_abs near
    have hHi := q_le_add_of_abs near
    have sign : selected < 0 := by
      have h1 : product + -(1 / 2 : ℚ) + error < 0 := by
        rw [← sub_eq_add_neg, sub_add_eq_add_sub]
        exact sub_neg.mpr (add_lt_of_neg_of_lt negative errorSmall)
      exact lt_of_le_of_lt hHi h1
    rw [ite_eq_left sign] at trunc
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : (integer : ℚ) - 1 - error ≤ product - 1 / 2 := by
        have hA := sub_le_sub_right trunc.1.le error
        have hB : selected - error ≤ product + -(1 / 2 : ℚ) :=
          sub_le_iff_le_add.mpr hHi
        rw [← sub_eq_add_neg] at hB
        exact hA.trans hB
      have h2 := sub_le_sub_right h1 (integer : ℚ)
      have hEq1 : (integer : ℚ) - 1 - error - (integer : ℚ) = -(1 / 2 + error) - 1 / 2 := by
        rw [sub_sub (integer : ℚ), sub_right_comm, sub_self, zero_sub, neg_add, sub_eq_add_neg,
          neg_add, add_right_comm, show -(1 / 2 : ℚ) + -(1 / 2) = -1 by decide +kernel]
      have hEq2 : product - 1 / 2 - (integer : ℚ) = product - (integer : ℚ) - 1 / 2 :=
        sub_right_comm _ _ _
      rw [hEq1, hEq2] at h2
      exact (sub_le_sub_iff_right (1 / 2 : ℚ)).mp h2
    · have h1 : product + -(1 / 2 : ℚ) - error ≤ (integer : ℚ) := hLo.trans trunc.2
      have h2 := sub_le_sub_right h1 (integer : ℚ)
      have hEq : product + -(1 / 2 : ℚ) - error - (integer : ℚ) =
          product - (integer : ℚ) - (1 / 2 + error) := by
        rw [← sub_eq_add_neg, sub_sub product, sub_right_comm]
      rw [hEq, sub_self] at h2
      exact sub_nonpos.mp h2
  · rw [ite_eq_right negative] at near
    have hLo := q_sub_le_of_abs near
    have hHi := q_le_add_of_abs near
    have hProdNN : 0 ≤ product := le_of_not_gt negative
    have sign : ¬ selected < 0 := not_lt.mpr (by
      have h1 : 0 ≤ product + (1 / 2 : ℚ) - error :=
        sub_nonneg.mpr (errorSmall.le.trans (le_add_of_nonneg_left hProdNN))
      exact h1.trans hLo)
    rw [ite_eq_right sign] at trunc
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : (integer : ℚ) ≤ product + 1 / 2 + error := trunc.1.trans hHi
      have h2 := sub_le_sub_right h1 (integer : ℚ)
      have hEq : product + 1 / 2 + error - (integer : ℚ) =
          product - (integer : ℚ) + (1 / 2 + error) := by
        rw [add_assoc, add_sub_right_comm]
      rw [sub_self, hEq] at h2
      exact neg_le_iff_add_nonneg.mpr h2
    · have h1 : product + 1 / 2 - error ≤ (integer : ℚ) + 1 := hLo.trans trunc.2.le
      have h2 := sub_le_sub_right h1 ((integer : ℚ) + 1 / 2 - error)
      have hEq1 : product + 1 / 2 - error - ((integer : ℚ) + 1 / 2 - error) =
          product - (integer : ℚ) := by
        rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
      have hEq2 : (integer : ℚ) + 1 - ((integer : ℚ) + 1 / 2 - error) = 1 / 2 + error := by
        rw [sub_sub_eq_add_sub, add_assoc (integer : ℚ), add_sub_add_left_eq_sub,
          add_sub_right_comm, show (1 : ℚ) - 1 / 2 = 1 / 2 by decide +kernel]
      rw [hEq1, hEq2] at h2
      exact h2

theorem expReduce_contract (wide : Binary64) (finite : wide.Finite)
    (lower : -104 ≤ numerical64 wide) (upper : numerical64 wide ≤ 89) :
    let reduced := Portable.expReduce wide;
    -151 ≤ reduced.1 ∧ reduced.1 ≤ 129 ∧ reduced.2.Finite ∧
      |numerical64 reduced.2| ≤ 349/1000 ∧
      (numerical64 wide ≤ 0 → reduced.1 ≤ 0) := by
  simp only [Portable.expReduce, Portable.expReduceWord, Portable.expExponent,
    Portable.expRemainder, Conversion.ofI32Word_eq]
  have constants := reduction_constants
  obtain ⟨logFinite, hiFinite, loFinite, logLo, logHi, hiLo, hiHi, loLo, loHi,
    sumLo, sumHi, drift⟩ := constants
  have logPos : 0 < numerical64 Portable.log2e := lt_trans zero_lt_one logLo
  have xBound : |numerical64 wide| ≤ 104 :=
    abs_le.mpr ⟨lower, upper.trans (by decide +kernel)⟩
  have sharper : numerical64 wide * numerical64 Portable.log2e ≤ 2581 / 20 := by
    have h1 : numerical64 wide * numerical64 Portable.log2e ≤
        89 * numerical64 Portable.log2e :=
      mul_le_mul_of_nonneg_right upper logPos.le
    exact h1.trans ((mul_le_mul_of_nonneg_left logHi.le (by decide +kernel)).trans
      (by decide +kernel))
  have prodLower : -151 ≤ numerical64 wide * numerical64 Portable.log2e := by
    have h1 : -104 * numerical64 Portable.log2e ≤
        numerical64 wide * numerical64 Portable.log2e :=
      mul_le_mul_of_nonneg_right lower logPos.le
    have h2 : -(104 * (29 / 20 : ℚ)) ≤ -(104 * numerical64 Portable.log2e) :=
      neg_le_neg (mul_le_mul_of_nonneg_left logHi.le (by decide +kernel))
    rw [← neg_mul, ← neg_mul] at h2
    exact ((by decide +kernel : (-151 : ℚ) ≤ -104 * (29 / 20)).trans h2).trans h1
  have prodUpper : numerical64 wide * numerical64 Portable.log2e ≤ 130 :=
    sharper.trans (by decide +kernel)
  have productProof := binary64_mul_finite_error wide Portable.log2e finite logFinite
    (abs_le.mpr ⟨(by decide +kernel : (-65536 : ℚ) ≤ -151).trans prodLower,
      prodUpper.trans (by decide +kernel)⟩)
  generalize hProd : wide.mul Portable.log2e = product at productProof ⊢
  let half : Binary64 := if wide.less ⟨0⟩ then ⟨0xbfe0000000000000⟩ else ⟨0x3fe0000000000000⟩
  have halfValue : numerical64 half = if numerical64 wide < 0 then -(1 / 2 : ℚ) else 1 / 2 := by
    have compare := numerical64_less wide (Binary64.mk 0) finite (by decide)
    have zeroValue : numerical64 (Binary64.mk 0) = 0 := by decide
    rw [zeroValue] at compare
    dsimp only [half]
    rw [compare]
    by_cases sign : numerical64 wide < 0
    · rw [decide_eq_true sign, ite_eq_left rfl, ite_eq_left sign]; exact b64_neg_half_val
    · rw [decide_eq_false sign, ite_eq_right Bool.false_ne_true, ite_eq_right sign]
      exact b64_pos_half_val
  have halfFinite : half.Finite := by
    dsimp only [half]; cases wide.less ⟨0⟩ <;> decide +kernel
  have halfAbs : |numerical64 half| ≤ 1 / 2 := by
    rw [halfValue]; split <;> decide +kernel
  have prodAbs : |numerical64 product| ≤ 152 :=
    (q_abs_le_of_sub productProof.2
      (abs_le.mpr ⟨prodLower, prodUpper.trans (by decide +kernel)⟩)).trans (by decide +kernel)
  have selectedProof := binary64_add_finite_error product half productProof.1 halfFinite
    ((abs_add_le _ _).trans ((add_le_add prodAbs halfAbs).trans (by decide +kernel)))
  generalize hSel : product.add half = selected at selectedProof ⊢
  have selectedBound : |numerical64 selected| ≤ 65536 :=
    (q_abs_le_of_sub selectedProof.2
      ((abs_add_le _ _).trans
        ((add_le_add prodAbs halfAbs).trans (by decide +kernel : (152 : ℚ) + 1 / 2 ≤ 153)))).trans
      (by decide +kernel)
  have cast := numerical64_toI32_trunc selected selectedProof.1 selectedBound
  have trunc := numerical64_trunc_toward_zero selected selectedProof.1
  rw [← cast] at trunc
  rw [show (Conversion.toI32Word selected).toInt = Conversion.toI32 selected from rfl]
  generalize hExp : Conversion.toI32 selected = exponent at trunc ⊢
  have signLink : numerical64 wide * numerical64 Portable.log2e < 0 ↔ numerical64 wide < 0 := by
    have h := mul_lt_mul_iff_left₀ (b := numerical64 wide) (c := 0) logPos
    rw [zero_mul] at h
    exact h
  have combined :
      |numerical64 selected -
        (numerical64 wide * numerical64 Portable.log2e +
          (if numerical64 wide * numerical64 Portable.log2e < 0 then -(1 / 2 : ℚ) else 1 / 2))| ≤
      2 / 137438953472 := by
    simp only [signLink]
    rw [← halfValue]
    have hId : numerical64 selected - (numerical64 wide * numerical64 Portable.log2e +
        numerical64 half) =
        (numerical64 selected - (numerical64 product + numerical64 half)) +
          (numerical64 product - numerical64 wide * numerical64 Portable.log2e) := by
      rw [← add_sub_add_right_eq_sub (a := numerical64 product)
        (b := numerical64 wide * numerical64 Portable.log2e) (c := numerical64 half),
        sub_add_sub_cancel]
    rw [hId]
    exact (abs_add_le _ _).trans ((add_le_add selectedProof.2 productProof.2).trans
      (by decide +kernel))
  have nearest := trunc_selection_band (numerical64 wide * numerical64 Portable.log2e)
    (numerical64 selected) exponent (2 / 137438953472) (by decide +kernel) combined trunc
  have exponentLo : -151 ≤ exponent := by
    have h1 := q_le_add_of_abs nearest
    have h2 : (-152 : ℚ) < (exponent : ℚ) := by
      have hA : (-151 : ℚ) - (1 / 2 + 2 / 137438953472) ≤ (exponent : ℚ) :=
        sub_le_iff_le_add.mpr (prodLower.trans h1)
      exact lt_of_lt_of_le (by decide +kernel) hA
    have hn : (-152 : Int) < exponent := Int.cast_lt.mp h2
    omega
  have exponentHi : exponent ≤ 129 := by
    have h1 := q_sub_le_of_abs nearest
    have h2 : (exponent : ℚ) < 130 := by
      have hA : (exponent : ℚ) ≤ 2581 / 20 + (1 / 2 + 2 / 137438953472) :=
        (sub_le_iff_le_add.mp h1).trans (add_le_add sharper le_rfl)
      exact lt_of_le_of_lt hA (by decide +kernel)
    have hn : exponent < (130 : Int) := Int.cast_lt.mp h2
    omega
  have exponentSize : exponent.natAbs < 2 ^ 53 := by omega
  have scaledFinite := ofInt_finite exponent exponentSize
  have scaledValue := numerical64_ofInt exponent exponentSize
  generalize hSc : Conversion.ofInt exponent = scaled at scaledFinite scaledValue ⊢
  have kBound : |(exponent : ℚ)| ≤ 151 :=
    abs_le.mpr ⟨Int.cast_le.mpr exponentLo,
      (Int.cast_le.mpr exponentHi).trans (by decide +kernel)⟩
  have highMagnitude : |numerical64 scaled * numerical64 Portable.ln2Hi| ≤ 151 := by
    rw [scaledValue, q_abs_mul, abs_of_nonneg hiLo]
    exact (mul_le_mul kBound hiHi hiLo (by decide +kernel)).trans (by decide +kernel)
  have highProof := binary64_mul_finite_error scaled Portable.ln2Hi scaledFinite hiFinite
    (highMagnitude.trans (by decide +kernel))
  rw [scaledValue] at highProof highMagnitude
  generalize hHiP : scaled.mul Portable.ln2Hi = highProduct at highProof ⊢
  have highBound : |numerical64 highProduct| ≤ 152 :=
    (q_abs_le_of_sub highProof.2 highMagnitude).trans (by decide +kernel)
  have partialProof := binary64_sub_finite_error wide highProduct finite highProof.1
    ((abs_sub _ _).trans ((add_le_add xBound highBound).trans (by decide +kernel)))
  generalize hInt : wide.sub highProduct = intermediate at partialProof ⊢
  have partialBound : |numerical64 intermediate| ≤ 257 :=
    (q_abs_le_of_sub partialProof.2
      ((abs_sub _ _).trans
        ((add_le_add xBound highBound).trans (by decide +kernel : (104 : ℚ) + 152 ≤ 256)))).trans
      (by decide +kernel)
  have lowMagnitude : |numerical64 scaled * numerical64 Portable.ln2Lo| ≤ 1 := by
    rw [scaledValue, q_abs_mul, abs_of_nonneg loLo]
    exact (mul_le_mul kBound loHi loLo (by decide +kernel)).trans (by decide +kernel)
  have lowProof := binary64_mul_finite_error scaled Portable.ln2Lo scaledFinite loFinite
    (lowMagnitude.trans (by decide +kernel))
  rw [scaledValue] at lowProof lowMagnitude
  generalize hLoP : scaled.mul Portable.ln2Lo = lowProduct at lowProof ⊢
  have lowBound : |numerical64 lowProduct| ≤ 2 :=
    (q_abs_le_of_sub lowProof.2 lowMagnitude).trans (by decide +kernel)
  have remainderProof := binary64_sub_finite_error intermediate lowProduct
    partialProof.1 lowProof.1
    ((abs_sub _ _).trans ((add_le_add partialBound lowBound).trans (by decide +kernel)))
  generalize hRem : intermediate.sub lowProduct = remainder at remainderProof ⊢
  have arithmetic :
      |numerical64 remainder -
        (numerical64 wide - (exponent : ℚ) *
          (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo))| ≤
      4 / 137438953472 := by
    have hId : numerical64 remainder -
        (numerical64 wide - (exponent : ℚ) *
          (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo)) =
        (numerical64 remainder - (numerical64 intermediate - numerical64 lowProduct)) +
        ((numerical64 intermediate - (numerical64 wide - numerical64 highProduct)) +
        (((exponent : ℚ) * numerical64 Portable.ln2Hi - numerical64 highProduct) +
        ((exponent : ℚ) * numerical64 Portable.ln2Lo - numerical64 lowProduct))) := by
      rw [mul_add]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      rw [add_left_comm (numerical64 highProduct) ((exponent : ℚ) * numerical64 Portable.ln2Hi),
        add_neg_cancel_left, add_left_comm (numerical64 lowProduct) (numerical64 intermediate),
        neg_add_cancel_left, add_left_comm (numerical64 lowProduct) (-numerical64 wide),
        add_left_comm (numerical64 lowProduct) ((exponent : ℚ) * numerical64 Portable.ln2Hi),
        add_left_comm (numerical64 lowProduct) ((exponent : ℚ) * numerical64 Portable.ln2Lo),
        add_neg_cancel, add_zero]
    rw [hId]
    have hHiS : |(exponent : ℚ) * numerical64 Portable.ln2Hi - numerical64 highProduct| ≤
        1 / 137438953472 := by rw [abs_sub_comm]; exact highProof.2
    have hLoS : |(exponent : ℚ) * numerical64 Portable.ln2Lo - numerical64 lowProduct| ≤
        1 / 137438953472 := by rw [abs_sub_comm]; exact lowProof.2
    exact ((abs_add_le _ _).trans (add_le_add remainderProof.2
      ((abs_add_le _ _).trans (add_le_add partialProof.2
        ((abs_add_le _ _).trans (add_le_add hHiS hLoS)))))).trans (by decide +kernel)
  have identity :
      numerical64 wide - (exponent : ℚ) *
        (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo) =
      (numerical64 wide * numerical64 Portable.log2e - (exponent : ℚ)) *
        (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo) +
      numerical64 wide *
        (1 - numerical64 Portable.log2e *
          (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo)) := by
    rw [sub_mul, mul_sub, mul_one, mul_assoc, add_comm (_ - _), sub_add_sub_cancel]
  have remainderBound : |numerical64 remainder| ≤ 349 / 1000 := by
    have small :
        |numerical64 wide *
          (1 - numerical64 Portable.log2e *
            (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo))| ≤
        104 / 1000000000000 := by
      rw [q_abs_mul]
      exact (mul_le_mul xBound drift (abs_nonneg _) (by decide +kernel)).trans (by decide +kernel)
    have main :
        |(numerical64 wide * numerical64 Portable.log2e - (exponent : ℚ)) *
          (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo)| ≤
        (1 / 2 + 2 / 137438953472) * (347 / 500) := by
      rw [q_abs_mul, abs_of_nonneg sumLo]
      exact mul_le_mul nearest sumHi sumLo (by decide +kernel)
    have hExact :
        |numerical64 wide - (exponent : ℚ) *
          (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo)| ≤
        (1 / 2 + 2 / 137438953472) * (347 / 500) + 104 / 1000000000000 := by
      rw [identity]
      exact (abs_add_le _ _).trans (add_le_add main small)
    exact (q_abs_le_of_sub arithmetic hExact).trans (by decide +kernel)
  have nonpositive : numerical64 wide ≤ 0 → exponent ≤ 0 := by
    intro hx
    have prod : numerical64 wide * numerical64 Portable.log2e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hx logPos.le
    have h1 : (exponent : ℚ) ≤ 0 + (1 / 2 + 2 / 137438953472) :=
      (sub_le_iff_le_add.mp (q_sub_le_of_abs nearest)).trans (add_le_add prod le_rfl)
    have h : (exponent : ℚ) < 1 := lt_of_le_of_lt h1 (by decide +kernel)
    have hn : exponent < (1 : Int) := Int.cast_lt.mp h
    omega
  exact ⟨exponentLo, exponentHi, remainderProof.1, remainderBound, nonpositive⟩

theorem expReduce_zero_remainder (wide : Binary64) (finite : wide.Finite)
    (zero : (Portable.expReduce wide).1 = 0) :
    (Portable.expReduce wide).2.Finite ∧
      numerical64 (Portable.expReduce wide).2 = numerical64 wide := by
  simp only [Portable.expReduce, Portable.expReduceWord, Portable.expExponent,
    Portable.expRemainder, Conversion.ofI32Word_eq] at zero ⊢
  let half : Binary64 := if wide.less ⟨0⟩ then ⟨0xbfe0000000000000⟩ else ⟨0x3fe0000000000000⟩
  let exponent := Conversion.toI32 ((wide.mul Portable.log2e).add half)
  change exponent = 0 at zero
  change ((wide.sub ((Conversion.ofInt exponent).mul Portable.ln2Hi)).sub
      ((Conversion.ofInt exponent).mul Portable.ln2Lo)).Finite ∧
    numerical64 ((wide.sub ((Conversion.ofInt exponent).mul Portable.ln2Hi)).sub
      ((Conversion.ofInt exponent).mul Portable.ln2Lo)) = numerical64 wide
  rw [zero]
  have high : (Conversion.ofInt 0).mul Portable.ln2Hi = ⟨0⟩ := rfl
  have low : (Conversion.ofInt 0).mul Portable.ln2Lo = ⟨0⟩ := rfl
  rw [high, low]
  have first := binary64_sub_zero_value wide finite
  have second := binary64_sub_zero_value (wide.sub ⟨0⟩) first.1
  exact ⟨second.1, second.2.trans first.2⟩

theorem exp_admitted_reduction (value : Binary32) (admitted : Portable.expSaturation value = none) :
    let reduced := Portable.expReduce (Conversion.widen value);
    value.Finite ∧ -151≤reduced.1 ∧ reduced.1≤129 ∧ reduced.2.Finite ∧
      |numerical64 reduced.2|≤349/1000 ∧ (numerical32 value≤0 → reduced.1≤0) := by
  have classifier := AcornVerif.CurrentExponential.expSaturation_ends value
  rw [admitted] at classifier
  have lowerFinite : (Binary32.mk Acorn.Constants.expUnderflowBits).Finite := by decide
  have upperFinite : (Binary32.mk Acorn.Constants.expOverflowBits).Finite := by decide
  have lowerValue : numerical32 (Binary32.mk Acorn.Constants.expUnderflowBits) = -104 := by
    change (-1 : ℚ) * 13631488 * (2 : ℚ) ^ (-17 : Int) = -104
    decide +kernel
  have upperValue : numerical32 (Binary32.mk Acorn.Constants.expOverflowBits) = 89 := by
    change (1 : ℚ) * 11665408 * (2 : ℚ) ^ (-17 : Int) = 89
    decide +kernel
  have lower := classifier.2.1
  have upper := classifier.2.2
  rw [numerical32_less _ _ lowerFinite classifier.1, decide_eq_true_eq, lowerValue] at lower
  rw [numerical32_less _ _ classifier.1 upperFinite, decide_eq_true_eq, upperValue] at upper
  have wideFinite := Conversion.widen_finite value classifier.1
  have wideValue := numerical_widen_exact value classifier.1
  have reduced := expReduce_contract (Conversion.widen value) wideFinite
    (by rw [wideValue]; exact le_of_lt lower) (by rw [wideValue]; exact le_of_lt upper)
  dsimp only at reduced ⊢
  rw [wideValue] at reduced
  exact ⟨classifier.1, reduced⟩

end AcornVerif.CurrentReduction
