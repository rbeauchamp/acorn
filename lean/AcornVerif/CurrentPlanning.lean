module

public import AcornContractsVerif.CurrentRounding
public import AcornVerif.CurrentPolicyMean
public import AcornVerif.CurrentRetirement
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

open Acorn Acorn.Features
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentPrediction
open AcornVerif.CurrentLearner AcornVerif.CurrentFeatureConsumers
open AcornVerif.CurrentBackupBounds AcornVerif.CurrentModelArithmetic AcornVerif.CurrentRounding
open AcornVerif.CurrentPolicyMean

namespace AcornVerif.CurrentPlanning

section Identities
variable {outcomes features actions : Type} [Fintype outcomes] [Fintype features]
  [Fintype actions]

theorem expectation_linear (mass : outcomes → ℚ) (outcome : outcomes → features → ℚ)
    (weight : features → ℚ) :
    ∑ i, mass i * ∑ j, weight j * outcome i j =
      ∑ j, weight j * ∑ i, mass i * outcome i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    mul_left_comm (mass i) (weight j) (outcome i j)

theorem expectation_maximum_le [Nonempty actions] (mass : outcomes → ℚ)
    (nonnegative : ∀ i, 0 ≤ mass i) (outcome : outcomes → features → ℚ)
    (weight : actions → features → ℚ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun a => ∑ j, weight a j * ∑ i, mass i * outcome i j) ≤
      ∑ i, mass i * Finset.univ.sup' Finset.univ_nonempty
        (fun a => ∑ j, weight a j * outcome i j) := by
  apply Finset.sup'_le
  intro a _
  rw [← expectation_linear]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun a => ∑ j, weight a j * outcome i j) (Finset.mem_univ a))
    (nonnegative i)

theorem expectation_maximum_eq [Nonempty actions] (mass : outcomes → ℚ)
    (nonnegative : ∀ i, 0 ≤ mass i) (outcome : outcomes → features → ℚ)
    (weight : actions → features → ℚ) (best : actions)
    (dominates : ∀ i a, ∑ j, weight a j * outcome i j ≤ ∑ j, weight best j * outcome i j) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun a => ∑ j, weight a j * ∑ i, mass i * outcome i j) =
      ∑ i, mass i * Finset.univ.sup' Finset.univ_nonempty
        (fun a => ∑ j, weight a j * outcome i j) := by
  apply le_antisymm (expectation_maximum_le mass nonnegative outcome weight)
  have each : ∀ i, Finset.univ.sup' Finset.univ_nonempty
      (fun a => ∑ j, weight a j * outcome i j) = ∑ j, weight best j * outcome i j := by
    intro i
    exact le_antisymm (Finset.sup'_le _ _ fun a _ => dominates i a)
      (Finset.le_sup' (fun a => ∑ j, weight a j * outcome i j) (Finset.mem_univ best))
  have hEq : ∑ i, mass i * Finset.univ.sup' Finset.univ_nonempty
      (fun a => ∑ j, weight a j * outcome i j) =
      ∑ j, weight best j * ∑ i, mass i * outcome i j :=
    (Finset.sum_congr rfl fun i _ => by rw [each i]).trans (expectation_linear mass outcome _)
  exact hEq.le.trans (Finset.le_sup' (fun a => ∑ j, weight a j * ∑ i, mass i * outcome i j)
    (Finset.mem_univ best))

theorem expectation_sandwiched [Nonempty actions] (mass : outcomes → ℚ)
    (nonnegative : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (rate lower upper : ℚ)
    (rateHigh : rate ≤ 1) (value : outcomes → actions → ℚ) (mixed : ℚ)
    (nominal : outcomes → ℚ)
    (above : mixed ≤ (1 - rate) *
        Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ i, mass i * value i a) +
      rate * ((∑ a, ∑ i, mass i * value i a) / (Fintype.card actions : ℚ)) + upper)
    (below : ∀ i, (1 - rate) * Finset.univ.sup' Finset.univ_nonempty (value i) +
      rate * ((∑ a, value i a) / (Fintype.card actions : ℚ)) - lower ≤ nominal i) :
    mixed ≤ ∑ i, mass i * nominal i + lower + upper := by
  have greatest : Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ i, mass i * value i a) ≤
      ∑ i, mass i * Finset.univ.sup' Finset.univ_nonempty (value i) := by
    apply Finset.sup'_le
    intro a _
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (value i) (Finset.mem_univ a))
      (nonnegative i)
  have mean : (∑ a, ∑ i, mass i * value i a) / (Fintype.card actions : ℚ) =
      ∑ i, mass i * ((∑ a, value i a) / (Fintype.card actions : ℚ)) := by
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_div_assoc]
  have complement : 0 ≤ 1 - rate := sub_nonneg.mpr rateHigh
  have each : ∀ i, mass i * ((1 - rate) * Finset.univ.sup' Finset.univ_nonempty (value i) +
      rate * ((∑ a, value i a) / (Fintype.card actions : ℚ))) ≤
      mass i * (nominal i + lower) := fun i =>
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (below i)) (nonnegative i)
  have summed := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  have expand : ∑ i, mass i * (nominal i + lower) =
      ∑ i, mass i * nominal i + lower := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
  have convex : ∑ i, mass i * ((1 - rate) * Finset.univ.sup' Finset.univ_nonempty (value i) +
      rate * ((∑ a, value i a) / (Fintype.card actions : ℚ))) =
      (1 - rate) * ∑ i, mass i * Finset.univ.sup' Finset.univ_nonempty (value i) +
        rate * ∑ i, mass i * ((∑ a, value i a) / (Fintype.card actions : ℚ)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => mul_left_comm (mass i) _ _)
      (Finset.sum_congr rfl fun i _ => mul_left_comm (mass i) _ _)
  rw [mean] at above
  have scaled := mul_le_mul_of_nonneg_left greatest complement
  rw [expand, convex] at summed
  exact above.trans (add_le_add ((add_le_add scaled le_rfl).trans summed) le_rfl)

theorem backup_propagation (before after expected : features → ℚ) :
    ∑ j, after j * expected j - ∑ j, before j * expected j =
      ∑ j, (after j - before j) * expected j := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm

end Identities

private theorem q_nat_le (a b : Nat) (h : Nat.ble a b = true) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_nat_mul_le (a b c : Nat) (h : Nat.ble (a * b) c = true) :
    (a : ℚ) * (b : ℚ) ≤ (c : ℚ) := by
  rw [← Nat.cast_mul]; exact q_nat_le (a * b) c h

private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem q_div_add_div_eq (a b c d e f : Nat) (hb : Nat.ble 1 b = true)
    (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : (a * d + b * c) * f = e * (b * d)) :
    (a : ℚ) / (b : ℚ) + (c : ℚ) / (d : ℚ) = (e : ℚ) / (f : ℚ) := by
  have hb0 : (0 : ℚ) < b := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb)
  have hd0 : (0 : ℚ) < d := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hd)
  rw [div_add_div _ _ hb0.ne' hd0.ne',
    div_eq_div_iff (mul_pos hb0 hd0).ne' (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hf)).ne',
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, h]

private theorem q_b32_pow_eq (m : Nat) (e : Nat) (v : Nat) (h : m = v * 2 ^ e) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(e : Int)) = (v : ℚ) := by
  rw [one_mul, zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero e two_ne_zero)]
  have hCast : (m : ℚ) = ((v * 2 ^ e : Nat) : ℚ) := congrArg Nat.cast h
  rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hCast

private theorem q_abs_le_of_sub {x y r : ℚ} (h : |x - y| ≤ r) : |x| ≤ |y| + r := by
  have hTri := abs_add_le (x - y) y
  rw [sub_add_cancel] at hTri
  rw [add_comm]
  exact hTri.trans (add_le_add h le_rfl)

private theorem q_abs_sub_le_of_add {x y z r1 r2 : ℚ}
    (h1 : |x - y| ≤ r1) (h2 : |y - z| ≤ r2) : |x - z| ≤ r1 + r2 := by
  have hTri := abs_add_le (x - y) (y - z)
  rw [sub_add_sub_cancel] at hTri
  exact hTri.trans (add_le_add h1 h2)

private theorem q_nat_mul_eq (a b c : Nat) (h : a * b = c) :
    (a : ℚ) * (b : ℚ) = (c : ℚ) := by
  rw [← Nat.cast_mul, h]

private theorem q_nat_add_le (a b c : Nat) (h : Nat.ble (a + b) c = true) :
    (a : ℚ) + (b : ℚ) ≤ (c : ℚ) := by
  rw [← Nat.cast_add]; exact q_nat_le (a + b) c h

private theorem q_nat_add3_le (a b c d : Nat) (h : Nat.ble (a + b + c) d = true) :
    (a : ℚ) + (b : ℚ) + (c : ℚ) ≤ (d : ℚ) := by
  rw [← Nat.cast_add, ← Nat.cast_add]; exact q_nat_le (a + b + c) d h

private theorem q_nat_add4_le (a b c d e : Nat) (h : Nat.ble (a + b + c + d) e = true) :
    (a : ℚ) + (b : ℚ) + (c : ℚ) + (d : ℚ) ≤ (e : ℚ) := by
  rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]; exact q_nat_le (a + b + c + d) e h

private theorem q_nat_add_lt (a b c : Nat) (h : Nat.ble (a + b + 1) c = true) :
    (a : ℚ) + (b : ℚ) < (c : ℚ) := by
  rw [← Nat.cast_add]
  exact Nat.cast_lt.mpr (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h))

private theorem q_div_le_nat (a b c : Nat) (hb : Nat.ble 1 b = true)
    (h : Nat.ble a (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) :=
  (div_le_iff₀ (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb))).mpr
    ((Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)).trans_eq (Nat.cast_mul c b))

private theorem q_div_pow_eq (b n d : Nat) (hb : Nat.ble 1 b = true)
    (hd : Nat.ble 1 d = true) (h : 2 ^ n * d = b) :
    (1 : ℚ) / (b : ℚ) * (2 : ℚ) ^ n = 1 / (d : ℚ) := by
  have hb0 : (0 : ℚ) < b := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb)
  have hd0 : (0 : ℚ) < d := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hd)
  rw [one_div_mul_eq_div, div_eq_div_iff hb0.ne' hd0.ne', one_mul]
  have hCast : ((2 ^ n * d : Nat) : ℚ) = (b : ℚ) := congrArg Nat.cast h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hCast
  exact hCast

private theorem q_div_pow_nat_eq (b n v : Nat) (hb : Nat.ble 1 b = true) (h : 2 ^ n = v * b) :
    (1 : ℚ) / (b : ℚ) * (2 : ℚ) ^ n = (v : ℚ) := by
  have hb0 : (0 : ℚ) < b := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb)
  rw [one_div_mul_eq_div, div_eq_iff hb0.ne']
  have hCast : ((2 ^ n : Nat) : ℚ) = ((v * b : Nat) : ℚ) := congrArg Nat.cast h
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hCast
  exact hCast

private theorem q_nat_mul_pow_eq (a n v : Nat) (h : a * 2 ^ n = v) :
    (a : ℚ) * (2 : ℚ) ^ n = (v : ℚ) := by
  have hCast : ((a * 2 ^ n : Nat) : ℚ) = (v : ℚ) := congrArg Nat.cast h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hCast
  exact hCast

private theorem q_nat_mul_div_le (a b c d e : Nat) (hc : Nat.ble 1 c = true)
    (he : Nat.ble 1 e = true) (h : Nat.ble (a * b * e) (d * c) = true) :
    (a : ℚ) * ((b : ℚ) / (c : ℚ)) ≤ (d : ℚ) / (e : ℚ) := by
  rw [← mul_div_assoc]
  refine (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hc))
    (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true he))).mpr ?_
  have h1 : ((a * b * e : Nat) : ℚ) ≤ ((d * c : Nat) : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h1

private theorem q_pow_div_eq (n d v : Nat) (hd : Nat.ble 1 d = true) (h : 2 ^ n = v * d) :
    (2 : ℚ) ^ n / (d : ℚ) = (v : ℚ) := by
  rw [div_eq_iff (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hd)).ne']
  have hCast : ((2 ^ n : Nat) : ℚ) = ((v * d : Nat) : ℚ) := congrArg Nat.cast h
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hCast
  exact hCast

private theorem q_lower_chain {x y z r s : ℚ} (h1 : |x - y| ≤ r) (h2 : x - s ≤ z) :
    y - (r + s) ≤ z := by
  have ha := add_le_add (abs_le.mp h1).1 (le_refl y)
  rw [sub_add_cancel, neg_add_eq_sub] at ha
  rw [← sub_sub]
  exact (sub_le_sub_right ha s).trans h2

private theorem q_upper_chain {x y z r s : ℚ} (h1 : |x - y| ≤ r) (h2 : z ≤ x + s) :
    z ≤ y + (r + s) := by
  have ha := add_le_add (abs_le.mp h1).2 (le_refl y)
  rw [sub_add_cancel, add_comm] at ha
  rw [← add_assoc]
  exact h2.trans (add_le_add ha le_rfl)

private theorem q_convex_sub (e a b c d : ℚ) :
    (1 - e) * a + e * b - ((1 - e) * c + e * d) = (1 - e) * (a - c) + e * (b - d) := by
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]

private theorem q_diff_backup_bounds {t c cont r p gd exM a S ms mr : ℚ}
    (hSum : |t - (c + cont)| ≤ 1 / 4096 * S) (hCen : |c - (r - p)| ≤ 1 / 131072)
    (hProd : |p - gd| ≤ 1 / 131072)
    (hLo : exM - (a + 1 / 65536 + 1 / 2048 * S + ms * S) ≤ cont)
    (hHi : cont ≤ exM + (a + 1 / 65536 + 1 / 2048 * S + mr * S)) :
    r - gd + exM - (a + 1 / 32768 + (3 / 4096 + ms) * S) ≤ t ∧
      t ≤ r - gd + exM + (a + 1 / 32768 + (3 / 4096 + mr) * S) := by
  have h1 : |(r - p) - (r - gd)| ≤ 1 / 131072 := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hProd
  have h2 : |(c + cont) - (r - gd + cont)| ≤ 1 / 65536 := by
    rw [add_sub_add_right_eq_sub]
    exact (q_abs_sub_le_of_add hCen h1).trans_eq
      (q_div_add_div_eq 1 131072 1 131072 1 65536 rfl rfl rfl rfl)
  have hTot : |t - (r - gd + cont)| ≤ 1 / 4096 * S + 1 / 65536 :=
    q_abs_sub_le_of_add hSum h2
  have hHalf : (1 : ℚ) / 65536 + 1 / 65536 = 1 / 32768 :=
    q_div_add_div_eq 1 65536 1 65536 1 32768 rfl rfl rfl rfl
  have hFrac : (1 : ℚ) / 2048 + 1 / 4096 = 3 / 4096 :=
    q_div_add_div_eq 1 2048 1 4096 3 4096 rfl rfl rfl rfl
  have hComb (m : ℚ) : a + 1 / 65536 + 1 / 2048 * S + m * S + (1 / 4096 * S + 1 / 65536) =
      a + 1 / 32768 + (3 / 4096 + m) * S := by
    rw [add_mul, ← hFrac, add_mul, ← hHalf]
    ac_rfl
  constructor
  · have hA := add_le_add (abs_le.mp hTot).1 (le_refl (r - gd + cont))
    rw [sub_add_cancel, neg_add_eq_sub] at hA
    have hB := sub_le_sub_right (add_le_add (le_refl (r - gd)) hLo) (1 / 4096 * S + 1 / 65536)
    rw [← add_sub_assoc, sub_sub, hComb ms] at hB
    exact hB.trans hA
  · have hA := add_le_add (abs_le.mp hTot).2 (le_refl (r - gd + cont))
    rw [sub_add_cancel, add_comm] at hA
    have hB := add_le_add (add_le_add (le_refl (r - gd)) hHi) (le_refl (1 / 4096 * S + 1 / 65536))
    rw [← add_assoc (r - gd) exM, add_assoc (r - gd + exM), hComb mr] at hB
    exact hA.trans hB

variable {criterion : Criterion} {dimension : Dimension}

private theorem zero_fin : Binary32.zero.Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem zero_numeric : numerical32 Binary32.zero = 0 := rfl

def termRadius : ℚ := 1 / 131072 + 1 / 2048

theorem expectation_numeric (value : Expectation) :
    value.value.Finite ∧ 0 ≤ numerical32 value.value ∧ numerical32 value.value ≤ 1 := by
  have bounds := CurrentModels.interval_numeric expectationRange value
  have lower : numerical32 expectationRange.lower = 0 := zero_numeric
  have upper : numerical32 expectationRange.upper = 1 :=
    q_b32_pow_eq 8388608 23 1 rfl
  rw [lower, upper] at bounds
  exact ⟨value.legal.1, bounds.1, bounds.2⟩

theorem term_bound {rule : ValueRule} (weight : Weight rule) (expected : Expectation) :
    (weight.value.mul expected.value).Finite ∧
      |numerical32 (weight.value.mul expected.value) -
        numerical32 weight.value * numerical32 expected.value| ≤ 1 / 131072 ∧
      |numerical32 (weight.value.mul expected.value)| ≤ 101 := by
  have w := weight_numerical_bound rule weight
  have n := expectation_numeric expected
  have product : |numerical32 weight.value * numerical32 expected.value| ≤ 101 := by
    rw [abs_mul, abs_of_nonneg n.2.1]
    have hM := mul_le_mul w.2 n.2.2 n.2.1 (Nat.cast_nonneg 101)
    rwa [mul_one] at hM
  have rounded := binary32_rounded_mul weight.value expected.value w.1 n.1
    (product.trans (q_nat_le 101 8589934592 rfl))
  have cap := binary32_rounded_exact (Binary32.mk 0x42ca0000)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  have capValue : numerical32 (Binary32.mk 0x42ca0000) = 101 :=
    q_b32_pow_eq 13238272 17 101 rfl
  rw [capValue] at cap
  refine ⟨rounded.1,
    binary32_mul_unit_error _ _ w.1 n.1 rounded.1 (product.trans (q_nat_le 101 128 rfl)),
    abs_le.mpr ⟨?_, ?_⟩⟩
  · exact Rounded.mono cap.neg rounded.2 (abs_le.mp product).1
  · exact Rounded.mono rounded.2 cap (abs_le.mp product).2

theorem sum_rounding (terms : List (Binary32 × ℚ)) (initial : Binary32)
    (finite : initial.Finite)
    (room : |numerical32 initial| + 102 * (terms.length : ℚ) ≤ 8192)
    (close : ∀ term ∈ terms, term.1.Finite ∧ |numerical32 term.1| ≤ 101 ∧
      |numerical32 term.1 - term.2| ≤ 1 / 131072) :
    (Binary32.sumFrom initial (terms.map Prod.fst)).Finite ∧
      |numerical32 (Binary32.sumFrom initial (terms.map Prod.fst)) -
        (numerical32 initial + (terms.map Prod.snd).sum)| ≤
          (terms.length : ℚ) * termRadius ∧
      |numerical32 (Binary32.sumFrom initial (terms.map Prod.fst))| ≤
        |numerical32 initial| + 102 * (terms.length : ℚ) := by
  induction terms generalizing initial with
  | nil =>
    simp only [List.map_nil, Binary32.sumFrom_def, List.foldl_nil, List.sum_nil, add_zero,
      sub_self, abs_zero, List.length_nil, Nat.cast_zero, zero_mul, mul_zero, le_rfl,
      and_self, finite]
  | cons term rest ih =>
    obtain ⟨termFinite, termBound, termClose⟩ := close term (List.mem_cons_self ..)
    have count : (((term :: rest).length : Nat) : ℚ) = (rest.length : ℚ) + 1 := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [count] at room
    have nonnegative : (0 : ℚ) ≤ (rest.length : ℚ) := Nat.cast_nonneg _
    have roomExp : |numerical32 initial| + 102 + 102 * (rest.length : ℚ) ≤ 8192 := by
      rw [mul_add, mul_one, add_comm (102 * _), ← add_assoc] at room; exact room
    have initRoom : |numerical32 initial| + 102 ≤ 8192 :=
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg 102) nonnegative)).trans roomExp
    have exactBound : |numerical32 initial + numerical32 term.1| ≤ 8192 :=
      ((abs_add_le _ _).trans (add_le_add le_rfl (termBound.trans (q_nat_le 101 102 rfl)))).trans
        initRoom
    have sum := binary32_rounded_add initial term.1 finite termFinite
      (exactBound.trans (q_nat_le 8192 8589934592 rfl))
    have error := binary32_add_sum_error initial term.1 finite termFinite sum.1 exactBound
    have magnitude : |numerical32 (initial.add term.1)| ≤ |numerical32 initial| + 102 := by
      have h1 := q_abs_le_of_sub error
      have h2 := h1.trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl termBound)) le_rfl)
      have h102 : (101 : ℚ) + 1 / 2048 ≤ 102 :=
        (add_le_add le_rfl (div_le_one_of_le₀ (q_nat_le 1 2048 rfl) (Nat.cast_nonneg 2048))).trans
          (q_nat_add_le 101 1 102 rfl)
      rw [add_assoc] at h2
      exact h2.trans (add_le_add le_rfl h102)
    have tail := ih (initial.add term.1) sum.1
      ((add_le_add magnitude le_rfl).trans roomExp)
      (fun other member => close other (List.mem_cons_of_mem term member))
    have same : Binary32.sumFrom initial ((term :: rest).map Prod.fst) =
        Binary32.sumFrom (initial.add term.1) (rest.map Prod.fst) := by
      simp only [List.map_cons, Binary32.sumFrom_def, List.foldl_cons]
    have expand : ((rest.length : ℚ) + 1) * termRadius =
        (rest.length : ℚ) * termRadius + termRadius := by
      rw [add_mul, one_mul]
    have step : (1 : ℚ) / 2048 + 1 / 131072 = termRadius := add_comm _ _
    rw [same, count, expand]
    refine ⟨tail.1, ?_, ?_⟩
    · have split : numerical32 (Binary32.sumFrom (initial.add term.1) (rest.map Prod.fst)) -
          (numerical32 initial + ((term :: rest).map Prod.snd).sum) =
          (numerical32 (Binary32.sumFrom (initial.add term.1) (rest.map Prod.fst)) -
            (numerical32 (initial.add term.1) + (rest.map Prod.snd).sum)) +
          ((numerical32 (initial.add term.1) - (numerical32 initial + numerical32 term.1)) +
            (numerical32 term.1 - term.2)) := by
        simp only [List.map_cons, List.sum_cons]
        rw [← add_assoc (numerical32 initial),
          ← sub_add_sub_cancel _
            (numerical32 (initial.add term.1) + (rest.map Prod.snd).sum)]
        congr 1
        rw [add_sub_add_right_eq_sub, sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_add_sub_cancel]
      rw [split]
      exact (abs_add_le _ _).trans (add_le_add tail.2.1
        (((abs_add_le _ _).trans (add_le_add error termClose)).trans_eq step))
    · rw [mul_add, mul_one, add_comm (102 * _), ← add_assoc]
      exact tail.2.2.trans (add_le_add magnitude le_rfl)

def rankedTerm (value : ValueFunction criterion dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat) (entry : RankIdx dimension × FeatIdx dimension) :
    Binary32 × ℚ :=
  (((value.controller.learners.get action).state.weights.get entry.2).value.mul
      (expected.get entry.1).value,
    numerical32 ((value.controller.learners.get action).state.weights.get entry.2).value *
      numerical32 (expected.get entry.1).value)

def exactRankedValue (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat) : ℚ :=
  ((ranked.occupied.map (rankedTerm value expected action)).map Prod.snd).sum

theorem rankedValues_get (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat) :
    (value.rankedValues ranked expected).get action =
      Binary32.sumFrom .zero ((ranked.occupied.map (rankedTerm value expected action)).map
        Prod.fst) := by
  simp only [ValueFunction.rankedValues_def, Binary32.sumMap_eq, vector_get, Vector.getElem_map,
    rankedTerm, Function.comp_def, List.map_map]

theorem rankedTerm_close (value : ValueFunction criterion dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat) (entry : RankIdx dimension × FeatIdx dimension) :
    (rankedTerm value expected action entry).1.Finite ∧
      |numerical32 (rankedTerm value expected action entry).1| ≤ 101 ∧
      |numerical32 (rankedTerm value expected action entry).1 -
        (rankedTerm value expected action entry).2| ≤ 1 / 131072 := by
  have bound := term_bound
    ((value.controller.learners.get action).state.weights.get entry.2) (expected.get entry.1)
  exact ⟨bound.1, bound.2.2, bound.2.1⟩

theorem ranked_value_rounding (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat)
    (narrow : (rankDimension dimension).capacity ≤ 64) :
    ((value.rankedValues ranked expected).get action).Finite ∧
      |numerical32 ((value.rankedValues ranked expected).get action) -
        exactRankedValue value ranked expected action| ≤
          (ranked.occupied.length : ℚ) * termRadius ∧
      |numerical32 ((value.rankedValues ranked expected).get action)| ≤
        102 * (ranked.occupied.length : ℚ) := by
  rw [rankedValues_get]
  have count : (ranked.occupied.map (rankedTerm value expected action)).length =
      ranked.occupied.length := List.length_map _
  have few : (ranked.occupied.length : ℚ) ≤ 64 :=
    Nat.cast_le.mpr (le_trans ranked.occupied_length narrow)
  have sum := sum_rounding (ranked.occupied.map (rankedTerm value expected action)) .zero
    zero_fin
    (by
      rw [zero_numeric, abs_zero, zero_add, count]
      exact (mul_le_mul_of_nonneg_left few (Nat.cast_nonneg 102)).trans
        (q_nat_mul_le 102 64 8192 rfl))
    (by
      intro term member
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
      exact rankedTerm_close value expected action entry)
  rw [count, zero_numeric, abs_zero, zero_add, zero_add] at sum
  exact sum

theorem ranked_value_bound (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat) :
    ((value.rankedValues ranked expected).get action).Finite ∧
      |numerical32 ((value.rankedValues ranked expected).get action)| ≤
        predictionRadius ranked.occupied.length := by
  rw [rankedValues_get]
  have sum := prediction_sumFrom_bound 0 .zero
    ((ranked.occupied.map (rankedTerm value expected action)).map Prod.fst) zero_fin
    (by change |(0 : ℚ)| ≤ (0 : ℚ) * 256; rw [abs_zero, zero_mul])
    (by
      intro word member
      obtain ⟨term, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp inside
      have close := rankedTerm_close value expected action entry
      exact ⟨close.1, close.2.1⟩)
  simpa only [List.length_map, Nat.zero_add] using sum

theorem ranked_values_congr (first second : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat)
    (same : ∀ entry ∈ ranked.occupied,
      (first.controller.learners.get action).state.weights.get entry.2 =
        (second.controller.learners.get action).state.weights.get entry.2) :
    (first.rankedValues ranked expected).get action =
      (second.rankedValues ranked expected).get action := by
  rw [rankedValues_get, rankedValues_get]
  exact congrArg (Binary32.sumFrom Binary32.zero) (congrArg (List.map Prod.fst)
    (List.map_congr_left fun entry member => by simp only [rankedTerm, same entry member]))

theorem ranked_value_propagation (before after : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat) :
    exactRankedValue after ranked expected action -
        exactRankedValue before ranked expected action =
      (ranked.occupied.map fun entry =>
        (numerical32 ((after.controller.learners.get action).state.weights.get entry.2).value -
          numerical32 ((before.controller.learners.get action).state.weights.get entry.2).value) *
          numerical32 (expected.get entry.1).value).sum := by
  unfold exactRankedValue
  induction ranked.occupied with
  | nil => simp only [List.map_nil, List.sum_nil, sub_self]
  | cons entry rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [rankedTerm]
    rw [sub_mul, add_sub_add_comm]

theorem ranked_values_vacant (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity)
    (action : Action metaCount.word.toNat) (vacant : ranked.occupied = []) :
    (value.rankedValues ranked expected).get action = Binary32.zero := by
  rw [rankedValues_get, vacant, Binary32.sumFrom_def]
  rfl

theorem ranked_nominal_bound (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity) :
    (value.rankedNominal ranked expected).Finite ∧
      |numerical32 (value.rankedNominal ranked expected)| ≤
        predictionRadius ranked.occupied.length := by
  have each := fun action => ranked_value_bound value ranked expected action
  cases criterion with
  | discounted =>
    obtain ⟨chosen, same⟩ := (best_spec
      (⟨value.rankedValues ranked expected, value.epsilon⟩ : PolicySnapshot metaCount)
      fun action => (each action).1).1
    change (PolicySnapshot.best (⟨value.rankedValues ranked expected, value.epsilon⟩ :
      PolicySnapshot metaCount)).Finite ∧ |numerical32 (PolicySnapshot.best
        (⟨value.rankedValues ranked expected, value.epsilon⟩ : PolicySnapshot metaCount))| ≤ _
    rw [same]
    exact each chosen
  | differential =>
    exact expected_bound
      (⟨value.rankedValues ranked expected, value.epsilon⟩ : PolicySnapshot metaCount) _ each

variable {count : Word.Count}

instance : Nonempty (Action count.word.toNat) := ⟨firstAction count⟩

theorem best_rounding (snapshot : PolicySnapshot count) (exact : Action count.word.toNat → ℚ)
    (radius : ℚ)
    (close : ∀ action, (snapshot.values.get action).Finite ∧
      |numerical32 (snapshot.values.get action) - exact action| ≤ radius) :
    snapshot.best.Finite ∧
      |numerical32 snapshot.best - Finset.univ.sup' Finset.univ_nonempty exact| ≤ radius := by
  have spec := best_spec snapshot fun action => (close action).1
  obtain ⟨chosen, same⟩ := spec.1
  rw [same]
  refine ⟨(close chosen).1, abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨best, _, attained⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty exact
    have dominated := spec.2 best
    rw [same] at dominated
    have near := (abs_le.mp (close best).2).1
    rw [attained]
    exact near.trans (sub_le_sub_right dominated (exact best))
  · have upper : exact chosen ≤ Finset.univ.sup' Finset.univ_nonempty exact :=
      Finset.le_sup' exact (Finset.mem_univ chosen)
    have near := (abs_le.mp (close chosen).2).2
    exact (sub_le_sub_left upper _).trans near

def deviationWord (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) (action : Action metaCount.word.toNat) : Binary32 :=
  (transition.deviations.get action).state.linearPrediction (transition.ranked.input features)

theorem deviation_bound (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) (action : Action metaCount.word.toNat) :
    (deviationWord transition features action).Finite ∧
      |numerical32 (deviationWord transition features action)| ≤
        predictionRadius (transition.ranked.input features).indices.length :=
  prediction_bound (transition.deviations.get action).state (transition.ranked.input features)

def exactOutcomeValue (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (action : Action metaCount.word.toNat) : ℚ :=
  exactRankedValue value transition.ranked (transition.expected features) action +
    numerical32 shared + numerical32 (deviationWord transition features action)

theorem rank_capacity (dimension : Dimension) : (rankDimension dimension).capacity ≤ 32768 := by
  have bound := rankExponentFrom_le dimension.capacity 15 0
  change rankWidth dimension ≤ 2 ^ 15
  rw [rankWidth_eq]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.zero_add 15 ▸ bound)

theorem ranked_radius (ranked : RankedFeatures dimension) :
    predictionRadius ranked.occupied.length ≤ 8388608 := by
  have width := le_trans ranked.occupied_length (rank_capacity dimension)
  unfold predictionRadius
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (le_trans (Nat.min_le_left _ _) width)) (Nat.cast_nonneg 256)).trans
    (q_nat_mul_le 32768 256 8388608 rfl)

theorem radius_cap (inputs : Nat) : predictionRadius inputs ≤ 4294967296 := by
  unfold predictionRadius
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.min_le_right inputs (2 ^ 24))) (Nat.cast_nonneg 256)).trans
    (q_nat_mul_le (2 ^ 24) 256 4294967296 rfl)

theorem input_radius (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    predictionRadius (ranked.input features).indices.length ≤ 8388608 := by
  have width := le_trans (active_cardinality (ranked.input features)) (rank_capacity dimension)
  unfold predictionRadius
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (le_trans (Nat.min_le_left _ _) width)) (Nat.cast_nonneg 256)).trans
    (q_nat_mul_le 32768 256 8388608 rfl)

def wideOutcome (ranked shared deviation : Binary32) : Binary64 :=
  ((Conversion.widen ranked).add (Conversion.widen shared)).add (Conversion.widen deviation)

theorem outcomeValues_get (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (action : Action metaCount.word.toNat) :
    (transition.outcomeValues value features shared).get action =
      Conversion.narrow (wideOutcome
        ((value.rankedValues transition.ranked (transition.expected features)).get action)
        shared (deviationWord transition features action)) := by
  simp only [Transition.outcomeValues_def, Transition.expected, deviationWord, wideOutcome,
    vector_get, Vector.getElem_ofFn, Fin.eta]

theorem wide_total (ranked shared deviation : Binary32)
    (rankedFinite : ranked.Finite) (sharedFinite : shared.Finite)
    (deviationFinite : deviation.Finite) (rankedBound : |numerical32 ranked| ≤ 8388608)
    (sharedBound : |numerical32 shared| ≤ 4294967296)
    (deviationBound : |numerical32 deviation| ≤ 8388608) :
    (wideOutcome ranked shared deviation).Finite ∧
      |numerical64 (wideOutcome ranked shared deviation) -
        (numerical32 ranked + numerical32 shared + numerical32 deviation)| ≤ 1 / 65536 ∧
      |numerical64 (wideOutcome ranked shared deviation)| ≤
        |numerical32 ranked| + |numerical32 shared| + |numerical32 deviation| + 1 / 65536 := by
  have radius : (1 : ℚ) / 137438953472 * (2 : ℚ) ^ 20 = 1 / 131072 :=
    q_div_pow_eq 137438953472 20 131072 rfl rfl rfl
  have limit : (65536 : ℚ) * (2 : ℚ) ^ 20 = 68719476736 :=
    q_nat_mul_pow_eq 65536 20 68719476736 rfl
  have firstTriangle := abs_add_le (numerical32 ranked) (numerical32 shared)
  have first := binary64_add_scaled (Conversion.widen ranked) (Conversion.widen shared) 20
    (Nat.le_of_ble_eq_true rfl) (Conversion.widen_finite ranked rankedFinite)
    (Conversion.widen_finite shared sharedFinite)
    (by
      rw [numerical_widen_exact ranked rankedFinite, numerical_widen_exact shared sharedFinite,
        limit]
      exact (firstTriangle.trans (add_le_add rankedBound sharedBound)).trans
        (q_nat_add_le 8388608 4294967296 68719476736 rfl))
  have firstError := first.2
  rw [numerical_widen_exact ranked rankedFinite, numerical_widen_exact shared sharedFinite,
    radius] at firstError
  have firstSize : |numerical64 ((Conversion.widen ranked).add (Conversion.widen shared))| ≤
      |numerical32 ranked| + |numerical32 shared| + 1 / 131072 :=
    (q_abs_le_of_sub firstError).trans (add_le_add firstTriangle le_rfl)
  have secondTriangle := abs_add_le
    (numerical64 ((Conversion.widen ranked).add (Conversion.widen shared)))
    (numerical32 deviation)
  have second := binary64_add_scaled ((Conversion.widen ranked).add (Conversion.widen shared))
    (Conversion.widen deviation) 20 (Nat.le_of_ble_eq_true rfl) first.1
    (Conversion.widen_finite deviation deviationFinite)
    (by
      rw [numerical_widen_exact deviation deviationFinite, limit]
      have hB1 : |numerical32 ranked| + |numerical32 shared| + 1 / 131072 ≤ 4303355905 :=
        (add_le_add (add_le_add rankedBound sharedBound) (q_div_le_nat 1 131072 1 rfl rfl)).trans
          (q_nat_add3_le 8388608 4294967296 1 4303355905 rfl)
      exact (secondTriangle.trans (add_le_add (firstSize.trans hB1) deviationBound)).trans
        (q_nat_add_le 4303355905 8388608 68719476736 rfl))
  have secondError := second.2
  rw [numerical_widen_exact deviation deviationFinite, radius] at secondError
  change (((Conversion.widen ranked).add (Conversion.widen shared)).add
      (Conversion.widen deviation)).Finite ∧
    |numerical64 (((Conversion.widen ranked).add (Conversion.widen shared)).add
      (Conversion.widen deviation)) -
        (numerical32 ranked + numerical32 shared + numerical32 deviation)| ≤ 1 / 65536 ∧
    |numerical64 (((Conversion.widen ranked).add (Conversion.widen shared)).add
      (Conversion.widen deviation))| ≤
        |numerical32 ranked| + |numerical32 shared| + |numerical32 deviation| + 1 / 65536
  have close : |numerical64 (((Conversion.widen ranked).add (Conversion.widen shared)).add
      (Conversion.widen deviation)) -
        (numerical32 ranked + numerical32 shared + numerical32 deviation)| ≤ 1 / 65536 := by
    have hFirstShift :
        |numerical64 ((Conversion.widen ranked).add (Conversion.widen shared)) +
          numerical32 deviation -
            (numerical32 ranked + numerical32 shared + numerical32 deviation)| ≤ 1 / 131072 := by
      rw [add_sub_add_right_eq_sub]
      exact firstError
    exact (q_abs_sub_le_of_add secondError hFirstShift).trans_eq
      (q_div_add_div_eq 1 131072 1 131072 1 65536 rfl rfl rfl rfl)
  refine ⟨second.1, close, ?_⟩
  exact (q_abs_le_of_sub close).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add firstTriangle le_rfl)) le_rfl)

theorem allowance_small (ranked : RankedFeatures dimension)
    (narrow : (rankDimension dimension).capacity ≤ 64) :
    0 ≤ (ranked.occupied.length : ℚ) * termRadius ∧
      (ranked.occupied.length : ℚ) * termRadius ≤ 1 / 16 := by
  have few : (ranked.occupied.length : ℚ) ≤ 64 :=
    Nat.cast_le.mpr (le_trans ranked.occupied_length narrow)
  have hRadiusNonneg : (0 : ℚ) ≤ termRadius :=
    add_nonneg (q_div_nn 1 131072) (q_div_nn 1 2048)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hRadiusNonneg, ?_⟩
  have hEq : termRadius = 65 / 131072 :=
    q_div_add_div_eq 1 131072 1 2048 65 131072 rfl rfl rfl rfl
  exact (mul_le_mul_of_nonneg_right few hRadiusNonneg).trans
    (hEq ▸ q_nat_mul_div_le 64 65 131072 1 16 rfl rfl rfl)

theorem outcome_total (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (action : Action metaCount.word.toNat)
    (narrow : (rankDimension dimension).capacity ≤ 64) (finite : shared.Finite)
    (bound : |numerical32 shared| ≤ 4294967296) :
    (wideOutcome
        ((value.rankedValues transition.ranked (transition.expected features)).get action)
        shared (deviationWord transition features action)).Finite ∧
      |numerical64 (wideOutcome
        ((value.rankedValues transition.ranked (transition.expected features)).get action)
        shared (deviationWord transition features action)) -
        exactOutcomeValue transition value features shared action| ≤
          (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 ∧
      |numerical64 (wideOutcome
        ((value.rankedValues transition.ranked (transition.expected features)).get action)
        shared (deviationWord transition features action))| ≤ 4311744513 := by
  have ranked := ranked_value_rounding value transition.ranked (transition.expected features)
    action narrow
  have few : (transition.ranked.occupied.length : ℚ) ≤ 64 :=
    Nat.cast_le.mpr (le_trans transition.ranked.occupied_length narrow)
  have rankedCap : |numerical32 ((value.rankedValues transition.ranked
      (transition.expected features)).get action)| ≤ 8388608 :=
    ranked.2.2.trans ((mul_le_mul_of_nonneg_left few (Nat.cast_nonneg 102)).trans
      (q_nat_mul_le 102 64 8388608 rfl))
  have deviation := deviation_bound transition features action
  have deviationCap := le_trans deviation.2 (input_radius transition.ranked features)
  have total := wide_total _ shared _ ranked.1 finite deviation.1 rankedCap bound deviationCap
  refine ⟨total.1, ?_, ?_⟩
  · unfold exactOutcomeValue
    have hShift :
        |numerical32 ((value.rankedValues transition.ranked
            (transition.expected features)).get action) + numerical32 shared +
            numerical32 (deviationWord transition features action) -
          (exactRankedValue value transition.ranked (transition.expected features) action +
            numerical32 shared + numerical32 (deviationWord transition features action))| ≤
          (transition.ranked.occupied.length : ℚ) * termRadius := by
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      exact ranked.2.1
    exact (q_abs_sub_le_of_add total.2.1 hShift).trans_eq (add_comm _ _)
  · exact total.2.2.trans
      ((add_le_add (add_le_add (add_le_add rankedCap bound) deviationCap)
        (q_div_le_nat 1 65536 1 rfl rfl)).trans
        (q_nat_add4_le 8388608 4294967296 8388608 1 4311744513 rfl))

private theorem pow20_div2048 : (1 : ℚ) / 2048 * (2 : ℚ) ^ 20 = 512 :=
  q_div_pow_nat_eq 2048 20 512 rfl rfl

private theorem cap128_value : numerical32 (Binary32.mk 0x43000000) = 128 :=
  q_b32_pow_eq 8388608 16 128 rfl

private theorem one_word_value : numerical32 Binary32.one = 1 :=
  q_b32_pow_eq 8388608 23 1 rfl

theorem outcome_value_rounding (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (action : Action metaCount.word.toNat) (k : Nat) (small : k ≤ 20)
    (narrow : (rankDimension dimension).capacity ≤ 64) (finite : shared.Finite)
    (bound : |numerical32 shared| ≤ 4294967296)
    (size : |exactOutcomeValue transition value features shared action| ≤ 7000 * (2 : ℚ) ^ k) :
    ((transition.outcomeValues value features shared).get action).Finite ∧
      |numerical32 ((transition.outcomeValues value features shared).get action) -
        exactOutcomeValue transition value features shared action| ≤
          (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 +
            1 / 2048 * (2 : ℚ) ^ k ∧
      |numerical32 ((transition.outcomeValues value features shared).get action)| ≤
        8000 * (2 : ℚ) ^ k := by
  rw [outcomeValues_get]
  have scale : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (one_le_two (α := ℚ))
  have total := outcome_total transition value features shared action narrow finite bound
  have allowance := allowance_small transition.ranked narrow
  have hSlack1 : (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 ≤ 1 :=
    (add_le_add allowance.2 le_rfl).trans
      ((q_div_add_div_eq 1 16 1 65536 4097 65536 rfl rfl rfl rfl).trans_le
        (q_div_le_nat 4097 65536 1 rfl rfl))
  have hWide : |numerical64 (wideOutcome
      ((value.rankedValues transition.ranked (transition.expected features)).get action)
      shared (deviationWord transition features action))| ≤ 7001 * (2 : ℚ) ^ k := by
    have h1 := (q_abs_le_of_sub total.2.1).trans
      (add_le_add size (hSlack1.trans (scale.trans_eq (one_mul _).symm)))
    rw [← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (q_nat_add_le 7000 1 7001 rfl)
      (zero_le_one.trans scale))
  have narrowed := narrow_scaled _ k small total.1
    (hWide.trans (mul_le_mul_of_nonneg_right (q_nat_le 7001 8192 rfl)
      (zero_le_one.trans scale)))
  have hErr : |numerical32 (Conversion.narrow (wideOutcome
      ((value.rankedValues transition.ranked (transition.expected features)).get action)
      shared (deviationWord transition features action))) -
      exactOutcomeValue transition value features shared action| ≤
      (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 +
        1 / 2048 * (2 : ℚ) ^ k :=
    (q_abs_sub_le_of_add narrowed.2 total.2.1).trans_eq (add_comm _ _)
  have hMag : |numerical32 (Conversion.narrow (wideOutcome
      ((value.rankedValues transition.ranked (transition.expected features)).get action)
      shared (deviationWord transition features action)))| ≤ 8000 * (2 : ℚ) ^ k := by
    have h1 := (q_abs_le_of_sub narrowed.2).trans
      (add_le_add hWide (mul_le_mul_of_nonneg_right (q_div_le_nat 1 2048 1 rfl rfl)
        (zero_le_one.trans scale)))
    rw [← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (q_nat_add_le 7001 1 8000 rfl)
      (zero_le_one.trans scale))
  exact ⟨narrowed.1, hErr, hMag⟩

theorem outcome_value_propagation (transition : Transition dimension criterion)
    (before after : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (action : Action metaCount.word.toNat) :
    exactOutcomeValue transition after features shared action -
        exactOutcomeValue transition before features shared action =
      (transition.ranked.occupied.map fun entry =>
        (numerical32 ((after.controller.learners.get action).state.weights.get entry.2).value -
          numerical32 ((before.controller.learners.get action).state.weights.get entry.2).value) *
          numerical32 ((transition.expected features).get entry.1).value).sum := by
  rw [← ranked_value_propagation before after transition.ranked (transition.expected features)
    action]
  unfold exactOutcomeValue
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

theorem outcome_decomposition (discount complete ranked residual : ℚ) :
    discount * residual + discount * ((complete - ranked) - residual) =
      discount * (complete - ranked) := by
  rw [← mul_add, add_sub_cancel]

theorem deterministic_outcome {actions : Type} [Fintype actions] [Nonempty actions]
    (discount : ℚ) (nonnegative : 0 ≤ discount) (complete ranked share : actions → ℚ)
    (residual : ℚ) (split : ∀ action, complete action = ranked action + share action) :
    Finset.univ.sup' Finset.univ_nonempty (fun action =>
        discount * ranked action + discount * residual +
          discount * (share action - residual)) =
      discount * Finset.univ.sup' Finset.univ_nonempty complete := by
  have each : (fun action => discount * ranked action + discount * residual +
      discount * (share action - residual)) = fun action => discount * complete action := by
    funext action
    rw [split action, add_assoc, ← mul_add, add_sub_cancel, ← mul_add]
  rw [each]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun action _ => mul_le_mul_of_nonneg_left
      (Finset.le_sup' complete (Finset.mem_univ action)) nonnegative
  · obtain ⟨best, _, attained⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty complete
    rw [attained]
    exact Finset.le_sup' (fun action => discount * complete action) (Finset.mem_univ best)

def outcomeRadius (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) (inputs : Nat) : ℚ :=
  predictionRadius transition.ranked.occupied.length + predictionRadius inputs +
    predictionRadius (transition.ranked.input features).indices.length + 513

theorem outcome_value_bound (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (inputs : Nat) (action : Action metaCount.word.toNat)
    (finite : shared.Finite) (bound : |numerical32 shared| ≤ predictionRadius inputs) :
    ((transition.outcomeValues value features shared).get action).Finite ∧
      |numerical32 ((transition.outcomeValues value features shared).get action)| ≤
        outcomeRadius transition features inputs := by
  rw [outcomeValues_get]
  have ranked := ranked_value_bound value transition.ranked (transition.expected features) action
  have deviation := deviation_bound transition features action
  have rankedCap := ranked_radius transition.ranked
  have sharedCap := radius_cap inputs
  have deviationCap := input_radius transition.ranked features
  have total := wide_total _ shared _ ranked.1 finite deviation.1 (le_trans ranked.2 rankedCap)
    (le_trans bound sharedCap) (le_trans deviation.2 deviationCap)
  have hWideCap : |numerical64 (wideOutcome
      ((value.rankedValues transition.ranked (transition.expected features)).get action)
      shared (deviationWord transition features action))| ≤ 8192 * (2 : ℚ) ^ 20 :=
    (total.2.2.trans
      ((add_le_add (add_le_add (add_le_add (ranked.2.trans rankedCap) (bound.trans sharedCap))
        (deviation.2.trans deviationCap)) (q_div_le_nat 1 65536 1 rfl rfl)).trans
        (q_nat_add4_le 8388608 4294967296 8388608 1 8589934592 rfl))).trans_eq
      (q_nat_mul_pow_eq 8192 20 8589934592 rfl).symm
  have narrowed := narrow_scaled _ 20 (Nat.le_of_ble_eq_true rfl) total.1 hWideCap
  have step := narrowed.2
  rw [pow20_div2048] at step
  refine ⟨narrowed.1, ?_⟩
  unfold outcomeRadius
  have hOuter := (q_abs_le_of_sub step).trans
    (add_le_add (total.2.2.trans (add_le_add (add_le_add (add_le_add ranked.2 bound) deviation.2)
      (q_div_le_nat 1 65536 1 rfl rfl))) le_rfl)
  rw [add_assoc] at hOuter
  exact hOuter.trans (add_le_add le_rfl (q_nat_add_le 1 512 513 rfl))

def exactOutcomeBest (transition : Transition dimension .discounted)
    (value : ValueFunction .discounted dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (exactOutcomeValue transition value features shared)

def horizon : ℚ := numerical32 Discount.g99.horizon

def clamp (x : ℚ) : ℚ := max (min x horizon) 0

theorem horizon_bounds : 0 ≤ horizon ∧ horizon ≤ 101 := by
  have finite : Discount.g99.horizon.Finite := Discount.g99.predictionRange.upperFinite
  have lower := (numerical32_order .zero Discount.g99.horizon zero_fin finite).mpr
    Discount.g99.predictionRange.ordered
  have upper := (numerical32_order Discount.g99.horizon (Binary32.mk 0x42ca0000) finite
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))).mpr (by decide)
  have capValue : numerical32 (Binary32.mk 0x42ca0000) = 101 :=
    q_b32_pow_eq 13238272 17 101 rfl
  rw [zero_numeric] at lower
  rw [capValue] at upper
  exact ⟨lower, upper⟩

theorem clamp_range (x : ℚ) : 0 ≤ clamp x ∧ clamp x ≤ horizon :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) horizon_bounds.1⟩

theorem clamp_lipschitz (x y : ℚ) : |clamp x - clamp y| ≤ |x - y| := by
  unfold clamp
  exact le_trans (abs_max_sub_max_le_abs _ _ _)
    (le_trans (abs_min_sub_min_le_max _ _ _ _)
      (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]))

theorem project_numeric (raw : Binary32) (finite : raw.Finite) :
    numerical32 (Prediction.project .g99 raw).value = clamp (numerical32 raw) := by
  have top : Discount.g99.horizon.Finite := Discount.g99.predictionRange.upperFinite
  have low := numerical32_less raw .zero finite zero_fin
  have high := numerical32_less Discount.g99.horizon raw top finite
  have bounds := horizon_bounds
  change numerical32 (raw.saturate .zero Discount.g99.horizon) = _
  rw [Binary32.saturate_eq_less]
  unfold clamp horizon
  rw [Binary32.finite_not_nan raw finite, low, high, zero_numeric]
  simp only [Bool.false_or, decide_eq_true_eq]
  split
  · rename_i negative
    rw [zero_numeric]
    exact (max_eq_right (le_trans (min_le_left _ _) (le_of_lt negative))).symm
  · split
    · rename_i above
      rw [min_eq_right (le_of_lt above)]
      exact (max_eq_left bounds.1).symm
    · rename_i notBelow notAbove
      rw [min_eq_left (not_lt.mp notAbove)]
      exact (max_eq_left (not_lt.mp notBelow)).symm

theorem clamped_add (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 8589934592) :
    (left.add right).Finite ∧
      |clamp (numerical32 (left.add right)) - clamp (numerical32 left + numerical32 right)| ≤
        1 / 131072 := by
  have sum := binary32_rounded_add left right leftFinite rightFinite bound
  have top := binary32_rounded_exact Discount.g99.horizon
    Discount.g99.predictionRange.upperFinite
  have bounds := horizon_bounds
  refine ⟨sum.1, ?_⟩
  by_cases above : horizon ≤ numerical32 left + numerical32 right
  · have rounded : horizon ≤ numerical32 (left.add right) := Rounded.mono top sum.2 above
    have exactSide : clamp (numerical32 left + numerical32 right) = horizon := by
      unfold clamp
      rw [min_eq_right above, max_eq_left bounds.1]
    have wordSide : clamp (numerical32 (left.add right)) = horizon := by
      unfold clamp
      rw [min_eq_right rounded, max_eq_left bounds.1]
    rw [exactSide, wordSide, sub_self, abs_zero]
    exact q_div_nn 1 131072
  · by_cases below : numerical32 left + numerical32 right ≤ 0
    · have rounded : numerical32 (left.add right) ≤ 0 := Rounded.mono sum.2 rounded_zero below
      have exactSide : clamp (numerical32 left + numerical32 right) = 0 := by
        unfold clamp
        exact max_eq_right (le_trans (min_le_left _ _) below)
      have wordSide : clamp (numerical32 (left.add right)) = 0 := by
        unfold clamp
        exact max_eq_right (le_trans (min_le_left _ _) rounded)
      rw [exactSide, wordSide, sub_self, abs_zero]
      exact q_div_nn 1 131072
    · have small : |numerical32 left + numerical32 right| ≤ 128 :=
        abs_le.mpr ⟨(neg_nonpos.mpr (Nat.cast_nonneg 128)).trans (le_of_lt (not_le.mp below)),
          (le_of_lt (not_le.mp above)).trans (bounds.2.trans (q_nat_le 101 128 rfl))⟩
      exact le_trans (clamp_lipschitz _ _)
        (binary32_add_unit_error left right leftFinite rightFinite sum.1 small)

theorem clamp_mono {x y : ℚ} (order : x ≤ y) : clamp x ≤ clamp y :=
  max_le_max (min_le_min order le_rfl) le_rfl

theorem clamp_above {x : ℚ} (above : horizon ≤ x) : clamp x = horizon := by
  unfold clamp
  rw [min_eq_right above, max_eq_left horizon_bounds.1]

theorem clamp_below {x : ℚ} (below : x ≤ 0) : clamp x = 0 := by
  unfold clamp
  exact max_eq_right (le_trans (min_le_left _ _) below)

theorem outcome_value_clamped (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (action : Action metaCount.word.toNat)
    (narrow : (rankDimension dimension).capacity ≤ 64) (finite : shared.Finite)
    (bound : |numerical32 shared| ≤ 4294967296) :
    ((transition.outcomeValues value features shared).get action).Finite ∧
      |clamp (numerical32 ((transition.outcomeValues value features shared).get action)) -
        clamp (exactOutcomeValue transition value features shared action)| ≤
          (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 + 1 / 2048 := by
  rw [outcomeValues_get]
  let w := wideOutcome
    ((value.rankedValues transition.ranked (transition.expected features)).get action)
    shared (deviationWord transition features action)
  have total := outcome_total transition value features shared action narrow finite bound
  have allowance := allowance_small transition.ranked narrow
  have reach := abs_le.mp total.2.1
  have top := horizon_bounds
  have wide := narrow_scaled w 20 (Nat.le_of_ble_eq_true rfl) total.1
    ((total.2.2.trans (q_nat_le 4311744513 8589934592 rfl)).trans_eq
      (q_nat_mul_pow_eq 8192 20 8589934592 rfl).symm)
  have far := wide.2
  rw [pow20_div2048] at far
  have farBounds := abs_le.mp far
  have hSlack1 : (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 ≤ 1 :=
    (add_le_add allowance.2 le_rfl).trans
      ((q_div_add_div_eq 1 16 1 65536 4097 65536 rfl rfl rfl rfl).trans_le
        (q_div_le_nat 4097 65536 1 rfl rfl))
  have hSlackNN : (0 : ℚ) ≤
      (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 + 1 / 2048 :=
    add_nonneg (add_nonneg allowance.1 (q_div_nn 1 65536)) (q_div_nn 1 2048)
  refine ⟨wide.1, ?_⟩
  by_cases inside : |numerical64 w| ≤ 8192
  · have tight := narrow_scaled w 0 (Nat.le_of_ble_eq_true rfl) total.1
      (by rw [pow_zero, mul_one]; exact inside)
    have step := tight.2
    rw [pow_zero, mul_one] at step
    exact le_trans (clamp_lipschitz _ _)
      ((q_abs_sub_le_of_add step total.2.1).trans_eq (add_comm _ _))
  · rcases lt_or_ge 8192 (numerical64 w) with above | notAbove
    · have hNHi : horizon ≤ numerical32 (Conversion.narrow w) := by
        have h1 := add_le_add farBounds.1 (le_refl (numerical64 w))
        rw [sub_add_cancel] at h1
        have h2 : (101 : ℚ) + 512 ≤ numerical64 w :=
          (q_nat_add_le 101 512 8192 rfl).trans above.le
        have h3 : (101 : ℚ) ≤ -512 + numerical64 w := by
          rw [neg_add_eq_sub]
          exact le_sub_iff_add_le.mpr h2
        exact top.2.trans (h3.trans h1)
      have hExHi : horizon ≤ exactOutcomeValue transition value features shared action := by
        have h1 := add_le_add reach.2
          (le_refl (exactOutcomeValue transition value features shared action))
        rw [sub_add_cancel] at h1
        have h2 : (101 : ℚ) + 1 ≤ numerical64 w :=
          (q_nat_add_le 101 1 8192 rfl).trans above.le
        have h3 : (101 : ℚ) + 1 ≤
            1 + exactOutcomeValue transition value features shared action :=
          h2.trans (h1.trans (add_le_add hSlack1 le_rfl))
        rw [add_comm (1 : ℚ)] at h3
        exact top.2.trans (le_of_add_le_add_right h3)
      rw [clamp_above hNHi, clamp_above hExHi, sub_self, abs_zero]
      exact hSlackNN
    · have below : numerical64 w < -8192 := by
        by_contra failure
        exact inside (abs_le.mpr ⟨not_lt.mp failure, notAbove⟩)
      have hNLo : numerical32 (Conversion.narrow w) ≤ 0 := by
        have h1 := add_le_add farBounds.2 (le_refl (numerical64 w))
        rw [sub_add_cancel] at h1
        have h2 : (512 : ℚ) + numerical64 w ≤ 512 + -8192 := add_le_add le_rfl below.le
        have h3 : (512 : ℚ) + -8192 ≤ 0 := by
          rw [← sub_eq_add_neg]
          exact sub_nonpos.mpr (q_nat_le 512 8192 rfl)
        exact h1.trans (h2.trans h3)
      have hExLo : exactOutcomeValue transition value features shared action ≤ 0 := by
        have h1 := add_le_add reach.1
          (le_refl (exactOutcomeValue transition value features shared action))
        rw [sub_add_cancel] at h1
        have h2 : exactOutcomeValue transition value features shared action ≤
            numerical64 w + 1 := by
          have hNeg := add_le_add (neg_le_neg hSlack1)
            (le_refl (exactOutcomeValue transition value features shared action))
          have hStep := hNeg.trans h1
          have hAdd := add_le_add hStep (le_refl (1 : ℚ))
          rw [neg_add_cancel_comm] at hAdd
          exact hAdd
        have h3 : numerical64 w + 1 ≤ -8192 + 1 := add_le_add below.le le_rfl
        have h4 : (-8192 : ℚ) + 1 ≤ 0 := by
          rw [neg_add_eq_sub]
          exact sub_nonpos.mpr (q_nat_le 1 8192 rfl)
        exact h2.trans (h3.trans h4)
      rw [clamp_below hNLo, clamp_below hExLo, sub_self, abs_zero]
      exact hSlackNN

theorem best_clamped {count : Word.Count} (snapshot : PolicySnapshot count)
    (exact : Action count.word.toNat → ℚ) (radius : ℚ)
    (close : ∀ action, (snapshot.values.get action).Finite ∧
      |clamp (numerical32 (snapshot.values.get action)) - clamp (exact action)| ≤ radius) :
    snapshot.best.Finite ∧
      |clamp (numerical32 snapshot.best) -
        clamp (Finset.univ.sup' Finset.univ_nonempty exact)| ≤ radius := by
  have spec := best_spec snapshot fun action => (close action).1
  obtain ⟨chosen, same⟩ := spec.1
  refine ⟨by rw [same]; exact (close chosen).1, abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨best, _, attained⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty exact
    have dominated := clamp_mono (spec.2 best)
    have near := (abs_le.mp (close best).2).1
    rw [attained]
    exact near.trans (sub_le_sub_right dominated _)
  · have upper := clamp_mono (Finset.le_sup' exact (Finset.mem_univ chosen))
    have near := (abs_le.mp (close chosen).2).2
    rw [same]
    exact (sub_le_sub_left upper _).trans near

theorem discounted_backup_close
    (reward continuation : Managed (Criterion.config .discounted .demon) dimension)
    (transition : Transition dimension .discounted)
    (value : ValueFunction .discounted dimension) (features : SwiftTd.ActiveSet dimension)
    (age : ModelAge) (gain : RewardRate) (radius : ℚ)
    (each : ∀ action, ((transition.outcomeValues value features
        (continuation.state.linearPrediction (modelInput .discounted features age))).get
          action).Finite ∧
      |clamp (numerical32 ((transition.outcomeValues value features
        (continuation.state.linearPrediction (modelInput .discounted features age))).get
          action)) -
        clamp (exactOutcomeValue transition value features
          (continuation.state.linearPrediction (modelInput .discounted features age))
          action)| ≤ radius) :
    let prediction := (Model.discounted reward continuation transition).predict value features age
    |numerical32 (prediction.target gain) -
      clamp (numerical32 prediction.reward.value +
        clamp (exactOutcomeBest transition value features
          (continuation.state.linearPrediction (modelInput .discounted features age))))| ≤
      radius + 1 / 131072 := by
  intro prediction
  have best := best_clamped
    (⟨transition.outcomeValues value features
      (continuation.state.linearPrediction (modelInput .discounted features age)),
      value.epsilon⟩ : PolicySnapshot metaCount)
    (exactOutcomeValue transition value features
      (continuation.state.linearPrediction (modelInput .discounted features age)))
    radius each
  have continuationValue := project_numeric _ best.1
  have continuationFinite := (Prediction.project .g99 (PolicySnapshot.best
    (⟨transition.outcomeValues value features
      (continuation.state.linearPrediction (modelInput .discounted features age)),
      value.epsilon⟩ : PolicySnapshot metaCount))).legal.1
  have continuationRange := clamp_range (numerical32 (PolicySnapshot.best
    (⟨transition.outcomeValues value features
      (continuation.state.linearPrediction (modelInput .discounted features age)),
      value.epsilon⟩ : PolicySnapshot metaCount)))
  rw [← continuationValue] at continuationRange
  have rewardBounds := CurrentModels.interval_numeric _ prediction.reward
  have lowerValue : numerical32 (Criterion.discounted.modelRewardRange).lower = 0 := zero_numeric
  rw [lowerValue] at rewardBounds
  have rewardTop : numerical32 (Criterion.discounted.modelRewardRange).upper = horizon := rfl
  rw [rewardTop] at rewardBounds
  have top := horizon_bounds
  have outer := clamped_add prediction.reward.value _ prediction.reward.legal.1
    continuationFinite
    (abs_le.mpr ⟨(neg_nonpos.mpr (Nat.cast_nonneg _)).trans
        (add_nonneg rewardBounds.1 continuationRange.1),
      (add_le_add rewardBounds.2 continuationRange.2).trans
        ((add_le_add top.2 top.2).trans (q_nat_add_le 101 101 8589934592 rfl))⟩)
  have continuationEq : prediction.continuation =
      (Prediction.project .g99 (PolicySnapshot.best
        (⟨transition.outcomeValues value features
          (continuation.state.linearPrediction (modelInput .discounted features age)),
          value.epsilon⟩ : PolicySnapshot metaCount))).value := by
    change ((Model.discounted reward continuation transition).predict value features
      age).continuation = _
    rw [Model.predict_def]
    dsimp only
    rw [Transition.lookahead_def, Criterion.modelContinuation_discounted]
    rfl
  have target : numerical32 (prediction.target gain) = clamp (numerical32
      (prediction.reward.value.add (Prediction.project .g99 (PolicySnapshot.best
        (⟨transition.outcomeValues value features
          (continuation.state.linearPrediction (modelInput .discounted features age)),
          value.epsilon⟩ : PolicySnapshot metaCount))).value)) := by
    unfold ModelPrediction.target
    dsimp only
    rw [continuationEq]
    exact project_numeric _ outer.1
  rw [target]
  rw [continuationValue] at outer
  have lifted := clamp_lipschitz
    (numerical32 prediction.reward.value + clamp (numerical32 (PolicySnapshot.best
      (⟨transition.outcomeValues value features
        (continuation.state.linearPrediction (modelInput .discounted features age)),
        value.epsilon⟩ : PolicySnapshot metaCount))))
    (numerical32 prediction.reward.value + clamp (exactOutcomeBest transition value features
      (continuation.state.linearPrediction (modelInput .discounted features age))))
  rw [add_sub_add_left_eq_sub] at lifted
  have chain := abs_sub_le
    (clamp (numerical32 (prediction.reward.value.add (Prediction.project .g99
      (PolicySnapshot.best (⟨transition.outcomeValues value features
        (continuation.state.linearPrediction (modelInput .discounted features age)),
        value.epsilon⟩ : PolicySnapshot metaCount))).value)))
    (clamp (numerical32 prediction.reward.value + clamp (numerical32 (PolicySnapshot.best
      (⟨transition.outcomeValues value features
        (continuation.state.linearPrediction (modelInput .discounted features age)),
        value.epsilon⟩ : PolicySnapshot metaCount)))))
    (clamp (numerical32 prediction.reward.value + clamp (exactOutcomeBest transition value
      features (continuation.state.linearPrediction (modelInput .discounted features age)))))
  have bestClose : |clamp (numerical32 (PolicySnapshot.best
      (⟨transition.outcomeValues value features
        (continuation.state.linearPrediction (modelInput .discounted features age)),
        value.epsilon⟩ : PolicySnapshot metaCount))) -
      clamp (exactOutcomeBest transition value features
        (continuation.state.linearPrediction (modelInput .discounted features age)))| ≤
      radius := best.2
  exact (chain.trans (add_le_add outer.2 (lifted.trans bestClose))).trans_eq (add_comm _ _)

theorem discounted_backup_rounding
    (reward continuation : Managed (Criterion.config .discounted .demon) dimension)
    (transition : Transition dimension .discounted)
    (value : ValueFunction .discounted dimension) (features : SwiftTd.ActiveSet dimension)
    (age : ModelAge) (gain : RewardRate) (narrow : (rankDimension dimension).capacity ≤ 64) :
    let prediction := (Model.discounted reward continuation transition).predict value features age
    |numerical32 (prediction.target gain) -
      clamp (numerical32 prediction.reward.value +
        clamp (exactOutcomeBest transition value features
          (continuation.state.linearPrediction (modelInput .discounted features age))))| ≤
      (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 + 1 / 2048 +
        1 / 131072 := by
  have sharedBound := prediction_bound continuation.state (modelInput .discounted features age)
  change (continuation.state.linearPrediction (modelInput .discounted features age)).Finite ∧
    |numerical32 (continuation.state.linearPrediction (modelInput .discounted features age))| ≤
      predictionRadius (modelInput .discounted features age).indices.length at sharedBound
  exact discounted_backup_close reward continuation transition value features age gain _
    fun action => outcome_value_clamped transition value features
      (continuation.state.linearPrediction (modelInput .discounted features age)) action narrow
      sharedBound.1 (le_trans sharedBound.2 (radius_cap _))

theorem words_sum {size : Nat} (words : Vector Binary32 size) :
    (words.toList.map numerical32).sum = ∑ action : Fin size, numerical32 (words.get action) := by
  rw [← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem ?_ ?_)
  · simp only [List.length_map, Vector.length_toList, List.length_ofFn]
  · intro index first second
    simp only [List.getElem_map, List.getElem_ofFn, vector_get, Vector.getElem_toList]

theorem greedy_mean_close (snapshot : PolicySnapshot count)
    (exact : Action count.word.toNat → ℚ) (radius : ℚ)
    (close : ∀ action, (snapshot.values.get action).Finite ∧
      |numerical32 (snapshot.values.get action) - exact action| ≤ radius) :
    |greedyMean snapshot -
      ((1 - numerical32 snapshot.epsilon.value) * Finset.univ.sup' Finset.univ_nonempty exact +
        numerical32 snapshot.epsilon.value *
          ((∑ action, exact action) / (count.word.toNat : ℚ)))| ≤ radius := by
  have rateBounds := CurrentModels.interval_numeric SwiftTd.exploreRange snapshot.epsilon
  have rateLower : numerical32 SwiftTd.exploreRange.lower = 0 := zero_numeric
  have rateUpper : numerical32 SwiftTd.exploreRange.upper = 1 := one_word_value
  rw [rateLower, rateUpper] at rateBounds
  have best := (best_rounding snapshot exact radius close).2
  have positive : (0 : ℚ) < (count.word.toNat : ℚ) := Nat.cast_pos.mpr count.positive
  have sums : |(snapshot.values.toList.map numerical32).sum - ∑ action, exact action| ≤
      (count.word.toNat : ℚ) * radius := by
    rw [words_sum, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have each := Finset.sum_le_sum fun action (_ : action ∈ Finset.univ) => (close action).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at each
    exact each
  have mean : |(snapshot.values.toList.map numerical32).sum / (count.word.toNat : ℚ) -
      (∑ action, exact action) / (count.word.toNat : ℚ)| ≤ radius := by
    rw [← sub_div, abs_div, abs_of_pos positive, div_le_iff₀ positive, mul_comm]
    exact sums
  have complement : 0 ≤ 1 - numerical32 snapshot.epsilon.value := sub_nonneg.mpr rateBounds.2
  unfold greedyMean
  rw [q_convex_sub]
  have triangle := abs_add_le
    ((1 - numerical32 snapshot.epsilon.value) *
      (numerical32 snapshot.best - Finset.univ.sup' Finset.univ_nonempty exact))
    (numerical32 snapshot.epsilon.value *
      ((snapshot.values.toList.map numerical32).sum / (count.word.toNat : ℚ) -
        (∑ action, exact action) / (count.word.toNat : ℚ)))
  rw [abs_mul, abs_mul, abs_of_nonneg complement, abs_of_nonneg rateBounds.1] at triangle
  have first := mul_le_mul_of_nonneg_left best complement
  have second := mul_le_mul_of_nonneg_left mean rateBounds.1
  exact triangle.trans
    ((add_le_add first second).trans_eq (by rw [← add_mul, sub_add_cancel, one_mul]))

theorem greedyMean_eq (snapshot : PolicySnapshot count)
    (finite : ∀ action, (snapshot.values.get action).Finite) :
    greedyMean snapshot =
      (1 - numerical32 snapshot.epsilon.value) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun action => numerical32 (snapshot.values.get action)) +
        numerical32 snapshot.epsilon.value *
          ((∑ action, numerical32 (snapshot.values.get action)) /
            (Fintype.card (Action count.word.toNat) : ℚ)) := by
  have best := (best_rounding snapshot (fun action => numerical32 (snapshot.values.get action))
    0 fun action => ⟨finite action, by rw [sub_self, abs_zero]⟩).2
  have same : numerical32 snapshot.best = Finset.univ.sup' Finset.univ_nonempty
      (fun action => numerical32 (snapshot.values.get action)) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp best)
  unfold greedyMean
  rw [same, words_sum, Fintype.card_fin]

theorem expected_expectation {outcomes : Type} [Fintype outcomes] (mass : outcomes → ℚ)
    (nonnegative : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (rate : SwiftTd.ExploreRate)
    (values : outcomes → Vector Binary32 count.word.toNat)
    (mixed : Vector Binary32 count.word.toNat) (k : Nat) (small : k ≤ 20)
    (few : count.word.toNat ≤ 8)
    (bounded : ∀ i action, ((values i).get action).Finite ∧
      |numerical32 ((values i).get action)| ≤ 8000 * (2 : ℚ) ^ k)
    (mixedBounded : ∀ action, (mixed.get action).Finite ∧
      |numerical32 (mixed.get action)| ≤ 8000 * (2 : ℚ) ^ k)
    (mixture : ∀ action, numerical32 (mixed.get action) =
      ∑ i, mass i * numerical32 ((values i).get action)) :
    numerical32 (PolicySnapshot.expected (⟨mixed, rate⟩ : PolicySnapshot count)) ≤
      ∑ i, mass i *
          numerical32 (PolicySnapshot.expected (⟨values i, rate⟩ : PolicySnapshot count)) +
        meanSlack * (2 : ℚ) ^ k + meanRadius * (2 : ℚ) ^ k := by
  have rateBounds := CurrentModels.interval_numeric SwiftTd.exploreRange rate
  have rateUpper : numerical32 SwiftTd.exploreRange.upper = 1 := one_word_value
  rw [rateUpper] at rateBounds
  have above := (expected_sandwich (⟨mixed, rate⟩ : PolicySnapshot count) k small few
    mixedBounded).2.2
  rw [greedyMean_eq (⟨mixed, rate⟩ : PolicySnapshot count) fun action =>
    (mixedBounded action).1] at above
  have below : ∀ i, (1 - numerical32 rate.value) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun action => numerical32 ((values i).get action)) +
      numerical32 rate.value * ((∑ action, numerical32 ((values i).get action)) /
        (Fintype.card (Action count.word.toNat) : ℚ)) - meanSlack * (2 : ℚ) ^ k ≤
      numerical32 (PolicySnapshot.expected (⟨values i, rate⟩ : PolicySnapshot count)) := by
    intro i
    have lower := (expected_sandwich (⟨values i, rate⟩ : PolicySnapshot count) k small few
      (bounded i)).2.1
    rw [greedyMean_eq (⟨values i, rate⟩ : PolicySnapshot count) fun action =>
      (bounded i action).1] at lower
    exact lower
  change numerical32 (PolicySnapshot.expected (⟨mixed, rate⟩ : PolicySnapshot count)) ≤
    (1 - numerical32 rate.value) * Finset.univ.sup' Finset.univ_nonempty
        (fun action => numerical32 (mixed.get action)) +
      numerical32 rate.value * ((∑ action, numerical32 (mixed.get action)) /
        (Fintype.card (Action count.word.toNat) : ℚ)) + meanRadius * (2 : ℚ) ^ k at above
  simp only [mixture] at above
  exact expectation_sandwiched mass nonnegative total (numerical32 rate.value)
    (meanSlack * (2 : ℚ) ^ k) (meanRadius * (2 : ℚ) ^ k) rateBounds.2
    (fun i action => numerical32 ((values i).get action)) _ _ above below

def exactOutcomeMean (transition : Transition dimension .differential)
    (value : ValueFunction .differential dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) : ℚ :=
  (1 - numerical32 value.epsilon.value) *
      Finset.univ.sup' Finset.univ_nonempty (exactOutcomeValue transition value features shared) +
    numerical32 value.epsilon.value *
      ((∑ action, exactOutcomeValue transition value features shared action) /
        (metaCount.word.toNat : ℚ))

theorem outcome_mean_rounding (transition : Transition dimension .differential)
    (value : ValueFunction .differential dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) (k : Nat) (small : k ≤ 20)
    (narrow : (rankDimension dimension).capacity ≤ 64) (finite : shared.Finite)
    (bound : |numerical32 shared| ≤ 4294967296)
    (size : ∀ action, |exactOutcomeValue transition value features shared action| ≤
      7000 * (2 : ℚ) ^ k) :
    (transition.lookahead value features shared).Finite ∧
      exactOutcomeMean transition value features shared -
          ((transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 +
            1 / 2048 * (2 : ℚ) ^ k + meanSlack * (2 : ℚ) ^ k) ≤
        numerical32 (transition.lookahead value features shared) ∧
      numerical32 (transition.lookahead value features shared) ≤
        exactOutcomeMean transition value features shared +
          ((transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 +
            1 / 2048 * (2 : ℚ) ^ k + meanRadius * (2 : ℚ) ^ k) ∧
      |numerical32 (transition.lookahead value features shared)| ≤ 8000 * (2 : ℚ) ^ k := by
  let snap : PolicySnapshot metaCount :=
    ⟨transition.outcomeValues value features shared, value.epsilon⟩
  have each := fun action => outcome_value_rounding transition value features shared action k
    small narrow finite bound (size action)
  have sandwich := expected_sandwich snap k small (Nat.le_of_ble_eq_true rfl)
    fun action => ⟨(each action).1, (each action).2.2⟩
  have close := greedy_mean_close snap (exactOutcomeValue transition value features shared)
    ((transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 + 1 / 2048 * (2 : ℚ) ^ k)
    fun action => ⟨(each action).1, (each action).2.1⟩
  have size := expected_bound snap (8000 * (2 : ℚ) ^ k)
    fun action => ⟨(each action).1, (each action).2.2⟩
  rw [Transition.lookahead_def]
  change snap.expected.Finite ∧ _
  unfold exactOutcomeMean
  refine ⟨sandwich.1, q_lower_chain close sandwich.2.1, q_upper_chain close sandwich.2.2, size.2⟩

theorem differential_backup_rounding
    (r c d : Managed (Criterion.config .differential .demon) dimension)
    (transition : Transition dimension .differential)
    (value : ValueFunction .differential dimension) (features : SwiftTd.ActiveSet dimension)
    (age : ModelAge) (gain : RewardRate) (k : Nat) (small : k ≤ 20)
    (narrow : (rankDimension dimension).capacity ≤ 64)
    (size : ∀ action, |exactOutcomeValue transition value features
      (c.state.linearPrediction (modelInput .differential features age)) action| ≤
        7000 * (2 : ℚ) ^ k) :
    let prediction := (Model.differential r c d transition).predict value features age
    (prediction.target gain).Finite ∧
      numerical32 prediction.reward.value -
          numerical32 gain.value * numerical32 prediction.duration.value +
          exactOutcomeMean transition value features
            (c.state.linearPrediction (modelInput .differential features age)) -
          ((transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
            (3 / 4096 + meanSlack) * (2 : ℚ) ^ k) ≤ numerical32 (prediction.target gain) ∧
      numerical32 (prediction.target gain) ≤
        numerical32 prediction.reward.value -
          numerical32 gain.value * numerical32 prediction.duration.value +
          exactOutcomeMean transition value features
            (c.state.linearPrediction (modelInput .differential features age)) +
          ((transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
            (3 / 4096 + meanRadius) * (2 : ℚ) ^ k) := by
  intro prediction
  have scale : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (one_le_two (α := ℚ))
  have sharedBound := prediction_bound c.state (modelInput .differential features age)
  change (c.state.linearPrediction (modelInput .differential features age)).Finite ∧
    |numerical32 (c.state.linearPrediction (modelInput .differential features age))| ≤
      predictionRadius (modelInput .differential features age).indices.length at sharedBound
  have outcome := outcome_mean_rounding transition value features
    (c.state.linearPrediction (modelInput .differential features age)) k small narrow
    sharedBound.1 (le_trans sharedBound.2 (radius_cap _)) size
  have rb := CurrentModels.interval_numeric _ prediction.reward
  have db := CurrentModels.interval_numeric _ prediction.duration
  have gb := CurrentModels.interval_numeric _ gain
  have cap : numerical32
      (Binary32.ofUInt64 Acorn.FeatureConstants.optionMaxDuration.toUInt64) = 128 := by
    rw [show Binary32.ofUInt64 Acorn.FeatureConstants.optionMaxDuration.toUInt64 =
      Binary32.mk 0x43000000 from rfl]
    exact cap128_value
  simp only [Criterion.modelRewardRange, zero_numeric, cap] at rb
  simp only [modelDurationRange, one_word_value, cap] at db
  have oneMk : numerical32 (Binary32.mk 0x3f800000) = 1 := one_word_value
  simp only [rewardRange, zero_numeric, oneMk] at gb
  have dNonneg : 0 ≤ numerical32 prediction.duration.value := le_trans zero_le_one db.1
  have productBound : |numerical32 gain.value * numerical32 prediction.duration.value| ≤ 128 := by
    rw [abs_of_nonneg (mul_nonneg gb.1 dNonneg)]
    exact (mul_le_mul gb.2 db.2 dNonneg zero_le_one).trans_eq (one_mul 128)
  have product := binary32_rounded_mul gain.value prediction.duration.value gain.legal.1
    prediction.duration.legal.1 (productBound.trans (q_nat_le 128 8589934592 rfl))
  have productError := binary32_mul_unit_error gain.value prediction.duration.value
    gain.legal.1 prediction.duration.legal.1 product.1 productBound
  have capWord := binary32_rounded_exact (Binary32.mk 0x43000000)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  rw [cap128_value] at capWord
  have productHigh : numerical32 (gain.value.mul prediction.duration.value) ≤ 128 :=
    Rounded.mono product.2 capWord (le_trans (le_abs_self _) productBound)
  have productLow : 0 ≤ numerical32 (gain.value.mul prediction.duration.value) :=
    Rounded.mono rounded_zero product.2 (mul_nonneg gb.1 dNonneg)
  have differenceBound : |numerical32 prediction.reward.value -
      numerical32 (gain.value.mul prediction.duration.value)| ≤ 128 :=
    abs_le.mpr ⟨(zero_sub (128 : ℚ)).symm.trans_le (sub_le_sub rb.1 productHigh),
      (sub_le_sub rb.2 productLow).trans_eq (sub_zero 128)⟩
  have centered := centered_reward_bound prediction.reward.value gain.value
    prediction.duration.value prediction.reward.legal.1 gain.legal.1 prediction.duration.legal.1
    rb gb db
  have centeredError := binary32_sub_unit_error prediction.reward.value
    (gain.value.mul prediction.duration.value) prediction.reward.legal.1 product.1 centered.1
    differenceBound
  have continuationSame : prediction.continuation = transition.lookahead value features
      (c.state.linearPrediction (modelInput .differential features age)) := by
    change ((Model.differential r c d transition).predict value features age).continuation = _
    rw [Model.predict_def]
  have sumBound : |numerical32 (prediction.reward.value.sub
      (gain.value.mul prediction.duration.value)) + numerical32 prediction.continuation| <
      8192 * (2 : ℚ) ^ k := by
    rw [continuationSame]
    have h128 : (128 : ℚ) ≤ 128 * (2 : ℚ) ^ k :=
      (mul_one (128 : ℚ)).symm.trans_le (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg 128))
    have hSum := (abs_add_le _ _).trans (add_le_add (centered.2.trans h128) outcome.2.2.2)
    rw [← add_mul] at hSum
    exact hSum.trans_lt (mul_lt_mul_of_pos_right (q_nat_add_lt 128 8000 8192 rfl)
      (zero_lt_one.trans_le scale))
  have sum := binary32_add_scaled
    (prediction.reward.value.sub (gain.value.mul prediction.duration.value))
    prediction.continuation k small centered.1 (continuationSame ▸ outcome.1) sumBound
  have target : prediction.target gain = (prediction.reward.value.sub
      (gain.value.mul prediction.duration.value)).add prediction.continuation := rfl
  rw [target]
  have sumErr := sum.2
  rw [continuationSame] at sumErr ⊢
  have hB := q_diff_backup_bounds sumErr centeredError productError outcome.2.1 outcome.2.2.1
  exact ⟨continuationSame ▸ sum.1, hB.1, hB.2⟩

theorem scale_exists (magnitude : ℚ) (n : Nat) (cap : magnitude ≤ 7000 * (2 : ℚ) ^ n) :
    ∃ k, k ≤ n ∧ magnitude ≤ 7000 * (2 : ℚ) ^ k ∧
      (2 : ℚ) ^ k ≤ max 1 (magnitude / 3500) := by
  induction n with
  | zero => exact ⟨0, le_rfl, cap, by rw [pow_zero]; exact le_max_left _ _⟩
  | succ n ih =>
    by_cases fits : magnitude ≤ 7000 * (2 : ℚ) ^ n
    · obtain ⟨k, small, room, scale⟩ := ih fits
      exact ⟨k, Nat.le_succ_of_le small, room, scale⟩
    · refine ⟨n + 1, le_rfl, cap, le_trans ?_ (le_max_right _ _)⟩
      refine (le_div_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_succ 3499))).mpr ?_
      rw [pow_succ, mul_assoc, mul_comm _ (2 * 3500),
        show (2 : ℚ) * 3500 = 7000 from q_nat_mul_eq 2 3500 7000 rfl]
      exact (not_le.mp fits).le

theorem differential_backup_relative
    (r c d : Managed (Criterion.config .differential .demon) dimension)
    (transition : Transition dimension .differential)
    (value : ValueFunction .differential dimension) (features : SwiftTd.ActiveSet dimension)
    (age : ModelAge) (gain : RewardRate) (narrow : (rankDimension dimension).capacity ≤ 64)
    (magnitude : ℚ)
    (within : ∀ action, |exactOutcomeValue transition value features
      (c.state.linearPrediction (modelInput .differential features age)) action| ≤ magnitude) :
    let prediction := (Model.differential r c d transition).predict value features age
    (prediction.target gain).Finite ∧
      numerical32 prediction.reward.value -
          numerical32 gain.value * numerical32 prediction.duration.value +
          exactOutcomeMean transition value features
            (c.state.linearPrediction (modelInput .differential features age)) -
          ((transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
            (3 / 4096 + meanSlack) * max 1 (magnitude / 3500)) ≤
        numerical32 (prediction.target gain) ∧
      numerical32 (prediction.target gain) ≤
        numerical32 prediction.reward.value -
          numerical32 gain.value * numerical32 prediction.duration.value +
          exactOutcomeMean transition value features
            (c.state.linearPrediction (modelInput .differential features age)) +
          ((transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
            (3 / 4096 + meanRadius) * max 1 (magnitude / 3500)) := by
  have sharedBound := prediction_bound c.state (modelInput .differential features age)
  change (c.state.linearPrediction (modelInput .differential features age)).Finite ∧
    |numerical32 (c.state.linearPrediction (modelInput .differential features age))| ≤
      predictionRadius (modelInput .differential features age).indices.length at sharedBound
  have allowance := allowance_small transition.ranked narrow
  have hSlack1 : (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 65536 ≤ 1 :=
    (add_le_add allowance.2 le_rfl).trans
      ((q_div_add_div_eq 1 16 1 65536 4097 65536 rfl rfl rfl rfl).trans_le
        (q_div_le_nat 4097 65536 1 rfl rfl))
  have capped : ∀ action, |exactOutcomeValue transition value features
      (c.state.linearPrediction (modelInput .differential features age)) action| ≤
      7000 * (2 : ℚ) ^ 20 := by
    intro action
    have total := outcome_total transition value features
      (c.state.linearPrediction (modelInput .differential features age)) action narrow
      sharedBound.1 (le_trans sharedBound.2 (radius_cap _))
    have hDiff := total.2.1
    rw [abs_sub_comm] at hDiff
    exact ((q_abs_le_of_sub hDiff).trans
      ((add_le_add total.2.2 hSlack1).trans
        (q_nat_add_le 4311744513 1 7340032000 rfl))).trans_eq
      (q_nat_mul_pow_eq 7000 20 7340032000 rfl).symm
  obtain ⟨k, small, room, scale⟩ := scale_exists (min magnitude (7000 * (2 : ℚ) ^ 20)) 20
    (min_le_right _ _)
  have wider : (2 : ℚ) ^ k ≤ max 1 (magnitude / 3500) :=
    le_trans scale (max_le_max le_rfl
      (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg 3500)))
  have result := differential_backup_rounding r c d transition value features age gain k small
    narrow fun action => le_trans (le_min (within action) (capped action)) room
  have radius : (0 : ℚ) ≤ 3 / 4096 + meanRadius :=
    add_nonneg (q_div_nn 3 4096) (add_nonneg (q_div_nn 1 2048) (q_div_nn 1 16777216))
  have slack : (0 : ℚ) ≤ 3 / 4096 + meanSlack :=
    add_nonneg (q_div_nn 3 4096)
      (add_nonneg (add_nonneg (q_div_nn 1 524288) (q_div_nn 1 2048))
        (add_nonneg (q_div_nn 1 2048) (q_div_nn 1 16777216)))
  have lowerScale := mul_le_mul_of_nonneg_left wider slack
  have upperScale := mul_le_mul_of_nonneg_left wider radius
  have lower : (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
      (3 / 4096 + meanSlack) * (2 : ℚ) ^ k ≤
      (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
        (3 / 4096 + meanSlack) * max 1 (magnitude / 3500) := add_le_add le_rfl lowerScale
  have upper : (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
      (3 / 4096 + meanRadius) * (2 : ℚ) ^ k ≤
      (transition.ranked.occupied.length : ℚ) * termRadius + 1 / 32768 +
        (3 / 4096 + meanRadius) * max 1 (magnitude / 3500) := add_le_add le_rfl upperScale
  exact ⟨result.1, le_trans (sub_le_sub_left lower _) result.2.1,
    le_trans result.2.2 (add_le_add le_rfl upper)⟩

theorem differential_continuation_bound
    (r c d : Managed (Criterion.config .differential .demon) dimension)
    (transition : Transition dimension .differential)
    (value : ValueFunction .differential dimension) (features : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    let prediction := (Model.differential r c d transition).predict value features age
    prediction.continuation.Finite ∧ |numerical32 prediction.continuation| ≤
      outcomeRadius transition features (modelInput .differential features age).indices.length := by
  intro prediction
  have shared := prediction_bound c.state (modelInput .differential features age)
  change (c.state.linearPrediction (modelInput .differential features age)).Finite ∧
    |numerical32 (c.state.linearPrediction (modelInput .differential features age))| ≤
      predictionRadius (modelInput .differential features age).indices.length at shared
  change ((Model.differential r c d transition).predict value features age).continuation.Finite ∧
    |numerical32 ((Model.differential r c d transition).predict value features age).continuation| ≤
      outcomeRadius transition features (modelInput .differential features age).indices.length
  rw [Model.predict_def]
  dsimp only
  rw [Transition.lookahead_def]
  exact expected_bound
    (⟨transition.outcomeValues value features
      (c.state.linearPrediction (modelInput .differential features age)), value.epsilon⟩ :
      PolicySnapshot metaCount) _
    fun action => outcome_value_bound transition value features _ _ action shared.1 shared.2

theorem differential_target_bound
    (r c d : Managed (Criterion.config .differential .demon) dimension)
    (transition : Transition dimension .differential)
    (value : ValueFunction .differential dimension) (features : SwiftTd.ActiveSet dimension)
    (age : ModelAge) (gain : RewardRate) :
    let prediction := (Model.differential r c d transition).predict value features age
    (prediction.target gain).Finite ∧ |numerical32 (prediction.target gain)| ≤
      outcomeRadius transition features (modelInput .differential features age).indices.length +
        384 := by
  intro prediction
  have rb := CurrentModels.interval_numeric _ prediction.reward
  have db := CurrentModels.interval_numeric _ prediction.duration
  have gb := CurrentModels.interval_numeric _ gain
  have one : numerical32 Binary32.one = 1 := one_word_value
  have cap : numerical32
      (Binary32.ofUInt64 Acorn.FeatureConstants.optionMaxDuration.toUInt64) = 128 := by
    rw [show Binary32.ofUInt64 Acorn.FeatureConstants.optionMaxDuration.toUInt64 =
      Binary32.mk 0x43000000 from rfl]
    exact cap128_value
  simp only [Criterion.modelRewardRange, zero_numeric, cap] at rb
  simp only [modelDurationRange, one, cap] at db
  change numerical32 (Binary32.mk 0x3f800000) = 1 at one
  simp only [rewardRange, zero_numeric, one] at gb
  have centered := centered_reward_bound prediction.reward.value gain.value
    prediction.duration.value prediction.reward.legal.1 gain.legal.1 prediction.duration.legal.1
    rb gb db
  have continuation := differential_continuation_bound r c d transition value features age
  change prediction.continuation.Finite ∧ |numerical32 prediction.continuation| ≤
    outcomeRadius transition features (modelInput .differential features age).indices.length
    at continuation
  have sharedCap := radius_cap (modelInput .differential features age).indices.length
  have rankedCap := ranked_radius transition.ranked
  have inputCap := input_radius transition.ranked features
  unfold outcomeRadius at continuation ⊢
  have triangle := abs_add_le
    (numerical32 (prediction.reward.value.sub (gain.value.mul prediction.duration.value)))
    (numerical32 prediction.continuation)
  have hContCap : |numerical32 prediction.continuation| ≤ 4311745025 :=
    continuation.2.trans
      ((add_le_add (add_le_add (add_le_add rankedCap sharedCap) inputCap) le_rfl).trans
        (q_nat_add4_le 8388608 4294967296 8388608 513 4311745025 rfl))
  have hSumLt : |numerical32 (prediction.reward.value.sub
      (gain.value.mul prediction.duration.value)) + numerical32 prediction.continuation| <
      (2 : ℚ) ^ (33 : Int) := by
    have hPow : (2 : ℚ) ^ (33 : Int) = (8589934592 : ℚ) := by
      change (2 : ℚ) ^ ((33 : Nat) : Int) = (8589934592 : ℚ)
      rw [zpow_natCast]
      have h := q_nat_mul_pow_eq 1 33 8589934592 rfl
      rw [Nat.cast_one, one_mul] at h
      exact h
    rw [hPow]
    exact (triangle.trans (add_le_add centered.2 hContCap)).trans_lt
      (q_nat_add_lt 128 4311745025 8589934592 rfl)
  have sum := binary32_add_finite_strict_error
    (prediction.reward.value.sub (gain.value.mul prediction.duration.value))
    prediction.continuation centered.1 continuation.1 33 le_rfl hSumLt
  have slack : |numerical32 (prediction.target gain) -
      (numerical32 (prediction.reward.value.sub (gain.value.mul prediction.duration.value)) +
        numerical32 prediction.continuation)| ≤ 256 := by
    have radius : (2 : ℚ) ^ (max ((33 : Int) - 24) (-149)) / 2 = 256 := by
      change (2 : ℚ) ^ ((9 : Nat) : Int) / 2 = 256
      rw [zpow_natCast]
      exact q_pow_div_eq 9 2 256 rfl rfl
    have hS := sum.2
    rw [radius] at hS
    exact hS
  refine ⟨sum.1, ?_⟩
  have hOut := (q_abs_le_of_sub slack).trans
    (add_le_add (triangle.trans (add_le_add centered.2 continuation.2)) le_rfl)
  rw [add_comm (128 : ℚ), add_assoc] at hOut
  exact hOut.trans (add_le_add le_rfl (q_nat_add_le 128 256 384 rfl))

def transitionSlots (transition : Transition dimension criterion) : Nat :=
  (transition.rows.toList.map fun row => retainedSlots row.state).sum +
    (transition.deviations.toList.map fun learner => retainedSlots learner.state).sum

theorem transition_weights (transition : Transition dimension criterion) :
    (transition.rows.toList.length + transition.deviations.toList.length) *
        (rankDimension dimension).capacity =
      (rankWidth dimension + Acorn.FeatureConstants.metaActionCount) * rankWidth dimension := by
  simp only [Vector.length_toList]

theorem transition_storage (transition : Transition dimension criterion) :
    transitionSlots transition ≤
      (rankWidth dimension + Acorn.FeatureConstants.metaActionCount) *
        (13 * rankWidth dimension + 2) := by
  have bound (rows : List (Managed (criterion.config .demon) (rankDimension dimension))) :
      (rows.map fun row => retainedSlots row.state).sum ≤
        rows.length * (13 * rankWidth dimension + 2) := by
    induction rows with
    | nil => exact Nat.zero_le _
    | cons row rest ih =>
      have h : retainedSlots row.state ≤ 13 * rankWidth dimension + 2 :=
        retained_slots_unique row.state (managed_schedule row).2.1
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add ih h
  have rows := bound transition.rows.toList
  have deviations := bound transition.deviations.toList
  simp only [Vector.length_toList] at rows deviations
  unfold transitionSlots
  rw [Nat.add_mul]
  exact Nat.add_le_add rows deviations

theorem transition_table (transition : Transition dimension criterion) :
    transition.ranked.table.toList.length = dimension.capacity ∧
      transition.ranked.slots.toList.length = (rankDimension dimension).capacity :=
  ⟨Vector.length_toList, Vector.length_toList⟩

theorem transition_budget (dimension : Dimension)
    (room : Acorn.FeatureConstants.skillCount ≤ dimension.capacity) :
    Acorn.FeatureConstants.skillCount *
        ((rankDimension dimension).capacity * (rankDimension dimension).capacity) ≤
      dimension.capacity :=
  rankWidth_budget dimension room

theorem default_width (dimension : Dimension) (standard : dimension.capacity = 16384) :
    (rankDimension dimension).capacity = 64 := by
  change rankWidth dimension = 64
  rw [rankWidth_eq]
  change 2 ^ rankExponentFrom dimension.capacity 15 0 = 64
  rw [standard]
  rfl

theorem complete_budget (dimension : Dimension) (large : 1024 ≤ dimension.capacity) :
    Acorn.FeatureConstants.skillCount *
        (((rankDimension dimension).capacity + Acorn.FeatureConstants.metaActionCount) *
          (rankDimension dimension).capacity) ≤ dimension.capacity := by
  obtain ⟨exponent, power⟩ := dimension.powerOfTwo
  have enough : Acorn.FeatureConstants.skillCount ≤ dimension.capacity :=
    le_trans (Nat.le_of_ble_eq_true rfl) large
  have rows := rankWidth_budget dimension enough
  have least := rankWidth_maximal dimension
  have width := rankWidth_eq dimension
  change Acorn.FeatureConstants.skillCount *
    ((rankWidth dimension + Acorn.FeatureConstants.metaActionCount) * rankWidth dimension) ≤
      dimension.capacity
  rw [width] at rows ⊢
  rw [power] at rows least large ⊢
  have skills : Acorn.FeatureConstants.skillCount = 3 := rfl
  have actions : Acorn.FeatureConstants.metaActionCount = 4 := rfl
  rw [skills] at rows least ⊢
  rw [actions]
  have wide : 4 ≤ rankExponent dimension := by
    by_contra narrow
    have small : rankExponent dimension + 1 ≤ 4 := Nat.lt_of_not_ge narrow
    have bound : 2 ^ (rankExponent dimension + 1) ≤ 2 ^ 4 :=
      Nat.pow_le_pow_right Nat.zero_lt_two small
    have prod := Nat.mul_le_mul_left 3 (Nat.mul_le_mul bound bound)
    exact Nat.not_lt.mpr (le_trans prod (le_trans (Nat.le_of_ble_eq_true rfl) large)) least
  have square : 2 ^ rankExponent dimension * 2 ^ rankExponent dimension =
      2 ^ (2 * rankExponent dimension) := by
    rw [← Nat.pow_add, Nat.two_mul]
  have room : 2 * rankExponent dimension + 2 ≤ exponent := by
    by_contra tight
    have small : exponent ≤ 2 * rankExponent dimension + 1 :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge tight)
    have bound : 2 ^ exponent ≤ 2 ^ (2 * rankExponent dimension + 1) :=
      Nat.pow_le_pow_right Nat.zero_lt_two small
    rw [Nat.pow_succ, Nat.mul_comm] at bound
    rw [square] at rows
    exact Nat.not_lt.mpr (le_trans rows bound)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
        (Nat.two_pow_pos _))
  have capacity : 2 ^ (2 * rankExponent dimension + 2) ≤ 2 ^ exponent :=
    Nat.pow_le_pow_right Nat.zero_lt_two room
  have sixteen : 16 ≤ 2 ^ rankExponent dimension := Nat.pow_le_pow_right Nat.zero_lt_two wide
  have h12 : 12 * 2 ^ rankExponent dimension ≤
      2 ^ rankExponent dimension * 2 ^ rankExponent dimension :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_of_ble_eq_true rfl) sixteen)
  rw [Nat.pow_add, ← square] at capacity
  rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 3 4]
  have h4 : 3 * (2 ^ rankExponent dimension * 2 ^ rankExponent dimension) +
      2 ^ rankExponent dimension * 2 ^ rankExponent dimension =
      2 ^ rankExponent dimension * 2 ^ rankExponent dimension * 2 ^ 2 := by
    rw [Nat.mul_comm _ (2 ^ 2), show 2 ^ 2 = 3 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  exact le_trans (Nat.add_le_add_left h12 _) (h4 ▸ capacity)

theorem default_budget (dimension : Dimension) (standard : dimension.capacity = 16384) :
    Acorn.FeatureConstants.skillCount *
        (((rankDimension dimension).capacity + Acorn.FeatureConstants.metaActionCount) *
          (rankDimension dimension).capacity) ≤ dimension.capacity := by
  rw [default_width dimension standard, standard]
  exact Nat.le_of_ble_eq_true rfl

theorem ranked_input_work (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (ranked.input features).indices.length ≤ (rankDimension dimension).capacity ∧
      (ranked.input features).indices.length ≤ features.indices.length + 1 :=
  ⟨active_cardinality _, ranked.input_length features⟩

theorem row_work (transition : Transition dimension criterion) (position : RankIdx dimension) :
    (transition.rows.get position).state.eligibleCount ≤ (rankDimension dimension).capacity :=
  managed_capacity _

theorem deviation_work (transition : Transition dimension criterion)
    (action : Action metaCount.word.toNat) :
    (transition.deviations.get action).state.eligibleCount ≤ (rankDimension dimension).capacity :=
  managed_capacity _

theorem changed_work (before after : RankedFeatures dimension) :
    (before.changed after).length ≤ (rankDimension dimension).capacity := by
  have bound := List.length_filter_le
    (fun position : RankIdx dimension =>
      after.slots[position.val]'position.isLt != before.slots[position.val]'position.isLt)
    (List.finRange (rankDimension dimension).capacity)
  rw [List.length_finRange] at bound
  exact bound

theorem boundary_work :
    planningFrames * planningSlots.length = 2 * Acorn.FeatureConstants.skillCount := by
  rw [planningFrames, planning_work]

theorem plan_empty {cfg : Acorn.Config} {actions : Nat}
    (controller : Controller cfg dimension actions) (action row : Action actions)
    (target : Binary32) :
    ((controller.plan action (SwiftTd.ActiveSet.empty dimension) target).1.learners.get
      row).state = (controller.learners.get row).state := by
  by_cases same : row = action
  · subst same
    rw [Controller.plan_def]
    change ((controller.learners.set row.val _ row.isLt)[row.val]'row.isLt).state = _
    rw [Vector.getElem_set_self]
    change ((controller.learners.get row).state.planStep cfg
      (SwiftTd.ActiveSet.empty dimension) target).1 = _
    rw [NumericState.planStep_def]
    dsimp only
    split
    · rfl
    · rw [NumericState.planWeightsGo_def]
      rfl
  · rw [CurrentModels.plan_other controller action row same]

theorem fillVacant_held {α : Type} (slots : List (Option α)) (entrants : List α) (index : Nat)
    (held : α) (stored : slots[index]? = some (some held)) :
    (fillVacant slots entrants)[index]? = some (some held) := by
  induction slots generalizing entrants index with
  | nil => cases stored
  | cons slot rest ih =>
    cases index with
    | zero =>
      have first : slot = some held := Option.some.inj stored
      subst first
      rfl
    | succ index =>
      cases slot with
      | some other => exact ih entrants index stored
      | none =>
        cases entrants with
        | nil => exact ih [] index stored
        | cons entrant more => exact ih more index stored

theorem fillVacant_source {α : Type} (slots : List (Option α)) (entrants : List α) (slot : α)
    (member : some slot ∈ fillVacant slots entrants) : some slot ∈ slots ∨ slot ∈ entrants := by
  induction slots generalizing entrants with
  | nil => cases member
  | cons head rest ih =>
    cases head with
    | some held =>
      rcases List.mem_cons.mp member with same | later
      · exact Or.inl (same ▸ List.mem_cons_self)
      · exact (ih entrants later).elim (fun inside => Or.inl (List.mem_cons_of_mem _ inside))
          Or.inr
    | none =>
      cases entrants with
      | nil =>
        rcases List.mem_cons.mp member with same | later
        · cases same
        · exact (ih [] later).elim (fun inside => Or.inl (List.mem_cons_of_mem _ inside)) Or.inr
      | cons entrant more =>
        rcases List.mem_cons.mp member with same | later
        · exact Or.inr (Option.some.inj same ▸ List.mem_cons_self)
        · exact (ih more later).elim (fun inside => Or.inl (List.mem_cons_of_mem _ inside))
            (fun inside => Or.inr (List.mem_cons_of_mem _ inside))

theorem mergeSlots_retained {α : Type} [BEq α] [LawfulBEq α] (held : List (Option α))
    (order : List α) (index : Nat) (slot : α) (stored : held[index]? = some (some slot))
    (ranked : slot ∈ order) : (mergeSlots held order)[index]? = some (some slot) := by
  apply fillVacant_held
  rw [List.getElem?_map, stored]
  simp only [Option.map_some, Option.filter, List.elem_eq_true_of_mem ranked, ↓reduceIte]

theorem mergeSlots_ranked {α : Type} [BEq α] [LawfulBEq α] (held : List (Option α))
    (order : List α) (slot : α) (member : some slot ∈ mergeSlots held order) : slot ∈ order := by
  rcases fillVacant_source _ _ slot member with kept | entrant
  · obtain ⟨before, _, same⟩ := List.mem_map.mp kept
    cases before with
    | none => cases same
    | some other =>
      simp only [Option.filter] at same
      split at same
      · rename_i hElem
        rw [← Option.some.inj same]
        exact List.mem_of_elem_eq_true hElem
      · cases same
  · exact (List.mem_filter.mp entrant).1

theorem held_inside (ranked : RankedFeatures dimension) (position : RankIdx dimension)
    (feature : FeatIdx dimension) (held : ranked.slots[position.val] = some feature) :
    position.val + 1 < (rankDimension dimension).capacity := by
  have vacant := ranked.reserved
  have bound := position.isLt
  by_cases last : position.val = (rankDimension dimension).capacity - 1
  · simp only [last] at held
    rw [vacant] at held
    contradiction
  · exact Nat.add_lt_of_lt_sub (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt bound) last)

theorem rerank_retained (ranked : RankedFeatures dimension) (order : List (FeatIdx dimension))
    (position : RankIdx dimension) (feature : FeatIdx dimension)
    (fresh : order.Nodup)
    (held : ranked.slots[position.val] = some feature) (still : feature ∈ order) :
    (ranked.rerank order fresh).slots[position.val] = some feature := by
  have reserved := held_inside ranked position feature held
  have inside : position.val < ranked.slots.toList.length - 1 := by
    rw [Vector.length_toList]
    exact Nat.lt_sub_of_add_lt reserved
  have stored : ranked.slots.toList.dropLast[position.val]? = some (some feature) := by
    rw [List.getElem?_dropLast]
    simp only [inside, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact position.isLt)]
    exact congrArg some held
  have merged := mergeSlots_retained ranked.slots.toList.dropLast order position.val feature
    stored still
  have bound : position.val < (mergeSlots ranked.slots.toList.dropLast order).length := by
    rw [mergeSlots_length, List.length_dropLast]
    exact inside
  have appended : (mergeSlots ranked.slots.toList.dropLast order ++ [none])[position.val]? =
      some (some feature) := by
    rw [List.getElem?_append_left bound]
    exact merged
  obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp appended
  rw [RankedFeatures.rerank_slots, RankedFeatures.merged]
  exact same

theorem rerank_ranked (ranked : RankedFeatures dimension) (order : List (FeatIdx dimension))
    (fresh : order.Nodup) (position : RankIdx dimension) (feature : FeatIdx dimension)
    (modeled : (ranked.rerank order fresh).slots[position.val] = some feature) :
    feature ∈ order := by
  have inside : (ranked.rerank order fresh).slots[position.val]'position.isLt ∈
      mergeSlots ranked.slots.toList.dropLast order ++ [none] := by
    rw [RankedFeatures.rerank_slots, RankedFeatures.merged]
    exact List.getElem_mem _
  rw [modeled] at inside
  rcases List.mem_append.mp inside with kept | last
  · exact mergeSlots_ranked ranked.slots.toList.dropLast order feature kept
  · cases List.mem_singleton.mp last

theorem retire_vacated (transition : Transition dimension criterion)
    (feature : FeatIdx dimension) (position : RankIdx dimension) :
    (transition.retire feature).ranked.slots[position.val] ≠ some feature := by
  unfold Transition.retire
  split
  · rename_i unheld
    intro held
    have member : position ∈ transition.ranked.holding feature :=
      List.mem_filter.mpr ⟨List.mem_finRange position, by rw [held]; exact beq_self_eq_true _⟩
    rw [unheld] at member
    cases member
  · rename_i first more holding
    rw [← holding]
    exact transition.ranked.vacate_holding feature position

theorem retire_fold_other (retired : List (RankIdx dimension)) (column : RankIdx dimension) :
    ∀ learner : Managed (criterion.config .demon) (rankDimension dimension), column ∉ retired →
      (retired.foldl (fun current position => current.retire position)
        learner).state.weights.get column = learner.state.weights.get column := by
  induction retired with
  | nil => intro learner _; rfl
  | cons head tail ih =>
    intro learner absent
    have different : column ≠ head := fun same => absent (same ▸ List.mem_cons_self)
    have rest : column ∉ tail := fun inside => absent (List.mem_cons_of_mem _ inside)
    rw [List.foldl_cons, ih (learner.retire head) rest]
    simp only [Managed.retire_def, Managed.apply_state, SwiftTd.Entry.apply_def]
    exact CurrentRetirement.retireIndex_weight_other learner.state head column different

theorem retire_fold_column (retired : List (RankIdx dimension)) (column : RankIdx dimension) :
    ∀ learner : Managed (criterion.config .demon) (rankDimension dimension),
      (column ∈ retired ∨ (learner.state.weights.get column).value = Binary32.zero) →
      ((retired.foldl (fun current position => current.retire position)
        learner).state.weights.get column).value = Binary32.zero := by
  induction retired with
  | nil =>
    intro learner source
    rcases source with member | zero
    · cases member
    · exact zero
  | cons head tail ih =>
    intro learner source
    rw [List.foldl_cons]
    apply ih (learner.retire head)
    by_cases same : column = head
    · rw [same]
      simp only [Managed.retire_def, Managed.apply_state, SwiftTd.Entry.apply_def]
      exact Or.inr (retire_registers learner.state head).2.1
    · rcases source with member | zero
      · exact Or.inl ((List.mem_cons.mp member).resolve_left same)
      · refine Or.inr ?_
        simp only [Managed.retire_def, Managed.apply_state, SwiftTd.Entry.apply_def]
        have kept := CurrentRetirement.retireIndex_weight_other learner.state head column same
        exact (congrArg Weight.value kept).trans zero

theorem forget_other
    (rows : Vector (Managed (criterion.config .demon) (rankDimension dimension))
      (rankDimension dimension).capacity)
    (positions : List (RankIdx dimension)) (row column : RankIdx dimension)
    (keptRow : row ∉ positions) (keptColumn : column ∉ positions) :
    ((Transition.forget rows positions).get row).state.weights.get column =
      (rows.get row).state.weights.get column := by
  have skipped : (positions.contains row) = false :=
    Bool.eq_false_iff.mpr fun h => keptRow (List.contains_iff_mem.mp h)
  simp only [Transition.forget, vector_get, Vector.getElem_mapFinIdx, Fin.eta, skipped,
    Bool.false_eq_true, ↓reduceIte]
  exact retire_fold_other positions column _ keptColumn

theorem forget_column
    (rows : Vector (Managed (criterion.config .demon) (rankDimension dimension))
      (rankDimension dimension).capacity)
    (positions : List (RankIdx dimension)) (row column : RankIdx dimension)
    (keptRow : row ∉ positions) (forgotten : column ∈ positions) :
    (((Transition.forget rows positions).get row).state.weights.get column).value =
      Binary32.zero := by
  have skipped : (positions.contains row) = false :=
    Bool.eq_false_iff.mpr fun h => keptRow (List.contains_iff_mem.mp h)
  simp only [Transition.forget, vector_get, Vector.getElem_mapFinIdx, Fin.eta, skipped,
    Bool.false_eq_true, ↓reduceIte]
  exact retire_fold_column positions column _ (Or.inl forgotten)

theorem forget_row
    (rows : Vector (Managed (criterion.config .demon) (rankDimension dimension))
      (rankDimension dimension).capacity)
    (positions : List (RankIdx dimension)) (row : RankIdx dimension) (forgotten : row ∈ positions) :
    (Transition.forget rows positions).get row = Managed.initial _ _ := by
  simp only [Transition.forget, vector_get, Vector.getElem_mapFinIdx, Fin.eta,
    List.contains_iff_mem.mpr forgotten, ↓reduceIte]

theorem forgetColumns_other {size : Nat}
    (learners : Vector (Managed (criterion.config .demon) (rankDimension dimension)) size)
    (positions : List (RankIdx dimension)) (index : Fin size) (column : RankIdx dimension)
    (kept : column ∉ positions) :
    ((Transition.forgetColumns learners positions).get index).state.weights.get column =
      (learners.get index).state.weights.get column := by
  simp only [Transition.forgetColumns, vector_get, Vector.getElem_map]
  exact retire_fold_other positions column _ kept

theorem forgetColumns_column {size : Nat}
    (learners : Vector (Managed (criterion.config .demon) (rankDimension dimension)) size)
    (positions : List (RankIdx dimension)) (index : Fin size) (column : RankIdx dimension)
    (forgotten : column ∈ positions) :
    (((Transition.forgetColumns learners positions).get index).state.weights.get column).value =
      Binary32.zero := by
  simp only [Transition.forgetColumns, vector_get, Vector.getElem_map]
  exact retire_fold_column positions column _ (Or.inl forgotten)

theorem retained_unchanged (ranked : RankedFeatures dimension) (order : List (FeatIdx dimension))
    (fresh : order.Nodup) (position : RankIdx dimension) (feature : FeatIdx dimension)
    (held : ranked.slots[position.val] = some feature) (still : feature ∈ order) :
    position ∉ ranked.changed (ranked.rerank order fresh) := by
  intro inside
  have differs := (List.mem_filter.mp inside).2
  rw [rerank_retained ranked order position feature fresh held still, held] at differs
  simp only [bne_self_eq_false, Bool.false_eq_true] at differs

theorem bias_unchanged (ranked : RankedFeatures dimension) (order : List (FeatIdx dimension))
    (fresh : order.Nodup) :
    RankedFeatures.bias dimension ∉ ranked.changed (ranked.rerank order fresh) := by
  intro inside
  have differs := (List.mem_filter.mp inside).2
  rw [(ranked.rerank order fresh).bias_vacant, ranked.bias_vacant] at differs
  simp only [bne_self_eq_false, Bool.false_eq_true] at differs

theorem rerank_weights (transition : Transition dimension criterion)
    (order : List (FeatIdx dimension)) (fresh : order.Nodup) (row column : RankIdx dimension)
    (rowFeature columnFeature : FeatIdx dimension)
    (rowHeld : transition.ranked.slots[row.val] = some rowFeature)
    (rowStill : rowFeature ∈ order)
    (columnHeld : transition.ranked.slots[column.val] = some columnFeature)
    (columnStill : columnFeature ∈ order) :
    ((transition.rerank order fresh).rows.get row).state.weights.get column =
      (transition.rows.get row).state.weights.get column :=
  forget_other transition.rows _ row column
    (retained_unchanged transition.ranked order fresh row rowFeature rowHeld rowStill)
    (retained_unchanged transition.ranked order fresh column columnFeature columnHeld columnStill)

theorem rerank_bias (transition : Transition dimension criterion)
    (order : List (FeatIdx dimension)) (fresh : order.Nodup) (row : RankIdx dimension)
    (rowFeature : FeatIdx dimension)
    (rowHeld : transition.ranked.slots[row.val] = some rowFeature)
    (rowStill : rowFeature ∈ order) :
    ((transition.rerank order fresh).rows.get row).state.weights.get
        (RankedFeatures.bias dimension) =
      (transition.rows.get row).state.weights.get (RankedFeatures.bias dimension) :=
  forget_other transition.rows _ row (RankedFeatures.bias dimension)
    (retained_unchanged transition.ranked order fresh row rowFeature rowHeld rowStill)
    (bias_unchanged transition.ranked order fresh)

theorem rerank_deviations (transition : Transition dimension criterion)
    (order : List (FeatIdx dimension)) (fresh : order.Nodup)
    (action : Action metaCount.word.toNat) (column : RankIdx dimension)
    (kept : (∃ feature, transition.ranked.slots[column.val] = some feature ∧ feature ∈ order) ∨
      column = RankedFeatures.bias dimension) :
    ((transition.rerank order fresh).deviations.get action).state.weights.get column =
      (transition.deviations.get action).state.weights.get column := by
  refine forgetColumns_other transition.deviations _ action column ?_
  rcases kept with ⟨feature, held, still⟩ | bias
  · exact retained_unchanged transition.ranked order fresh column feature held still
  · rw [bias]
    exact bias_unchanged transition.ranked order fresh

theorem bias_unoccupied (ranked : RankedFeatures dimension)
    (entry : RankIdx dimension × FeatIdx dimension) (member : entry ∈ ranked.occupied) :
    entry.1 ≠ RankedFeatures.bias dimension := by
  rw [RankedFeatures.occupied_def] at member
  obtain ⟨position, _, found⟩ := List.mem_filterMap.mp member
  cases held : ranked.slots[position.val]'position.isLt with
  | none =>
    rw [held] at found
    cases found
  | some feature =>
    simp only [held, Option.map_some, Option.some.injEq] at found
    subst found
    intro same
    have inside := held_inside ranked position feature held
    have last : position.val = (rankDimension dimension).capacity - 1 := congrArg Fin.val same
    exact Nat.not_lt.mpr
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt position.isLt))).ge
      (last ▸ inside)

theorem fold_present (positions : List (RankIdx dimension)) :
    ∀ (seen : Vector Expectation (rankDimension dimension).capacity)
      (position : RankIdx dimension),
      (positions.foldl (fun current active =>
        current.set active.val Expectation.present active.isLt) seen).get position =
        if position ∈ positions then Expectation.present else seen.get position := by
  induction positions with
  | nil => intro seen position; simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | cons head rest ih =>
    intro seen position
    rw [List.foldl_cons, ih (seen.set head.val Expectation.present head.isLt) position]
    by_cases later : position ∈ rest
    · simp only [later, List.mem_cons_of_mem head later, ↓reduceIte]
    · by_cases same : position = head
      · subst same
        simp only [later, List.mem_cons_self, ↓reduceIte, vector_get, Vector.getElem_set_self]
      · have different : head.val ≠ position.val := fun equal => same (Fin.ext equal.symm)
        have notMem : position ∉ head :: rest := fun h =>
          (List.mem_cons.mp h).elim same later
        simp only [later, notMem, ↓reduceIte, vector_get,
          Vector.getElem_set_ne head.isLt position.isLt different]

theorem position_exact (ranked : RankedFeatures dimension) (position : RankIdx dimension)
    (feature : FeatIdx dimension) (held : ranked.slots[position.val] = some feature) :
    ranked.position feature = some position := by
  obtain ⟨found, located⟩ := ranked.position_complete position feature held
  rw [located, ranked.slot_unique found position feature
    (ranked.position_slot feature found located) held]

theorem indicator_exact (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) (position : RankIdx dimension)
    (feature : FeatIdx dimension) (held : ranked.slots[position.val] = some feature) :
    (ranked.indicator features).get position =
      if feature ∈ features.indices then Expectation.present else Expectation.absent := by
  have fold := fold_present (ranked.active features).indices
    (Vector.replicate _ Expectation.absent) position
  have member : position ∈ (ranked.active features).indices ↔ feature ∈ features.indices := by
    constructor
    · intro inside
      obtain ⟨other, active, modeled⟩ := ranked.active_sound features position inside
      rw [held] at modeled
      rw [Option.some.inj modeled]
      exact active
    · intro active
      obtain ⟨found, inside, modeled⟩ := ranked.active_complete features position feature held
        active
      rw [← ranked.slot_unique found position feature modeled held]
      exact inside
  rw [RankedFeatures.indicator_def, fold]
  by_cases active : feature ∈ features.indices
  · simp only [active, member.mpr active, ↓reduceIte]
  · have absent : position ∉ (ranked.active features).indices := fun inside =>
      active (member.mp inside)
    simp only [active, absent, ↓reduceIte, vector_get, Vector.getElem_replicate]

theorem sweep_position (count : Nat)
    (position : Fin Acorn.FeatureConstants.optionMaxDuration) :
    (Nat.iterate RecentFeatures.before count position).val =
      (position.val + 127 * count) % 128 := by
  induction count generalizing position with
  | zero =>
    have bound : position.val < 128 := position.isLt
    change position.val = (position.val + 127 * 0) % 128
    rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt bound]
  | succ count ih =>
    change (Nat.iterate RecentFeatures.before count (RecentFeatures.before position)).val =
      (position.val + 127 * (count + 1)) % 128
    rw [ih (RecentFeatures.before position)]
    change ((position.val + 127) % 128 + 127 * count) % 128 = _
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_succ, Nat.add_comm (127 * count) 127,
      ← Nat.add_assoc]

theorem sweep_reaches (position target : Fin Acorn.FeatureConstants.optionMaxDuration) :
    Nat.iterate RecentFeatures.before ((position.val + 128 - target.val) % 128) position =
      target := by
  apply Fin.ext
  rw [sweep_position, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have htarget : target.val < 128 := target.isLt
  have ht : target.val ≤ 127 := Nat.le_of_lt_succ htarget
  have h1 : position.val + 128 - target.val = position.val + (128 - target.val) :=
    Nat.add_sub_assoc (Nat.le_of_lt htarget) position.val
  have h2 : 127 * (128 - target.val) = target.val + 128 * (127 - target.val) := by
    have hsplit : 128 - target.val = (127 - target.val) + 1 := Nat.succ_sub ht
    rw [hsplit, Nat.mul_add, Nat.mul_one, show 128 * (127 - target.val) =
      127 * (127 - target.val) + (127 - target.val) from by rw [Nat.succ_mul],
      ← Nat.add_assoc, Nat.add_comm target.val, Nat.add_assoc,
      Nat.add_sub_of_le ht]
  rw [h1, Nat.mul_add, ← Nat.add_assoc, show position.val + 127 * position.val =
    128 * position.val from by rw [Nat.add_comm, ← Nat.succ_mul], h2,
    Nat.add_left_comm, ← Nat.mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htarget]

theorem model_predictions_finite {criterion : Criterion} {dimension : Dimension}
    (model : Model dimension criterion) (value : ValueFunction criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    (model.predict value features age).continuation.Finite ∧
      (model.predict value features age).duration.value.Finite := by
  refine ⟨?_, (model.predict value features age).duration.legal.1⟩
  cases model with
  | discounted reward continuation transition =>
    rw [Model.predict_def]
    dsimp only
    rw [Criterion.modelContinuation_discounted]
    exact (Prediction.project .g99 _).legal.1
  | differential reward continuation duration transition =>
    exact (differential_continuation_bound reward continuation duration transition value features
      age).1

end AcornVerif.CurrentPlanning
