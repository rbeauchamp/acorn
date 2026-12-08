module

public import AcornVerif.PortableErrorBase
public import AcornVerif.PortableExpError
public import AcornVerif.PortableLnError
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Float.Model (Format UnpackedFloat)
open Acorn Float.Model.UnpackedFloat
  AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
  AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
  AcornVerif.CurrentIntervals AcornVerif.CurrentExponential AcornVerif.CurrentLogarithm
  AcornVerif.CurrentReduction AcornVerif.CurrentSeries AcornVerif.CurrentRounding
  AcornVerif.CurrentPortable AcornVerif.PortableErrorBase AcornVerif.PortableExpError

namespace AcornVerif.PortableActivationError

private theorem paBig1 : (2 : ℝ) ^ (-149 : Int) ≤ (2 : ℝ) ^ (-146 : Int) / 2 := by
  rw [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ), ← zpow_add₀ two_ne_zero]
  exact zpow_le_zpow_right₀ one_le_two (by decide)

private theorem paBig2 : (2 : ℝ) ^ (-200 : Int) ≤ 1 / 5 :=
  le_trans (zpow_le_zpow_right₀ one_le_two (by decide : (-200 : Int) ≤ -3)) (by norm_num)

private theorem paQ :
    (((((2 ^ (-1 : Int)) : ℚ) = (1 / 2) ∧
    (((2 ^ (53 : Nat)) * (2 ^ (-54 : Int))) : ℚ) ≤ (1 / 2)) ∧
    ((4 : ℚ) = ((2 ^ (52 : Nat)) * (2 ^ (-50 : Int))) ∧
    ((0 : ℚ) < 89 ∧
    ((-104) : ℚ) < (-18)))) ∧
    (((0 : ℚ) < (1 / 8) ∧
    (((2 ^ (-3 : Int)) : ℚ) ≤ (1 / 8) ∧
    ((2 * 10) : ℚ) ≤ (2 ^ (5 : Int)))) ∧
    (((1 + (2 ^ (5 : Int))) : ℚ) ≤ (2 ^ (6 : Int)) ∧
    ((((1 / 8) * 2) : ℚ) ≤ 65536 ∧
    ((-104) : ℚ) < (-(2 * 10)))))) := by
  norm_num

private theorem paR1 :
    ((((((((1 / 2) : ℝ) < 1 ∧
    ((1 - (1 / 2)) : ℝ) = (1 / 2)) ∧
    (((2 ^ (2 : Nat)) : ℝ) = 4 ∧
    ((2 ^ (2 : Int)) : ℝ) = 4)) ∧
    ((((2 ^ (-7 : Int)) : ℝ) ≤ (1 / 100) ∧
    ((2 - 1) : ℝ) = 1) ∧
    ((8 : ℝ) ≤ 65536 ∧
    (0 : ℝ) < (9 / 10)))) ∧
    ((((4 : ℝ) ≤ ((40 / 9) * (9 / 10)) ∧
    (0 : ℝ) ≤ (40 / 9)) ∧
    (((2 ^ (3 : Int)) : ℝ) ≤ 8 ∧
    ((40 / 9) : ℝ) ≤ (2 ^ (3 : Int)))) ∧
    (((((5 / 2) + ((1 / 100) + (40 / 9))) : ℝ) ≤ (2 ^ (3 : Int)) ∧
    (((1 / 100) + ((5 / 2) + ((1 / 100) + (40 / 9)))) : ℝ) ≤ 8) ∧
    (((8 * (1 / 2)) : ℝ) ≤ (2 ^ (2 : Int)) ∧
    (((2 ^ (2 : Int)) : ℝ) ≤ 8 ∧
    ((((2 ^ (-51 : Int)) + (2 ^ (-51 : Int))) + (2 ^ (-51 : Int))) : ℝ) ≤ (2 ^ (-49 : Int))))))) ∧
    ((((((99 / 100) : ℝ) ≤ (1 - (1 / 100)) ∧
    (((2 - (2 ^ (-25 : Int))) + (2 ^ (-26 : Int))) : ℝ) = (2 - (2 ^ (-26 : Int)))) ∧
    ((0 : ℝ) < (99 / 100) ∧
    ((2 ^ (1 : Int)) : ℝ) ≤ 8)) ∧
    (((((2 - (2 ^ (-26 : Int))) + (2 + (2 ^ (-52 : Int)))) : ℝ) ≤ (4 - (2 ^ (-27 : Int))) ∧
    (1 : ℝ) ≤ ((99 / 100) + ((1 / 2) - (1 / 100)))) ∧
    ((((4 - (2 ^ (-27 : Int))) + (2 ^ (-51 : Int))) : ℝ) < 4 ∧
    (1 : ℝ) ≤ (2 * (99 / 100))))) ∧
    (((((((2 ^ (-52 : Int)) + (2 ^ (-53 : Int))) + (2 ^ (-60 : Int))) : ℝ) < (2 ^ (-51 : Int)) ∧
    ((-(1 / 2)) : ℝ) ≤ ((3 / 2) - 2)) ∧
    ((((3 / 2) - 1) : ℝ) ≤ (1 / 2) ∧
    ((9 / 10) : ℝ) ≤ (3 / 2))) ∧
    ((((3 / 2) : ℝ) ≤ (5 / 2) ∧
    (((((1 / 2) ^ 2) / (2 * (3 / 2))) + (2 ^ (-20 : Int))) : ℝ) ≤ (1 / 11)) ∧
    (((9 / 10) : ℝ) ≤ (1 - (1 / 11)) ∧
    (((2 + (1 / 11)) : ℝ) ≤ (5 / 2) ∧
    ((9 / 5) : ℝ) ≤ (2 * (9 / 10)))))))) ∧
    ((((((0 : ℝ) < (9 / 5) ∧
    (((((1 / 11) ^ 2) / (9 / 5)) + (2 ^ (-20 : Int))) : ℝ) ≤ (1 / 200)) ∧
    (((199 / 200) : ℝ) ≤ (1 - (1 / 200)) ∧
    ((2 + (1 / 200)) : ℝ) ≤ (5 / 2))) ∧
    ((((9 / 10) : ℝ) ≤ (199 / 200) ∧
    ((199 / 100) : ℝ) ≤ (2 * (199 / 200))) ∧
    ((0 : ℝ) < (199 / 100) ∧
    (((((1 / 200) ^ 2) / (199 / 100)) + (2 ^ (-20 : Int))) : ℝ) ≤ (2 ^ (-16 : Int))))) ∧
    (((((9 / 10) : ℝ) ≤ (1 - (2 ^ (-16 : Int))) ∧
    ((2 + (2 ^ (-16 : Int))) : ℝ) ≤ (5 / 2)) ∧
    ((1 : ℝ) ≤ (2 * (9 / 10)) ∧
    (((2 ^ (-16 : Int)) ^ 2) : ℝ) ≤ (2 ^ (-32 : Int)))) ∧
    (((((2 ^ (-32 : Int)) + (2 ^ (-49 : Int))) : ℝ) ≤ (2 ^ (-30 : Int)) ∧
    (2 : ℝ) < 4) ∧
    (((2 + 2) : ℝ) = 4 ∧
    ((0 : ℝ) < 4 ∧
    (((4 * (2 ^ (24 : Nat))) + 2) : ℝ) < (2 ^ (27 : Nat))))))) ∧
    (((((((2 * (2 ^ (27 : Nat))) * (2 ^ (-28 : Int))) : ℝ) = 1 ∧
    (1 : ℝ) ≤ ((2 ^ (23 : Nat)) * (2 ^ (-22 : Int)))) ∧
    (((2 - (2 ^ (-23 : Int))) : ℝ) ≤ (4 - (2 ^ (-22 : Int))) ∧
    (((2 - (2 ^ (-25 : Int))) + (2 ^ (-51 : Int))) : ℝ) < 2)) ∧
    (((1 : ℝ) ≤ (2 - (2 ^ (-24 : Int))) ∧
    ((1 + (2 ^ (-23 : Int))) : ℝ) ≤ 2) ∧
    ((((1 + (2 ^ (-25 : Int))) ^ 2) : ℝ) ≤ (1 + (2 ^ (-23 : Int))) ∧
    (1 : ℝ) ≤ ((1 + (2 ^ (-25 : Int))) - (2 ^ (-51 : Int)))))) ∧
    ((((1 : ℝ) ≤ 8 ∧
    (0 : ℝ) ≤ 4) ∧
    (((6931471806 / 10000000000) : ℝ) < (6932 / 10000) ∧
    ((6931 / 10000) : ℝ) < (6931471805 / 10000000000))) ∧
    ((((2 ^ (-2 : Int)) : ℝ) = (1 / 4) ∧
    ((7 / 2) : ℝ) ≤ 8) ∧
    (((1 + (2 ^ (-53 : Int))) : ℝ) ≤ (8 / 7) ∧
    ((0 : ℝ) ≤ (8 / 7) ∧
    (((8 / 7) * (7 / 2)) : ℝ) ≤ 4))))))) := by
  norm_num

private theorem paR2 :
    ((((((((1 + (2 ^ (-52 : Int))) : ℝ) ≤ 2 ∧
    (((2 ^ (-53 : Int)) * 4) : ℝ) = (2 ^ (-51 : Int))) ∧
    (((((-151 : Int) : ℝ)) : ℝ) < 0 ∧
    (((((-151 : Int) : ℝ)) * (6931 / 10000)) : ℝ) ≤ (-104))) ∧
    ((((1 + (1 + (2 ^ (-41 : Int)))) : ℝ) ≤ (7 / 2) ∧
    ((2 ^ (-53 : Int)) : ℝ) ≤ (1 / 8)) ∧
    ((0 : ℝ) ≤ (1 / 8) ∧
    (((1 / 8) * (7 / 2)) : ℝ) ≤ 1))) ∧
    (((((((-25 : Int) : ℝ)) : ℝ) < 0 ∧
    ((-18) : ℝ) ≤ ((((-25 : Int) : ℝ)) * (6932 / 10000))) ∧
    (((((-150 : Int) : ℝ)) : ℝ) < 0 ∧
    ((-104) : ℝ) ≤ ((((-150 : Int) : ℝ)) * (6932 / 10000)))) ∧
    ((((((-145 : Int) : ℝ)) : ℝ) < 0 ∧
    (((((-145 : Int) : ℝ)) * (6931 / 10000)) : ℝ) ≤ (-100)) ∧
    ((0 : ℝ) < (1 / 10) ∧
    (((1 / 10) : ℝ) ≤ 1 ∧
    ((((1 + (1 / 10)) + (((1 / 10) ^ 2) / 2)) + (((1 / 10) ^ 3) * (4 / (6 * 3)))) : ℝ) < (4 /
      3)))))) ∧
    (((((((4 / 3))⁻¹ : ℝ) = (3 / 4) ∧
    ((((-23 : Int) : ℝ)) : ℝ) < 0) ∧
    (((((((-23 : Int) : ℝ)) * (6931 / 10000)) - (1 / 10)) : ℝ) < (-16) ∧
    ((2 ^ (-24 : Int)) : ℝ) < ((1 - (2 ^ (-24 : Int))) * ((2 ^ (-23 : Int)) * (3 / 4))))) ∧
    (((((1 / 2) + (2 ^ (-15 : Int))) : ℝ) < 1 ∧
    ((((1 / 2) + (2 ^ (-15 : Int))) * (1 / 2)) : ℝ) < 1) ∧
    ((((1 / 2) + (2 ^ (-15 : Int))) : ℝ) ≤ 1 ∧
    ((1 / 4) : ℝ) < 1))) ∧
    ((((0 : ℝ) ≤ (3 / 2) ∧
    (((3 / 2) * (1 / 4)) : ℝ) ≤ (2 ^ (-1 : Int))) ∧
    ((((((3 / 2) * (1 / 4)) + ((2 ^ (-1 - 52 : Int)) / 2)) + 1) : ℝ) ≤ (2 ^ (1 : Int)) ∧
    ((((((3 / 2) * (1 / 4)) + 1) + ((2 ^ (-1 - 52 : Int)) / 2)) + ((2 ^ (1 - 52 : Int)) / 2)) :
      ℝ) ≤ (3 / 2))) ∧
    (((((((((3 / 2) * 0) + (2 ^ (-53 : Int))) + ((2 ^ (-1 - 52 : Int)) / 2)) + ((2 ^ (1 - 52 :
      Int)) / 2)) / (1 - (1 / 4))) : ℝ) ≤ (2 ^ (-50 : Int)) ∧
    ((1 / 4) : ℝ) ≤ 1) ∧
    (((12 / (39916800 * 11)) : ℝ) ≤ (2 ^ (-25 : Int)) ∧
    ((((1 / 4) ^ 10) : ℝ) ≤ (2 ^ (-20 : Int)) ∧
    (((2 ^ (-50 : Int)) + (2 ^ (-45 : Int))) : ℝ) ≤ (2 ^ (-44 : Int)))))))) ∧
    (((((((2 * (1 / 8)) : ℝ) ≤ (1 / 4) ∧
    (0 : ℝ) ≤ (4 / (6 * 3))) ∧
    (((((1 + (1 / 4)) + (((1 / 4) ^ 2) / 2)) + (((1 / 4) ^ 3) * (4 / (6 * 3)))) : ℝ) ≤ (1 + (3 /
      10)) ∧
    ((1 + (2 ^ (-44 : Int))) : ℝ) ≤ (5 / 4))) ∧
    (((0 : ℝ) ≤ (5 / 4) ∧
    (((5 / 4) * (3 / 10)) : ℝ) ≤ (1 / 2)) ∧
    (((1 / 2) : ℝ) ≤ 8 ∧
    ((((2 ^ (-53 : Int)) * (1 + (2 ^ (-44 : Int)))) + (2 ^ (-44 : Int))) : ℝ) ≤ (2 ^ (-43 :
      Int))))) ∧
    (((((1 + (2 ^ (-43 : Int))) : ℝ) ≤ 2 ∧
    ((2 * (3 / 10)) : ℝ) ≤ 1) ∧
    (((2 + 1) : ℝ) ≤ (7 / 2) ∧
    (0 : ℝ) < (1 / 8))) ∧
    ((((1 / 4) : ℝ) ≤ (2 * (1 / 8)) ∧
    (0 : ℝ) ≤ (1 / 4)) ∧
    (((493 / 384) : ℝ) ≤ (((1 + (1 / 4)) + (((1 / 4) ^ 2) / 2)) + (((1 / 4) ^ 3) / 6)) ∧
    ((0 : ℝ) < (493 / 384) ∧
    (((493 / 384))⁻¹ : ℝ) ≤ (78 / 100)))))) ∧
    ((((((1 + (2 ^ (-41 : Int))) : ℝ) ≤ (79 / 78) ∧
    (0 : ℝ) ≤ (79 / 78)) ∧
    ((((79 / 78) * (78 / 100)) : ℝ) ≤ (79 / 100) ∧
    ((21 / 100) : ℝ) ≤ (1 - (79 / 100)))) ∧
    (((0 : ℝ) < (21 / 100) ∧
    ((2 ^ (-3 : Int)) : ℝ) ≤ (21 / 100)) ∧
    (((1 + (79 / 100)) : ℝ) ≤ (7 / 2) ∧
    (((1 / 5) : ℝ) ≤ ((1 - (2 ^ (-53 : Int))) * (21 / 100)) ∧
    (0 : ℝ) ≤ (1 - (2 ^ (-53 : Int))))))) ∧
    ((((0 : ℝ) ≤ (1 / 5) ∧
    ((2 + (71 / 10)) : ℝ) = (91 / 10)) ∧
    ((0 : ℝ) ≤ (91 / 10) ∧
    (((91 / 10) * (78 / 100)) : ℝ) ≤ (71 / 10))) ∧
    (((((((2 ^ (-53 : Int)) * ((1 + (2 ^ (-51 : Int))) * (1 + ((71 / 10) * (2 ^ (-41 : Int))))))
      + ((2 ^ (-51 : Int)) * (1 + ((71 / 10) * (2 ^ (-41 : Int)))))) + ((71 / 10) * (2 ^ (-41 :
      Int)))) : ℝ) ≤ (2 ^ (-38 : Int)) ∧
    ((((-28 : Int) : ℝ)) : ℝ) < 0) ∧
    ((20 : ℝ) ≤ (2 * 10) ∧
    (((-20) : ℝ) ≤ ((((-28 : Int) : ℝ)) * (6932 / 10000)) ∧
    (((1 / 2) + (2 ^ (-14 : Int))) : ℝ) ≤ 1))))))) := by
  norm_num

private theorem r01_lt : (0 : ℝ) < 1 := zero_lt_one
private theorem r01_le : (0 : ℝ) ≤ 1 := zero_le_one
private theorem r02_lt : (0 : ℝ) < 2 := zero_lt_two
private theorem r02_le : (0 : ℝ) ≤ 2 := zero_le_two
private theorem r12_le : (1 : ℝ) ≤ 2 := one_le_two
private theorem r12_lt : (1 : ℝ) < 2 := one_lt_two
private theorem r2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
private theorem q02_lt : (0 : ℚ) < 2 := zero_lt_two
private theorem q02_le : (0 : ℚ) ≤ 2 := zero_le_two
private theorem q12_le : (1 : ℚ) ≤ 2 := one_le_two
private theorem q2_ne : (2 : ℚ) ≠ 0 := two_ne_zero
private theorem rle {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem rlt {a b c : ℝ} (h1 : a < b) (h2 : b < c) : a < c := lt_trans h1 h2
private theorem rlt_le {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) : a < c := lt_of_lt_of_le h1 h2
private theorem rle_lt {a b c : ℝ} (h1 : a ≤ b) (h2 : b < c) : a < c := lt_of_le_of_lt h1 h2
private theorem radd {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem radd_l (c : ℝ) {a b : ℝ} (h : a ≤ b) : c + a ≤ c + b := add_le_add_right h c
private theorem radd_r {a b : ℝ} (h : a ≤ b) (c : ℝ) : a + c ≤ b + c := add_le_add_left h c
private theorem rsub {a b c d : ℝ} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := sub_le_sub h1 h2
private theorem rsub_l (c : ℝ) {a b : ℝ} (h : a ≤ b) : c - b ≤ c - a := sub_le_sub_left h c
private theorem rsub_r {a b : ℝ} (h : a ≤ b) (c : ℝ) : a - c ≤ b - c := sub_le_sub_right h c
private theorem rmul {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d := mul_le_mul h1 h2 hc hb
private theorem rmul_l {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
private theorem rmul_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private theorem rmul_lt_l {a b c : ℝ} (h : a < b) (hc : 0 < c) : c * a < c * b :=
  mul_lt_mul_of_pos_left h hc
private theorem rmul_lt_r {a b c : ℝ} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  mul_lt_mul_of_pos_right h hc
private theorem rdiv_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  div_le_div_of_nonneg_right h hc
private theorem rdiv_l {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : b ≤ c) : a / c ≤ a / b :=
  div_le_div_of_nonneg_left ha hb h
private theorem radd_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := add_pos ha hb
private theorem radd_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := add_nonneg ha hb
private theorem rmul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := mul_pos ha hb
private theorem rmul_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private theorem rdiv_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := div_pos ha hb
private theorem rdiv_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := div_nonneg ha hb
private theorem qle {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem qlt {a b c : ℚ} (h1 : a < b) (h2 : b < c) : a < c := lt_trans h1 h2
private theorem qlt_le {a b c : ℚ} (h1 : a < b) (h2 : b ≤ c) : a < c := lt_of_lt_of_le h1 h2
private theorem qle_lt {a b c : ℚ} (h1 : a ≤ b) (h2 : b < c) : a < c := lt_of_le_of_lt h1 h2
private theorem dr {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem rmul_one_le {a b : ℝ} (h : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have hm := rmul_r h hb; rwa [one_mul] at hm
private theorem rmul_one_lt {a b : ℝ} (h : a < 1) (hb : 0 < b) : a * b < b := by
  have hm := rmul_lt_r h hb; rwa [one_mul] at hm
private theorem rle_one_mul {a b : ℝ} (h : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have hm := rmul_r h hb; rwa [one_mul] at hm
private theorem rlt_one_mul {a b : ℝ} (h : 1 < a) (hb : 0 < b) : b < a * b := by
  have hm := rmul_lt_r h hb; rwa [one_mul] at hm
private theorem rdiv_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a := by
  have hd := rdiv_l ha r01_lt hb; rwa [div_one] at hd
private theorem rdiv_one_lt {a b : ℝ} (ha : 0 < a) (hb : 1 < b) : a / b < a := by
  have hd := div_lt_div_of_pos_left ha r01_lt hb; rwa [div_one] at hd
private theorem int_add_neg_sub (a b : Int) : a + -b = a - b := Int.add_neg_eq_sub
private theorem int_neg_add_sub (a b : Int) : -b + a = a - b :=
  (Int.add_comm _ _).trans Int.add_neg_eq_sub
private theorem int_one_add_sub (a : Int) : (1 : Int) + (a - 23) = a - 22 := by
  rw [Int.sub_eq_add_neg, Int.add_left_comm, Int.sub_eq_add_neg]; rfl

private theorem two_zpow_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos r02_lt k
private theorem two_zpow_nonneg (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k := (two_zpow_pos k).le
private theorem two_zpow_le {a b : Int} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ r12_le h
private theorem two_zpow_lt {a b : Int} (h : a < b) : (2 : ℝ) ^ a < (2 : ℝ) ^ b :=
  (zpow_lt_zpow_iff_right₀ r12_lt).mpr h
private theorem two_zpow_le_one {k : Int} (h : k ≤ 0) : (2 : ℝ) ^ k ≤ 1 :=
  zpow_zero (2 : ℝ) ▸ two_zpow_le h
private theorem two_zpow_lt_one {k : Int} (h : k < 0) : (2 : ℝ) ^ k < 1 :=
  zpow_zero (2 : ℝ) ▸ two_zpow_lt h
private theorem two_zpow_mul_eq {a b c : Int} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ r2_ne, h]
private theorem two_npow_mul_zpow {n : Nat} {b c : Int} (h : (n : Int) + b = c) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_natCast (2 : ℝ) n, two_zpow_mul_eq h]
private theorem two_zpow_mul_npow {a : Int} {n : Nat} {c : Int} (h : a + (n : Int) = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ n = (2 : ℝ) ^ c := by rw [← zpow_natCast (2 : ℝ) n, two_zpow_mul_eq h]
private theorem two_zpow_neg_one : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by rw [zpow_neg_one, one_div]
private theorem two_mul_zpow {a b : Int} (h : 1 + a = b) : 2 * (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
  have hz := two_zpow_mul_eq (a := 1) (b := a) (c := b) h; rwa [zpow_one] at hz
private theorem half_mul_zpow {a b : Int} (h : -1 + a = b) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ b := two_zpow_neg_one ▸ two_zpow_mul_eq h
private theorem zpow_mul_half {a b : Int} (h : a + -1 = b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) = (2 : ℝ) ^ b := two_zpow_neg_one ▸ two_zpow_mul_eq h
private theorem two_zpow_div_two {a b : Int} (h : a - 1 = b) : (2 : ℝ) ^ a / 2 = (2 : ℝ) ^ b := by
  rw [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ), two_zpow_mul_eq ((int_add_neg_sub a 1).trans h)]
private theorem two_zpow_add_self {a b : Int} (h : a + 1 = b) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
  rw [← two_mul, two_mul_zpow ((Int.add_comm 1 a).trans h)]
private theorem two_zpow_q_pos (k : Int) : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos q02_lt k
private theorem two_zpow_q_le {a b : Int} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  zpow_le_zpow_right₀ q12_le h
private theorem two_zpow_q_mul_eq {a b c : Int} (h : a + b = c) :
    (2 : ℚ) ^ a * (2 : ℚ) ^ b = (2 : ℚ) ^ c := by rw [← zpow_add₀ q2_ne, h]
private theorem two_mul_zpow_q {a b : Int} (h : 1 + a = b) : 2 * (2 : ℚ) ^ a = (2 : ℚ) ^ b := by
  have hz := two_zpow_q_mul_eq (a := 1) (b := a) (c := b) h; rwa [zpow_one] at hz

private theorem half_pos_r : (0 : ℝ) < 1 / 2 := one_div_pos.mpr r02_lt
private theorem half_nn_r : (0 : ℝ) ≤ 1 / 2 := half_pos_r.le
private theorem half_lt_one_r : (1 / 2 : ℝ) < 1 := paR1.1.1.1.1.1.1
private theorem half_le_one_r : (1 / 2 : ℝ) ≤ 1 := half_lt_one_r.le
private theorem one_sub_half_r : (1 : ℝ) - 1 / 2 = 1 / 2 := paR1.1.1.1.1.1.2
private theorem two_sq_r : (2 : ℝ) ^ (2 : Nat) = 4 := paR1.1.1.1.1.2.1
private theorem two_zpow2_r : (2 : ℝ) ^ (2 : Int) = 4 := paR1.1.1.1.1.2.2
private theorem two_zpow_le_100th {k : Int} (hk : k ≤ -7) : (2 : ℝ) ^ k ≤ 1 / 100 :=
  rle (two_zpow_le hk) (paR1.1.1.1.2.1.1)
private theorem two_zpow_sub_ge_half {k : Int} (hk : k ≤ -1) : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ k :=
  one_sub_half_r ▸ rsub_l 1 (two_zpow_neg_one ▸ two_zpow_le hk)
private theorem bit_lt2_cases : ∀ {n : Nat}, n < 2 → n = 0 ∨ n = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | _ + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _))
private theorem eq_false_of_not_true : ∀ {b : Bool}, (!b) = true → b = false
  | false, _ => rfl
  | true, h => absurd h (dr rfl)

noncomputable def realSigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

theorem realSigmoid_eq_div (x : ℝ) : realSigmoid x = 1 / (1 + Real.exp (-x)) :=
  (one_div _).symm

theorem realSigmoid_eq_exp_div (x : ℝ) : realSigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [realSigmoid_eq_div, Real.exp_neg]
  have hp := Real.exp_pos x
  have hd1 : 1 + (Real.exp x)⁻¹ ≠ 0 := (radd_pos r01_lt (inv_pos.mpr hp)).ne'
  have hd2 : 1 + Real.exp x ≠ 0 := (radd_pos r01_lt hp).ne'
  rw [div_eq_div_iff hd1 hd2, one_mul, mul_add, mul_one, mul_inv_cancel₀ hp.ne', add_comm]

theorem realSigmoid_pos (x : ℝ) : 0 < realSigmoid x :=
  realSigmoid_eq_div x ▸ rdiv_pos r01_lt (radd_pos r01_lt (Real.exp_pos (-x)))

theorem realSigmoid_lt_one (x : ℝ) : realSigmoid x < 1 :=
  realSigmoid_eq_div x ▸
    (div_lt_one (radd_pos r01_lt (Real.exp_pos (-x)))).mpr
      (lt_add_of_pos_right 1 (Real.exp_pos (-x)))

theorem realSigmoid_bounds (x : ℝ) : 0 < realSigmoid x ∧ realSigmoid x < 1 :=
  ⟨realSigmoid_pos x, realSigmoid_lt_one x⟩

theorem realSigmoid_strictMono : StrictMono realSigmoid := fun _ _ hab => by
  rw [realSigmoid_eq_div, realSigmoid_eq_div]
  exact one_div_lt_one_div_of_lt (radd_pos r01_lt (Real.exp_pos _))
    (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg hab)) 1)

noncomputable def realTanh (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))

theorem realTanh_eq_neg_exp (x : ℝ) :
    realTanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  have hne := (Real.exp_pos x).ne'
  have h2 : Real.exp (-x) * (Real.exp x)⁻¹ = Real.exp (-(2 * x)) := by
    rw [← Real.exp_neg, ← Real.exp_add, two_mul, neg_add]
  change (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) = _
  rw [← mul_div_mul_right _ _ (inv_ne_zero hne), sub_mul, add_mul, mul_inv_cancel₀ hne, h2]

theorem realTanh_eq_expm1 (x : ℝ) :
    realTanh x = (Real.exp (2 * x) - 1) / (2 + (Real.exp (2 * x) - 1)) := by
  have hne := (Real.exp_pos x).ne'
  have h2 : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add, two_mul]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [Real.exp_neg, inv_mul_cancel₀ hne]
  have hden : (2 : ℝ) + (Real.exp (2 * x) - 1) = Real.exp (2 * x) + 1 := by
    have h21 : (2 : ℝ) - 1 = 1 := paR1.1.1.1.2.1.2
    rw [← add_sub_assoc, add_comm (2 : ℝ), add_sub_assoc, h21]
  change (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) = _
  rw [← mul_div_mul_right _ _ hne, sub_mul, add_mul, h2, h1, hden]

theorem realTanh_odd (x : ℝ) : realTanh (-x) = -realTanh x := by
  unfold realTanh; rw [neg_neg, ← neg_div, neg_sub, add_comm]

theorem realTanh_bounds (x : ℝ) : -1 < realTanh x ∧ realTanh x < 1 := by
  have hp1 := Real.exp_pos x
  have hp2 := Real.exp_pos (-x)
  have hden := radd_pos hp1 hp2
  change -1 < (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) ∧ _
  refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_one hden).mpr ?_⟩
  · rw [neg_one_mul, neg_add, sub_eq_add_neg]; exact add_lt_add_left (neg_lt_self hp1) _
  · exact sub_lt_iff_lt_add.mpr (by rw [add_assoc]; exact lt_add_of_pos_right _ (radd_pos hp2 hp2))

theorem realTanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realTanh x :=
  rdiv_nn (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hx)))
    (radd_pos (Real.exp_pos x) (Real.exp_pos (-x))).le

theorem realTanh_strictMono : StrictMono realTanh := fun a b hab => by
  rw [realTanh_eq_neg_exp a, realTanh_eq_neg_exp b]
  have heq : ∀ t : ℝ, 0 < 1 + t → (1 - t) / (1 + t) = 2 / (1 + t) - 1 := fun t ht => by
    have h21 : (2 : ℝ) - 1 = 1 := paR1.1.1.1.2.1.2
    rw [div_sub_one ht.ne', sub_add_eq_sub_sub, h21]
  have hpa := radd_pos r01_lt (Real.exp_pos (-(2 * a)))
  have hpb := radd_pos r01_lt (Real.exp_pos (-(2 * b)))
  rw [heq _ hpa, heq _ hpb]
  have he := Real.exp_lt_exp.mpr (neg_lt_neg (rmul_lt_l hab r02_lt))
  exact sub_lt_sub_right (div_lt_div_of_pos_left r02_lt hpb (add_lt_add_right he 1)) 1

private theorem realTanh_zero : realTanh 0 = 0 := by
  change (Real.exp 0 - Real.exp (-0)) / (Real.exp 0 + Real.exp (-0)) = 0
  rw [neg_zero, sub_self, zero_div]

private theorem realTanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < realTanh x :=
  realTanh_zero ▸ realTanh_strictMono hx

private theorem rat_abs_le_65536 {q : ℚ} {r : ℝ} (hq : (q : ℝ) = r) (h : |r| ≤ 8) :
    |q| ≤ 65536 := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs, hq, Rat.cast_ofNat]
  exact rle h (paR1.1.1.1.2.2.1)

private theorem cexp32_of_pos {x : ℝ} (hx : 0 < x) :
    cexp Format.binary32 x = max (binade x - 23) (-149) := by
  unfold cexp; rw [ite_eq_right hx.ne']
  change max (binade x + 1 - (23 + 1)) (-149) = max (binade x - 23) (-149)
  rw [add_sub_add_right_eq_sub]

private theorem sqrt_upper_gap {m : ℝ} (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int)) :
    Real.sqrt m ≤ 2 - (2 : ℝ) ^ (-25 : Int) := by
  have hnum : (4 : ℝ) - (2 : ℝ) ^ (-22 : Int) ≤ (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 := by
    have hexp : (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 =
        4 - (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-50 : Int) := by
      rw [sub_sq, two_sq_r, mul_assoc, two_mul_zpow (a := -25) (b := -24) rfl,
        two_mul_zpow (a := -24) (b := -23) rfl, sq,
        two_zpow_mul_eq (a := -25) (b := -25) (c := -50) rfl]
    rw [hexp]
    exact rle (rsub_l 4 (two_zpow_le (dr rfl))) (le_add_of_nonneg_right (two_zpow_nonneg _))
  have hnn : (0 : ℝ) ≤ 2 - (2 : ℝ) ^ (-25 : Int) :=
    sub_nonneg.mpr (rle (two_zpow_le_one (dr rfl)) r12_le)
  exact Real.sqrt_sq hnn ▸ Real.sqrt_le_sqrt (rle hmHi hnum)

private theorem abs_sub_le_two {a b c e1 e2 : ℝ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) : |a - c| ≤ e1 + e2 :=
  sub_add_sub_cancel a b c ▸ rle (abs_add_le (a - b) (b - c)) (radd h1 h2)

private theorem abs_sub_le_three {a b c d e1 e2 e3 : ℝ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) (h3 : |c - d| ≤ e3) : |a - d| ≤ e1 + e2 + e3 :=
  abs_sub_le_two (abs_sub_le_two h1 h2) h3

private theorem rabs_tri {a b e1 e2 : ℝ} (h1 : |a - b| ≤ e1) (h2 : |b| ≤ e2) : |a| ≤ e1 + e2 :=
  sub_add_cancel a b ▸ rle (abs_add_le (a - b) b) (radd h1 h2)

private theorem le_add_of_abs_sub {a b e : ℝ} (h : |a - b| ≤ e) : a ≤ b + e :=
  sub_le_iff_le_add'.mp (abs_le.mp h).2

private theorem sub_le_of_abs_sub {a b e : ℝ} (h : |a - b| ≤ e) : b - e ≤ a :=
  sub_le_comm.mp (neg_sub a b ▸ neg_le.mp (abs_le.mp h).1)

private theorem lt_add_of_abs_sub_lt {a b e : ℝ} (h : |a - b| < e) : a < b + e :=
  sub_lt_iff_lt_add'.mp (abs_lt.mp h).2

private theorem sub_lt_of_abs_sub_lt {a b e : ℝ} (h : |a - b| < e) : b - e < a :=
  sub_lt_comm.mp (neg_sub a b ▸ neg_lt.mp (abs_lt.mp h).1)

private theorem le_mul_of_rel_err {a b ε : ℝ} (h : |a - b| ≤ ε * b) : a ≤ (1 + ε) * b := by
  rw [add_mul, one_mul]; exact le_add_of_abs_sub h

private theorem mul_le_of_rel_err {a b ε : ℝ} (h : |a - b| ≤ ε * b) : (1 - ε) * b ≤ a := by
  rw [sub_mul, one_mul]; exact sub_le_of_abs_sub h

private theorem roundNearestEven64_one : roundNearestEven Format.binary64 (1 : ℝ) = 1 :=
  zpow_zero (2 : ℝ) ▸ roundNearestEven_zpow Format.binary64 0 (dr rfl)

private theorem roundNearestEven64_two : roundNearestEven Format.binary64 (2 : ℝ) = 2 :=
  zpow_one (2 : ℝ) ▸ roundNearestEven_zpow Format.binary64 1 (dr rfl)

private theorem roundNearestEven32_one : roundNearestEven Format.binary32 (1 : ℝ) = 1 :=
  zpow_zero (2 : ℝ) ▸ roundNearestEven_zpow Format.binary32 0 (dr rfl)

private theorem rat_dyadic_nat_eq (m n p : Nat) (h : m = p * 2 ^ n) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(n : Int)) = (p : ℚ) := by
  have hc : (m : ℚ) = (p : ℚ) * (2 : ℚ) ^ n := by
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [one_mul, hc, zpow_neg, zpow_natCast, mul_inv_cancel_right₀ (pow_ne_zero n q2_ne)]

private theorem rat_dyadic_eq (m n : Nat) (p q : Int) (hq : q ≠ 0)
    (h : (m : Int) * q = p * (2 ^ n : Nat)) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(n : Int)) = (p : ℚ) / (q : ℚ) := by
  rw [one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero n q2_ne) (Int.cast_ne_zero.mpr hq)]
  have hc := congrArg (fun z : Int => (z : ℚ)) h
  rwa [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat] at hc

private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl
private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl

private theorem negate32_magnitude (x : Binary32) : x.negate.magnitude = x.magnitude := by
  change ((x.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1)) = (x.bits.toNat &&& (2 ^ 31 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]

private theorem negate32_finite (x : Binary32) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7f800000; rw [negate32_magnitude]; exact hx

private theorem negate32_sign_bit (x : Binary32) :
    unpackSign (spec := Format.binary32) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary32) x.bits.toBitVec ^^^ 1#1 := by
  apply BitVec.eq_of_toNat_eq
  change ((x.bits.toNat ^^^ 2 ^ 31) >>> 31) % 2 = ((x.bits.toNat >>> 31) % 2) ^^^ 1
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow,
    Nat.div_self (Nat.two_pow_pos 31)]
  rcases bit_lt2_cases (Nat.div_lt_of_lt_mul x.bits.toNat_lt) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private theorem numerical32_negate (x : Binary32) (hx : x.Finite) :
    numerical32 x.negate = -numerical32 x := by
  rw [numerical32_units x.negate (negate32_finite x hx), numerical32_units x hx]
  have hmag : Conversion.magnitudeUnits32 x.negate = Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32; rw [negate32_magnitude]
  rw [hmag, negate32_sign_bit]
  cases unpackSign (spec := Format.binary32) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    rcases bit_lt2_cases s.isLt with h0 | h1
    · have hs0 : BitVec.ofFin s = 0#1 := BitVec.eq_of_toNat_eq h0
      have hx0 : (0#1 ^^^ 1#1 : BitVec 1) = 1#1 := rfl
      rw [hs0, hx0, signOfBitVec0, signOfBitVec1, signCoefficient, signCoefficient,
        neg_mul, one_mul, neg_mul]
    · have hs1 : BitVec.ofFin s = 1#1 := BitVec.eq_of_toNat_eq h1
      have hx1 : (1#1 ^^^ 1#1 : BitVec 1) = 0#1 := rfl
      rw [hs1, hx1, signOfBitVec0, signOfBitVec1, signCoefficient, signCoefficient,
        neg_mul, one_mul, neg_mul, neg_neg]

private theorem absWord32_finite (x : Binary32) (hx : x.Finite) :
    (⟨x.bits &&& 0x7fffffff⟩ : Binary32).Finite := by
  change ((x.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat < 0x7f800000
  have ha : ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff := rfl
  rw [UInt32.and_assoc, ha]
  exact hx

private theorem absWord32_nonneg_sign (x : Binary32) :
    unpackSign (spec := Format.binary32) ((x.bits &&& 0x7fffffff) : UInt32).toBitVec = 0#1 := by
  apply BitVec.eq_of_toNat_eq
  change ((x.bits &&& 0x7fffffff).toNat >>> 31) % 2 = 0
  have hm : (x.bits &&& 0x7fffffff).toNat < 2 ^ 31 := Binary32.magnitude_lt x
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hm]

private theorem numerical32_absWord (x : Binary32) (hx : x.Finite) :
    numerical32 ⟨x.bits &&& 0x7fffffff⟩ = |numerical32 x| := by
  rw [numerical32_units ⟨x.bits &&& 0x7fffffff⟩ (absWord32_finite x hx), numerical32_units x hx,
    absWord32_nonneg_sign, signOfBitVec0]
  have hmag : Conversion.magnitudeUnits32 ⟨x.bits &&& 0x7fffffff⟩ =
      Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32 Binary32.magnitude
    have ha : ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff := rfl
    rw [UInt32.and_assoc, ha]
  rw [hmag]
  have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_nonneg (Nat.cast_nonneg _) (two_zpow_q_pos _).le
  cases Sign.ofBitVec (unpackSign (spec := Format.binary32) x.bits.toBitVec) with
  | positive => rw [signCoefficient, one_mul, abs_of_nonneg hnn]
  | negative => rw [signCoefficient, signCoefficient, neg_mul, one_mul, neg_mul, abs_neg,
      abs_of_nonneg hnn]

private theorem negative_iff_neg_of_nonzero (x : Binary32) (hx : x.Finite)
    (hnz : x.magnitude ≠ 0) :
    (x.negative = true → numerical32 x < 0) ∧ (x.negative = false → 0 < numerical32 x) := by
  have hunits_pos : 0 < Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32
    dsimp only
    split_ifs with he0
    · have h0 : x.magnitude = x.magnitude % 2 ^ 23 := by
        have hdm := (Nat.div_add_mod x.magnitude (2 ^ 23)).symm
        rw [he0, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm
      exact Nat.mul_pos (Nat.pos_of_ne_zero (h0 ▸ hnz)) (Nat.two_pow_pos 925)
    · exact Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos 23) (Nat.le_add_right _ _))
        (Nat.two_pow_pos _)
  have hpos_q : (0 : ℚ) < (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_pos (Nat.cast_pos.mpr hunits_pos) (two_zpow_q_pos _)
  have hlt2 : x.bits.toNat / 2 ^ 31 < 2 := Nat.div_lt_of_lt_mul x.bits.toNat_lt
  constructor
  · intro hneg
    have hge1 : 1 ≤ x.bits.toNat / 2 ^ 31 :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos 31)).mpr
        (Nat.one_mul (2 ^ 31) ▸ (Binary32.negative_iff x).mp hneg)
    have hd1 : x.bits.toNat / 2 ^ 31 = 1 :=
      (bit_lt2_cases hlt2).resolve_left (Nat.ne_of_gt hge1)
    have hsign : unpackSign (spec := Format.binary32) x.bits.toBitVec = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow, hd1]
    rw [numerical32_units x hx, hsign, signOfBitVec1, signCoefficient, neg_mul, one_mul, neg_mul]
    exact neg_lt_zero.mpr hpos_q
  · intro hpos
    have hlt31 : x.bits.toNat < 2 ^ 31 := Nat.lt_of_not_ge fun hge =>
      Bool.false_ne_true (hpos.symm.trans ((Binary32.negative_iff x).mpr hge))
    have hsign : unpackSign (spec := Format.binary32) x.bits.toBitVec = 0#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt31]
    rw [numerical32_units x hx, hsign, signOfBitVec0, signCoefficient, one_mul]
    exact hpos_q

private theorem zero32_val : numerical32 Binary32.zero = 0 := dr rfl
private theorem one32_val : numerical32 Binary32.one = 1 :=
  rat_dyadic_nat_eq 8388608 23 1 rfl
private theorem one64_fin : (⟨0x3ff0000000000000⟩ : Binary64).Finite := dr rfl
private theorem one64_val : numerical64 (⟨0x3ff0000000000000⟩ : Binary64) = 1 :=
  rat_dyadic_nat_eq 4503599627370496 52 1 rfl
private theorem half64_fin : (⟨0x3fe0000000000000⟩ : Binary64).Finite := dr rfl
private theorem half64_val : numerical64 (⟨0x3fe0000000000000⟩ : Binary64) = 1 / 2 :=
  rat_dyadic_eq 4503599627370496 53 1 2 (dr rfl) rfl
private theorem two64_fin : (⟨0x4000000000000000⟩ : Binary64).Finite := dr rfl
private theorem two64_val : numerical64 (⟨0x4000000000000000⟩ : Binary64) = 2 :=
  rat_dyadic_nat_eq 4503599627370496 51 2 rfl
private theorem threeHalves64_fin : (⟨0x3ff8000000000000⟩ : Binary64).Finite := dr rfl
private theorem threeHalves64_val : numerical64 (⟨0x3ff8000000000000⟩ : Binary64) = 3 / 2 :=
  rat_dyadic_eq 6755399441055744 52 3 2 (dr rfl) rfl
private theorem eighteen32_val :
    (⟨0x41900000⟩ : Binary32).Finite ∧ numerical32 ⟨0x41900000⟩ = 18 :=
  ⟨dr rfl, rat_dyadic_nat_eq 9437184 19 18 rfl⟩
private theorem ten32_val :
    (⟨0x41200000⟩ : Binary32).Finite ∧ numerical32 ⟨0x41200000⟩ = 10 :=
  ⟨dr rfl, rat_dyadic_nat_eq 10485760 20 10 rfl⟩
private theorem eighth32_val :
    (⟨0x3e000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3e000000⟩ = 1 / 8 :=
  ⟨dr rfl, rat_dyadic_eq 8388608 26 1 8 (dr rfl) rfl⟩
private theorem two32_val :
    (⟨0x40000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x40000000⟩ = 2 :=
  ⟨dr rfl, rat_dyadic_nat_eq 8388608 22 2 rfl⟩
private theorem expUnderflow_val :
    (⟨Acorn.Constants.expUnderflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expUnderflowBits⟩ = -104 := by
  refine ⟨dr rfl, ?_⟩
  change (-1 : ℚ) * (13631488 : Nat) * (2 : ℚ) ^ (-(17 : Nat) : Int) = -((104 : Nat) : ℚ)
  rw [neg_mul, neg_mul, neg_inj]
  exact rat_dyadic_nat_eq 13631488 17 104 rfl
private theorem expOverflow_val :
    (⟨Acorn.Constants.expOverflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expOverflowBits⟩ = 89 :=
  ⟨dr rfl, rat_dyadic_nat_eq 11665408 17 89 rfl⟩

private theorem less32_lt_iff {a b : Binary32} (ha : a.Finite) (hb : b.Finite) :
    a.less b = true ↔ numerical32 a < numerical32 b := by
  rw [numerical32_less a b ha hb, decide_eq_true_eq]

private theorem less32_false_iff {a b : Binary32} (ha : a.Finite) (hb : b.Finite) :
    a.less b = false ↔ numerical32 b ≤ numerical32 a := by
  rw [numerical32_less a b ha hb, decide_eq_false_iff_not, not_lt]

private theorem not_less32_true_iff {a b : Binary32} (ha : a.Finite) (hb : b.Finite) :
    (!a.less b) = true ↔ numerical32 b ≤ numerical32 a := by
  rw [Bool.not_eq_true', less32_false_iff ha hb]

private theorem not_less32_false_iff {a b : Binary32} (ha : a.Finite) (hb : b.Finite) :
    ¬(!a.less b) = true ↔ numerical32 a < numerical32 b := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, Classical.not_not, less32_lt_iff ha hb]

private theorem expWide_rel_error (value : Binary32) (finite : value.Finite)
    (lo : -104 < numerical32 value) (hi : numerical32 value < 89) :
    (Portable.expWide value).Finite ∧
      |(numerical64 (Portable.expWide value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 value : ℝ) := by
  have hsat : Portable.expSaturation value = none := by
    unfold Portable.expSaturation
    have hnan := Binary32.finite_not_nan value finite
    have hovf := (less32_lt_iff finite expOverflow_val.1).mpr (expOverflow_val.2.symm ▸ hi)
    have hund := (less32_lt_iff expUnderflow_val.1 finite).mpr (expUnderflow_val.2.symm ▸ lo)
    rw [hnan, hovf, hund]
    rfl
  have h := exp_admitted_wide_rel_error value hsat
  rw [Portable.expWide_eq_spec]
  exact ⟨h.1, h.2.2⟩

private theorem scale_normal64_band_exact (y : Binary64) (q : Int)
    (hyFin : y.Finite) (hyLo : (1 / 2 : ℝ) ≤ (numerical64 y : ℝ))
    (hyHi : (numerical64 y : ℝ) < 4) (hqLo : -75 ≤ q) (hqHi : q ≤ 63) :
    (y.mul (Portable.powerOfTwo q)).Finite ∧
      numerical64 (y.mul (Portable.powerOfTwo q)) = numerical64 y * (2 : ℚ) ^ q := by
  have hyPos_r : (0 : ℝ) < (numerical64 y : ℝ) := rlt_le half_pos_r hyLo
  have hsign0 : y.bits.toNat / 2 ^ 63 = 0 := by
    by_contra hne
    have hdiv1 := (bit_lt2_cases (Nat.div_lt_of_lt_mul y.bits.toNat_lt)).resolve_left hne
    have hu : unpackSign (spec := Format.binary64) y.bits.toBitVec = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (y.bits.toNat >>> 63) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow, hdiv1]
    have hq := numerical64_units y hyFin
    rw [hu, signOfBitVec1, signCoefficient, neg_mul, one_mul, neg_mul] at hq
    have hle0_q : numerical64 y ≤ 0 :=
      hq ▸ neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (two_zpow_q_pos _).le)
    exact not_lt.mpr (Rat.cast_nonpos.mpr hle0_q) hyPos_r
  have hlt63 : y.bits.toNat < 2 ^ 63 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 63)).mp hsign0
  let ev : UInt64 := (y.bits >>> 52) &&& 0x7ff
  let fv : UInt64 := y.bits &&& 0xfffffffffffff
  have hmag : y.magnitude = y.bits.toNat := by
    change y.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt63]
  have hd : y.bits.toNat = ev.toNat * 2 ^ 52 + fv.toNat :=
    hmag ▸ Conversion.fields64_decomposition y
  have hf : fv.toNat < 2 ^ 52 := Conversion.fraction64_bound y.bits
  have hev_lt2047 : ev.toNat < 2047 := by
    have hfin : y.magnitude < 0x7ff0000000000000 := hyFin
    rw [hmag, hd] at hfin
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfin)
  have hu0 : unpackSign (spec := Format.binary64) y.bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (y.bits.toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, hsign0]
  have hyUnits : numerical64 y = (fieldUnits 52 (ev.toNat * 2 ^ 52 + fv.toNat) : ℚ) *
      (2 : ℚ) ^ (-1074 : Int) := by
    rw [numerical64_fieldUnits y hyFin, hu0, signOfBitVec0, hmag, hd, signCoefficient, one_mul]
  have hyLo_q : (1 / 2 : ℚ) ≤ numerical64 y :=
    (Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat])
  have hyHi_q : numerical64 y < 4 :=
    (Rat.cast_lt (K := ℝ)).mp (by rwa [Rat.cast_ofNat])
  have hev_ge : 1022 ≤ ev.toNat := by
    by_contra hlt
    have hlt' : ev.toNat ≤ 1021 := Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hlt)
    rw [fieldUnits_fields 52 ev.toNat fv.toNat hf] at hyUnits
    split_ifs at hyUnits with he0
    · have hfv_q : (fv.toNat : ℚ) < (2 : ℚ) ^ (52 : Nat) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_lt.mpr hf
      have hlt2 : numerical64 y < (2 : ℚ) ^ (-1022 : Int) := by
        rw [hyUnits, ← two_zpow_q_mul_eq (a := 52) (b := -1074) (c := -1022) rfl, zpow_ofNat]
        exact mul_lt_mul_of_pos_right hfv_q (two_zpow_q_pos _)
      have hnum : (2 : ℚ) ^ (-1022 : Int) < 1 / 2 := by
        have hq1 : (2 : ℚ) ^ (-1 : Int) = 1 / 2 := paQ.1.1.1
        rw [← hq1]
        exact zpow_lt_zpow_right₀ (one_lt_two : (1 : ℚ) < 2) (dr rfl : (-1022 : Int) < -1)
      exact not_le.mpr (qlt hlt2 hnum) hyLo_q
    · have hfv_q : ((2 ^ 52 + fv.toNat : Nat) : ℚ) < (2 : ℚ) ^ (53 : Nat) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_pow]
        exact Nat.cast_lt.mpr (Nat.add_lt_add_left hf (2 ^ 52))
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hyUnits
      have hpow : (2 : ℚ) ^ (ev.toNat - 1) * (2 : ℚ) ^ (-1074 : Int) ≤ (2 : ℚ) ^ (-54 : Int) := by
        rw [← zpow_natCast, two_zpow_q_mul_eq rfl]
        exact two_zpow_q_le
          (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hlt' 1)) (-1074))
      have hlt2 : numerical64 y < 1 / 2 := by
        rw [hyUnits, mul_assoc]
        exact qlt_le
          (mul_lt_mul_of_pos_right hfv_q (mul_pos (pow_pos q02_lt _) (two_zpow_q_pos (-1074))))
          (qle (mul_le_mul_of_nonneg_left hpow (pow_nonneg q02_le 53))
            (paQ.1.1.2))
      exact not_le.mpr hlt2 hyLo_q
  have hev_le : ev.toNat ≤ 1024 := by
    by_contra hgt
    have hge : 1025 ≤ ev.toNat := Nat.lt_of_not_ge hgt
    rw [fieldUnits_fields 52 ev.toNat fv.toNat hf,
      ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (dr rfl) hge)),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hyUnits
    have hlo1 : (2 : ℚ) ^ (52 : Nat) ≤ ((2 ^ 52 + fv.toNat : Nat) : ℚ) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr (Nat.le_add_right _ _)
    have hlo2 : (2 : ℚ) ^ (-50 : Int) ≤ (2 : ℚ) ^ (ev.toNat - 1) * (2 : ℚ) ^ (-1074 : Int) := by
      rw [← zpow_natCast, two_zpow_q_mul_eq rfl]
      exact two_zpow_q_le
        (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hge 1)) (-1074))
    have hge4 : (4 : ℚ) ≤ numerical64 y := by
      have h4q : (4 : ℚ) = (2 : ℚ) ^ (52 : Nat) * (2 : ℚ) ^ (-50 : Int) :=
        paQ.1.2.1
      rw [hyUnits, mul_assoc, h4q]
      exact mul_le_mul hlo1 hlo2 (two_zpow_q_pos _).le (Nat.cast_nonneg _)
    exact not_lt.mpr hge4 hyHi_q
  have hpoly := model_positive_normal_word y hlt63
    (Nat.lt_of_lt_of_le (dr rfl) hev_ge) hev_lt2047
  let m : Nat := 2 ^ 52 + fv.toNat
  let e : Int := (ev.toNat : Int) - 1075
  have hm_lo : 2 ^ 52 ≤ m := Nat.le_add_right _ _
  have hm_hi : m < 2 ^ 53 := Nat.add_lt_add_left hf (2 ^ 52)
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hm_lo
  have he_lo' : -53 ≤ e := Int.sub_le_sub_right (Int.ofNat_le.mpr hev_ge) 1075
  have he_hi' : e ≤ -51 := Int.sub_le_sub_right (Int.ofNat_le.mpr hev_le) 1075
  have he_lo : -1074 ≤ e := Int.le_trans (dr rfl) he_lo'
  have he_hi : e ≤ 971 := Int.le_trans he_hi' (dr rfl)
  have heq_lo : -1074 ≤ e + q := Int.le_trans (dr rfl) (Int.add_le_add he_lo' hqLo)
  have heq_hi : e + q ≤ 971 := Int.le_trans (Int.add_le_add he_hi' hqHi) (dr rfl)
  have hmul_eq : y.mul (Portable.powerOfTwo q) =
      ⟨(Float.Model.pack (.finite .positive m (e + q) hm_pos)).toBits⟩ := by
    conv_lhs => rw [hpoly]
    exact binary64_scale_normal_model m e q hm_lo hm_hi he_lo he_hi
      (Int.le_trans (dr rfl) hqLo) (Int.le_trans hqHi (dr rfl)) heq_lo
  have hdec_y : decoded64 y = .finite .positive m e hm_pos := by
    conv_lhs => rw [hpoly]
    exact model_unpack_pack_normal .positive m e hm_lo hm_hi he_lo he_hi
  have hdec_mul : decoded64 (y.mul (Portable.powerOfTwo q)) =
      .finite .positive m (e + q) hm_pos :=
    hmul_eq ▸ model_unpack_pack_normal .positive m (e + q) hm_lo hm_hi heq_lo heq_hi
  refine ⟨(model_decoded64_finite _).mp (hdec_mul ▸ rfl), ?_⟩
  unfold numerical64
  rw [hdec_mul, hdec_y]
  simp only [unpackedValue, signCoefficient, one_mul, zpow_add₀ q2_ne]
  rw [mul_assoc]

private theorem half64_eq_powerOfTwo :
    (⟨0x3fe0000000000000⟩ : Binary64) = Portable.powerOfTwo (-1) := dr rfl

private theorem div64_local_err (a b : Binary64) (ar br : ℝ) (e : Int)
    (haFin : a.Finite) (hbFin : b.Finite)
    (ha : (numerical64 a : ℝ) = ar) (hb : (numerical64 b : ℝ) = br)
    (hbNe : numerical64 b ≠ 0) (heLo : -1022 ≤ e) (he8 : (2 : ℝ) ^ e ≤ 8)
    (hbd : |ar / br| ≤ (2 : ℝ) ^ e) :
    (a.div b).Finite ∧
      |(numerical64 (a.div b) : ℝ) - ar / br| ≤ (2 : ℝ) ^ (e - 53) := by
  have hq : |numerical64 a / numerical64 b| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_div, ha, hb]) (rle hbd he8)
  have hfin := (binary64_div_finite_error a b haFin hbFin hbNe hq).1
  have hrnd := binary64_div_roundNearestEven a b haFin hbFin hbNe hfin
  rw [ha, hb] at hrnd
  refine ⟨hfin, ?_⟩
  rw [hrnd]
  have h := roundAt64_local (ar / br) e hbd heLo
  rwa [two_zpow_div_two (Int.sub_sub e 52 1)] at h

private theorem add64_local_err (a b : Binary64) (ar br : ℝ) (e : Int)
    (haFin : a.Finite) (hbFin : b.Finite)
    (ha : (numerical64 a : ℝ) = ar) (hb : (numerical64 b : ℝ) = br)
    (heLo : -1022 ≤ e) (he8 : (2 : ℝ) ^ e ≤ 8)
    (hbd : |ar + br| ≤ (2 : ℝ) ^ e) :
    (a.add b).Finite ∧
      |(numerical64 (a.add b) : ℝ) - (ar + br)| ≤ (2 : ℝ) ^ (e - 53) := by
  have hq : |numerical64 a + numerical64 b| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_add, ha, hb]) (rle hbd he8)
  have hfin := (binary64_add_finite_error a b haFin hbFin hq).1
  have hrnd := binary64_add_roundNearestEven a b haFin hbFin hfin
  rw [ha, hb] at hrnd
  refine ⟨hfin, ?_⟩
  rw [hrnd]
  have h := roundAt64_local (ar + br) e hbd heLo
  rwa [two_zpow_div_two (Int.sub_sub e 52 1)] at h

private theorem heron_alg_id {y s : ℝ} (hy : y ≠ 0) :
    (y + s ^ 2 / y) * (1 / 2) - s = (y - s) ^ 2 / (2 * y) := by
  have h12 : (1 / 2 : ℝ) * (2 * y) = y := by
    rw [← mul_assoc, one_div_mul_cancel r2_ne, one_mul]
  rw [eq_div_iff (mul_ne_zero r2_ne hy), sub_mul, mul_assoc (y + s ^ 2 / y), h12,
    add_mul, div_mul_cancel₀ _ hy, sub_sq, ← sq, add_sub_right_comm, mul_comm s (2 * y)]

private theorem sqrtStep_contract (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite)
    (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4) (hs : s = Real.sqrt m)
    (hgLo : 9 / 10 ≤ (numerical64 guess : ℝ)) (hgHi : (numerical64 guess : ℝ) ≤ 5 / 2)
    (hε : |(numerical64 guess : ℝ) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s| ≤
        ε ^ 2 / (2 * (numerical64 guess : ℝ)) + (2 : ℝ) ^ (-49 : Int) := by
  let y : ℝ := (numerical64 guess : ℝ)
  have hyPos : 0 < y := rlt_le (paR1.1.1.1.2.2.2) hgLo
  have hmPos : 0 < m := rlt_le r01_lt hmLo
  have hyNe_q : numerical64 guess ≠ 0 := fun h0 => hyPos.ne' (by simp only [y, h0, Rat.cast_zero])
  have hmy : |m / y| ≤ 40 / 9 := by
    rw [abs_of_pos (rdiv_pos hmPos hyPos), div_le_iff₀ hyPos]
    exact rle hmHi (rle (paR1.1.1.2.1.1.1)
      (rmul_l hgLo (paR1.1.1.2.1.1.2)))
  have hdiv := div64_local_err mantissa guess m y 3 hmFin hgFin hmEq rfl hyNe_q (dr rfl)
    (paR1.1.1.2.1.2.1) (rle hmy (paR1.1.1.2.1.2.2))
  have hdivAbs : |(numerical64 (mantissa.div guess) : ℝ)| ≤ (2 : ℝ) ^ (-50 : Int) + 40 / 9 :=
    rabs_tri hdiv.2 hmy
  have hsumPre : |y + (numerical64 (mantissa.div guess) : ℝ)| ≤
      5 / 2 + ((2 : ℝ) ^ (-50 : Int) + 40 / 9) :=
    rle (abs_add_le y _) (radd ((abs_of_pos hyPos).symm ▸ hgHi) hdivAbs)
  have h2m50 := two_zpow_le_100th (k := -50) (dr rfl)
  have hsum := add64_local_err guess (mantissa.div guess) y _ 3 hgFin hdiv.1 rfl rfl (dr rfl)
    (paR1.1.1.2.1.2.1)
    (rle hsumPre (rle (radd_l (5 / 2) (radd_r h2m50 (40 / 9)))
      (paR1.1.1.2.2.1.1)))
  have hsumAbs : |(numerical64 (guess.add (mantissa.div guess)) : ℝ)| ≤ 8 :=
    rle (rabs_tri hsum.2 hsumPre) (rle (radd h2m50 (radd_l (5 / 2) (radd_r h2m50 (40 / 9))))
      (paR1.1.1.2.2.1.2))
  have hprodB : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)| ≤
      (2 : ℝ) ^ (2 : Int) := by
    rw [abs_mul, abs_of_pos half_pos_r]
    exact rle (rmul_r hsumAbs half_nn_r) (paR1.1.1.2.2.2.1)
  have hprodQ : |numerical64 (guess.add (mantissa.div guess)) *
      numerical64 (⟨0x3fe0000000000000⟩ : Binary64)| ≤ 65536 :=
    rat_abs_le_65536
      (by rw [Rat.cast_mul, half64_val, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat])
      (rle hprodB (paR1.1.1.2.2.2.2.1))
  have hstepFin : (Portable.sqrtStep mantissa guess).Finite :=
    (binary64_mul_finite_error _ ⟨0x3fe0000000000000⟩ hsum.1 half64_fin hprodQ).1
  have hstepRound := binary64_mul_roundNearestEven (guess.add (mantissa.div guess))
    ⟨0x3fe0000000000000⟩ hsum.1 half64_fin hstepFin
  rw [half64_val, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hstepRound
  have hmulErr : |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
      (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)| ≤ (2 : ℝ) ^ (-51 : Int) := by
    change |(numerical64 ((guess.add (mantissa.div guess)).mul ⟨0x3fe0000000000000⟩) : ℝ) - _| ≤ _
    rw [hstepRound]
    have h := roundAt64_local _ 2 hprodB (dr rfl)
    rwa [two_zpow_div_two (a := 2 - 52) (b := -51) rfl] at h
  have h2yPos : 0 < 2 * y := rmul_pos r02_lt hyPos
  have halgBound : |(y + m / y) * (1 / 2) - s| ≤ ε ^ 2 / (2 * y) := by
    have hsSq : s ^ 2 = m := hs ▸ Real.sq_sqrt hmPos.le
    rw [← hsSq, heron_alg_id hyPos.ne', abs_of_nonneg (rdiv_nn (sq_nonneg _) h2yPos.le)]
    exact rdiv_r (sq_abs (y - s) ▸ pow_le_pow_left₀ (abs_nonneg _) hε 2) h2yPos.le
  have hstep_sum : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2) -
      (y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2)| ≤ (2 : ℝ) ^ (-51 : Int) := by
    rw [← sub_mul, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (a := -50) (b := -51) rfl]
    exact rmul_r hsum.2 half_nn_r
  have hstep_div : |(y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2) -
      (y + m / y) * (1 / 2)| ≤ (2 : ℝ) ^ (-51 : Int) := by
    rw [← sub_mul, add_sub_add_left_eq_sub, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (a := -50) (b := -51) rfl]
    exact rmul_r hdiv.2 half_nn_r
  have h123_b : (2 : ℝ) ^ (-51 : Int) + (2 : ℝ) ^ (-51 : Int) + (2 : ℝ) ^ (-51 : Int) ≤
      (2 : ℝ) ^ (-49 : Int) :=
    paR1.1.1.2.2.2.2.2
  refine ⟨hstepFin, ?_⟩
  have htot := abs_sub_le_two (rle (abs_sub_le_three hmulErr hstep_sum hstep_div) h123_b) halgBound
  rwa [add_comm] at htot

private theorem sqrtStep_tight (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite)
    (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int)) (hs : s = Real.sqrt m)
    (hε_small : ε ≤ (2 : ℝ) ^ (-30 : Int))
    (hε : |(numerical64 guess : ℝ) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s| < (2 : ℝ) ^ (-51 : Int) := by
  let y : ℝ := (numerical64 guess : ℝ)
  have hmPos : 0 < m := rlt_le r01_lt hmLo
  have hsLo : 1 ≤ s := hs ▸ Real.sqrt_one ▸ Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 - (2 : ℝ) ^ (-25 : Int) := hs ▸ sqrt_upper_gap hmHi
  have hyLo_s : s - ε ≤ y := sub_le_of_abs_sub hε
  have hyLo : 99 / 100 ≤ y :=
    rle (paR1.1.2.1.1.1.1)
      (rle (rsub hsLo (rle hε_small (two_zpow_le_100th (dr rfl)))) hyLo_s)
  have hyHi : y ≤ 2 - (2 : ℝ) ^ (-26 : Int) := by
    have hq : (2 - (2 : ℝ) ^ (-25 : Int)) + (2 : ℝ) ^ (-26 : Int) = 2 - (2 : ℝ) ^ (-26 : Int) :=
      paR1.1.2.1.1.1.2
    exact rle (le_add_of_abs_sub hε) (hq ▸ radd hsHi (rle hε_small (two_zpow_le (dr rfl))))
  have hyPos : 0 < y := rlt_le (paR1.1.2.1.1.2.1) hyLo
  have hyNe_q : numerical64 guess ≠ 0 := fun h0 => hyPos.ne' (by simp only [y, h0, Rat.cast_zero])
  have hmy_le2 : m / y ≤ 2 := by
    have h1 : m = s ^ 2 := hs ▸ (Real.sq_sqrt hmPos.le).symm
    rw [div_le_iff₀ hyPos, h1]
    have hε2 : 2 * ε ≤ (2 : ℝ) ^ (-25 : Int) :=
      rle (two_mul_zpow (a := -30) (b := -29) rfl ▸ rmul_l hε_small r02_le)
        (two_zpow_le (dr rfl))
    have ha : s ^ 2 ≤ s * (2 - (2 : ℝ) ^ (-25 : Int)) :=
      sq s ▸ rmul_l hsHi (rle r01_le hsLo)
    have hb : s * (2 - (2 : ℝ) ^ (-25 : Int)) ≤ 2 * s - (2 : ℝ) ^ (-25 : Int) := by
      rw [mul_sub, mul_comm s 2]
      exact rsub_l _ (le_mul_of_one_le_left (two_zpow_nonneg _) hsLo)
    have hc : 2 * s - (2 : ℝ) ^ (-25 : Int) ≤ 2 * y :=
      rle (rsub_l _ hε2) (mul_sub (2 : ℝ) s ε ▸ rmul_l hyLo_s r02_le)
    exact rle ha (rle hb hc)
  have hdivB : |m / y| ≤ (2 : ℝ) ^ (1 : Int) := by
    rw [abs_of_pos (rdiv_pos hmPos hyPos), zpow_one]; exact hmy_le2
  have hdiv := div64_local_err mantissa guess m y 1 hmFin hgFin hmEq rfl hyNe_q (dr rfl)
    (paR1.1.2.1.1.2.2) hdivB
  have hy2 : y ≤ 2 := rle hyHi (sub_le_self 2 (two_zpow_nonneg _))
  have hmy_lo : 1 / 2 ≤ m / y :=
    (le_div_iff₀ hyPos).mpr (rle (rmul_l hy2 half_nn_r)
      (by rw [one_div_mul_cancel r2_ne]; exact hmLo))
  have hsumExact_hi : y + (numerical64 (mantissa.div guess) : ℝ) ≤ 4 - (2 : ℝ) ^ (-27 : Int) :=
    rle (radd hyHi (rle (le_add_of_abs_sub hdiv.2) (radd_r hmy_le2 _)))
      (paR1.1.2.1.2.1.1)
  have hsumExact_lo : 1 ≤ y + (numerical64 (mantissa.div guess) : ℝ) :=
    rle (paR1.1.2.1.2.1.2)
      (radd hyLo (rle (rsub_l _ (two_zpow_le_100th (dr rfl)))
        (rle (rsub_r hmy_lo _) (sub_le_of_abs_sub hdiv.2))))
  have hsumB : |y + (numerical64 (mantissa.div guess) : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
    rw [abs_of_pos (rlt_le r01_lt hsumExact_lo), two_zpow2_r]
    exact rle hsumExact_hi (sub_le_self 4 (two_zpow_nonneg _))
  have hsum := add64_local_err guess (mantissa.div guess) y _ 2 hgFin hdiv.1 rfl rfl (dr rfl)
    (paR1.1.1.2.2.2.2.1) hsumB
  have hsumLo : (1 / 2 : ℝ) ≤ (numerical64 (guess.add (mantissa.div guess)) : ℝ) :=
    rle (two_zpow_sub_ge_half (dr rfl : (-51 : Int) ≤ -1))
      (rle (rsub_r hsumExact_lo _) (sub_le_of_abs_sub hsum.2))
  have hsumHi : (numerical64 (guess.add (mantissa.div guess)) : ℝ) < 4 :=
    rle_lt (rle (le_add_of_abs_sub hsum.2) (radd_r hsumExact_hi _))
      (paR1.1.2.1.2.2.1 :
        (4 - (2 : ℝ) ^ (-27 : Int)) + (2 : ℝ) ^ (-51 : Int) < 4)
  have hhalf := scale_normal64_band_exact (guess.add (mantissa.div guess)) (-1)
    hsum.1 hsumLo hsumHi (dr rfl) (dr rfl)
  rw [← half64_eq_powerOfTwo] at hhalf
  have hstepVal : (numerical64 (Portable.sqrtStep mantissa guess) : ℝ) =
      (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2) := by
    change (numerical64 ((guess.add (mantissa.div guess)).mul ⟨0x3fe0000000000000⟩) : ℝ) = _
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hhalf.2
    rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat, two_zpow_neg_one] at hr; exact hr
  have h2yPos : 0 < 2 * y := rmul_pos r02_lt hyPos
  have halgBound : |(y + m / y) * (1 / 2) - s| ≤ (2 : ℝ) ^ (-60 : Int) := by
    have hsSq : s ^ 2 = m := hs ▸ Real.sq_sqrt hmPos.le
    rw [← hsSq, heron_alg_id hyPos.ne', abs_of_nonneg (rdiv_nn (sq_nonneg _) h2yPos.le)]
    have hsq : (y - s) ^ 2 ≤ (2 : ℝ) ^ (-60 : Int) := by
      rw [← sq_abs, ← two_zpow_mul_eq (a := -30) (b := -30) (c := -60) rfl, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (rle hε hε_small) 2
    have hden : (1 : ℝ) ≤ 2 * y :=
      rle (paR1.1.2.1.2.2.2) (rmul_l hyLo r02_le)
    exact rle (rdiv_r hsq h2yPos.le) (rdiv_one_le (two_zpow_nonneg (-60)) hden)
  have hstep_sum : |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2)| ≤ (2 : ℝ) ^ (-52 : Int) := by
    rw [hstepVal, ← sub_mul, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (a := -51) (b := -52) rfl]
    exact rmul_r hsum.2 half_nn_r
  have hstep_div : |(y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2) -
      (y + m / y) * (1 / 2)| ≤ (2 : ℝ) ^ (-53 : Int) := by
    rw [← sub_mul, add_sub_add_left_eq_sub, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (a := -52) (b := -53) rfl]
    exact rmul_r hdiv.2 half_nn_r
  exact ⟨hhalf.1, rle_lt (abs_sub_le_three hstep_sum hstep_div halgBound)
    (paR1.1.2.2.1.1.1)⟩

private theorem sqrtHeron5_error (mantissa : Binary64) (m : ℝ)
    (hmFin : mantissa.Finite) (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int)) :
    let y0 : Binary64 := ⟨0x3ff8000000000000⟩
    let y1 := Portable.sqrtStep mantissa y0
    let y2 := Portable.sqrtStep mantissa y1
    let y3 := Portable.sqrtStep mantissa y2
    let y4 := Portable.sqrtStep mantissa y3
    let y5 := Portable.sqrtStep mantissa y4
    y5.Finite ∧ |(numerical64 y5 : ℝ) - Real.sqrt m| < (2 : ℝ) ^ (-51 : Int) := by
  let s : ℝ := Real.sqrt m
  have hm4 : m ≤ 4 := rle hmHi (sub_le_self 4 (two_zpow_nonneg _))
  have hsLo : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 := (two_sq_r ▸ Real.sqrt_sq r02_le) ▸ Real.sqrt_le_sqrt hm4
  let y0 : Binary64 := ⟨0x3ff8000000000000⟩
  let y1 := Portable.sqrtStep mantissa y0
  let y2 := Portable.sqrtStep mantissa y1
  let y3 := Portable.sqrtStep mantissa y2
  let y4 := Portable.sqrtStep mantissa y3
  have hy0Val : (numerical64 y0 : ℝ) = 3 / 2 := by
    change (numerical64 ⟨0x3ff8000000000000⟩ : ℝ) = 3 / 2
    rw [threeHalves64_val, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
  have he0 : |(numerical64 y0 : ℝ) - s| ≤ 1 / 2 := by
    rw [hy0Val, abs_le]
    exact ⟨rle (paR1.1.2.2.1.1.2) (rsub_l _ hsHi),
      rle (rsub_l _ hsLo) (paR1.1.2.2.1.2.1)⟩
  have h1 := sqrtStep_contract mantissa y0 m s (1 / 2) hmFin threeHalves64_fin hmEq
    hmLo hm4 rfl (hy0Val ▸ paR1.1.2.2.1.2.2)
    (hy0Val ▸ paR1.1.2.2.2.1.1) he0
  have h49 := two_zpow_le (a := -49) (b := -20) (dr rfl)
  have he1 : |(numerical64 y1 : ℝ) - s| ≤ 1 / 11 := by
    have h := h1.2; rw [hy0Val] at h
    exact rle h (rle (radd_l _ h49)
      (paR1.1.2.2.2.1.2))
  have hy1Lo : 9 / 10 ≤ (numerical64 y1 : ℝ) :=
    rle (paR1.1.2.2.2.2.1) (rle (rsub_r hsLo _) (sub_le_of_abs_sub he1))
  have hy1Hi : (numerical64 y1 : ℝ) ≤ 5 / 2 :=
    rle (le_add_of_abs_sub he1) (rle (radd_r hsHi _) (paR1.1.2.2.2.2.2.1))
  have h2 := sqrtStep_contract mantissa y1 m s (1 / 11) hmFin h1.1 hmEq hmLo hm4 rfl hy1Lo hy1Hi he1
  have he2 : |(numerical64 y2 : ℝ) - s| ≤ 1 / 200 := by
    have hden := rle (paR1.1.2.2.2.2.2.2) (rmul_l hy1Lo r02_le)
    exact rle h2.2 (rle (radd (rdiv_l (sq_nonneg _) (paR1.2.1.1.1.1.1) hden) h49)
      (paR1.2.1.1.1.1.2))
  have hy2Lo : 199 / 200 ≤ (numerical64 y2 : ℝ) :=
    rle (paR1.2.1.1.1.2.1)
      (rle (rsub_r hsLo _) (sub_le_of_abs_sub he2))
  have hy2Hi : (numerical64 y2 : ℝ) ≤ 5 / 2 :=
    rle (le_add_of_abs_sub he2)
      (rle (radd_r hsHi _) (paR1.2.1.1.1.2.2))
  have h3 := sqrtStep_contract mantissa y2 m s (1 / 200) hmFin h2.1 hmEq hmLo hm4 rfl
    (rle (paR1.2.1.1.2.1.1) hy2Lo) hy2Hi he2
  have he3 : |(numerical64 y3 : ℝ) - s| ≤ (2 : ℝ) ^ (-16 : Int) := by
    have hden := rle (paR1.2.1.1.2.1.2) (rmul_l hy2Lo r02_le)
    exact rle h3.2 (rle (radd (rdiv_l (sq_nonneg _) (paR1.2.1.1.2.2.1) hden) h49)
      (paR1.2.1.1.2.2.2))
  have hy3Lo : 9 / 10 ≤ (numerical64 y3 : ℝ) :=
    rle (paR1.2.1.2.1.1.1)
      (rle (rsub_r hsLo _) (sub_le_of_abs_sub he3))
  have hy3Hi : (numerical64 y3 : ℝ) ≤ 5 / 2 :=
    rle (le_add_of_abs_sub he3)
      (rle (radd_r hsHi _) (paR1.2.1.2.1.1.2))
  have h4 := sqrtStep_contract mantissa y3 m s ((2 : ℝ) ^ (-16 : Int)) hmFin h3.1 hmEq
    hmLo hm4 rfl hy3Lo hy3Hi he3
  have he4 : |(numerical64 y4 : ℝ) - s| ≤ (2 : ℝ) ^ (-30 : Int) := by
    have hden := rle (paR1.2.1.2.1.2.1) (rmul_l hy3Lo r02_le)
    have hdiv : ((2 : ℝ) ^ (-16 : Int)) ^ 2 / (2 * (numerical64 y3 : ℝ)) ≤ (2 : ℝ) ^ (-32 : Int) :=
      rle (rdiv_one_le (sq_nonneg _) hden)
        (paR1.2.1.2.1.2.2)
    exact rle h4.2 (rle (radd_r hdiv _)
      (paR1.2.1.2.2.1.1))
  exact sqrtStep_tight mantissa y4 m s ((2 : ℝ) ^ (-30 : Int)) hmFin h4.1 hmEq
    hmLo hmHi rfl le_rfl he4

private theorem nearestEvenInt_eq_of_open_interval (x : ℝ) (n : Int)
    (hlo : (n : ℝ) - 1 / 2 < x) (hhi : x < (n : ℝ) + 1 / 2) :
    nearestEvenInt x = n := by
  by_cases hge : (n : ℝ) ≤ x
  · have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hge, rlt hhi (add_lt_add_right half_lt_one_r _)⟩
    rw [← hfl]
    exact nearestEvenInt_eq_floor_of_frac_lt_half x (hfl ▸ sub_lt_iff_lt_add'.mpr hhi)
  · have hfl : ⌊x⌋ = n - 1 := by
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact ⟨(rlt (sub_lt_sub_left half_lt_one_r _) hlo).le, lt_of_not_ge hge⟩
    have hgt : (1 / 2 : ℝ) < x - ((n - 1 : Int) : ℝ) := by
      rw [Int.cast_sub, Int.cast_one, lt_sub_iff_add_lt, add_comm (1 / 2 : ℝ),
        sub_add_eq_add_sub, add_sub_assoc, ← neg_sub (1 : ℝ), one_sub_half_r, ← sub_eq_add_neg]
      exact hlo
    have hc := nearestEvenInt_eq_ceil_of_frac_gt_half x (hfl ▸ hgt)
    rw [hfl, Int.sub_add_cancel] at hc; exact hc

private theorem sqrt_mantissa_midpoint_gap (q₀ : Nat) (oddExp : Bool) (n : Int)
    (hqLo : 2 ^ 23 ≤ q₀) (hqHi : q₀ < 2 ^ 24)
    (hgt1 : oddExp = false → 2 ^ 23 < q₀) :
    let m : ℝ := if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)
    (2 : ℝ) ^ (-28 : Int) ≤ |Real.sqrt m * (2 : ℝ) ^ (23 : Nat) - ((n : ℝ) + 1 / 2)| := by
  let m : ℝ := if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
    else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)
  have hmLo : 1 < m := by
    cases oddExp
    · change 1 < (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)
      have h1 : (2 : ℝ) ^ (23 : Nat) < (q₀ : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_lt.mpr (hgt1 rfl)
      rw [← zpow_zero (2 : ℝ), ← two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl]
      exact rmul_lt_r h1 (two_zpow_pos _)
    · change 1 < (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr hqLo
      have hlt : (1 : ℝ) < (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-22 : Int) := by
        rw [two_npow_mul_zpow (n := 23) (b := -22) (c := 1) rfl, zpow_one]; exact r12_lt
      exact rlt_le hlt (rmul_r h1 (two_zpow_nonneg _))
  have hmHi : m < 4 := by
    have h2 : (q₀ : ℝ) < (2 : ℝ) ^ (24 : Nat) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_lt.mpr hqHi
    cases oddExp
    · change (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) < 4
      have hlt := rmul_lt_r h2 (two_zpow_pos (-23))
      rw [two_npow_mul_zpow (n := 24) (b := -23) (c := 1) rfl, zpow_one] at hlt
      exact rlt hlt (paR1.2.1.2.2.1.2)
    · change (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int) < 4
      have hlt := rmul_lt_r h2 (two_zpow_pos (-22))
      rw [two_npow_mul_zpow (n := 24) (b := -22) (c := 2) rfl, two_zpow2_r] at hlt; exact hlt
  let B : ℝ := Real.sqrt m * (2 : ℝ) ^ (23 : Nat)
  have h23pos : (0 : ℝ) < (2 : ℝ) ^ (23 : Nat) := pow_pos r02_lt 23
  have hB_lo : (2 : ℝ) ^ (23 : Nat) < B := by
    have hm := rmul_lt_r (Real.sqrt_one ▸ Real.sqrt_lt_sqrt r01_le hmLo) h23pos
    rwa [one_mul] at hm
  have hB_hi : B < (2 : ℝ) ^ (24 : Nat) := by
    have h2 : Real.sqrt m < 2 :=
      (two_sq_r ▸ Real.sqrt_sq r02_le) ▸ Real.sqrt_lt_sqrt (rlt r01_lt hmLo).le hmHi
    exact pow_succ' (2 : ℝ) 23 ▸ rmul_lt_r h2 h23pos
  by_cases hfar : |B - ((n : ℝ) + 1 / 2)| ≥ 1
  · exact rle (two_zpow_le_one (dr rfl)) hfar
  · have hnear : |B - ((n : ℝ) + 1 / 2)| < 1 := lt_of_not_ge hfar
    have hmid_lo : B - 1 < (n : ℝ) + 1 / 2 := sub_lt_comm.mp (abs_lt.mp hnear).2
    have hmid_hi : (n : ℝ) + 1 / 2 < B + 1 := sub_lt_iff_lt_add'.mp (by
      rw [abs_sub_comm] at hnear; exact (abs_lt.mp hnear).2)
    have hmid_pos : 0 < (n : ℝ) + 1 / 2 :=
      rlt (sub_pos.mpr (rlt (one_lt_pow₀ r12_lt (dr rfl : 23 ≠ 0)) hB_lo)) hmid_lo
    have h2n1_eq : 2 * (n : ℝ) + 1 = 2 * ((n : ℝ) + 1 / 2) := by
      rw [mul_add, mul_one_div_cancel r2_ne]
    have hsum_pos : 0 < 2 * B + (2 * (n : ℝ) + 1) :=
      radd_pos (rmul_pos r02_lt (rlt h23pos hB_lo)) (h2n1_eq ▸ rmul_pos r02_lt hmid_pos)
    have hsum_lt : 2 * B + (2 * (n : ℝ) + 1) < (2 : ℝ) ^ (27 : Nat) := by
      have h2n1 : 2 * (n : ℝ) + 1 < 2 * B + 2 := by
        have hm := rmul_lt_l hmid_hi r02_lt
        rwa [mul_add, mul_add, mul_one, mul_one_div_cancel r2_ne] at hm
      have h4B : 2 * B + (2 * (n : ℝ) + 1) < 4 * B + 2 := by
        have h := add_lt_add_right h2n1 (2 * B)
        have h22 : (2 : ℝ) + 2 = 4 := paR1.2.1.2.2.2.1
        rwa [← add_assoc (2 * B) (2 * B), ← add_mul, h22] at h
      exact rlt h4B (rlt (add_lt_add_left (rmul_lt_l hB_hi
        (paR1.2.1.2.2.2.2.1)) 2)
        (paR1.2.1.2.2.2.2.2))
    have hB_sq : (2 * B) ^ 2 = m * (2 : ℝ) ^ (48 : Nat) := by
      change (2 * (Real.sqrt m * (2 : ℝ) ^ (23 : Nat))) ^ 2 = _
      rw [mul_pow, mul_pow, Real.sq_sqrt (rlt r01_lt hmLo).le, ← pow_mul, mul_left_comm, ← pow_add]
    have heven_int : ∃ E : Int, (2 * B) ^ 2 = (2 * E : Int) := by
      rw [hB_sq]
      cases oddExp
      · change ∃ E : Int, (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) * (2 : ℝ) ^ (48 : Nat) = _
        refine ⟨(q₀ : Int) * 2 ^ 24, ?_⟩
        rw [mul_assoc, two_zpow_mul_npow (a := -23) (n := 48) (c := 25) rfl, zpow_ofNat,
          Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
          mul_left_comm, ← pow_succ']
      · change ∃ E : Int, (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int) * (2 : ℝ) ^ (48 : Nat) = _
        refine ⟨(q₀ : Int) * 2 ^ 25, ?_⟩
        rw [mul_assoc, two_zpow_mul_npow (a := -22) (n := 48) (c := 26) rfl, zpow_ofNat,
          Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
          mul_left_comm, ← pow_succ']
    obtain ⟨E, hE⟩ := heven_int
    have hodd_ne : (2 * E - (2 * n + 1) ^ 2 : Int) ≠ 0 := by
      intro h0
      have heq : 2 * E = (2 * n + 1) ^ 2 := Int.sub_eq_zero.mp h0
      have h1 : (2 * n + 1) ^ 2 % 2 = 1 := by
        rw [sq, Int.mul_emod, Int.mul_add_emod_self_left]; rfl
      have h2 : (2 * E) % 2 = 0 := Int.mul_emod_right 2 E
      rw [heq, h1] at h2; exact absurd h2 (dr rfl)
    have hint_ge1 : (1 : ℝ) ≤ |(2 * B) ^ 2 - (2 * (n : ℝ) + 1) ^ 2| := by
      rw [hE]
      have hcast : (((2 * E : Int) : ℝ) - (2 * (n : ℝ) + 1) ^ 2) =
          (((2 * E - (2 * n + 1) ^ 2 : Int) : ℝ)) := by
        rw [Int.cast_sub, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_mul,
          Int.cast_ofNat, Int.cast_one]
      rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hodd_ne))
    have hfactor : |2 * B - (2 * (n : ℝ) + 1)| = 2 * |B - ((n : ℝ) + 1 / 2)| := by
      rw [h2n1_eq, ← mul_sub, abs_mul, abs_of_pos r02_lt]
    rw [sq_sub_sq, mul_comm, abs_mul, abs_of_pos hsum_pos, hfactor] at hint_ge1
    have h1 := rle hint_ge1 (rmul_l hsum_lt.le (rmul_nn r02_le (abs_nonneg _)))
    have hm := rmul_r h1 (two_zpow_nonneg (-28))
    have h127 : (2 : ℝ) * (2 : ℝ) ^ (27 : Nat) * (2 : ℝ) ^ (-28 : Int) = 1 :=
      paR1.2.2.1.1.1.1
    rwa [one_mul, mul_assoc (2 : ℝ) |B - ((n : ℝ) + 1 / 2)|, mul_left_comm (2 : ℝ),
      mul_assoc |B - ((n : ℝ) + 1 / 2)|, h127, mul_one] at hm

theorem sqrt_zero : Portable.sqrt .zero = .zero := dr rfl

theorem sqrt_neg_nan (value : Binary32) (h : value.less .zero = true) :
    Portable.sqrt value = ⟨0x7fc00000⟩ := by
  unfold Portable.sqrt; rw [h, Bool.or_true, ite_eq_left rfl]

private theorem cexp32_scaled_unit (r : ℝ) (q : Int) (hr1 : 1 ≤ r) (hr2 : r < 2)
    (hq : -75 ≤ q) : cexp Format.binary32 (r * (2 : ℝ) ^ q) = q - 23 := by
  have ha_pos : 0 < r * (2 : ℝ) ^ q := rmul_pos (rlt_le r01_lt hr1) (two_zpow_pos q)
  have hbin : binade (r * (2 : ℝ) ^ q) = q := by
    apply binade_eq_of_bounds _ q
    · rw [abs_of_pos ha_pos]
      exact rle_one_mul hr1 (two_zpow_nonneg q)
    · rw [abs_of_pos ha_pos, ← two_zpow_mul_eq (rfl : q + 1 = q + 1), zpow_one, mul_comm _ (2 : ℝ)]
      exact rmul_lt_r hr2 (two_zpow_pos q)
  rw [cexp32_of_pos ha_pos, hbin]
  exact max_eq_left (Int.le_trans (dr rfl) (Int.sub_le_sub_right hq 23))

private theorem sqrt_exact_rounded_case_one (y5r : ℝ) (q : Int) (hq : -75 ≤ q)
    (hy5Err : |y5r - 1| < (2 : ℝ) ^ (-51 : Int)) :
    roundNearestEven Format.binary32 (y5r * (2 : ℝ) ^ q) =
      roundNearestEven Format.binary32 ((2 : ℝ) ^ q) := by
  rw [roundNearestEven_zpow Format.binary32 q (Int.le_trans (dr rfl) hq)]
  have hq125 : (-149 : Int) + 24 ≤ q := Int.le_trans (dr rfl) hq
  by_cases hge : (2 : ℝ) ^ q ≤ y5r * (2 : ℝ) ^ q
  · apply roundNearestEven_just_above_zpow Format.binary32 q _ hq125 hge
    have hm := rmul_lt_r (rlt_le (lt_add_of_abs_sub_lt hy5Err)
      (radd_l 1 (two_zpow_le (dr rfl : (-51 : Int) ≤ -24)))) (two_zpow_pos q)
    rwa [add_mul, one_mul, two_zpow_mul_eq (int_neg_add_sub q 24)] at hm
  · apply roundNearestEven_just_below_zpow Format.binary32 q _ hq125 _ (lt_of_not_ge hge)
    have hm := rmul_lt_r (rle_lt (rsub_l 1 (two_zpow_le (dr rfl : (-51 : Int) ≤ -25)))
      (sub_lt_of_abs_sub_lt hy5Err)) (two_zpow_pos q)
    have heq : (1 - (2 : ℝ) ^ (-25 : Int)) * (2 : ℝ) ^ q =
        (2 : ℝ) ^ q - (2 : ℝ) ^ (q - (Format.binary32.mantissaBits : Int)) / 2 := by
      have hk : (-25 : Int) + q = (q - 24) - 1 := by
        rw [Int.sub_sub, Int.add_comm]; exact int_add_neg_sub q 25
      rw [sub_mul, one_mul, two_zpow_mul_eq hk, ← two_zpow_div_two rfl]; rfl
    rwa [heq] at hm

private theorem binary64_mant_val (exp frac : UInt64)
    (hexp : 1023 ≤ exp.toNat ∧ exp.toNat ≤ 1024) (hfrac : frac.toNat < 2 ^ 52) :
    (⟨frac ||| (exp <<< 52)⟩ : Binary64).Finite ∧
      numerical64 ⟨frac ||| (exp <<< 52)⟩ =
        ((2 ^ 52 + frac.toNat : Nat) : ℚ) * (2 : ℚ) ^ ((exp.toNat : Int) - 1075) := by
  let w : Binary64 := ⟨frac ||| (exp <<< 52)⟩
  have he_lt : exp.toNat < 2 ^ 11 := Nat.lt_of_le_of_lt hexp.2 (dr rfl)
  have hbits : w.bits.toNat = exp.toNat * 2 ^ 52 + frac.toNat := by
    have hw := Conversion.wideFields_exact exp frac he_lt hfrac
    rwa [UInt64.or_comm] at hw
  have hlt_inf : w.bits.toNat < 0x7ff0000000000000 :=
    hbits ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfrac _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hexp.2) _)
        (Nat.le_of_ble_eq_true rfl))
  have hfin : w.Finite := Nat.lt_of_le_of_lt Nat.and_le_left hlt_inf
  have hlt63 : w.bits.toNat < 2 ^ 63 :=
    Nat.lt_trans hlt_inf (Nat.le_of_ble_eq_true rfl : 0x7ff0000000000000 + 1 ≤ 2 ^ 63)
  have hsign : unpackSign (spec := Format.binary64) w.bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (w.bits.toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]
  have hmag : w.magnitude = exp.toNat * 2 ^ 52 + frac.toNat := by
    change w.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt63, hbits]
  refine ⟨hfin, ?_⟩
  have he_ne0 : ¬ exp.toNat = 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (dr rfl) hexp.1)
  have he_sub : ((exp.toNat - 1 : Nat) : Int) + -1074 = (exp.toNat : Int) - 1075 := by
    rw [Int.ofNat_sub (Nat.le_trans (dr rfl) hexp.1), int_add_neg_sub, Int.sub_sub]; rfl
  rw [numerical64_fieldUnits w hfin, hsign, signOfBitVec0, hmag,
    fieldUnits_fields 52 exp.toNat frac.toNat hfrac, ite_eq_right he_ne0]
  simp only [signCoefficient, one_mul]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    ← zpow_natCast (2 : ℚ) (exp.toNat - 1), two_zpow_q_mul_eq he_sub]

private theorem sqrt_pos_unpack (value : Binary32) (finite : value.Finite)
    (hpos_q : 0 < numerical32 value) :
    let bits := (Conversion.widen value).bits
    let expBiased : UInt64 := (bits >>> 52) &&& 0x7ff
    let oddExp : Bool := (expBiased &&& 1) == 0
    let mantissaExp : UInt64 := if oddExp then 1024 else 1023
    let mantissa : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
    let scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
    let q : Int := (((expBiased.toNat + 1023) / 2 : Nat) : Int) - 1023
    ∃ q₀ : Nat, 2 ^ 23 ≤ q₀ ∧ q₀ < 2 ^ 24 ∧ mantissa.Finite ∧
      -75 ≤ q ∧ q ≤ 63 ∧ scale = Portable.powerOfTwo q ∧
      (numerical32 value : ℝ) = (numerical64 mantissa : ℝ) * (2 : ℝ) ^ (2 * q) ∧
      (numerical64 mantissa : ℝ) =
        (if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
         else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)) ∧
      1 ≤ (numerical64 mantissa : ℝ) ∧
      (numerical64 mantissa : ℝ) ≤ 4 - (2 : ℝ) ^ (-22 : Int) := by
  have hdecomp := PortableLnError.widen_pos_decomp value finite hpos_q
  obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ := hdecomp
  let bits := (Conversion.widen value).bits
  let expBiased : UInt64 := (bits >>> 52) &&& 0x7ff
  let e64 : Nat := expBiased.toNat
  let fracW : UInt64 := bits &&& (0xfffffffffffff : UInt64)
  let oddExp : Bool := (expBiased &&& 1) == 0
  let mantissaExp : UInt64 := if oddExp then 1024 else 1023
  let mantissa : Binary64 := ⟨fracW ||| (mantissaExp <<< 52)⟩
  let scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
  have hfrac64_lt : fracW.toNat < 2 ^ 52 := Conversion.fraction64_bound bits
  have hodd_iff : oddExp = true ↔ e64 % 2 = 0 := by
    change ((expBiased &&& 1) == 0) = true ↔ expBiased.toNat % 2 = 0
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    change (expBiased.toNat &&& 1) = 0 ↔ expBiased.toNat % 2 = 0
    rw [Nat.and_one_is_mod]
  have hmantExp_toNat : mantissaExp.toNat = if oddExp then 1024 else 1023 := by
    change (if oddExp then (1024 : UInt64) else 1023).toNat = _; cases oddExp <;> rfl
  have hmantExp_bounds : 1023 ≤ mantissaExp.toNat ∧ mantissaExp.toNat ≤ 1024 := by
    rw [hmantExp_toNat]; cases oddExp <;> exact ⟨dr rfl, dr rfl⟩
  have hm0 := binary64_mant_val 1023 fracW (dr rfl) hfrac64_lt
  have hmant := binary64_mant_val mantissaExp fracW hmantExp_bounds hfrac64_lt
  have hmant_val_q : numerical64 mantissa =
      if oddExp then (q₀ : ℚ) * (2 : ℚ) ^ (-22 : Int)
      else (q₀ : ℚ) * (2 : ℚ) ^ (-23 : Int) := by
    cases ho : oddExp
    · rw [ite_eq_right Bool.false_ne_true, hmant.2, hmantExp_toNat, ho,
        ite_eq_right Bool.false_ne_true]
      exact hm0.2.symm.trans hmant0_val
    · rw [ite_eq_left rfl, hmant.2, hmantExp_toNat, ho, ite_eq_left rfl]
      have hstep : ((2 ^ 52 + fracW.toNat : Nat) : ℚ) * (2 : ℚ) ^ (-51 : Int) =
          2 * (((2 ^ 52 + fracW.toNat : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int)) := by
        rw [mul_left_comm, two_mul_zpow_q (a := -52) (b := -51) rfl]
      have hexp1 : ((1024 : Nat) : Int) - 1075 = (-51 : Int) := rfl
      have hexp0 : ((UInt64.toNat 1023 : Nat) : Int) - 1075 = (-52 : Int) := rfl
      have hm0' := hm0.2
      rw [hexp0] at hm0'
      rw [hexp1, hstep, ← hm0', hmant0_val, mul_left_comm,
        two_mul_zpow_q (a := -23) (b := -22) rfl]
  let q : Int := (((e64 + 1023) / 2 : Nat) : Int) - 1023
  have hq_lo_b : -75 ≤ q :=
    Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_right he_lo 1023)))
      1023
  have hq_hi_b : q ≤ 63 :=
    Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_right he_hi 1023)))
      1023
  have hscale_eq : scale = Portable.powerOfTwo q := by
    have hsum_lt : e64 + 1023 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right he_hi 1023)
        (Nat.le_of_ble_eq_true rfl : 1150 + 1023 + 1 ≤ 2 ^ 64)
    have harg : ((expBiased + 1023) >>> 1).toNat = (e64 + 1023) / 2 := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_add]
      change ((e64 + 1023) % 2 ^ 64) / 2 ^ (1 % 64) = (e64 + 1023) / 2
      rw [Nat.mod_eq_of_lt hsum_lt]; rfl
    have hdiv_lt : (e64 + 1023) / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsum_lt
    have hpow_arg : (((q + 1023) % (2 ^ 64)).toNat.toUInt64).toNat = (e64 + 1023) / 2 := by
      have hq1 : q + 1023 = (((e64 + 1023) / 2 : Nat) : Int) := Int.sub_add_cancel _ 1023
      have hdiv_lt_i : (((e64 + 1023) / 2 : Nat) : Int) < 2 ^ 64 := Int.ofNat_lt.mpr hdiv_lt
      rw [hq1, Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_lt_i, Int.toNat_natCast]
      change ((e64 + 1023) / 2) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt hdiv_lt
    have hword : ((expBiased + 1023) >>> 1) = ((q + 1023) % (2 ^ 64)).toNat.toUInt64 :=
      UInt64.toNat.inj (harg.trans hpow_arg.symm)
    dsimp only [scale, Portable.powerOfTwo]
    rw [hword]
  have hval_decomp_r :
      (numerical32 value : ℝ) = (numerical64 mantissa : ℝ) * (2 : ℝ) ^ (2 * q) := by
    have hdm : 2 * ((e64 + 1023) / 2) + (e64 + 1023) % 2 = e64 + 1023 :=
      Nat.div_add_mod (e64 + 1023) 2
    have hq_eq : numerical32 value = numerical64 mantissa * (2 : ℚ) ^ (2 * q) := by
      rw [hval_eq, hmant_val_q, hmant0_val]
      cases ho : oddExp
      · have heven : e64 % 2 = 1 :=
          (bit_lt2_cases (Nat.mod_lt e64 (dr rfl))).resolve_left fun h =>
            Bool.false_ne_true (ho.symm.trans (hodd_iff.mpr h))
        have hmod0 : (e64 + 1023) % 2 = 0 := by rw [Nat.add_mod, heven]
        have hdm0 : 2 * ((e64 + 1023) / 2) = e64 + 1023 := by
          rw [hmod0, Nat.add_zero] at hdm; exact hdm
        have hexp : (e64 : Int) - 1023 = 2 * q := by
          have hi := congrArg (fun n : Nat => (n : Int)) hdm0
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hi
          change (e64 : Int) - 1023 = 2 * ((((e64 + 1023) / 2 : Nat) : Int) - 1023)
          rw [Int.mul_sub, hi, Int.add_sub_assoc]; rfl
        rw [ite_eq_right Bool.false_ne_true, hexp]
      · have hodd : e64 % 2 = 0 := hodd_iff.mp ho
        have hmod1 : (e64 + 1023) % 2 = 1 := by rw [Nat.add_mod, hodd]
        have hdm1 : 2 * ((e64 + 1023) / 2) + 1 = e64 + 1023 := hmod1 ▸ hdm
        have hexp : (e64 : Int) - 1023 = 2 * q + 1 := by
          have hi := congrArg (fun n : Nat => (n : Int)) hdm1
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hi
          change (e64 : Int) - 1023 = 2 * ((((e64 + 1023) / 2 : Nat) : Int) - 1023) + 1
          rw [Int.mul_sub, sub_add_eq_add_sub, hi, Int.add_sub_assoc]
          rfl
        have h22 : (-23 : Int) + (2 * q + 1) = -22 + 2 * q := by
          rw [← Int.add_assoc, Int.add_right_comm (-23) (2 * q) 1]; rfl
        rw [ite_eq_left rfl, hexp, mul_assoc, mul_assoc, two_zpow_q_mul_eq h22,
          ← two_zpow_q_mul_eq (rfl : (-22 : Int) + 2 * q = -22 + 2 * q)]
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq_eq
    rwa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at hr
  have hm_eq_if : (numerical64 mantissa : ℝ) =
      if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) := by
    rw [hmant_val_q]
    cases oddExp
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
    · rw [ite_eq_left rfl, ite_eq_left rfl,
        Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
  have hmLo : 1 ≤ (numerical64 mantissa : ℝ) := by
    rw [hm_eq_if]
    have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr hq_lo
    cases oddExp
    · rw [ite_eq_right Bool.false_ne_true, ← zpow_zero (2 : ℝ),
        ← two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl]
      exact rmul_r h1 (two_zpow_nonneg _)
    · rw [ite_eq_left rfl]
      exact rle (paR1.2.2.1.1.1.2) (rmul_r h1 (two_zpow_nonneg _))
  have hmHi : (numerical64 mantissa : ℝ) ≤ 4 - (2 : ℝ) ^ (-22 : Int) := by
    rw [hm_eq_if]
    have h2 : (q₀ : ℝ) ≤ (2 : ℝ) ^ (24 : Nat) - 1 := by
      have hc : (q₀ : ℝ) ≤ ((2 ^ 24 - 1 : Nat) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt hq_hi)
      rwa [Nat.cast_sub (dr rfl : 1 ≤ 2 ^ 24), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hc
    cases oddExp
    · rw [ite_eq_right Bool.false_ne_true]
      have hm1 := rmul_r h2 (two_zpow_nonneg (-23))
      rw [sub_mul, one_mul, two_npow_mul_zpow (n := 24) (b := -23) (c := 1) rfl, zpow_one] at hm1
      exact rle hm1 (paR1.2.2.1.1.2.1)
    · rw [ite_eq_left rfl]
      have hm1 := rmul_r h2 (two_zpow_nonneg (-22))
      rwa [sub_mul, one_mul, two_npow_mul_zpow (n := 24) (b := -22) (c := 2) rfl, two_zpow2_r]
        at hm1
  exact ⟨q₀, hq_lo, hq_hi, hmant.1, hq_lo_b, hq_hi_b, hscale_eq,
    hval_decomp_r, hm_eq_if, hmLo, hmHi⟩

theorem sqrt_exact_rounded (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite ∧
      ((numerical32 (Portable.sqrt value) : ℚ) : ℝ) =
        roundNearestEven Format.binary32 (Real.sqrt (numerical32 value : ℝ)) := by
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hless : value.less .zero = false :=
    (less32_false_iff finite (dr rfl)).mpr (zero32_val.symm ▸ nonneg)
  by_cases hzero : numerical32 value = 0
  · have hmag0 : value.magnitude = 0 := by
      by_contra hnz
      have hsign := negative_iff_neg_of_nonzero value finite hnz
      cases hn : value.negative
      · exact (hsign.2 hn).ne' hzero
      · exact (hsign.1 hn).ne hzero
    have hmeq : value.magnitudeEq 0 = true := by rw [Binary32.magnitudeEq_exact, hmag0]; rfl
    have hsq : Portable.sqrt value = .zero := by
      unfold Portable.sqrt
      rw [hnan, hless, hmeq]; rfl
    rw [hsq, hzero]
    exact ⟨dr rfl, by rw [zero32_val, Rat.cast_zero, Real.sqrt_zero, roundNearestEven_zero]⟩
  · have hpos_q : 0 < numerical32 value := lt_of_le_of_ne nonneg (Ne.symm hzero)
    have hpnz := PortableLnError.positive_sign_and_nonzero value finite hpos_q
    have hmeq0 : value.magnitudeEq 0 = false := by
      rw [Binary32.magnitudeEq_exact, beq_eq_false_iff_ne]; exact Nat.ne_of_gt hpnz.2
    have hmeqInf : value.magnitudeEq 0x7f800000 = false := by
      rw [Binary32.magnitudeEq_exact, beq_eq_false_iff_ne]; exact Nat.ne_of_lt finite
    let bits := (Conversion.widen value).bits
    let expBiased : UInt64 := (bits >>> 52) &&& 0x7ff
    let oddExp : Bool := (expBiased &&& 1) == 0
    let mantissaExp : UInt64 := if oddExp then 1024 else 1023
    let mantissa : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
    let scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
    let q : Int := (((expBiased.toNat + 1023) / 2 : Nat) : Int) - 1023
    obtain ⟨q₀, hq_lo, hq_hi, hmantFin, hq_lo_b, hq_hi_b, hscale_eq, hval_decomp_r,
      hm_eq_if, hmLo, hmHi⟩ := sqrt_pos_unpack value finite hpos_q
    let m : ℝ := (numerical64 mantissa : ℝ)
    let y5 := Portable.sqrtStep mantissa (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa
      (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa ⟨0x3ff8000000000000⟩))))
    have hsqrt_eq : Portable.sqrt value = Conversion.narrow (y5.mul scale) := by
      unfold Portable.sqrt
      rw [hnan, hless, hmeq0, hmeqInf]; rfl
    have hheron := sqrtHeron5_error mantissa m hmantFin rfl hmLo hmHi
    have hy5Err : |(numerical64 y5 : ℝ) - Real.sqrt m| < (2 : ℝ) ^ (-51 : Int) := hheron.2
    have hsLo : 1 ≤ Real.sqrt m := Real.sqrt_one ▸ Real.sqrt_le_sqrt hmLo
    have hsHi : Real.sqrt m ≤ 2 - (2 : ℝ) ^ (-25 : Int) := sqrt_upper_gap hmHi
    have hy5Lo : (1 / 2 : ℝ) ≤ (numerical64 y5 : ℝ) :=
      (rle_lt (two_zpow_sub_ge_half (dr rfl : (-51 : Int) ≤ -1))
        (rle_lt (rsub_r hsLo _) (sub_lt_of_abs_sub_lt hy5Err))).le
    have hy5Hi : (numerical64 y5 : ℝ) < 2 :=
      rlt (rlt_le (lt_add_of_abs_sub_lt hy5Err) (radd_r hsHi _))
        (paR1.2.2.1.1.2.2)
    have hscaled := scale_normal64_band_exact y5 q hheron.1 hy5Lo
      (rlt hy5Hi (paR1.2.1.2.2.1.2)) hq_lo_b hq_hi_b
    rw [← hscale_eq] at hscaled
    have hwideVal_r : (numerical64 (y5.mul scale) : ℝ) = (numerical64 y5 : ℝ) * (2 : ℝ) ^ q := by
      have hr := congrArg (fun x : ℚ => (x : ℝ)) hscaled.2
      rwa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at hr
    have hwideAbs_lt : |(numerical64 (y5.mul scale) : ℝ)| <
        (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      rw [hwideVal_r, abs_of_pos (rmul_pos (rlt_le half_pos_r hy5Lo) (two_zpow_pos _))]
      have h1 : (numerical64 y5 : ℝ) * (2 : ℝ) ^ q < (2 : ℝ) ^ (64 : Int) :=
        rlt_le (rmul_lt_r hy5Hi (two_zpow_pos q))
          (two_mul_zpow (a := 63) (b := 64) rfl ▸ rmul_l (two_zpow_le hq_hi_b) r02_le)
      have h3 : (2 : ℝ) ^ (127 : Int) ≤ (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
        rle_one_mul (paR1.2.2.1.2.1.1)
          (two_zpow_nonneg 127)
      exact rlt_le (rlt h1 (two_zpow_lt (dr rfl))) h3
    have hnFin := narrow_finite_of_abs_lt (y5.mul scale) hscaled.1 hwideAbs_lt
    have hround := narrow_roundNearestEven (y5.mul scale) hscaled.1 hnFin
    have hsqrt_decomp : Real.sqrt (numerical32 value : ℝ) = Real.sqrt m * (2 : ℝ) ^ q := by
      rw [hval_decomp_r, Real.sqrt_mul (rle r01_le hmLo)]
      congr 1
      rw [show (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 by
        rw [sq, two_zpow_mul_eq (two_mul q).symm], Real.sqrt_sq (two_zpow_nonneg q)]
    change m = if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) at hm_eq_if
    rw [hsqrt_eq]
    refine ⟨hnFin, ?_⟩
    rw [hround, hwideVal_r, hsqrt_decomp]
    by_cases hm1 : oddExp = false ∧ q₀ = 2 ^ 23
    · have hm_eq1 : m = 1 := by
        rw [hm_eq_if, hm1.1, hm1.2, ite_eq_right Bool.false_ne_true, Nat.cast_pow, Nat.cast_ofNat,
          two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl, zpow_zero]
      rw [hm_eq1, Real.sqrt_one] at hy5Err
      rw [hm_eq1, Real.sqrt_one, one_mul]
      exact sqrt_exact_rounded_case_one (numerical64 y5 : ℝ) q hq_lo_b hy5Err
    · have hgt1 : oddExp = false → 2 ^ 23 < q₀ := fun ho =>
        Nat.lt_of_le_of_ne hq_lo fun hq => hm1 ⟨ho, hq.symm⟩
      have hm_gt1 : 1 + (2 : ℝ) ^ (-23 : Int) ≤ m := by
        rw [hm_eq_if]
        cases ho : oddExp
        · rw [ite_eq_right Bool.false_ne_true]
          have h1 : (2 : ℝ) ^ (23 : Nat) + 1 ≤ (q₀ : ℝ) := by
            have hc := Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt (hgt1 ho))
            rwa [Nat.cast_succ, Nat.cast_pow, Nat.cast_ofNat] at hc
          have hm := rmul_r h1 (two_zpow_nonneg (-23))
          rwa [add_mul, one_mul, two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl, zpow_zero]
            at hm
        · rw [ite_eq_left rfl]
          have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by
            rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr hq_lo
          have hm := rmul_r h1 (two_zpow_nonneg (-22))
          rw [two_npow_mul_zpow (n := 23) (b := -22) (c := 1) rfl, zpow_one] at hm
          exact rle (paR1.2.2.1.2.1.2) hm
      have hs_gt1 : 1 + (2 : ℝ) ^ (-25 : Int) ≤ Real.sqrt m :=
        Real.sqrt_sq (radd_nn r01_le (two_zpow_nonneg _)) ▸
          Real.sqrt_le_sqrt (rle (paR1.2.2.1.2.2.1) hm_gt1)
      have hy5_ge1 : 1 ≤ (numerical64 y5 : ℝ) :=
        (rle_lt (paR1.2.2.1.2.2.2)
          (rle_lt (rsub_r hs_gt1 _) (sub_lt_of_abs_sub_lt hy5Err))).le
      have hce_a := cexp32_scaled_unit (numerical64 y5 : ℝ) q hy5_ge1 hy5Hi hq_lo_b
      have hce_b := cexp32_scaled_unit (Real.sqrt m) q hsLo
        (rle_lt hsHi (sub_lt_self 2 (two_zpow_pos _))) hq_lo_b
      unfold roundNearestEven
      rw [hce_a, hce_b]
      congr 2
      have hpow_cancel : (2 : ℝ) ^ q * (2 : ℝ) ^ (-(q - 23)) = (2 : ℝ) ^ (23 : Nat) := by
        have hk : q + -(q - 23) = (23 : Int) := by
          rw [Int.neg_sub, ← Int.add_sub_assoc, Int.add_comm q 23, Int.add_sub_cancel]
        rw [two_zpow_mul_eq hk, zpow_ofNat]
      rw [mul_assoc, mul_assoc, hpow_cancel]
      let A : ℝ := (numerical64 y5 : ℝ) * (2 : ℝ) ^ (23 : Nat)
      let B : ℝ := Real.sqrt m * (2 : ℝ) ^ (23 : Nat)
      let n : Int := ⌊B + 1 / 2⌋
      have hgap_lo := sqrt_mantissa_midpoint_gap q₀ oddExp (n - 1) hq_lo hq_hi hgt1
      have hgap_hi := sqrt_mantissa_midpoint_gap q₀ oddExp n hq_lo hq_hi hgt1
      dsimp only at hgap_lo hgap_hi
      rw [← hm_eq_if] at hgap_lo hgap_hi
      have hB_minus_lo : (2 : ℝ) ^ (-28 : Int) ≤ B - ((n : ℝ) - 1 / 2) := by
        have hsub : ((n - 1 : Int) : ℝ) + 1 / 2 = (n : ℝ) - 1 / 2 := by
          rw [Int.cast_sub, Int.cast_one, sub_add_eq_add_sub, add_sub_assoc,
            ← neg_sub (1 : ℝ), one_sub_half_r, ← sub_eq_add_neg]
        rw [hsub] at hgap_lo
        rwa [abs_of_nonneg (sub_nonneg.mpr (sub_le_iff_le_add.mpr (Int.floor_le (B + 1 / 2))))]
          at hgap_lo
      have hB_minus_hi : (2 : ℝ) ^ (-28 : Int) ≤ ((n : ℝ) + 1 / 2) - B := by
        have hlt := lt_sub_iff_add_lt.mpr (Int.lt_floor_add_one (B + 1 / 2))
        rw [add_sub_assoc, one_sub_half_r] at hlt
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hgap_hi
      have hAB : |A - B| < (2 : ℝ) ^ (-28 : Int) := by
        change |(numerical64 y5 : ℝ) * (2 : ℝ) ^ (23 : Nat) -
          Real.sqrt m * (2 : ℝ) ^ (23 : Nat)| < _
        rw [← sub_mul, abs_mul, abs_of_pos (pow_pos r02_lt 23)]
        have hm := rmul_lt_r hy5Err (pow_pos r02_lt 23)
        rwa [two_zpow_mul_npow (a := -51) (n := 23) (c := -28) rfl] at hm
      rw [nearestEvenInt_eq_of_open_interval A n
        (rle_lt (le_sub_comm.mp hB_minus_lo) (sub_lt_of_abs_sub_lt hAB))
        (rlt_le (lt_add_of_abs_sub_lt hAB) (by rwa [add_comm, ← le_sub_iff_add_le])),
        nearestEvenInt_eq_of_open_interval B n
          (sub_pos.mp (rlt_le (two_zpow_pos (-28)) hB_minus_lo))
          (sub_pos.mp (rlt_le (two_zpow_pos (-28)) hB_minus_hi))]

theorem sqrt_finite (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite :=
  (sqrt_exact_rounded value finite nonneg).1

theorem sqrt_nonneg (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    0 ≤ numerical32 (Portable.sqrt value) :=
  (Rat.cast_nonneg (K := ℝ)).mp
    ((sqrt_exact_rounded value finite nonneg).2.symm ▸
      roundNearestEven_nonneg Format.binary32 (Real.sqrt_nonneg _))

theorem sqrt_mono (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : 0 ≤ numerical32 x) (hxy : numerical32 x ≤ numerical32 y) :
    numerical32 (Portable.sqrt x) ≤ numerical32 (Portable.sqrt y) :=
  (Rat.cast_le (K := ℝ)).mp
    ((sqrt_exact_rounded x hx hx0).2.symm ▸ (sqrt_exact_rounded y hy (qle hx0 hxy)).2.symm ▸
      roundNearestEven_mono Format.binary32 (Real.sqrt_le_sqrt (Rat.cast_le.mpr hxy)))

theorem sqrt_error (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite ∧
      0 ≤ numerical32 (Portable.sqrt value) ∧
      |(numerical32 (Portable.sqrt value) : ℝ) - Real.sqrt (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (Real.sqrt (numerical32 value : ℝ)) / 2 :=
  have h := sqrt_exact_rounded value finite nonneg
  ⟨h.1, sqrt_nonneg value finite nonneg,
    h.2.symm ▸ roundNearestEven_half_ulp Format.binary32 (Real.sqrt (numerical32 value : ℝ))⟩

private theorem unit_ratio_bounds (num den : Binary64) (a b : ℝ)
    (hnumFin : num.Finite) (hdenFin : den.Finite)
    (ha : (numerical64 num : ℝ) = a) (hb : (numerical64 den : ℝ) = b)
    (hlo : 0 ≤ a) (hle : a ≤ b) (hbLo : (1 / 2 : ℝ) ≤ b) (hbHi : b ≤ 4)
    (haNorm : a = 0 ∨ (2 : ℝ) ^ (-200 : Int) ≤ a) :
    (num.div den).Finite ∧
      0 ≤ (numerical64 (num.div den) : ℝ) ∧
      (numerical64 (num.div den) : ℝ) ≤ 1 ∧
      |(numerical64 (num.div den) : ℝ) - a / b| ≤ (2 : ℝ) ^ (-53 : Int) * (a / b) := by
  have hbPos : 0 < b := rlt_le half_pos_r hbLo
  have hbNe_q : numerical64 den ≠ 0 := fun h0 => hbPos.ne' (by rw [← hb, h0, Rat.cast_zero])
  have hqBound_r : |a / b| ≤ 1 := by
    rw [abs_of_nonneg (rdiv_nn hlo hbPos.le), div_le_one hbPos]; exact hle
  have hqFin : (num.div den).Finite :=
    (binary64_div_finite_error num den hnumFin hdenFin hbNe_q
      (rat_abs_le_65536 (by rw [Rat.cast_div, ha, hb])
        (rle hqBound_r (paR1.2.2.2.1.1.1)))).1
  have hqRound := binary64_div_roundNearestEven num den hnumFin hdenFin hbNe_q hqFin
  rw [ha, hb] at hqRound
  refine ⟨hqFin, hqRound ▸ roundNearestEven_nonneg Format.binary64 (rdiv_nn hlo hbPos.le),
    hqRound ▸ roundNearestEven64_one ▸ roundNearestEven_mono Format.binary64
      ((div_le_one hbPos).mpr hle), ?_⟩
  rw [hqRound]
  rcases haNorm with ha0 | haGe
  · simp only [ha0, zero_div, roundNearestEven_zero, sub_self, abs_zero, mul_zero, le_refl]
  · have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |a / b| := by
      rw [abs_of_nonneg (rdiv_nn hlo hbPos.le)]
      have h1 := rle (rdiv_r haGe (paR1.2.2.2.1.1.2)) (rdiv_l hlo hbPos hbHi)
      have hpow : (2 : ℝ) ^ (-200 : Int) / 4 = (2 : ℝ) ^ (-202 : Int) := by
        rw [← two_zpow2_r, ← zpow_sub₀ r2_ne]; rfl
      exact rle (hpow.symm ▸ two_zpow_le (dr rfl : (-1022 : Int) ≤ -202)) h1
    have hrel := roundAt64_rel (a / b) hge_min
    rwa [abs_of_nonneg (rdiv_nn hlo hbPos.le)] at hrel

private theorem narrow_unit_bounds (y : Binary64) (hyFin : y.Finite)
    (hlo : 0 ≤ (numerical64 y : ℝ)) (hhi : (numerical64 y : ℝ) ≤ 1) :
    (Conversion.narrow y).Finite ∧
      0 ≤ numerical32 (Conversion.narrow y) ∧
      numerical32 (Conversion.narrow y) ≤ 1 := by
  have habs_lt : |(numerical64 y : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    rw [abs_of_nonneg hlo]
    exact rle_lt hhi (rlt_le (zpow_zero (2 : ℝ) ▸ two_zpow_lt (dr rfl))
      (rle_one_mul (paR1.2.2.1.2.1.1)
        (two_zpow_nonneg 127)))
  have hnFin := narrow_finite_of_abs_lt y hyFin habs_lt
  have hround := narrow_roundNearestEven y hyFin hnFin
  exact ⟨hnFin,
    (Rat.cast_nonneg (K := ℝ)).mp (hround ▸ roundNearestEven_nonneg Format.binary32 hlo),
    (Rat.cast_le (K := ℝ)).mp ((Rat.cast_one : ((1 : ℚ) : ℝ) = 1).symm ▸ hround ▸
      roundNearestEven32_one ▸ roundNearestEven_mono Format.binary32 hhi)⟩

private theorem ulp32_one : ulp Format.binary32 (1 : ℝ) = (2 : ℝ) ^ (-23 : Int) :=
  zpow_zero (2 : ℝ) ▸ ulp_zpow Format.binary32 0

private theorem ulp32_zero : ulp Format.binary32 (0 : ℝ) = (2 : ℝ) ^ (-149 : Int) := by
  unfold ulp; rw [cexp_zero]; rfl

private theorem exp_lt_two_zpow_of_le {x : ℝ} {k : Int} (hk : (k : ℝ) < 0)
    (hx : x ≤ (k : ℝ) * (6932 / 10000)) : Real.exp x < (2 : ℝ) ^ k :=
  exp_zpow_log2 k ▸ Real.exp_lt_exp.mpr (rle_lt hx
    (mul_lt_mul_of_neg_left
      (rlt log2_bounds.2 (paR1.2.2.2.1.2.1)) hk))

private theorem two_zpow_lt_exp_of_le {x : ℝ} {k : Int} (hk : (k : ℝ) < 0)
    (hx : (k : ℝ) * (6931 / 10000) ≤ x) : (2 : ℝ) ^ k < Real.exp x :=
  exp_zpow_log2 k ▸ Real.exp_lt_exp.mpr (rlt_le
    (mul_lt_mul_of_neg_left
      (rlt (paR1.2.2.2.1.2.2) log2_bounds.1) hk)
    hx)

private theorem sat_one_error (T : ℝ) (m : Int) (hTPos : 0 < T) (hTLt1 : T < 1)
    (hdiff : 1 - T < (2 : ℝ) ^ (-25 : Int)) :
    Binary32.one.Finite ∧ 0 ≤ numerical32 Binary32.one ∧ numerical32 Binary32.one ≤ 1 ∧
      |(numerical32 Binary32.one : ℝ) - T| ≤ (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 T ∧
      ulp Format.binary32 T ≤ ulp Format.binary32 (numerical32 Binary32.one : ℝ) ∧
      |(numerical32 Binary32.one : ℝ) - T| ≤
        (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 (numerical32 Binary32.one : ℝ) := by
  have hT_half : (2 : ℝ) ^ (-1 : Int) ≤ T :=
    two_zpow_neg_one.symm ▸
      rle (two_zpow_sub_ge_half (dr rfl : (-25 : Int) ≤ -1)) (sub_le_comm.mp hdiff.le)
  have hbin : binade T = -1 := binade_eq_of_bounds _ (-1)
    ((abs_of_pos hTPos).symm ▸ hT_half)
    (by
      have h0 : (-1 : Int) + 1 = 0 := rfl
      rw [abs_of_pos hTPos, h0, zpow_zero]; exact hTLt1)
  have hulp_T : ulp Format.binary32 T = (2 : ℝ) ^ (-24 : Int) := by
    rw [ulp, cexp32_of_pos hTPos, hbin]; rfl
  have hulp_le : ulp Format.binary32 T ≤ ulp Format.binary32 (1 : ℝ) :=
    hulp_T ▸ ulp32_one ▸ two_zpow_le (dr rfl)
  have herr_T : |1 - T| ≤ (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 T := by
    rw [abs_of_pos (sub_pos.mpr hTLt1), hulp_T]
    rw [← half_mul_zpow (a := -24) (b := -25) rfl] at hdiff
    exact rle hdiff.le (rmul_r (le_add_of_nonneg_right (two_zpow_nonneg m)) (two_zpow_nonneg (-24)))
  refine ⟨dr rfl, one32_val.symm ▸ zero_le_one, one32_val.symm ▸ le_rfl, ?_, ?_, ?_⟩
  · rw [one32_val, Rat.cast_one]; exact herr_T
  · rw [one32_val, Rat.cast_one]; exact hulp_le
  · rw [one32_val, Rat.cast_one]
    exact rle herr_T (rmul_l hulp_le (radd_nn half_nn_r (two_zpow_nonneg m)))

private theorem narrow_unit_rel_to_ulp (qWord : Binary64) (T : ℝ) (k m : Int)
    (hqFin : qWord.Finite) (hqLo : 0 ≤ (numerical64 qWord : ℝ))
    (hqHi : (numerical64 qWord : ℝ) ≤ 1)
    (hTPos : 0 < T) (hrel : |(numerical64 qWord : ℝ) - T| ≤ (2 : ℝ) ^ k * T)
    (hkm : k + 24 ≤ m) (hm : m ≤ -3) :
    (Conversion.narrow qWord).Finite ∧
      0 ≤ numerical32 (Conversion.narrow qWord) ∧
      numerical32 (Conversion.narrow qWord) ≤ 1 ∧
      |(numerical32 (Conversion.narrow qWord) : ℝ) - T| ≤
        (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 T ∧
      ulp Format.binary32 T ≤ ulp Format.binary32 (numerical32 (Conversion.narrow qWord) : ℝ) ∧
      |(numerical32 (Conversion.narrow qWord) : ℝ) - T| ≤
        (1 / 2 + (2 : ℝ) ^ m) *
          ulp Format.binary32 (numerical32 (Conversion.narrow qWord) : ℝ) := by
  have hnarrow := narrow_unit_bounds qWord hqFin hqLo hqHi
  have hround := narrow_roundNearestEven qWord hqFin hnarrow.1
  have hmul := rmul_l (abs_of_pos hTPos ▸ abs_le_two_pow_24_mul_ulp32 T) (two_zpow_nonneg k)
  rw [← mul_assoc, two_zpow_mul_npow rfl] at hmul
  have hulp_pert : |(numerical64 qWord : ℝ) - T| ≤ (2 : ℝ) ^ m * ulp Format.binary32 T :=
    rle hrel (rle hmul (rmul_r (two_zpow_le hkm) (ulp_pos _ _).le))
  have hm_lt : (2 : ℝ) ^ m < 1 / 4 := by
    have hq : (2 : ℝ) ^ (-2 : Int) = 1 / 4 := paR1.2.2.2.2.1.1
    exact hq ▸ two_zpow_lt (Int.lt_of_le_of_lt hm (dr rfl))
  have hpert := roundNearestEven_perturbed_ulp Format.binary32 (numerical64 qWord : ℝ) T
    ((2 : ℝ) ^ m) (two_zpow_nonneg m) hm_lt hulp_pert
  exact ⟨hnarrow.1, hnarrow.2.1, hnarrow.2.2, hround ▸ hpert.1, hround ▸ hpert.2.1,
    hround ▸ hpert.2.2⟩

private theorem add_const64_rel_err (cWord eWord : Binary64) (c : ℝ)
    (hcFin : cWord.Finite) (heFin : eWord.Finite)
    (hcVal : (numerical64 cWord : ℝ) = c)
    (hcRound : roundNearestEven Format.binary64 c = c)
    (hcLo : 1 ≤ c) (hePos : 0 < (numerical64 eWord : ℝ))
    (hceHi : c + (numerical64 eWord : ℝ) ≤ 7 / 2) :
    (cWord.add eWord).Finite ∧
      c ≤ (numerical64 (cWord.add eWord) : ℝ) ∧
      (numerical64 (cWord.add eWord) : ℝ) ≤ 4 ∧
      |(numerical64 (cWord.add eWord) : ℝ) - (c + (numerical64 eWord : ℝ))| ≤
        (2 : ℝ) ^ (-53 : Int) * (c + (numerical64 eWord : ℝ)) := by
  let e : ℝ := (numerical64 eWord : ℝ)
  have hcePos : 0 < c + e := radd_pos (rlt_le r01_lt hcLo) hePos
  have hdenFin : (cWord.add eWord).Finite :=
    (binary64_add_finite_error cWord eWord hcFin heFin
      (rat_abs_le_65536 (by rw [Rat.cast_add, hcVal])
        ((abs_of_pos hcePos).symm ▸ rle hceHi (paR1.2.2.2.2.1.2)))).1
  have hdenRound := binary64_add_roundNearestEven cWord eWord hcFin heFin hdenFin
  rw [hcVal] at hdenRound
  have hdenErr : |(numerical64 (cWord.add eWord) : ℝ) - (c + e)| ≤
      (2 : ℝ) ^ (-53 : Int) * (c + e) := by
    rw [hdenRound]
    have hrel := roundAt64_rel (c + e) ((abs_of_pos hcePos).symm ▸
      rle (two_zpow_le_one (dr rfl)) (rle hcLo (le_add_of_nonneg_right hePos.le)))
    rwa [abs_of_pos hcePos] at hrel
  have hdenLo : c ≤ (numerical64 (cWord.add eWord) : ℝ) := by
    rw [hdenRound]
    have h := roundNearestEven_mono Format.binary64 (le_add_of_nonneg_right hePos.le : c ≤ c + e)
    rwa [hcRound] at h
  have hdenHi : (numerical64 (cWord.add eWord) : ℝ) ≤ 4 :=
    rle (le_mul_of_rel_err hdenErr) (rle (rmul (paR1.2.2.2.2.2.1)
      hceHi hcePos.le (paR1.2.2.2.2.2.2.1)) (paR1.2.2.2.2.2.2.2))
  exact ⟨hdenFin, hdenLo, hdenHi, hdenErr⟩

private theorem div_denom_rel_err {a D d : ℝ} (ha : 0 < a) (hD : 0 < D) (hd : 0 < d)
    (hdenErr : |d - D| ≤ (2 : ℝ) ^ (-53 : Int) * D) :
    |a / d - a / D| ≤ (2 : ℝ) ^ (-52 : Int) * (a / D) := by
  have hdiff : a / d - a / D = a * (D - d) / (d * D) := by
    rw [div_sub_div a a hd.ne' hD.ne', mul_sub, mul_comm d a]
  have hd_ge : (1 / 2 : ℝ) * D ≤ d :=
    rle (rmul_r (two_zpow_sub_ge_half (dr rfl : (-53 : Int) ≤ -1)) hD.le)
      (mul_le_of_rel_err hdenErr)
  rw [hdiff, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (rmul_pos hd hD), abs_sub_comm]
  have h1 := rdiv_r (rmul_l hdenErr ha.le) (rmul_pos hd hD).le
  have h2 : a * ((2 : ℝ) ^ (-53 : Int) * D) / (d * D) = (2 : ℝ) ^ (-53 : Int) * (a / d) := by
    rw [mul_left_comm a, ← mul_assoc ((2 : ℝ) ^ (-53 : Int)), mul_div_mul_right _ _ hD.ne',
      mul_div_assoc]
  have h3 : a / d ≤ 2 * (a / D) := by
    have heq : a / ((1 / 2 : ℝ) * D) = 2 * (a / D) := by
      rw [← mul_div_assoc, div_eq_div_iff (rmul_pos half_pos_r hD).ne' hD.ne',
        mul_assoc (2 : ℝ) a, mul_left_comm a (1 / 2 : ℝ), ← mul_assoc (2 : ℝ),
        mul_one_div_cancel r2_ne, one_mul]
    exact heq ▸ rdiv_l ha.le (rmul_pos half_pos_r hD) hd_ge
  have h4 := rmul_l h3 (two_zpow_nonneg (-53))
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-53 : Int)) 2,
    two_mul_zpow (a := -53) (b := -52) rfl] at h4
  exact rle (h2 ▸ h1) h4

private theorem compose_three_rel_err {q x₂ x₁ T δ₃ δ₂ δ₁ δ : ℝ}
    (hT : 0 < T) (hδ₃ : 0 ≤ δ₃) (hδ₂ : 0 ≤ δ₂)
    (hq : |q - x₂| ≤ δ₃ * x₂) (h₂ : |x₂ - x₁| ≤ δ₂ * x₁) (h₁ : |x₁ - T| ≤ δ₁ * T)
    (hcoeff : δ₃ * ((1 + δ₂) * (1 + δ₁)) + δ₂ * (1 + δ₁) + δ₁ ≤ δ) :
    |q - T| ≤ δ * T := by
  have hx₁_ub := le_mul_of_rel_err h₁
  have hx₂_ub := rle (le_mul_of_rel_err h₂) (rmul_l hx₁_ub (radd_nn r01_le hδ₂))
  have hq_T : |q - x₂| ≤ (δ₃ * ((1 + δ₂) * (1 + δ₁))) * T := by
    rw [mul_assoc, mul_assoc]; exact rle hq (rmul_l hx₂_ub hδ₃)
  have h2_T : |x₂ - x₁| ≤ (δ₂ * (1 + δ₁)) * T := by
    rw [mul_assoc]; exact rle h₂ (rmul_l hx₁_ub hδ₂)
  have hsum := abs_sub_le_three hq_T h2_T h₁
  rw [← add_mul, ← add_mul] at hsum
  exact rle hsum (rmul_r hcoeff hT.le)

private theorem compose_rel_pow2 {q x₂ x₁ T : ℝ} {k : Int} (hk0 : 0 ≤ k) (hk : k ≤ 50)
    (hT : 0 < T) (hq : |q - x₂| ≤ (2 : ℝ) ^ (-53 : Int) * x₂)
    (h₂ : |x₂ - x₁| ≤ (2 : ℝ) ^ (-52 : Int) * x₁) (h₁ : |x₁ - T| ≤ (2 : ℝ) ^ (-k) * T) :
    |q - T| ≤ (2 : ℝ) ^ (-k + 1) * T := by
  apply compose_three_rel_err hT (two_zpow_nonneg _) (two_zpow_nonneg _) hq h₂ h₁
  have h1b : (1 : ℝ) + (2 : ℝ) ^ (-k) ≤ 2 := by
    have h := radd_l 1 (two_zpow_le_one (Int.neg_nonpos_of_nonneg hk0))
    rwa [one_add_one_eq_two] at h
  have hprod : (1 + (2 : ℝ) ^ (-52 : Int)) * (1 + (2 : ℝ) ^ (-k)) ≤ 4 :=
    two_sq_r ▸ sq (2 : ℝ) ▸ rmul (paR2.1.1.1.1.1.1) h1b
      (radd_nn r01_le (two_zpow_nonneg _)) r02_le
  have ht1 : (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) * (1 + (2 : ℝ) ^ (-k))) ≤
      (2 : ℝ) ^ (-51 : Int) := by
    have h4 : (2 : ℝ) ^ (-53 : Int) * 4 = (2 : ℝ) ^ (-51 : Int) :=
      paR2.1.1.1.1.1.2
    exact h4 ▸ rmul_l hprod (two_zpow_nonneg (-53))
  have ht2 : (2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-k)) ≤ (2 : ℝ) ^ (-51 : Int) := by
    have hm := rmul_l h1b (two_zpow_nonneg (-52))
    rwa [mul_comm _ (2 : ℝ), two_mul_zpow (a := -52) (b := -51) rfl] at hm
  have h12 := rle (two_zpow_add_self (a := -51) (b := -50) rfl ▸ radd ht1 ht2)
    (two_zpow_le (Int.neg_le_neg hk))
  rw [← two_zpow_add_self rfl]; exact radd_r h12 _

private theorem sigmoid_error_neg_branch (value : Binary32) (finite : value.Finite)
    (hx_gt104_q : -104 < numerical32 value) (hx_neg_q : numerical32 value < 0) :
    let eWord := Portable.expWide value
    let denWord := (Binary64.mk 0x3ff0000000000000).add eWord
    let res := Conversion.narrow (eWord.div denWord)
    res.Finite ∧ 0 ≤ numerical32 res ∧ numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  let x : ℝ := (numerical32 value : ℝ)
  have hsig_pos := realSigmoid_pos x
  have hexp_lt1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr (Rat.cast_lt_zero.mpr hx_neg_q)
  have hexp_lo : (2 : ℝ) ^ (-151 : Int) < Real.exp x := by
    have hx_gt : (-104 : ℝ) < x := by
      have h := (Rat.cast_lt (K := ℝ)).mpr hx_gt104_q; rwa [Rat.cast_neg, Rat.cast_ofNat] at h
    exact two_zpow_lt_exp_of_le (paR2.1.1.1.1.2.1)
      (rle (paR2.1.1.1.1.2.2) hx_gt.le)
  have he := expWide_rel_error value finite hx_gt104_q (qlt hx_neg_q
    (paQ.1.2.2.1))
  let eWord := Portable.expWide value
  let e : ℝ := (numerical64 eWord : ℝ)
  have hePos : (2 : ℝ) ^ (-152 : Int) ≤ e :=
    rle (half_mul_zpow (a := -151) (b := -152) rfl ▸
      rmul (two_zpow_sub_ge_half (dr rfl : (-41 : Int) ≤ -1)) hexp_lo.le
        (two_zpow_nonneg _) (sub_nonneg.mpr (two_zpow_le_one (dr rfl))))
      (mul_le_of_rel_err he.2)
  have he_gt0 : 0 < e := rlt_le (two_zpow_pos (-152)) hePos
  have heUb : e ≤ 1 + (2 : ℝ) ^ (-41 : Int) := by
    have hm := rmul_l hexp_lt1.le (radd_nn r01_le (two_zpow_nonneg (-41)))
    rw [mul_one] at hm; exact rle (le_mul_of_rel_err he.2) hm
  have h1e_hi : 1 + e ≤ 7 / 2 :=
    rle (radd_l 1 heUb) (paR2.1.1.1.2.1.1)
  have hden := add_const64_rel_err ⟨0x3ff0000000000000⟩ eWord 1 one64_fin he.1
    (by rw [one64_val, Rat.cast_one]) roundNearestEven64_one le_rfl he_gt0 h1e_hi
  let denWord := (Binary64.mk 0x3ff0000000000000).add eWord
  let d : ℝ := (numerical64 denWord : ℝ)
  have heLeDen : e ≤ d := by
    have h2 : (2 : ℝ) ^ (-53 : Int) * (1 + e) ≤ 1 :=
      rle (rmul (paR2.1.1.1.2.1.2) h1e_hi (radd_pos r01_lt he_gt0).le
        (paR2.1.1.1.2.2.1)) (paR2.1.1.1.2.2.2)
    exact rle (add_sub_cancel_left (1 : ℝ) e ▸ rsub_l _ h2) (sub_le_of_abs_sub hden.2.2.2)
  have hratio := unit_ratio_bounds eWord denWord e d he.1 hden.1 rfl rfl he_gt0.le heLeDen
    (rle half_le_one_r hden.2.1) hden.2.2.1 (Or.inr (rle (two_zpow_le (dr rfl)) hePos))
  have h1e_pos := radd_pos r01_lt he_gt0
  have h1E_pos := radd_pos r01_lt (Real.exp_pos x)
  have hd_pos := rlt_le r01_lt hden.2.1
  have h1 : |e / (1 + e) - realSigmoid x| ≤ (2 : ℝ) ^ (-41 : Int) * realSigmoid x := by
    rw [realSigmoid_eq_exp_div x]
    have hdiff : e / (1 + e) - Real.exp x / (1 + Real.exp x) =
        (e - Real.exp x) / ((1 + e) * (1 + Real.exp x)) := by
      rw [div_sub_div _ _ h1e_pos.ne' h1E_pos.ne', mul_add, mul_one, add_mul, one_mul,
        mul_comm e (Real.exp x), add_sub_add_right_eq_sub]
    rw [hdiff, abs_div, abs_of_pos (rmul_pos h1e_pos h1E_pos), ← mul_div_assoc]
    exact rle (rdiv_r he.2 (rmul_pos h1e_pos h1E_pos).le)
      (rdiv_l (rmul_nn (two_zpow_nonneg (-41)) (Real.exp_pos x).le) h1E_pos
        (rle_one_mul (le_add_of_nonneg_right he_gt0.le) h1E_pos.le))
  exact narrow_unit_rel_to_ulp (eWord.div denWord) (realSigmoid x) (-40) (-15)
    hratio.1 hratio.2.1 hratio.2.2.1 hsig_pos
    (compose_rel_pow2 (k := 41) (dr rfl) (dr rfl) hsig_pos hratio.2.2.2
      (div_denom_rel_err he_gt0 h1e_pos hd_pos hden.2.2.2) h1) (dr rfl) (dr rfl)

private theorem sigmoid_error_nonneg_branch (value : Binary32) (finite : value.Finite)
    (hx_nn_q : 0 ≤ numerical32 value) (hx_lt18_q : numerical32 value < 18) :
    let eWord := Portable.expWide value.negate
    let denWord := (Binary64.mk 0x3ff0000000000000).add eWord
    let res := Conversion.narrow ((Binary64.mk 0x3ff0000000000000).div denWord)
    res.Finite ∧ 0 ≤ numerical32 res ∧ numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  let x : ℝ := (numerical32 value : ℝ)
  have hsig_pos := realSigmoid_pos x
  have hx_nn : 0 ≤ x := Rat.cast_nonneg.mpr hx_nn_q
  have hnegVal := numerical32_negate value finite
  have he := expWide_rel_error value.negate (negate32_finite value finite)
    (hnegVal.symm ▸ qlt (paQ.1.2.2.2) (neg_lt_neg hx_lt18_q))
    (hnegVal.symm ▸ qle_lt (neg_nonpos.mpr hx_nn_q) (paQ.1.2.2.1))
  rw [show (numerical32 value.negate : ℝ) = -x by rw [hnegVal, Rat.cast_neg]] at he
  let eWord := Portable.expWide value.negate
  let e : ℝ := (numerical64 eWord : ℝ)
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nn)
  have hexp_pos := Real.exp_pos (-x)
  have hePos : 0 < e :=
    rlt_le (rmul_pos (rlt_le half_pos_r (two_zpow_sub_ge_half (dr rfl))) hexp_pos)
      (mul_le_of_rel_err he.2)
  have heUb : e ≤ 1 + (2 : ℝ) ^ (-41 : Int) := by
    have hm := rmul_l hexp_le1 (radd_nn r01_le (two_zpow_nonneg (-41)))
    rw [mul_one] at hm; exact rle (le_mul_of_rel_err he.2) hm
  have hden := add_const64_rel_err ⟨0x3ff0000000000000⟩ eWord 1 one64_fin he.1
    (by rw [one64_val, Rat.cast_one]) roundNearestEven64_one le_rfl hePos
    (rle (radd_l 1 heUb) (paR2.1.1.1.2.1.1))
  let denWord := (Binary64.mk 0x3ff0000000000000).add eWord
  let d : ℝ := (numerical64 denWord : ℝ)
  have hratio := unit_ratio_bounds ⟨0x3ff0000000000000⟩ denWord 1 d one64_fin hden.1
    (by rw [one64_val, Rat.cast_one]) rfl r01_le hden.2.1
    (rle half_le_one_r hden.2.1) hden.2.2.1 (Or.inr (two_zpow_le_one (dr rfl)))
  have h1e_pos := radd_pos r01_lt hePos
  have h1E_pos := radd_pos r01_lt hexp_pos
  have hd_pos := rlt_le r01_lt hden.2.1
  have h1 : |1 / (1 + e) - realSigmoid x| ≤ (2 : ℝ) ^ (-41 : Int) * realSigmoid x := by
    rw [realSigmoid_eq_div x]
    have hdiff : 1 / (1 + e) - 1 / (1 + Real.exp (-x)) =
        (Real.exp (-x) - e) / ((1 + e) * (1 + Real.exp (-x))) := by
      rw [div_sub_div _ _ h1e_pos.ne' h1E_pos.ne', one_mul, mul_one, add_sub_add_left_eq_sub]
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (rmul_pos h1e_pos h1E_pos)]
    have hcancel : (2 : ℝ) ^ (-41 : Int) * (1 + e) / ((1 + e) * (1 + Real.exp (-x))) =
        (2 : ℝ) ^ (-41 : Int) * (1 / (1 + Real.exp (-x))) := by
      rw [mul_comm (1 + e) (1 + Real.exp (-x)), mul_div_mul_right _ _ h1e_pos.ne', mul_one_div]
    exact rle (rdiv_r he.2 (rmul_pos h1e_pos h1E_pos).le)
      (hcancel ▸ rdiv_r (rmul_l (rle hexp_le1 (le_add_of_nonneg_right hePos.le))
        (two_zpow_nonneg (-41))) (rmul_pos h1e_pos h1E_pos).le)
  exact narrow_unit_rel_to_ulp ((Binary64.mk 0x3ff0000000000000).div denWord) (realSigmoid x)
    (-40) (-15) hratio.1 hratio.2.1 hratio.2.2.1 hsig_pos
    (compose_rel_pow2 (k := 41) (dr rfl) (dr rfl) hsig_pos hratio.2.2.2
      (div_denom_rel_err r01_lt h1e_pos hd_pos hden.2.2.2) h1) (dr rfl) (dr rfl)

theorem sigmoid_error (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite ∧
      0 ≤ numerical32 (Portable.sigmoid value) ∧
      numerical32 (Portable.sigmoid value) ≤ 1 ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) := by
  let x : ℝ := (numerical32 value : ℝ)
  have hsig_pos := realSigmoid_pos x
  unfold Portable.sigmoid
  rw [Binary32.finite_not_nan value finite, ite_eq_right Bool.false_ne_true]
  by_cases hhi18 : (!value.less ⟨0x41900000⟩) = true
  · rw [ite_eq_left hhi18]
    have hx_ge18 : (18 : ℝ) ≤ x := by
      have h := (Rat.cast_le (K := ℝ)).mpr
        (eighteen32_val.2 ▸ (not_less32_true_iff finite eighteen32_val.1).mp hhi18)
      rwa [Rat.cast_ofNat] at h
    have hexp_lt : Real.exp (-x) < (2 : ℝ) ^ (-25 : Int) :=
      exp_lt_two_zpow_of_le (paR2.1.1.2.1.1.1)
        (rle (neg_le_neg hx_ge18) (paR2.1.1.2.1.1.2))
    have hdiff_lt : 1 - realSigmoid x < (2 : ℝ) ^ (-25 : Int) := by
      rw [realSigmoid_eq_div]
      have hden := lt_add_of_pos_right (1 : ℝ) (Real.exp_pos (-x))
      rw [one_sub_div (rlt r01_lt hden).ne', add_sub_cancel_left]
      exact rlt (rdiv_one_lt (Real.exp_pos (-x)) hden) hexp_lt
    exact sat_one_error (realSigmoid x) (-15) hsig_pos (realSigmoid_lt_one x) hdiff_lt
  · rw [ite_eq_right hhi18]
    have hx_lt18_q : numerical32 value < 18 :=
      eighteen32_val.2 ▸ (not_less32_false_iff finite eighteen32_val.1).mp hhi18
    by_cases hlo104 : (!(Binary32.mk Acorn.Constants.expUnderflowBits).less value) = true
    · rw [ite_eq_left hlo104]
      have hx_le104 : x ≤ -104 := by
        have h := (Rat.cast_le (K := ℝ)).mpr
          (expUnderflow_val.2 ▸ (not_less32_true_iff expUnderflow_val.1 finite).mp hlo104)
        rwa [Rat.cast_neg, Rat.cast_ofNat] at h
      have hexp_lt : Real.exp x < (2 : ℝ) ^ (-150 : Int) :=
        exp_lt_two_zpow_of_le (paR2.1.1.2.1.2.1)
          (rle hx_le104 (paR2.1.1.2.1.2.2))
      have hsig_lt : realSigmoid x < (2 : ℝ) ^ (-150 : Int) := by
        rw [realSigmoid_eq_exp_div]
        exact rlt (rdiv_one_lt (Real.exp_pos x) (lt_add_of_pos_right 1 (Real.exp_pos x))) hexp_lt
      have hce_sig : cexp Format.binary32 (realSigmoid x) = -149 := by
        have hlo := abs_of_pos hsig_pos ▸ (binade_spec (realSigmoid x) hsig_pos.ne').1
        have hbin_lt : binade (realSigmoid x) < -150 :=
          (zpow_lt_zpow_iff_right₀ r12_lt).mp (rle_lt hlo hsig_lt)
        rw [cexp32_of_pos hsig_pos]
        exact max_eq_right (Int.le_trans (Int.sub_le_sub_right (Int.le_sub_one_of_lt hbin_lt) 23)
          (dr rfl))
      have hulp_sig : ulp Format.binary32 (realSigmoid x) = (2 : ℝ) ^ (-149 : Int) := by
        rw [ulp, hce_sig]
      have herr_zero : |(0 : ℝ) - realSigmoid x| ≤
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-149 : Int) := by
        rw [zero_sub, abs_neg, abs_of_pos hsig_pos, add_mul,
          half_mul_zpow (a := -149) (b := -150) rfl]
        exact (lt_add_of_lt_of_pos hsig_lt (rmul_pos (two_zpow_pos (-15)) (two_zpow_pos (-149)))).le
      refine ⟨dr rfl, zero32_val.symm ▸ le_rfl, zero32_val.symm ▸ zero_le_one, ?_, ?_, ?_⟩
      · rw [zero32_val, Rat.cast_zero, hulp_sig]; exact herr_zero
      · rw [zero32_val, Rat.cast_zero, hulp_sig, ulp32_zero]
      · rw [zero32_val, Rat.cast_zero, ulp32_zero]; exact herr_zero
    · rw [ite_eq_right hlo104]
      have hx_gt104_q : -104 < numerical32 value :=
        expUnderflow_val.2 ▸ (not_less32_false_iff expUnderflow_val.1 finite).mp hlo104
      by_cases hneg : value.less .zero = true
      · rw [ite_eq_left hneg]
        exact sigmoid_error_neg_branch value finite hx_gt104_q
          (zero32_val ▸ (less32_lt_iff finite (dr rfl)).mp hneg)
      · rw [ite_eq_right hneg]
        exact sigmoid_error_nonneg_branch value finite
          (zero32_val ▸ (less32_false_iff finite (dr rfl)).mp (Bool.eq_false_iff.mpr hneg))
          hx_lt18_q

theorem sigmoid_finite (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite :=
  (sigmoid_error value finite).1

theorem sigmoid_bounds (value : Binary32) (finite : value.Finite) :
    0 ≤ numerical32 (Portable.sigmoid value) ∧ numerical32 (Portable.sigmoid value) ≤ 1 :=
  ⟨(sigmoid_error value finite).2.1, (sigmoid_error value finite).2.2.1⟩

private theorem realSigmoid_strict_range {x : ℝ} (hxLo : -100 ≤ x) (hxHi : x ≤ 16) :
    (2 : ℝ) ^ (-146 : Int) < realSigmoid x ∧ realSigmoid x < 1 - (2 : ℝ) ^ (-24 : Int) := by
  constructor
  · have h1 : (2 : ℝ) ^ (-145 : Int) < Real.exp x :=
      two_zpow_lt_exp_of_le (paR2.1.1.2.2.1.1)
        (rle (paR2.1.1.2.2.1.2) hxLo)
    rw [realSigmoid_eq_exp_div]
    by_cases hxp : x ≤ 0
    · have hden : 1 + Real.exp x ≤ 2 :=
        (one_add_one_eq_two : (1 : ℝ) + 1 = 2) ▸ radd_l 1 (Real.exp_le_one_iff.mpr hxp)
      exact rlt_le (two_zpow_div_two (a := -145) (b := -146) rfl ▸
          div_lt_div_of_pos_right h1 r02_lt)
        (rdiv_l (Real.exp_pos x).le (radd_pos r01_lt (Real.exp_pos x)) hden)
    · have hhalf : (1 / 2 : ℝ) ≤ Real.exp x / (1 + Real.exp x) := by
        rw [le_div_iff₀ (radd_pos r01_lt (Real.exp_pos x)), one_div_mul_eq_div,
          div_le_iff₀ r02_lt, mul_two]
        exact radd_r (Real.one_le_exp (le_of_not_ge hxp)) _
      exact rlt_le (two_zpow_neg_one ▸ two_zpow_lt (dr rfl : (-146 : Int) < -1)) hhalf
  · rw [realSigmoid_eq_div, div_lt_iff₀ (radd_pos r01_lt (Real.exp_pos (-x)))]
    have hinv : (3 / 4 : ℝ) < Real.exp (-1 / 10) := by
      have hbound := Real.exp_bound (by
          rw [abs_of_pos paR2.1.1.2.2.2.1]
          exact paR2.1.1.2.2.2.2.1 :
          |(1 / 10 : ℝ)| ≤ 1)
        (dr rfl : 0 < 3)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add] at hbound
      have hup : Real.exp (1 / 10) < 4 / 3 := by
        have hle := le_add_of_abs_sub hbound
        have hf0 : Nat.factorial 0 = 1 := rfl
        have hf1 : Nat.factorial 1 = 1 := rfl
        have hf2 : Nat.factorial 2 = 2 := rfl
        have hf3 : Nat.factorial 3 = 6 := rfl
        have hs3 : ((Nat.succ 3 : ℕ) : ℝ) = 4 := rfl
        rw [abs_of_pos (paR2.1.1.2.2.2.1), pow_zero,
          pow_one, hf0, hf1, hf2, hf3,
          Nat.cast_one, div_one, div_one, hs3, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
          at hle
        exact rle_lt hle (paR2.1.1.2.2.2.2.2)
      rw [neg_div, Real.exp_neg]
      have hinv43 : (4 / 3 : ℝ)⁻¹ = 3 / 4 := paR2.1.2.1.1.1.1
      exact hinv43 ▸ inv_strictAnti₀ (Real.exp_pos _) hup
    have hlo_e : (2 : ℝ) ^ (-23 : Int) * (3 / 4) < Real.exp (-x) := by
      have harg : ((-23 : Int) : ℝ) * Real.log 2 - 1 / 10 < -x :=
        rlt_le (rlt (sub_lt_sub_right (mul_lt_mul_of_neg_left
          (rlt (paR1.2.2.2.1.2.2) log2_bounds.1)
          (paR2.1.2.1.1.1.2)) _)
          (paR2.1.2.1.1.2.1))
          (neg_le_neg hxHi)
      have hprod : (2 : ℝ) ^ (-23 : Int) * (3 / 4) <
          Real.exp (((-23 : Int) : ℝ) * Real.log 2 - 1 / 10) := by
        rw [sub_eq_add_neg, Real.exp_add, exp_zpow_log2 (-23), ← neg_div]
        exact rmul_lt_l hinv (two_zpow_pos _)
      exact rlt hprod (Real.exp_lt_exp.mpr harg)
    have hpos_m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-24 : Int) := sub_pos.mpr (two_zpow_lt_one (dr rfl))
    have hstep1 : (2 : ℝ) ^ (-24 : Int) <
        (1 - (2 : ℝ) ^ (-24 : Int)) * ((2 : ℝ) ^ (-23 : Int) * (3 / 4)) :=
      paR2.1.2.1.1.2.2
    have hstep2 : (1 : ℝ) < 1 - (2 : ℝ) ^ (-24 : Int) +
        (1 - (2 : ℝ) ^ (-24 : Int)) * ((2 : ℝ) ^ (-23 : Int) * (3 / 4)) := by
      rw [sub_add_eq_add_sub, lt_sub_iff_add_lt]; exact add_lt_add_right hstep1 1
    rw [mul_add, mul_one]
    exact rlt hstep2 (add_lt_add_right (rmul_lt_l hlo_e hpos_m) _)

theorem sigmoid_strict_bounds (value : Binary32) (finite : value.Finite)
    (lo : -100 ≤ numerical32 value) (hi : numerical32 value ≤ 16) :
    0 < numerical32 (Portable.sigmoid value) ∧ numerical32 (Portable.sigmoid value) < 1 := by
  have herr := sigmoid_error value finite
  let x : ℝ := (numerical32 value : ℝ)
  have hxLo : (-100 : ℝ) ≤ x := by
    have h := (Rat.cast_le (K := ℝ)).mpr lo; rwa [Rat.cast_neg, Rat.cast_ofNat] at h
  have hxHi : x ≤ 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hi; rwa [Rat.cast_ofNat] at h
  have ⟨hsig_gt, hsig_lt⟩ := realSigmoid_strict_range hxLo hxHi
  have hsig_pos := realSigmoid_pos x
  have hulp_le : ulp Format.binary32 (realSigmoid x) ≤ (2 : ℝ) ^ (-24 : Int) := by
    have hlo := abs_of_pos hsig_pos ▸ (binade_spec (realSigmoid x) hsig_pos.ne').1
    have hlt : binade (realSigmoid x) < 0 :=
      (zpow_lt_zpow_iff_right₀ r12_lt).mp (zpow_zero (2 : ℝ) ▸ rle_lt hlo (realSigmoid_lt_one x))
    have hce : cexp Format.binary32 (realSigmoid x) ≤ -24 := by
      rw [cexp32_of_pos hsig_pos]
      exact max_le (Int.sub_le_sub_right (Int.le_sub_one_of_lt hlt) 23) (dr rfl)
    exact two_zpow_le hce
  have hhalf_pos : (0 : ℝ) < 1 / 2 + (2 : ℝ) ^ (-15 : Int) := radd_pos half_pos_r (two_zpow_pos _)
  have hhalf_lt1 : (1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int) < 1 :=
    paR2.1.2.1.2.1.1
  constructor
  · have hulp_small : ulp Format.binary32 (realSigmoid x) ≤ realSigmoid x / 2 := by
      by_cases hsub : realSigmoid x < (2 : ℝ) ^ (-126 : Int)
      · have hlo := abs_of_pos hsig_pos ▸ (binade_spec (realSigmoid x) hsig_pos.ne').1
        have hlt : binade (realSigmoid x) < -126 :=
          (zpow_lt_zpow_iff_right₀ r12_lt).mp (rle_lt hlo hsub)
        have hce : cexp Format.binary32 (realSigmoid x) = -149 := by
          rw [cexp32_of_pos hsig_pos]
          exact max_eq_right (Int.le_trans (Int.sub_le_sub_right (Int.le_sub_one_of_lt hlt) 23)
            (dr rfl))
        rw [ulp, hce]
        exact rle (paBig1)
          (rdiv_r hsig_gt.le r02_le)
      · have hbin_ge : -126 ≤ binade (realSigmoid x) :=
          binade_zpow (-126) ▸ binade_mono (two_zpow_pos (-126)) (le_of_not_gt hsub)
        have hce : cexp Format.binary32 (realSigmoid x) = binade (realSigmoid x) - 23 := by
          rw [cexp32_of_pos hsig_pos]
          exact max_eq_left (Int.sub_le_sub_right hbin_ge 23)
        have hbin_le := abs_of_pos hsig_pos ▸ (binade_spec (realSigmoid x) hsig_pos.ne').1
        rw [ulp, hce, ← two_zpow_mul_eq (int_neg_add_sub (binade (realSigmoid x)) 23)]
        have hle := rmul (two_zpow_neg_one ▸ two_zpow_le (dr rfl : (-23 : Int) ≤ -1))
          hbin_le (two_zpow_nonneg _) half_nn_r
        rwa [one_div_mul_eq_div] at hle
    have hmul : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) <
        realSigmoid x := by
      refine rle_lt (rmul_l hulp_small hhalf_pos.le) ?_
      rw [div_eq_mul_one_div (realSigmoid x) 2, mul_comm (realSigmoid x), ← mul_assoc]
      exact rmul_one_lt (paR2.1.2.1.2.1.2) hsig_pos
    exact (Rat.cast_pos (K := ℝ)).mp (rlt_le (sub_pos.mpr hmul) (sub_le_of_abs_sub herr.2.2.2.1))
  · have h1 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) <
        (2 : ℝ) ^ (-24 : Int) :=
      rle_lt (rmul_l hulp_le hhalf_pos.le) (rmul_one_lt hhalf_lt1 (two_zpow_pos (-24)))
    have h3 := add_lt_add hsig_lt h1
    rw [sub_add_cancel] at h3
    exact (Rat.cast_lt (K := ℝ)).mp
      ((Rat.cast_one : ((1 : ℚ) : ℝ) = 1).symm ▸ rle_lt (le_add_of_abs_sub herr.2.2.2.1) h3)

theorem sigmoid_error_one_ulp (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) :=
  have h := sigmoid_error value finite
  ⟨h.1, rle h.2.2.2.2.2
    (rmul_one_le (paR2.1.2.1.2.2.1) (ulp_pos _ _).le)⟩

private def expm1HexCoeffs : List Binary64 :=
  [⟨0x3e927e4fb7789f5c⟩, ⟨0x3ec71de3a556c734⟩, ⟨0x3efa01a01a01a01a⟩,
   ⟨0x3f2a01a01a01a01a⟩, ⟨0x3f56c16c16c16c17⟩, ⟨0x3f81111111111111⟩,
   ⟨0x3fa5555555555555⟩, ⟨0x3fc5555555555555⟩, ⟨0x3fe0000000000000⟩,
   ⟨0x3ff0000000000000⟩]

private theorem expm1Series_eq (arg : Binary64) :
    Portable.expm1Series arg = Binary64.hornerFrom arg ⟨0⟩ expm1HexCoeffs := rfl

private noncomputable def expm1ExactCoeffs : List ℝ :=
  [1 / 3628800, 1 / 362880, 1 / 40320, 1 / 5040, 1 / 720, 1 / 120, 1 / 24, 1 / 6, 1 / 2, 1]

private theorem evalHorner_add (r a b : ℝ) : ∀ cs : List ℝ,
    evalHorner r (a + b) cs = a * r ^ cs.length + evalHorner r b cs
  | [] => by change a + b = a * r ^ 0 + b; rw [pow_zero, mul_one]
  | c :: cs => by
    change evalHorner r ((a + b) * r + c) cs = _
    rw [add_mul, add_assoc, evalHorner_add r (a * r) (b * r + c) cs, mul_assoc, ← pow_succ']
    rfl

private theorem evalHorner_mul_cons (r c : ℝ) (cs : List ℝ) :
    r * evalHorner r 0 (c :: cs) = r * evalHorner r 0 cs + c * r ^ (cs.length + 1) := by
  change r * evalHorner r (0 * r + c) cs = _
  rw [zero_mul, zero_add]
  have h0 := evalHorner_add r c 0 cs
  rw [add_zero] at h0
  rw [h0, mul_add, mul_left_comm, ← pow_succ', add_comm]

private theorem evalHorner_expm1_mul (r : ℝ) :
    r * evalHorner r 0 expm1ExactCoeffs =
      (∑ m ∈ Finset.range 11, r ^ m / (m.factorial : ℝ)) - 1 := by
  unfold expm1ExactCoeffs
  repeat rw [evalHorner_mul_cons]
  rw [show evalHorner r 0 [] = 0 from rfl, mul_zero, zero_add]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : Nat.factorial 0 = 1 := rfl
  have h1 : Nat.factorial 1 = 1 := rfl
  have h2 : Nat.factorial 2 = 2 := rfl
  have h3 : Nat.factorial 3 = 6 := rfl
  have h4 : Nat.factorial 4 = 24 := rfl
  have h5 : Nat.factorial 5 = 120 := rfl
  have h6 : Nat.factorial 6 = 720 := rfl
  have h7 : Nat.factorial 7 = 5040 := rfl
  have h8 : Nat.factorial 8 = 40320 := rfl
  have h9 : Nat.factorial 9 = 362880 := rfl
  have h10 : Nat.factorial 10 = 3628800 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, pow_zero, pow_one, Nat.cast_one,
    div_one, div_one, one_mul]
  simp only [one_div_mul_eq_div, Nat.cast_ofNat, add_assoc]
  rw [add_sub_cancel_left]

private theorem hex64_recip_ok (w : Binary64) (m k d : Nat) (hfin : w.Finite)
    (hval : numerical64 w = (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(k : Int)))
    (hk : 53 ≤ k) (hd : 0 < d) (hle : m ≤ 2 ^ k)
    (hlo : 2 ^ k ≤ m * d + d * 2 ^ (k - 53)) (hhi : m * d ≤ 2 ^ k + d * 2 ^ (k - 53)) :
    w.Finite ∧ |(numerical64 w : ℝ)| ≤ 1 ∧
      |(numerical64 w : ℝ) - 1 / (d : ℝ)| ≤ (2 : ℝ) ^ (-53 : Int) := by
  have hval_r : (numerical64 w : ℝ) = (m : ℝ) / (2 : ℝ) ^ k := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hval
    rwa [Rat.cast_mul, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
      Rat.cast_ofNat, one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hr
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos r02_lt k
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos := rmul_pos hd_pos h2k_pos
  refine ⟨hfin, ?_, ?_⟩
  · rw [hval_r, abs_of_nonneg (rdiv_nn (Nat.cast_nonneg _) h2k_pos.le), div_le_one h2k_pos,
      ← Nat.cast_ofNat, ← Nat.cast_pow]
    exact Nat.cast_le.mpr hle
  · rw [hval_r]
    have hdiff : (m : ℝ) / (2 : ℝ) ^ k - 1 / (d : ℝ) =
        ((m : ℝ) * (d : ℝ) - (2 : ℝ) ^ k) / ((d : ℝ) * (2 : ℝ) ^ k) := by
      rw [div_sub_div _ _ h2k_pos.ne' hd_pos.ne', mul_one, mul_comm ((2 : ℝ) ^ k) (d : ℝ)]
    have hrhs : (2 : ℝ) ^ (-53 : Int) =
        ((d : ℝ) * (2 : ℝ) ^ (k - 53)) / ((d : ℝ) * (2 : ℝ) ^ k) := by
      have hk' : (-53 : Int) + (k : Int) = ((k - 53 : Nat) : Int) := by
        rw [Int.ofNat_sub hk]; exact int_neg_add_sub (k : Int) 53
      rw [mul_div_mul_left _ _ hd_pos.ne', eq_div_iff h2k_pos.ne',
        two_zpow_mul_npow hk', zpow_natCast]
    rw [hdiff, abs_div, abs_of_pos hden_pos, hrhs]
    apply rdiv_r _ hden_pos.le
    rw [abs_le]
    have hlo_r : (2 : ℝ) ^ k ≤ (m : ℝ) * (d : ℝ) + (d : ℝ) * (2 : ℝ) ^ (k - 53) := by
      have h := Nat.cast_le (α := ℝ).mpr hlo
      rwa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        at h
    have hhi_r : (m : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ k + (d : ℝ) * (2 : ℝ) ^ (k - 53) := by
      have h := Nat.cast_le (α := ℝ).mpr hhi
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        at h
    exact ⟨neg_le.mp (by rw [neg_sub]; exact sub_le_iff_le_add'.mpr hlo_r),
      sub_le_iff_le_add'.mpr hhi_r⟩

private theorem expm1_hex_forall₂ :
    List.Forall₂
      (fun (c : Binary64) (r : ℝ) =>
        c.Finite ∧ |(numerical64 c : ℝ)| ≤ 1 ∧ |(numerical64 c : ℝ) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      expm1HexCoeffs expm1ExactCoeffs := by
  unfold expm1HexCoeffs expm1ExactCoeffs
  refine List.Forall₂.cons
    (hex64_recip_ok ⟨0x3e927e4fb7789f5c⟩ 5205430426443612 74 3628800 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3ec71de3a556c734⟩ 6506788033054516 71 362880 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3efa01a01a01a01a⟩ 7320136537186330 68 40320 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3f2a01a01a01a01a⟩ 7320136537186330 65 5040 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3f56c16c16c16c17⟩ 6405119470038039 62 720 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3f81111111111111⟩ 4803839602528529 59 120 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3fa5555555555555⟩ 6004799503160661 57 24 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3fc5555555555555⟩ 6004799503160661 55 6 (dr rfl) rfl
      (dr rfl) (dr rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons ⟨half64_fin, ?_, ?_⟩
    (List.Forall₂.cons ⟨one64_fin, ?_, ?_⟩ List.Forall₂.nil)))))))))
  · rw [half64_val, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, abs_of_pos half_pos_r]
    exact half_le_one_r
  · rw [half64_val, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_self, abs_zero]
    exact two_zpow_nonneg _
  · rw [one64_val, Rat.cast_one, abs_one]
  · rw [one64_val, Rat.cast_one, sub_self, abs_zero]; exact two_zpow_nonneg _

private theorem expm1Series_error (rWord : Binary64) (hrFin : rWord.Finite)
    (hrPos : 0 < (numerical64 rWord : ℝ)) (hrLe : (numerical64 rWord : ℝ) ≤ 1 / 4) :
    (Portable.expm1Series rWord).Finite ∧
      |(numerical64 rWord : ℝ) * (numerical64 (Portable.expm1Series rWord) : ℝ) -
        (Real.exp (numerical64 rWord : ℝ) - 1)| ≤
        (2 : ℝ) ^ (-44 : Int) * (Real.exp (numerical64 rWord : ℝ) - 1) := by
  let r : ℝ := (numerical64 rWord : ℝ)
  have hrAbs : |r| ≤ 1 / 4 := (abs_of_pos hrPos).symm ▸ hrLe
  have hhorner := hornerFrom_error rWord r expm1HexCoeffs expm1ExactCoeffs
    (1 / 4) (3 / 2) 1 0 ((2 : ℝ) ^ (-53 : Int)) (-1) 1 hrFin
    (paR2.1.2.1.2.2.2) (paR2.1.2.2.1.1.1) (two_zpow_nonneg _) hrAbs hrAbs
    (by rw [sub_self, abs_zero]) (dr rfl) (dr rfl) (dr rfl) (dr rfl)
    (paR2.1.2.2.1.1.2)
    (paR2.1.2.2.1.2.1)
    (paR2.1.2.2.1.2.2)
    expm1_hex_forall₂
  rw [← expm1Series_eq] at hhorner
  have hhorner_num : |(numerical64 (Portable.expm1Series rWord) : ℝ) -
      evalHorner r 0 expm1ExactCoeffs| ≤ (2 : ℝ) ^ (-50 : Int) :=
    rle hhorner.2.2 (paR2.1.2.2.2.1.1)
  have htrunc := Real.exp_bound (rle hrAbs (paR2.1.2.2.2.1.2)) (dr rfl : 0 < 11)
  have htrunc_r : |r * evalHorner r 0 expm1ExactCoeffs - (Real.exp r - 1)| ≤
      (2 : ℝ) ^ (-45 : Int) * r := by
    rw [abs_sub_comm, evalHorner_expm1_mul r, sub_sub_sub_cancel_right]
    refine rle htrunc ?_
    rw [abs_of_pos hrPos, pow_succ', mul_assoc, mul_comm ((2 : ℝ) ^ (-45 : Int)) r]
    have hfac : ((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-25 : Int) := by
      have h11 : Nat.factorial 11 = 39916800 := rfl
      have hs11 : Nat.succ 11 = 12 := rfl
      rw [h11, hs11]
      exact paR2.1.2.2.2.2.1
    have hprod : r ^ 10 * (((Nat.succ 11 : ℕ) : ℝ) /
        (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-45 : Int) :=
      two_zpow_mul_eq (a := -20) (b := -25) (c := -45) rfl ▸
        rmul (rle (pow_le_pow_left₀ hrPos.le hrLe 10) (paR2.1.2.2.2.2.2.1))
          hfac (rdiv_nn (Nat.cast_nonneg _) (rmul_nn (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (two_zpow_nonneg _)
    exact rmul_l hprod hrPos.le
  have hge_r : r ≤ Real.exp r - 1 := le_sub_iff_add_le.mpr (add_comm 1 r ▸ Real.add_one_le_exp r)
  have h1 : |r * (numerical64 (Portable.expm1Series rWord) : ℝ) -
      r * evalHorner r 0 expm1ExactCoeffs| ≤ (2 : ℝ) ^ (-50 : Int) * r := by
    rw [← mul_sub, abs_mul, abs_of_pos hrPos, mul_comm ((2 : ℝ) ^ (-50 : Int)) r]
    exact rmul_l hhorner_num hrPos.le
  have htri := abs_sub_le_two h1 htrunc_r
  rw [← add_mul] at htri
  exact ⟨hhorner.1, rle htri (rle (rmul_r (paR2.1.2.2.2.2.2.2) hrPos.le)
    (rmul_l hge_r (two_zpow_nonneg _)))⟩

private theorem binary32_mul_two_exact_normal (a : Binary32) (haFin : a.Finite)
    (haLo : 1 / 8 ≤ numerical32 a) (haHi : numerical32 a < 10) :
    ((Binary32.mk 0x40000000).mul a).Finite ∧
      numerical32 ((Binary32.mk 0x40000000).mul a) = 2 * numerical32 a := by
  have haPos : 0 < numerical32 a := qlt_le (paQ.2.1.1) haLo
  obtain ⟨_, _, q₀, _, hq_hi, hmant0_val, hval_eq⟩ := PortableLnError.widen_pos_decomp a haFin haPos
  let k₀ : Int := ((((Conversion.widen a).bits >>> 52 &&& 0x7ff : UInt64).toNat : Int) - 1023)
  have ha_dyad : numerical32 a = (q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) := by
    rw [hval_eq, hmant0_val, mul_assoc, two_zpow_q_mul_eq (int_neg_add_sub k₀ 23)]
  have hk_ge : -3 ≤ k₀ := by
    by_contra hlt
    have hq_lt : (q₀ : ℚ) < (2 : ℚ) ^ (24 : Nat) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_lt.mpr hq_hi
    have h1 : numerical32 a < 1 / 8 := by
      rw [ha_dyad]
      have hk27 : k₀ - 23 ≤ -27 :=
        Int.le_trans (Int.sub_le_sub_right (Int.le_sub_one_of_lt (Int.lt_of_not_ge hlt)) 23)
          (dr rfl)
      have hb := mul_le_mul_of_nonneg_left (two_zpow_q_le hk27) (pow_nonneg q02_le 24)
      rw [← zpow_ofNat (2 : ℚ) 24, two_zpow_q_mul_eq (a := 24) (b := -27) (c := -3) rfl] at hb
      exact qlt_le (mul_lt_mul_of_pos_right hq_lt (two_zpow_q_pos _))
        (qle hb (paQ.2.1.2.1))
    exact not_le.mpr h1 haLo
  have hbound : |numerical32 ⟨0x40000000⟩ * numerical32 a| ≤ (2 : ℚ) ^ (5 : Int) := by
    rw [two32_val.2, abs_of_pos (mul_pos q02_lt haPos)]
    exact qle (mul_le_mul_of_nonneg_left haHi.le q02_le)
      (paQ.2.1.2.2)
  have hloc := model_mul_dyadic_local Format.binary32
    (decoded32 ⟨0x40000000⟩) (decoded32 a)
    (canonical32 ⟨0x40000000⟩ two32_val.1).2.1 (canonical32 a haFin).2.1 5 hbound
  have hfits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hloc.1)
      6 (dr rfl)
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a)) -
        numerical32 ⟨0x40000000⟩ * numerical32 a) (numerical32 ⟨0x40000000⟩ * numerical32 a)
    rw [sub_add_cancel] at htri
    have herr : |unpackedValue (UnpackedFloat.mul Format.binary32
        (decoded32 ⟨0x40000000⟩) (decoded32 a)) -
        numerical32 ⟨0x40000000⟩ * numerical32 a| ≤ 1 := by
      have h1 : (2 : ℚ) ^ (max (5 + 1 - (Format.binary32.mantissaBits : Int))
          Format.binary32.minExponent) / 2 ≤ 1 := by
        change (2 : ℚ) ^ (max (5 + 1 - (23 + 1 : Int)) (-149)) / 2 ≤ 1
        have hmax : max (5 + 1 - (23 + 1 : Int)) (-149) = -18 := dr rfl
        rw [hmax]
        exact qle (div_le_self (two_zpow_q_pos _).le q12_le)
          (zpow_zero (2 : ℚ) ▸ two_zpow_q_le (dr rfl))
      exact qle hloc.2 h1
    exact qle (qle htri (add_le_add herr hbound)) (paQ.2.2.1)
  have hdec : decoded32 ((Binary32.mk 0x40000000).mul a) =
      UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits (0x40000000 : UInt32)).unpack
        (Float32.Model.ofBits a.bits).unpack)) = _
    rw [model_ofBits32_decoded ⟨0x40000000⟩ two32_val.1, model_ofBits32_decoded a haFin]
    exact model_unpack_pack_normalized _ _ hloc.1 hfits
  have hmulFin : ((Binary32.mk 0x40000000).mul a).Finite :=
    (model_decoded32_finite _).mp (hdec ▸ model_normalized_finite _ _ hloc.1)
  refine ⟨hmulFin, ?_⟩
  have hround := binary32_mul_roundNearestEven ⟨0x40000000⟩ a two32_val.1 haFin hmulFin
  rw [two32_val.2, ha_dyad] at hround
  have hdyad : ((2 : ℚ) : ℝ) * (((q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) : ℚ) : ℝ) =
      (((q₀ : Int) : ℝ)) * (2 : ℝ) ^ (k₀ - 22) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat, Int.cast_natCast,
      mul_left_comm, two_mul_zpow (int_one_add_sub k₀)]
  rw [hdyad, roundNearestEven_dyadic_exact Format.binary32 (q₀ : Int) (k₀ - 22)
    hq_hi (Int.le_trans (dr rfl) (Int.sub_le_sub_right hk_ge 22)), ← hdyad, ← ha_dyad] at hround
  exact (Rat.cast_inj (α := ℝ)).mp (by rw [Rat.cast_mul]; exact hround)

private theorem exp_two_x_sub_one_le {x : ℝ} (hxPos : 0 < x) (hx_lt8 : x < 1 / 8) :
    Real.exp (2 * x) - 1 ≤ 3 / 10 := by
  let t : ℝ := 2 * x
  have htPos : 0 < t := rmul_pos r02_lt hxPos
  have htLe : t ≤ 1 / 4 :=
    rle (rmul_l hx_lt8.le r02_le) (paR2.2.1.1.1.1.1)
  have h1 := Real.exp_bound (abs_of_pos htPos ▸ rle htLe (paR2.1.2.2.2.1.2)) (dr
    rfl : 0 < 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h1
  have h2 := le_add_of_abs_sub h1
  have hf0 : Nat.factorial 0 = 1 := rfl
  have hf1 : Nat.factorial 1 = 1 := rfl
  have hf2 : Nat.factorial 2 = 2 := rfl
  have hf3 : Nat.factorial 3 = 6 := rfl
  have hs3 : ((Nat.succ 3 : ℕ) : ℝ) = 4 := rfl
  rw [abs_of_pos htPos, pow_zero, pow_one, hf0, hf1, hf2, hf3,
    Nat.cast_one, div_one, div_one, hs3, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at h2
  have ha := rdiv_r (pow_le_pow_left₀ htPos.le htLe 2) r02_le
  have hb := rmul_r (pow_le_pow_left₀ htPos.le htLe 3)
    (paR2.2.1.1.1.1.2)
  exact sub_le_iff_le_add'.mpr (rle h2 (rle (radd (radd (radd_l 1 htLe) ha) hb)
    (paR2.2.1.1.1.2.1)))

private theorem tanhMagnitude_small_branch (a : Binary32) (haFin : a.Finite)
    (haPos : 0 < numerical32 a) (hx_lt8_q : numerical32 a < 1 / 8) :
    let rWord := (Conversion.widen a).mul ⟨0x4000000000000000⟩
    let uWord := rWord.mul (Portable.expm1Series rWord)
    let res := Conversion.narrow (uWord.div ((Binary64.mk 0x4000000000000000).add uWord))
    res.Finite ∧ 0 ≤ numerical32 res ∧ numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  let x : ℝ := (numerical32 a : ℝ)
  have hxPos : 0 < x := Rat.cast_pos.mpr haPos
  have hx_lt8 : x < 1 / 8 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hx_lt8_q
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  have htPos := realTanh_pos_of_pos hxPos
  obtain ⟨he_lo, _, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ :=
    PortableLnError.widen_pos_decomp a haFin haPos
  let k₀ : Int := ((((Conversion.widen a).bits >>> 52 &&& 0x7ff : UInt64).toNat : Int) - 1023)
  have hk_lo : -149 ≤ k₀ := Int.sub_le_sub_right (Int.ofNat_le.mpr he_lo) 1023
  have ha_dyad : numerical32 a = (q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) := by
    rw [hval_eq, hmant0_val, mul_assoc, two_zpow_q_mul_eq (int_neg_add_sub k₀ 23)]
  have hwideFin := Conversion.widen_finite a haFin
  have hwideVal := numerical_widen_exact a haFin
  let rWord := (Conversion.widen a).mul ⟨0x4000000000000000⟩
  have hrBound_q : |numerical64 (Conversion.widen a) *
      numerical64 (⟨0x4000000000000000⟩ : Binary64)| ≤ 65536 := by
    rw [hwideVal, two64_val, abs_of_pos (mul_pos haPos q02_lt)]
    exact qle (mul_le_mul_of_nonneg_right hx_lt8_q.le q02_le)
      (paQ.2.2.2.1)
  have hrFin : rWord.Finite :=
    (binary64_mul_finite_error (Conversion.widen a) ⟨0x4000000000000000⟩
      hwideFin two64_fin hrBound_q).1
  have hrVal : (numerical64 rWord : ℝ) = 2 * x := by
    have hround := binary64_mul_roundNearestEven (Conversion.widen a) ⟨0x4000000000000000⟩
      hwideFin two64_fin hrFin
    rw [hwideVal, two64_val, ha_dyad] at hround
    have hdyad : (((q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) : ℚ) : ℝ) * ((2 : ℚ) : ℝ) =
        (((q₀ : Int) : ℝ)) * (2 : ℝ) ^ (k₀ - 22) := by
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat, Int.cast_natCast,
        mul_assoc, mul_comm _ (2 : ℝ), two_mul_zpow (int_one_add_sub k₀)]
    rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (q₀ : Int) (k₀ - 22)
      (Nat.lt_trans hq_hi (dr rfl)) (Int.le_trans (dr rfl) (Int.sub_le_sub_right hk_lo 22)),
      ← hdyad, ← ha_dyad] at hround
    rw [hround, Rat.cast_ofNat]; exact mul_comm x 2
  have hx_ge_min : (2 : ℝ) ^ (-149 : Int) ≤ x := by
    have h1 : (2 : ℚ) ^ (-149 : Int) ≤ numerical32 a := by
      rw [ha_dyad]
      have hq1 : (2 : ℚ) ^ (23 : Nat) ≤ (q₀ : ℚ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr hq_lo
      rw [← two_zpow_q_mul_eq (a := 23) (b := -172) (c := -149) rfl, zpow_ofNat]
      exact mul_le_mul hq1 (two_zpow_q_le (Int.sub_le_sub_right hk_lo 23))
        (two_zpow_q_pos _).le (Nat.cast_nonneg _)
    have h := (Rat.cast_le (K := ℝ)).mpr h1
    rwa [Rat.cast_zpow, Rat.cast_ofNat] at h
  have h2x_pos := rmul_pos r02_lt hxPos
  have h2x_le : 2 * x ≤ 1 / 4 :=
    rle (rmul_l hx_lt8.le r02_le) (paR2.2.1.1.1.1.1)
  have hser := expm1Series_error rWord hrFin (hrVal ▸ h2x_pos) (hrVal ▸ h2x_le)
  rw [hrVal] at hser
  let sWord := Portable.expm1Series rWord
  let U : ℝ := Real.exp (2 * x) - 1
  have hU_ge : 2 * x ≤ U := le_sub_iff_add_le.mpr (add_comm 1 (2 * x) ▸ Real.add_one_le_exp (2 * x))
  have hU_pos := rlt_le h2x_pos hU_ge
  have hU_ub : U ≤ 3 / 10 := exp_two_x_sub_one_le hxPos hx_lt8
  have hprod_ge : (2 : ℝ) ^ (-150 : Int) ≤ 2 * x * (numerical64 sWord : ℝ) := by
    have hhalf : (2 : ℝ) ^ (-150 : Int) ≤ (1 / 2) * (2 * (2 : ℝ) ^ (-149 : Int)) := by
      rw [← mul_assoc, one_div_mul_cancel r2_ne, one_mul]; exact two_zpow_le (dr rfl)
    exact rle hhalf (rle (rmul (two_zpow_sub_ge_half (dr rfl : (-44 : Int) ≤ -1))
      (rle (rmul_l hx_ge_min r02_le) hU_ge) (rmul_nn r02_le (two_zpow_nonneg _))
      (sub_nonneg.mpr (two_zpow_le_one (dr rfl)))) (mul_le_of_rel_err hser.2))
  have hprod_pos := rlt_le (two_zpow_pos (-150)) hprod_ge
  have hprod_ub : 2 * x * (numerical64 sWord : ℝ) ≤ 1 / 2 :=
    rle (le_mul_of_rel_err hser.2)
      (rle (rmul (paR2.2.1.1.1.2.2) hU_ub hU_pos.le
        (paR2.2.1.1.2.1.1))
          (paR2.2.1.1.2.1.2))
  let uWord := rWord.mul sWord
  have huFin : uWord.Finite :=
    (binary64_mul_finite_error rWord sWord hrFin hser.1
      (rat_abs_le_65536 (by rw [Rat.cast_mul, hrVal])
        ((abs_of_pos hprod_pos).symm ▸ rle hprod_ub
          (paR2.2.1.1.2.2.1)))).1
  have huRound := binary64_mul_roundNearestEven rWord sWord hrFin hser.1 huFin
  rw [hrVal] at huRound
  have huMulErr : |(numerical64 uWord : ℝ) - 2 * x * (numerical64 sWord : ℝ)| ≤
      (2 : ℝ) ^ (-53 : Int) * (2 * x * (numerical64 sWord : ℝ)) := by
    rw [huRound]
    have hrel := roundAt64_rel _
      ((abs_of_pos hprod_pos).symm ▸ rle (two_zpow_le (dr rfl)) hprod_ge)
    rwa [abs_of_pos hprod_pos] at hrel
  let u : ℝ := (numerical64 uWord : ℝ)
  have huErr : |u - U| ≤ (2 : ℝ) ^ (-43 : Int) * U := by
    have hu1 : |u - 2 * x * (numerical64 sWord : ℝ)| ≤
        ((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int))) * U := by
      rw [mul_assoc ((2 : ℝ) ^ (-53 : Int))]
      exact rle huMulErr (rmul_l (le_mul_of_rel_err hser.2) (two_zpow_nonneg (-53)))
    have hsum := abs_sub_le_two hu1 hser.2
    rw [← add_mul] at hsum
    exact rle hsum (rmul_r (paR2.2.1.1.2.2.2)
      hU_pos.le)
  have huGe : (2 : ℝ) ^ (-151 : Int) ≤ u :=
    rle (half_mul_zpow (a := -150) (b := -151) rfl ▸
      rmul (two_zpow_sub_ge_half (dr rfl : (-53 : Int) ≤ -1)) hprod_ge (two_zpow_nonneg _)
        (sub_nonneg.mpr (two_zpow_le_one (dr rfl)))) (mul_le_of_rel_err huMulErr)
  have hu_gt0 := rlt_le (two_zpow_pos (-151)) huGe
  have huUb : u ≤ 1 :=
    rle (le_mul_of_rel_err huErr)
      (rle (rmul (paR2.2.1.2.1.1.1) hU_ub hU_pos.le r02_le)
        (paR2.2.1.2.1.1.2))
  have hden := add_const64_rel_err ⟨0x4000000000000000⟩ uWord 2 two64_fin huFin
    (by rw [two64_val, Rat.cast_ofNat]) roundNearestEven64_two r12_le hu_gt0
    (rle (radd_l 2 huUb) (paR2.2.1.2.1.2.1))
  let denWord := (Binary64.mk 0x4000000000000000).add uWord
  let d : ℝ := (numerical64 denWord : ℝ)
  have hratio := unit_ratio_bounds uWord denWord u d huFin hden.1 rfl rfl hu_gt0.le
    (rle huUb (rle r12_le hden.2.1)) (rle (rle half_le_one_r r12_le) hden.2.1) hden.2.2.1
    (Or.inr (rle (two_zpow_le (dr rfl)) huGe))
  have h2u_pos := radd_pos r02_lt hu_gt0
  have h2U_pos := radd_pos r02_lt hU_pos
  have hd_pos := rlt_le r02_lt hden.2.1
  have h1 : |u / (2 + u) - realTanh x| ≤ (2 : ℝ) ^ (-43 : Int) * realTanh x := by
    rw [realTanh_eq_expm1 x]
    have hdiff : u / (2 + u) - U / (2 + U) = 2 * (u - U) / ((2 + u) * (2 + U)) := by
      rw [div_sub_div _ _ h2u_pos.ne' h2U_pos.ne', mul_add, add_mul, mul_comm u U,
        add_sub_add_right_eq_sub, mul_comm u 2, ← mul_sub]
    rw [hdiff, abs_div, abs_mul, abs_of_pos r02_lt, abs_of_pos (rmul_pos h2u_pos h2U_pos)]
    have hb := rdiv_l (rmul_nn r02_le (rmul_nn (two_zpow_nonneg (-43)) hU_pos.le))
      (rmul_pos r02_lt h2U_pos) (rmul_r (le_add_of_nonneg_right hu_gt0.le) h2U_pos.le)
    rw [mul_div_mul_left _ _ r2_ne] at hb
    rw [← mul_div_assoc]
    exact rle (rdiv_r (rmul_l huErr r02_le) (rmul_pos h2u_pos h2U_pos).le) hb
  exact narrow_unit_rel_to_ulp (uWord.div denWord) (realTanh x) (-42) (-14)
    hratio.1 hratio.2.1 hratio.2.2.1 htPos
    (compose_rel_pow2 (k := 43) (dr rfl) (dr rfl) htPos hratio.2.2.2
      (div_denom_rel_err hu_gt0 h2u_pos hd_pos hden.2.2.2) h1) (dr rfl) (dr rfl)

private theorem tanhMagnitude_medium_branch (a : Binary32) (haFin : a.Finite)
    (hx_ge8_q : 1 / 8 ≤ numerical32 a) (hx_lt10_q : numerical32 a < 10) :
    let eWord := Portable.expWide ((Binary32.mk 0x40000000).mul a).negate
    let res := Conversion.narrow
      (((Binary64.mk 0x3ff0000000000000).sub eWord).div
        ((Binary64.mk 0x3ff0000000000000).add eWord))
    res.Finite ∧ 0 ≤ numerical32 res ∧ numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  let x : ℝ := (numerical32 a : ℝ)
  have hx_ge8 : (1 / 8 : ℝ) ≤ x := by
    have h := (Rat.cast_le (K := ℝ)).mpr hx_ge8_q
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  have htPos := realTanh_pos_of_pos (rlt_le (paR2.2.1.2.1.2.2) hx_ge8)
  have h2x := binary32_mul_two_exact_normal a haFin hx_ge8_q hx_lt10_q
  let twoX := (Binary32.mk 0x40000000).mul a
  have hnegVal : numerical32 twoX.negate = -(2 * numerical32 a) := by
    rw [numerical32_negate twoX h2x.1, h2x.2]
  have he := expWide_rel_error twoX.negate (negate32_finite twoX h2x.1)
    (hnegVal.symm ▸ qlt (paQ.2.2.2.2)
      (neg_lt_neg (mul_lt_mul_of_pos_left hx_lt10_q q02_lt)))
    (hnegVal.symm ▸ qlt (neg_lt_zero.mpr (mul_pos q02_lt
      (qlt_le (paQ.2.1.1) hx_ge8_q)))
      (paQ.1.2.2.1))
  rw [show (numerical32 twoX.negate : ℝ) = -(2 * x) by
    rw [hnegVal, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]] at he
  let eWord := Portable.expWide twoX.negate
  let e : ℝ := (numerical64 eWord : ℝ)
  let E : ℝ := Real.exp (-(2 * x))
  have hE_pos := Real.exp_pos (-(2 * x))
  have hE_le : E ≤ 78 / 100 := by
    have h2x_ge : (1 / 4 : ℝ) ≤ 2 * x :=
      rle (paR2.2.1.2.2.1.1) (rmul_l hx_ge8 r02_le)
    have h2 : (493 / 384 : ℝ) ≤ Real.exp (1 / 4) := by
      have hs := Real.sum_le_exp_of_nonneg (paR2.2.1.2.2.1.2) 4
      have hf0 : Nat.factorial 0 = 1 := rfl
      have hf1 : Nat.factorial 1 = 1 := rfl
      have hf2 : Nat.factorial 2 = 2 := rfl
      have hf3 : Nat.factorial 3 = 6 := rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        hf0, hf1, hf2, hf3, Nat.cast_one, div_one, div_one, Nat.cast_ofNat, Nat.cast_ofNat] at hs
      exact rle (paR2.2.1.2.2.2.1) hs
    exact rle (Real.exp_le_exp.mpr (neg_le_neg h2x_ge)) (Real.exp_neg (1 / 4) ▸
      rle (inv_anti₀ (paR2.2.1.2.2.2.2.1) h2) (paR2.2.1.2.2.2.2.2))
  have hePos : 0 < e :=
    rlt_le (rmul_pos (rlt_le half_pos_r (two_zpow_sub_ge_half (dr rfl))) hE_pos)
      (mul_le_of_rel_err he.2)
  have heLe : e ≤ 79 / 100 :=
    rle (le_mul_of_rel_err he.2)
      (rle (rmul (paR2.2.2.1.1.1.1) hE_le hE_pos.le
        (paR2.2.2.1.1.1.2)) (paR2.2.2.1.1.2.1))
  have h1me_lo : (21 / 100 : ℝ) ≤ 1 - e :=
    rle (paR2.2.2.1.1.2.2) (rsub_l 1 heLe)
  have h1me_pos : 0 < 1 - e := rlt_le (paR2.2.2.1.2.1.1) h1me_lo
  let numWord := (Binary64.mk 0x3ff0000000000000).sub eWord
  let denWord := (Binary64.mk 0x3ff0000000000000).add eWord
  have hnumFin : numWord.Finite :=
    (binary64_sub_finite_error ⟨0x3ff0000000000000⟩ eWord one64_fin he.1
      (rat_abs_le_65536 (by rw [Rat.cast_sub, one64_val, Rat.cast_one])
        ((abs_of_pos h1me_pos).symm ▸ rle (sub_le_self 1 hePos.le)
          (paR1.2.2.2.1.1.1)))).1
  have hnumRound := binary64_sub_roundNearestEven ⟨0x3ff0000000000000⟩ eWord one64_fin he.1 hnumFin
  rw [one64_val, Rat.cast_one] at hnumRound
  have hnumErr : |(numerical64 numWord : ℝ) - (1 - e)| ≤ (2 : ℝ) ^ (-53 : Int) * (1 - e) := by
    change |(numerical64 ((Binary64.mk 0x3ff0000000000000).sub eWord) : ℝ) - _| ≤ _
    rw [hnumRound]
    have hrel := roundAt64_rel (1 - e) ((abs_of_pos h1me_pos).symm ▸
      rle (rle (two_zpow_le (dr rfl : (-1022 : Int) ≤ -3)) (paR2.2.2.1.2.1.2))
        h1me_lo)
    rwa [abs_of_pos h1me_pos] at hrel
  have hden := add_const64_rel_err ⟨0x3ff0000000000000⟩ eWord 1 one64_fin he.1
    (by rw [one64_val, Rat.cast_one]) roundNearestEven64_one le_rfl hePos
    (rle (radd_l 1 heLe) (paR2.2.2.1.2.2.1))
  let n : ℝ := (numerical64 numWord : ℝ)
  let d : ℝ := (numerical64 denWord : ℝ)
  have hnLo : (1 / 5 : ℝ) ≤ n :=
    rle (rle (paR2.2.2.1.2.2.2.1)
      (rmul_l h1me_lo (paR2.2.2.1.2.2.2.2))) (mul_le_of_rel_err hnumErr)
  have hnLe1 : n ≤ 1 := by
    rw [show n = roundNearestEven Format.binary64 (1 - e) from hnumRound]
    have h := roundNearestEven_mono Format.binary64 (sub_le_self 1 hePos.le)
    rwa [roundNearestEven64_one] at h
  have hratio := unit_ratio_bounds numWord denWord n d hnumFin hden.1 rfl rfl
    (rle (paR2.2.2.2.1.1.1) hnLo) (rle hnLe1 hden.2.1)
    (rle half_le_one_r hden.2.1) hden.2.2.1
    (Or.inr (rle (paBig2) hnLo))
  have h1e_pos := radd_pos r01_lt hePos
  have h1E_pos := radd_pos r01_lt hE_pos
  have hd_pos := rlt_le r01_lt hden.2.1
  have h1 : |(1 - e) / (1 + e) - realTanh x| ≤
      (71 / 10) * (2 : ℝ) ^ (-41 : Int) * realTanh x := by
    rw [realTanh_eq_neg_exp x]
    have hdiff : (1 - e) / (1 + e) - (1 - E) / (1 + E) =
        2 * (E - e) / ((1 + e) * (1 + E)) := by
      have hn1 : (1 - e) * (1 + E) = 1 + E - e - e * E := by
        rw [sub_mul, one_mul, mul_add, mul_one, sub_add_eq_sub_sub]
      have hn2 : (1 + e) * (1 - E) = 1 - E + e - e * E := by
        rw [add_mul, one_mul, mul_sub, mul_one, add_sub_assoc]
      rw [div_sub_div _ _ h1e_pos.ne' h1E_pos.ne', hn1, hn2, sub_sub_sub_cancel_right,
        sub_add_eq_sub_sub, sub_right_comm (1 + E) e (1 - E), ← sub_add, add_sub_cancel_left,
        ← two_mul, sub_sub, ← two_mul, ← mul_sub]
    rw [hdiff, abs_div, abs_mul, abs_of_pos r02_lt, abs_sub_comm,
      abs_of_pos (rmul_pos h1e_pos h1E_pos)]
    have hfactor : 2 * E / (1 + e) ≤ (71 / 10) * (1 - E) := by
      have ha : 2 * E / (1 + e) ≤ 2 * E :=
        rdiv_one_le (rmul_nn r02_le hE_pos.le) (le_add_of_nonneg_right hePos.le)
      have hb : 2 * E ≤ (71 / 10) * (1 - E) := by
        have h91eq : (2 : ℝ) + 71 / 10 = 91 / 10 := paR2.2.2.2.1.1.2
        rw [mul_sub, mul_one, le_sub_iff_add_le, ← add_mul, h91eq]
        exact rle (rmul_l hE_le (paR2.2.2.2.1.2.1))
          (paR2.2.2.2.1.2.2)
      exact rle ha hb
    have hrew : 2 * ((2 : ℝ) ^ (-41 : Int) * E) / ((1 + e) * (1 + E)) =
        (2 : ℝ) ^ (-41 : Int) * (2 * E / (1 + e)) / (1 + E) := by
      rw [mul_left_comm (2 : ℝ), ← div_div, mul_div_assoc]
    have hrew2 : (2 : ℝ) ^ (-41 : Int) * ((71 / 10 : ℝ) * (1 - E)) / (1 + E) =
        (71 / 10 : ℝ) * (2 : ℝ) ^ (-41 : Int) * ((1 - E) / (1 + E)) := by
      rw [mul_left_comm ((2 : ℝ) ^ (-41 : Int)), ← mul_assoc (71 / 10 : ℝ), mul_div_assoc]
    exact rle (hrew ▸ rdiv_r (rmul_l he.2 r02_le) (rmul_pos h1e_pos h1E_pos).le)
      (hrew2 ▸ rdiv_r (rmul_l hfactor (two_zpow_nonneg (-41))) h1E_pos.le)
  have h2 : |n / d - (1 - e) / (1 + e)| ≤ (2 : ℝ) ^ (-51 : Int) * ((1 - e) / (1 + e)) := by
    have hd_ge := rle (rmul_r (two_zpow_sub_ge_half (dr rfl : (-53 : Int) ≤ -1)) h1e_pos.le)
      (mul_le_of_rel_err hden.2.2.2)
    have ha_part : |n / d - (1 - e) / d| ≤ (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
      rw [← sub_div, abs_div, abs_of_pos hd_pos]
      have heq : (2 : ℝ) ^ (-53 : Int) * (1 - e) / ((1 / 2 : ℝ) * (1 + e)) =
          (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
        rw [← zpow_mul_half (a := -52) (b := -53) rfl, mul_right_comm,
          mul_comm (1 / 2 : ℝ) (1 + e), mul_div_mul_right _ _ half_pos_r.ne', mul_div_assoc]
      exact rle (rdiv_r hnumErr hd_pos.le)
        (heq ▸ rdiv_l (rmul_nn (two_zpow_nonneg (-53)) h1me_pos.le)
          (rmul_pos half_pos_r h1e_pos) hd_ge)
    have hsum := abs_sub_le_two ha_part (div_denom_rel_err h1me_pos h1e_pos hd_pos hden.2.2.2)
    rwa [← add_mul, two_zpow_add_self (a := -52) (b := -51) rfl] at hsum
  have hrel_q : |(numerical64 (numWord.div denWord) : ℝ) - realTanh x| ≤
      (2 : ℝ) ^ (-38 : Int) * realTanh x :=
    compose_three_rel_err htPos (two_zpow_nonneg _) (two_zpow_nonneg _) hratio.2.2.2 h2 h1
      (paR2.2.2.2.2.1.1)
  exact narrow_unit_rel_to_ulp (numWord.div denWord) (realTanh x) (-38) (-14)
    hratio.1 hratio.2.1 hratio.2.2.1 htPos hrel_q (dr rfl) (dr rfl)

private theorem tanhMagnitude_error (a : Binary32) (haFin : a.Finite)
    (haPos : 0 < numerical32 a) :
    (Portable.tanhMagnitude a).Finite ∧
      0 ≤ numerical32 (Portable.tanhMagnitude a) ∧
      numerical32 (Portable.tanhMagnitude a) ≤ 1 ∧
      |(numerical32 (Portable.tanhMagnitude a) : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.tanhMagnitude a) : ℝ) ∧
      |(numerical32 (Portable.tanhMagnitude a) : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.tanhMagnitude a) : ℝ) := by
  let x : ℝ := (numerical32 a : ℝ)
  have htPos := realTanh_pos_of_pos (Rat.cast_pos.mpr haPos)
  unfold Portable.tanhMagnitude
  by_cases hge10 : (!a.less ⟨0x41200000⟩) = true
  · rw [ite_eq_left hge10]
    have hx_ge10 : (10 : ℝ) ≤ x := by
      have h := (Rat.cast_le (K := ℝ)).mpr
        (ten32_val.2 ▸ (not_less32_true_iff haFin ten32_val.1).mp hge10)
      rwa [Rat.cast_ofNat] at h
    have hexp_lt : Real.exp (-(2 * x)) < (2 : ℝ) ^ (-28 : Int) :=
      exp_lt_two_zpow_of_le (paR2.2.2.2.2.1.2)
        (rle (neg_le_neg (rle (paR2.2.2.2.2.2.1)
          (rmul_l hx_ge10 r02_le)))
          (paR2.2.2.2.2.2.2.1))
    have hdiff_lt : 1 - realTanh x < (2 : ℝ) ^ (-25 : Int) := by
      rw [realTanh_eq_neg_exp]
      have hden := lt_add_of_pos_right (1 : ℝ) (Real.exp_pos (-(2 * x)))
      rw [one_sub_div (rlt r01_lt hden).ne', sub_sub_eq_add_sub, add_assoc (1 : ℝ),
        add_sub_cancel_left, ← two_mul]
      have ha := rdiv_one_lt (rmul_pos r02_lt (Real.exp_pos (-(2 * x)))) hden
      exact rlt_le (rlt ha (two_mul_zpow (a := -28) (b := -27) rfl ▸
        rmul_lt_l hexp_lt r02_lt)) (two_zpow_le (dr rfl))
    exact sat_one_error (realTanh x) (-14) htPos (realTanh_bounds x).2 hdiff_lt
  · rw [ite_eq_right hge10]
    have hx_lt10_q : numerical32 a < 10 :=
      ten32_val.2 ▸ (not_less32_false_iff haFin ten32_val.1).mp hge10
    by_cases hlt8 : a.less ⟨0x3e000000⟩ = true
    · rw [ite_eq_left hlt8]
      exact tanhMagnitude_small_branch a haFin haPos
        (eighth32_val.2 ▸ (less32_lt_iff haFin eighth32_val.1).mp hlt8)
    · rw [ite_eq_right hlt8]
      exact tanhMagnitude_medium_branch a haFin
        (eighth32_val.2 ▸ (less32_false_iff haFin eighth32_val.1).mp (Bool.eq_false_iff.mpr hlt8))
        hx_lt10_q

theorem tanh_zero : Portable.tanh .zero = .zero := dr rfl

theorem tanh_error (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite ∧
      -1 ≤ numerical32 (Portable.tanh value) ∧
      numerical32 (Portable.tanh value) ≤ 1 ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) := by
  unfold Portable.tanh
  rw [Binary32.finite_not_nan value finite, ite_eq_right Bool.false_ne_true]
  by_cases hmag0 : value.magnitudeEq 0 = true
  · rw [ite_eq_left hmag0]
    have hmag_eq : value.magnitude = 0 := by
      rw [Binary32.magnitudeEq_exact] at hmag0; exact beq_iff_eq.mp hmag0
    have hval0 : numerical32 value = 0 := by
      rw [numerical32_fieldUnits value finite, hmag_eq, fieldUnits_zero, Nat.cast_zero,
        mul_zero, zero_mul]
    have hnn := rmul_nn (radd_nn half_nn_r (two_zpow_nonneg (-14)))
      (ulp_pos Format.binary32 (0 : ℝ)).le
    refine ⟨dr rfl, zero32_val.symm ▸ neg_nonpos.mpr zero_le_one, zero32_val.symm ▸ zero_le_one,
      ?_, ?_, ?_⟩
    · rw [zero32_val, hval0, Rat.cast_zero, realTanh_zero, sub_self, abs_zero]; exact hnn
    · rw [zero32_val, hval0, Rat.cast_zero, realTanh_zero]
    · rw [zero32_val, hval0, Rat.cast_zero, realTanh_zero, sub_self, abs_zero]; exact hnn
  · rw [ite_eq_right hmag0]
    have hmag_ne : value.magnitude ≠ 0 := fun h =>
      hmag0 (by rw [Binary32.magnitudeEq_exact, h]; rfl)
    let a : Binary32 := ⟨value.bits &&& 0x7fffffff⟩
    have haFin := absWord32_finite value finite
    have haVal := numerical32_absWord value finite
    have hsign := negative_iff_neg_of_nonzero value finite hmag_ne
    have haPos : 0 < numerical32 a := by
      rw [haVal]; cases hn : value.negative
      · exact (abs_of_pos (hsign.2 hn)).symm ▸ hsign.2 hn
      · exact (abs_of_neg (hsign.1 hn)).symm ▸ neg_pos.mpr (hsign.1 hn)
    have hmag_err := tanhMagnitude_error a haFin haPos
    cases hn : value.negative
    · rw [ite_eq_right Bool.false_ne_true]
      have ha_eq : numerical32 a = numerical32 value := haVal.trans (abs_of_pos (hsign.2 hn))
      rw [ha_eq] at hmag_err
      exact ⟨hmag_err.1, qle (neg_nonpos.mpr zero_le_one) hmag_err.2.1, hmag_err.2.2⟩
    · rw [ite_eq_left rfl]
      let res := Portable.tanhMagnitude a
      have ha_eq_r : (numerical32 a : ℝ) = -(numerical32 value : ℝ) := by
        rw [haVal.trans (abs_of_neg (hsign.1 hn)), Rat.cast_neg]
      have hresNegVal := numerical32_negate res hmag_err.1
      have hresNegVal_r : (numerical32 res.negate : ℝ) = -(numerical32 res : ℝ) := by
        rw [hresNegVal, Rat.cast_neg]
      rw [ha_eq_r, realTanh_odd] at hmag_err
      have hsub : |-(numerical32 res : ℝ) - realTanh (numerical32 value : ℝ)| =
          |(numerical32 res : ℝ) - -realTanh (numerical32 value : ℝ)| := by
        rw [sub_neg_eq_add, ← neg_add', abs_neg, add_comm]
      refine ⟨negate32_finite res hmag_err.1, hresNegVal ▸ neg_le_neg hmag_err.2.2.1,
        hresNegVal ▸ qle (neg_nonpos.mpr hmag_err.2.1) zero_le_one, ?_, ?_, ?_⟩
      · rw [hresNegVal_r, hsub]; exact ulp_neg Format.binary32 _ ▸ hmag_err.2.2.2.1
      · rw [hresNegVal_r, ulp_neg]; exact ulp_neg Format.binary32 _ ▸ hmag_err.2.2.2.2.1
      · rw [hresNegVal_r, ulp_neg, hsub]; exact hmag_err.2.2.2.2.2

theorem tanh_finite (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite :=
  (tanh_error value finite).1

theorem tanh_bounds (value : Binary32) (finite : value.Finite) :
    -1 ≤ numerical32 (Portable.tanh value) ∧ numerical32 (Portable.tanh value) ≤ 1 :=
  ⟨(tanh_error value finite).2.1, (tanh_error value finite).2.2.1⟩

theorem tanh_odd (value : Binary32) (finite : value.Finite) :
    numerical32 (Portable.tanh value.negate) = -numerical32 (Portable.tanh value) := by
  have hnegFin := negate32_finite value finite
  unfold Portable.tanh
  rw [Binary32.finite_not_nan value finite, Binary32.finite_not_nan value.negate hnegFin,
    ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  have hmeq_same : value.negate.magnitudeEq 0 = value.magnitudeEq 0 := by
    rw [Binary32.magnitudeEq_exact, Binary32.magnitudeEq_exact, negate32_magnitude]
  rw [hmeq_same]
  by_cases hmag0 : value.magnitudeEq 0 = true
  · rw [ite_eq_left hmag0, ite_eq_left hmag0, zero32_val, neg_zero]
  · rw [ite_eq_right hmag0, ite_eq_right hmag0,
      UInt32.toNat.inj (negate32_magnitude value)]
    have hneg_flip : value.negate.negative = !value.negative := by
      have hge_iff : ∀ n : Nat, 2 ^ 31 ≤ n ↔ 1 ≤ n / 2 ^ 31 := fun n => by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos 31), Nat.one_mul]
      apply Bool.eq_iff_iff.mpr
      rw [Binary32.negative_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        Binary32.negative_iff]
      change 2 ^ 31 ≤ (value.bits.toNat ^^^ 2 ^ 31) ↔ ¬ 2 ^ 31 ≤ value.bits.toNat
      rw [hge_iff, hge_iff, Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 31)]
      have hlt2 : value.bits.toNat / 2 ^ 31 < 2 := Nat.div_lt_of_lt_mul value.bits.toNat_lt_size
      rcases bit_lt2_cases hlt2 with h0 | h1
      · rw [h0]; exact ⟨fun _ => Nat.not_le.mpr Nat.zero_lt_one, fun _ => Nat.le_refl 1⟩
      · rw [h1]
        exact ⟨fun h => absurd h (Nat.not_le.mpr Nat.zero_lt_one),
          fun h => absurd (Nat.le_refl 1) h⟩
    have hmag_ne : value.magnitude ≠ 0 := fun h =>
      hmag0 (by rw [Binary32.magnitudeEq_exact, h]; rfl)
    let a : Binary32 := ⟨value.bits &&& 0x7fffffff⟩
    have haFin := absWord32_finite value finite
    have haVal := numerical32_absWord value finite
    have hsign := negative_iff_neg_of_nonzero value finite hmag_ne
    have haPos : 0 < numerical32 a := by
      rw [haVal]; cases hn : value.negative
      · exact (abs_of_pos (hsign.2 hn)).symm ▸ hsign.2 hn
      · exact (abs_of_neg (hsign.1 hn)).symm ▸ neg_pos.mpr (hsign.1 hn)
    have hresFin := (tanhMagnitude_error a haFin haPos).1
    rw [hneg_flip]
    cases value.negative
    · rw [Bool.not_false, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      exact numerical32_negate (Portable.tanhMagnitude a) hresFin
    · rw [Bool.not_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
      rw [numerical32_negate (Portable.tanhMagnitude a) hresFin, neg_neg]

theorem tanh_error_one_ulp (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) :=
  have h := tanh_error value finite
  ⟨h.1, rle h.2.2.2.2.2
    (rmul_one_le (paR2.2.2.2.2.2.2.2) (ulp_pos _ _).le)⟩

end AcornVerif.PortableActivationError
