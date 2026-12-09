module

public import AcornRung1Archive.CurrentFirstChoice
public import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.CurrentTraceCounts
open Acorn Acorn.Features Acorn.Handcrafted
  AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds
  AcornVerif.CurrentLearner AcornVerif.CurrentPreReward AcornVerif.CurrentFeatureConsumers
  AcornVerif.CurrentControl AcornVerif.CurrentCreditHorizon AcornVerif.CurrentFirstChoice
open SwiftTd (ActiveSet)

section Words

private theorem qle {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem qlt_le {a b c : ℚ} (h1 : a < b) (h2 : b ≤ c) : a < c := lt_of_lt_of_le h1 h2
private theorem qle_lt {a b c : ℚ} (h1 : a ≤ b) (h2 : b < c) : a < c := lt_of_le_of_lt h1 h2
private theorem qadd {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  add_le_add h1 h2
private theorem qmul_l {a b c : ℚ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private theorem qmul_r {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc

private theorem zero_fin_tc : Binary32.zero.Finite := by decide
private theorem tie_fin_tc : tieWindow.Finite := by decide
private theorem prune_fin_tc : pruneWord.Finite := by decide
private theorem zero_isZero_tc : Binary32.zero.isZero = true := by decide
private theorem zero_not_isZero_false_tc : (!Binary32.zero.isZero) = false := by decide
private theorem neg3_le_33_tc : (-3 : Int) ≤ 33 := by decide
private theorem low_le_step_key (criterion : Criterion) :
    (lowChain criterion 0).key ≤ stepWord.key := by
  cases criterion <;> decide

private theorem nat_223_lt_250 {a b : Nat} (h : a ≤ b) (hb : 1 ≤ b) : 223 * a < 250 * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 223 h)
    (Nat.mul_lt_mul_of_pos_right (by decide : 223 < 250) hb)

def freshChain (criterion : Criterion) : Nat → Binary32
  | 0 => stepWord
  | age + 1 => (freshChain criterion age).mul (decayOf criterion)

theorem freshChain_facts (criterion : Criterion) (age : Nat) :
    Small (freshChain criterion age) ∧ 0 ≤ numerical32 (freshChain criterion age) ∧
      numerical32 (freshChain criterion age) ≤ numerical32 stepWord := by
  induction age with
  | zero => exact ⟨small_step, step_nonneg, le_rfl⟩
  | succ age ih =>
    have product := mul_small ih.1 (small_decay criterion)
    have lower := mul_nonneg' ih.1 (small_decay criterion) ih.2.1 (decay_nonneg criterion)
    have upper := mul_le_self ih.1 (small_decay criterion) ih.2.1 (decay_le_one criterion)
    exact ⟨small_between product.1 small_zero ih.1 (zero_value.symm ▸ lower) upper,
      lower, qle upper ih.2.2⟩

theorem low_le_fresh (criterion : Criterion) (age : Nat) :
    numerical32 (lowChain criterion age) ≤ numerical32 (freshChain criterion age) := by
  induction age with
  | zero =>
    exact num_le (lowChain_facts criterion 0).1.1 small_step.1 (low_le_step_key criterion)
  | succ age ih =>
    exact mul_mono (lowChain_facts criterion age).1 (small_decay criterion)
      (freshChain_facts criterion age).1 (small_decay criterion)
      (lowChain_facts criterion age).2.1 (decay_nonneg criterion) ih le_rfl

theorem freshChain_above (criterion : Criterion) (age : Nat) (near : age ≤ 80) :
    numerical32 pruneWord < numerical32 (freshChain criterion age) :=
  qlt_le (lowChain_above criterion age near) (low_le_fresh criterion age)

theorem freshChain_antitone (criterion : Criterion) (age more : Nat) :
    numerical32 (freshChain criterion (age + more)) ≤ numerical32 (freshChain criterion age) := by
  induction more with
  | zero => exact le_rfl
  | succ more ih =>
    have facts := freshChain_facts criterion (age + more)
    exact qle (mul_le_self facts.1 (small_decay criterion) facts.2.1 (decay_le_one criterion)) ih

private theorem tcC :
    (((((((2 : ℚ) ^ (-14 : Int) = 1 / 16384) ∧ ((2 : ℚ) ^ (-24 : Int) = 1 / 16777216)) ∧
      (((2 : ℚ) ^ (-28 : Int) = 1 / 268435456) ∧
      (((2 : ℚ) ^ (-38 : Int) = 1 / 274877906944) ∧
      ((2 : ℚ) ^ (-43 : Int) = 1 / 8796093022208)))) ∧
      ((((2 : ℚ) ^ (-54 : Int) = 1 / 18014398509481984) ∧ ((2 : ℚ) ^ (-3 : Int) = 1 / 8)) ∧
      (((2 : ℚ) ^ (max ((-3 : Int) - 24) (-149)) / 2 = 1 / 268435456) ∧
      (((0 : ℚ) ≤ 1 / 268435456) ∧ ((0 : ℚ) ≤ 1 / 16384))))) ∧
      (((((0 : ℚ) < 1 / 8796093022208) ∧ ((0 : ℚ) ≤ 89099 / 100000)) ∧
      (((0 : ℚ) ≤ 89101 / 100000) ∧
      (((0 : ℚ) ≤ 89 / 100) ∧ ((89 / 100 : ℚ) ≤ 1)))) ∧
      ((((0 : ℚ) < 100) ∧ (((0 : ℚ) ≤ 89000 / 89099) ∧ ((89000 / 89099 : ℚ) ≤ 1))) ∧
      (((89 / 100 : ℚ) = 89000 / 89099 * (89099 / 100000)) ∧
      (((0 : ℚ) ≤ 1 - 89101 / 100000) ∧ ((0 : ℚ) ≤ 1 - 89000 / 89099)))))) ∧
      ((((((0 : ℚ) ≤ 1 - 89099 / 100000) ∧
      ((0 : ℚ) ≤ 8796093 * (1 / 8796093022208))) ∧
      (((0 : ℚ) ≤ 99 / 10000000 - 1 / 268435456) ∧
      (((0 : ℚ) ≤ (1 - 89101 / 100000) * (99 / 10000000) - 2 * (1 / 268435456)) ∧
      ((13743900 * (1 / 274877906944 : ℚ) ≤ 1 / 16384))))) ∧
      ((((0 : ℚ) ≤ 1998) ∧
      (((0 : ℚ) ≤ 1999) ∧ ((0 : ℚ) ≤ 14948499 * (1 / 16777216)))) ∧
      (((0 : ℚ) ≤ 1 / 16777216) ∧
      ((((16777216 : ℚ) = 2 ^ 24) ∧ ((18014398509481984 : ℚ) = 2 ^ 54)) ∧
      ((89099 / 100000 : ℚ) ≤
        14948499 * (1 / 16777216) - (14948499 * (1 / 16777216) / 16777216 + 1 / 16777216)))))) ∧
      ((((14948499 * (1 / 16777216) +
        (14948499 * (1 / 16777216) / 16777216 + 1 / 16777216) ≤ (89101 / 100000 : ℚ)) ∧
      ((1998 : ℚ) * (1 / 268435456) + (1998 * (1 / 16384) + 1 / 16384) < 1 / 8)) ∧
      (((1999 : ℚ) * (1 / 268435456) + 1999 * (1 / 16384) ≤ 4) ∧
      (((1999 : ℚ) * (1 / 268435456) + 1999 * (1 / 16384) +
        8796093 * (1 / 8796093022208) < 1 / 8) ∧
      ((12245815 * (1 / 274877906944 : ℚ) + 1 / 268435456 =
        391898848 * (1 / 8796093022208)))))) ∧
      ((((8796093 * (1 / 8796093022208 : ℚ) + 1 / 268435456 =
        8828861 * (1 / 8796093022208))) ∧
      (((13743900 * (1 / 274877906944 : ℚ) - 1 / 268435456 =
        439772032 * (1 / 8796093022208))) ∧
      ((8796093 * (1 / 8796093022208 : ℚ) + 1 / 268435456 <
        99 / 10000000 - 1 / 268435456)))) ∧
      (((8796093 * (1 / 8796093022208 : ℚ) + 1 / 268435456 < (1 - 89101 / 100000) *
      (99 / 10000000) - 2 * (1 / 268435456))) ∧ (((8796093 * (1 / 8796093022208 : ℚ) + 2 *
      (1 / 268435456) < 99 / 10000000)) ∧ ((2 * (1 / 268435456 : ℚ) ≤ (1 - 89000 / 89099) *
      (99 / 10000000))))))))) ∧
      (((0 : ℚ) ≤ 49 / 55 ∧ (49 / 55 : ℚ) ≤ 89099 / 100000 ∧
        (99 : ℚ) / 10000000 ≤ (49 / 55 : ℚ) ^ 14 * (13743900 * (1 / 274877906944))) ∧
      ((0 : ℚ) < 9 * (12245815 * (1 / 274877906944)) - 8 * (13743900 * (1 / 274877906944)) ∧
        9 * (12245815 * (1 / 274877906944 : ℚ)) - 8 * (13743900 * (1 / 274877906944)) <
          8796093 * (1 / 8796093022208)) ∧
      ((89101 / 100000 : ℚ) ≤ 605 / 679 ∧
        (605 / 679 : ℚ) ^ 15 * (13743900 * (1 / 274877906944)) ≤ 886 / 100000000 ∧
        (886 / 100000000 : ℚ) + 8796093 * (1 / 8796093022208) < 1 / 8 ∧
        (1 - 89099 / 100000 : ℚ) * (886 / 100000000) ≤
          8796093 * (1 / 8796093022208) - 1 / 268435456 ∧
        (1 : ℚ) ≤ 9007202)) := by
  norm_num

theorem fresh_word (criterion : Criterion) (age : Nat) :
    (freshChain criterion age).Finite ∧ 0 ≤ numerical32 (freshChain criterion age) ∧
      numerical32 (freshChain criterion age) ≤ (2 : ℚ) ^ (-14 : Int) := by
  have facts := freshChain_facts criterion age
  refine ⟨facts.1.1, facts.2.1, qle facts.2.2 ?_⟩
  rw [step_value, tcC.1.1.1.1.2.2.1, tcC.1.1.1.1.1.1]
  exact tcC.1.2.1.1.2.2.2

end Words

section Numbers

open AcornVerif.CurrentRounding

private theorem tie_value_rat :
    numerical32 tieWindow = 8796093 * (1 / 8796093022208 : ℚ) := by
  rw [tie_value, tcC.1.1.1.1.2.2.2]
private theorem step_value_rat :
    numerical32 stepWord = 13743900 * (1 / 274877906944 : ℚ) := by
  rw [step_value, tcC.1.1.1.1.2.2.1]

private theorem q_le_of_abs_sub {x y e : ℚ} (h : |y - x| ≤ e) : x - e ≤ y := by
  rw [← neg_add_eq_sub]
  exact le_sub_iff_add_le.mp (abs_le.mp h).1

private theorem q_ge_of_abs_sub {x y e : ℚ} (h : |y - x| ≤ e) : y ≤ x + e := by
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

private theorem q_abs_le_of_sub {x y e : ℚ} (h : |y - x| ≤ e) : |y| ≤ e + |x| := by
  have h1 : |y| = |(y - x) + x| := by rw [sub_add_cancel]
  rw [h1]
  exact qle (abs_add_le _ _) (add_le_add_left h _)

theorem decay_word : decayOf .discounted = ⟨0x3f641893⟩ := rfl

theorem decay_value :
    numerical32 (decayOf .discounted) = 14948499 * (2 : ℚ) ^ (-24 : Int) := by
  rw [decay_word]
  change (1 : ℚ) * 14948499 * (2 : ℚ) ^ (-24 : Int) = _
  rw [one_mul]

theorem prune_value : numerical32 pruneWord = 9007202 * (2 : ℚ) ^ (-54 : Int) := by
  change (1 : ℚ) * 9007202 * (2 : ℚ) ^ (-54 : Int) = _
  rw [one_mul]

theorem fresh_step (age : Nat) (near : age ≤ 80) :
    (89099 / 100000 : ℚ) * numerical32 (freshChain .discounted age) ≤
        numerical32 (freshChain .discounted (age + 1)) ∧
      numerical32 (freshChain .discounted (age + 1)) ≤
        (89101 / 100000 : ℚ) * numerical32 (freshChain .discounted age) := by
  have facts := freshChain_facts .discounted age
  have next := freshChain_facts .discounted (age + 1)
  have above := freshChain_above .discounted age near
  have same : freshChain .discounted (age + 1) =
      (freshChain .discounted age).mul (decayOf .discounted) := rfl
  rw [same] at next ⊢
  have error := binary32_mul_relative (freshChain .discounted age) (decayOf .discounted)
    facts.1.1 (small_decay .discounted).1 next.1.1
  rw [decay_value, tcC.1.1.1.1.1.2] at error
  rw [prune_value, tcC.1.1.1.2.1.1] at above
  have hd_nn := tcC.1.2.1.2.1.2.2
  have h24_nn := tcC.1.2.1.2.2.1
  have hlo_c := tcC.1.2.1.2.2.2.2
  have hhi_c := tcC.1.2.2.1.1.1
  let x := numerical32 (freshChain .discounted age)
  let d : ℚ := 14948499 * (1 / 16777216)
  rw [abs_of_nonneg (mul_nonneg facts.2.1 hd_nn)] at error
  have h150_le : (1 : ℚ) / 2 ^ 150 ≤ (1 / 16777216) * (9007202 * (1 / 18014398509481984)) := by
    have hPow : (1 : ℚ) / 2 ^ 150 ≤ (1 / 16777216) * (1 / 18014398509481984) := by
      rw [tcC.1.2.1.2.2.2.1.1, tcC.1.2.1.2.2.2.1.2, one_div_mul_one_div, ← pow_add]
      exact one_div_le_one_div_of_le (pow_pos zero_lt_two 78)
        (pow_le_pow_right₀ one_le_two (by decide : 78 ≤ 150))
    have hPruneGe : (1 / 18014398509481984 : ℚ) ≤ 9007202 * (1 / 18014398509481984) :=
      le_mul_of_one_le_left
        (by rw [tcC.1.2.1.2.2.2.1.2]; exact one_div_nonneg.mpr (pow_nonneg zero_le_two _))
        tcC.2.2.2.2.2.2.2
    exact qle hPow (qmul_l hPruneGe h24_nn)
  have h150 : (1 : ℚ) / 2 ^ 150 ≤ x * (1 / 16777216) := by
    rw [mul_comm]
    exact qle h150_le (qmul_l above.le h24_nn)
  have herr : |numerical32 ((freshChain .discounted age).mul (decayOf .discounted)) - x * d| ≤
      x * (d / 16777216 + 1 / 16777216) := by
    rw [mul_add, ← mul_div_assoc]
    exact qle error (add_le_add_right h150 _)
  refine ⟨?_, ?_⟩
  · have h1 := q_le_of_abs_sub herr
    rw [← mul_sub, mul_comm] at h1
    exact qle (qmul_r hlo_c facts.2.1) h1
  · have h2 := q_ge_of_abs_sub herr
    rw [← mul_add, mul_comm] at h2
    exact qle h2 (qmul_r hhi_c facts.2.1)

theorem fresh_ratio (age more : Nat) (near : age + more ≤ 81) :
    (89099 / 100000 : ℚ) ^ more * numerical32 (freshChain .discounted age) ≤
        numerical32 (freshChain .discounted (age + more)) ∧
      numerical32 (freshChain .discounted (age + more)) ≤
        (89101 / 100000 : ℚ) ^ more * numerical32 (freshChain .discounted age) := by
  induction more with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, Nat.add_zero]
    exact ⟨le_rfl, le_rfl⟩
  | succ more ih =>
    obtain ⟨low, high⟩ := ih (Nat.le_of_succ_le near)
    obtain ⟨stepLow, stepHigh⟩ := fresh_step (age + more) (Nat.le_of_lt_succ near)
    change _ ≤ numerical32 (freshChain .discounted (age + more + 1)) ∧
      numerical32 (freshChain .discounted (age + more + 1)) ≤ _
    refine ⟨?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact qle (qmul_l low tcC.1.1.2.1.1.2) stepLow
    · rw [pow_succ', mul_assoc]
      exact qle stepHigh (qmul_l high tcC.1.1.2.1.2.1)

theorem fresh_bounds (age : Nat) (near : age ≤ 81) :
    (89099 / 100000 : ℚ) ^ age * (13743900 * (2 : ℚ) ^ (-38 : Int)) ≤
        numerical32 (freshChain .discounted age) ∧
      numerical32 (freshChain .discounted age) ≤
        (89101 / 100000 : ℚ) ^ age * (13743900 * (2 : ℚ) ^ (-38 : Int)) := by
  have ratio := fresh_ratio 0 age ((Nat.zero_add age).symm ▸ near)
  rw [Nat.zero_add] at ratio
  have start : numerical32 (freshChain .discounted 0) = 13743900 * (2 : ℚ) ^ (-38 : Int) :=
    step_value
  rw [start] at ratio
  exact ratio

end Numbers

section Sums

theorem repeatSum_near (word : Binary32) (finite : word.Finite)
    (nonneg : 0 ≤ numerical32 word) (small : numerical32 word ≤ (2 : ℚ) ^ (-14 : Int)) :
    ∀ count ≤ 1999, (repeatSum word count).Finite ∧
      |numerical32 (repeatSum word count) - count * numerical32 word| ≤
        count * (2 : ℚ) ^ (-28 : Int) := by
  intro count
  induction count with
  | zero =>
    intro _
    rw [repeatSum_zero]
    refine ⟨zero_fin_tc, ?_⟩
    rw [zero_value, Nat.cast_zero, zero_mul, zero_mul, sub_zero, abs_zero]
  | succ count ih =>
    intro fits
    obtain ⟨sumFinite, near⟩ := ih (Nat.le_of_succ_le fits)
    have counted : (count : ℚ) ≤ 1998 := Nat.cast_le.mpr (Nat.le_of_lt_succ fits)
    rw [tcC.1.1.1.1.1.1] at small
    rw [tcC.1.1.1.1.2.1] at near ⊢
    have product : (count : ℚ) * numerical32 word ≤ 1998 * (1 / 16384) :=
      mul_le_mul counted small nonneg tcC.1.2.1.2.1.1
    have productNonneg : 0 ≤ (count : ℚ) * numerical32 word :=
      mul_nonneg (Nat.cast_nonneg count) nonneg
    have hNearBound : |numerical32 (repeatSum word count) - count * numerical32 word| ≤
        1998 * (1 / 268435456) :=
      qle near (qmul_r counted tcC.1.1.1.2.2.2.1)
    have hAbsLt : |numerical32 (repeatSum word count) + numerical32 word| <
        (2 : ℚ) ^ (-3 : Int) := by
      rw [tcC.1.1.1.2.1.2]
      have hsplit : numerical32 (repeatSum word count) + numerical32 word =
          (numerical32 (repeatSum word count) - count * numerical32 word) +
            ((count : ℚ) * numerical32 word + numerical32 word) := by
        rw [← add_assoc, sub_add_cancel]
      rw [hsplit]
      have hProd : |(count : ℚ) * numerical32 word + numerical32 word| ≤
          1998 * (1 / 16384) + 1 / 16384 := by
        rw [abs_of_nonneg (add_nonneg productNonneg nonneg)]
        exact qadd product small
      exact qle_lt (qle (abs_add_le _ _) (qadd hNearBound hProd)) tcC.1.2.2.1.1.2
    have step := AcornVerif.CurrentPrediction.binary32_add_finite_strict_error
      (repeatSum word count) word sumFinite finite (-3) neg3_le_33_tc hAbsLt
    rw [tcC.1.1.1.2.2.1] at step
    rw [repeatSum_succ]
    refine ⟨step.1, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    have hEq : numerical32 ((repeatSum word count).add word) -
          ((count : ℚ) * numerical32 word + numerical32 word) =
        (numerical32 ((repeatSum word count).add word) -
            (numerical32 (repeatSum word count) + numerical32 word)) +
          (numerical32 (repeatSum word count) - (count : ℚ) * numerical32 word) := by
      rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_add_eq_add_sub, sub_add_sub_cancel]
    rw [hEq, add_comm ((count : ℚ) * (1 / 268435456))]
    exact qle (abs_add_le _ _) (qadd step.2 near)

theorem repeatSum_small (word : Binary32) (finite : word.Finite)
    (nonneg : 0 ≤ numerical32 word) (small : numerical32 word ≤ (2 : ℚ) ^ (-14 : Int))
    (count : Nat) (fits : count ≤ 1999) : Small (repeatSum word count) := by
  obtain ⟨sumFinite, near⟩ := repeatSum_near word finite nonneg small count fits
  have counted : (count : ℚ) ≤ 1999 := Nat.cast_le.mpr fits
  rw [tcC.1.1.1.1.1.1] at small
  rw [tcC.1.1.1.1.2.1] at near
  have product : (count : ℚ) * numerical32 word ≤ 1999 * (1 / 16384) :=
    mul_le_mul counted small nonneg tcC.1.2.1.2.1.2.1
  have hAbs : |numerical32 (repeatSum word count)| ≤
      1999 * (1 / 268435456) + 1999 * (1 / 16384) := by
    have h1 := q_abs_le_of_sub near
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg count) nonneg)] at h1
    exact qle h1 (qadd (qmul_r counted tcC.1.1.1.2.2.2.1) product)
  exact ⟨sumFinite, qle hAbs tcC.1.2.2.1.2.1⟩

theorem step_bound : numerical32 stepWord ≤ (2 : ℚ) ^ (-14 : Int) := by
  rw [step_value_rat, tcC.1.1.1.1.1.1]
  exact tcC.1.2.1.1.2.2.2

theorem freshSum_small (criterion : Criterion) (age count : Nat) (fits : count ≤ 1999) :
    Small (repeatSum (freshChain criterion age) count) ∧
      0 ≤ numerical32 (repeatSum (freshChain criterion age) count) ∧
      numerical32 (repeatSum (freshChain criterion age) count) ≤
        numerical32 (repeatSum stepWord count) := by
  have facts := freshChain_facts criterion age
  have total := sumFrom_le_repeat stepWord small_step
    (List.replicate count (freshChain criterion age)) .zero 0
    (fun k bound => repeatSum_small stepWord small_step.1 step_nonneg step_bound k
      (by rw [Nat.zero_add, List.length_replicate] at bound; exact Nat.le_trans bound fits))
    small_zero (le_of_eq zero_value.symm) (le_of_eq (by rw [repeatSum_zero]))
    (fun term member => by
      rw [List.eq_of_mem_replicate member]
      exact facts)
  rw [List.length_replicate, Nat.zero_add] at total
  exact total

theorem freshSum_older (criterion : Criterion) (age count : Nat) (old : 1 ≤ age)
    (fits : count ≤ 1999) :
    numerical32 (repeatSum (freshChain criterion age) count) ≤
      numerical32 (repeatSum (freshChain criterion 1) count) := by
  have onceSmall : ∀ k ≤ 1999, Small (repeatSum (freshChain criterion 1) k) :=
    fun k bound => (freshSum_small criterion 1 k bound).1
  have facts := freshChain_facts criterion age
  have below : numerical32 (freshChain criterion age) ≤ numerical32 (freshChain criterion 1) :=
    Nat.add_sub_cancel' old ▸ freshChain_antitone criterion 1 (age - 1)
  have total := sumFrom_le_repeat (freshChain criterion 1) (freshChain_facts criterion 1).1
    (List.replicate count (freshChain criterion age)) .zero 0
    (fun k bound => onceSmall k
      (by rw [Nat.zero_add, List.length_replicate] at bound; exact Nat.le_trans bound fits))
    small_zero (le_of_eq zero_value.symm) (le_of_eq (by rw [repeatSum_zero]))
    (fun term member => by
      rw [List.eq_of_mem_replicate member]
      exact ⟨facts.1, facts.2.1, below⟩)
  rw [List.length_replicate, Nat.zero_add] at total
  exact total.2.2

theorem repeatSum_one (word : Binary32) (finite : word.Finite) :
    numerical32 (repeatSum word 1) = numerical32 word := by
  rw [repeatSum_succ, repeatSum_zero]
  exact zero_add_same .zero word zero_isZero_tc finite

def Leads (lead : Binary32) (copies : Nat) (trail : Binary32) (fewer : Nat) : Prop :=
  (fewer : ℚ) * numerical32 trail + numerical32 tieWindow +
    ((copies : ℚ) + fewer + 1) * (2 : ℚ) ^ (-28 : Int) < (copies : ℚ) * numerical32 lead

theorem counted_lead (lead trail : Binary32) (leadFinite : lead.Finite)
    (trailFinite : trail.Finite) (leadNonneg : 0 ≤ numerical32 lead)
    (trailNonneg : 0 ≤ numerical32 trail)
    (leadSmall : numerical32 lead ≤ (2 : ℚ) ^ (-14 : Int))
    (trailSmall : numerical32 trail ≤ (2 : ℚ) ^ (-14 : Int)) (copies fewer : Nat)
    (fitsCopies : copies ≤ 1999) (fitsFewer : fewer ≤ 1999)
    (margin : Leads lead copies trail fewer) :
    (repeatSum trail fewer).key < ((repeatSum lead copies).sub tieWindow).key := by
  unfold Leads at margin
  obtain ⟨sumFinite, leadNear⟩ := repeatSum_near lead leadFinite leadNonneg leadSmall copies
    fitsCopies
  obtain ⟨lessFinite, trailNear⟩ := repeatSum_near trail trailFinite trailNonneg trailSmall
    fewer fitsFewer
  rw [tcC.1.1.1.1.2.1] at leadNear trailNear margin
  rw [tcC.1.1.1.1.1.1] at leadSmall
  have counted : (copies : ℚ) ≤ 1999 := Nat.cast_le.mpr fitsCopies
  have product : (copies : ℚ) * numerical32 lead ≤ 1999 * (1 / 16384) :=
    mul_le_mul counted leadSmall leadNonneg tcC.1.2.1.2.1.2.1
  have hSubLt : |numerical32 (repeatSum lead copies) - numerical32 tieWindow| <
      (2 : ℚ) ^ (-3 : Int) := by
    rw [tcC.1.1.1.2.1.2]
    have hLeadAbs : |numerical32 (repeatSum lead copies)| ≤
        1999 * (1 / 268435456) + 1999 * (1 / 16384) := by
      have h1 := q_abs_le_of_sub leadNear
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg copies) leadNonneg)] at h1
      exact qle h1 (qadd (qmul_r counted tcC.1.1.1.2.2.2.1) product)
    have hTieAbs : |numerical32 tieWindow| = 8796093 * (1 / 8796093022208) := by
      rw [tie_value_rat]
      exact abs_of_nonneg tcC.1.2.1.1.1.2
    exact qle_lt (qle (abs_sub _ _) (qadd hLeadAbs (le_of_eq hTieAbs))) tcC.1.2.2.1.2.2.1
  obtain ⟨gapFinite, gapNear⟩ := binary32_sub_finite_strict_error (repeatSum lead copies)
    tieWindow sumFinite tie_fin_tc (-3) neg3_le_33_tc hSubLt
  rw [tcC.1.1.1.2.2.1] at gapNear
  apply (numerical32_strict_order _ _ lessFinite gapFinite).mp
  have hTrail := q_ge_of_abs_sub trailNear
  have hLead := q_le_of_abs_sub leadNear
  have hGap := q_le_of_abs_sub gapNear
  have hLow : (copies : ℚ) * numerical32 lead - (copies : ℚ) * (1 / 268435456) -
      numerical32 tieWindow - 1 / 268435456 ≤
        numerical32 ((repeatSum lead copies).sub tieWindow) :=
    qle (sub_le_sub_right (sub_le_sub_right hLead _) _) hGap
  have hStrict : (fewer : ℚ) * numerical32 trail + (fewer : ℚ) * (1 / 268435456) <
      (copies : ℚ) * numerical32 lead - (copies : ℚ) * (1 / 268435456) -
        numerical32 tieWindow - 1 / 268435456 := by
    rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_sub_iff_add_lt]
    rw [add_mul, add_mul, one_mul] at margin
    have hRearr : (fewer : ℚ) * numerical32 trail + (fewer : ℚ) * (1 / 268435456) +
        1 / 268435456 + numerical32 tieWindow + (copies : ℚ) * (1 / 268435456) =
        (fewer : ℚ) * numerical32 trail + numerical32 tieWindow +
        ((copies : ℚ) * (1 / 268435456) + (fewer : ℚ) * (1 / 268435456) + 1 / 268435456) := by
      rw [add_right_comm ((fewer : ℚ) * numerical32 trail + (fewer : ℚ) * (1 / 268435456)),
        add_right_comm ((fewer : ℚ) * numerical32 trail),
        add_assoc ((fewer : ℚ) * numerical32 trail + numerical32 tieWindow),
        add_assoc ((fewer : ℚ) * numerical32 trail + numerical32 tieWindow),
        add_comm ((fewer : ℚ) * (1 / 268435456) + 1 / 268435456),
        ← add_assoc ((copies : ℚ) * (1 / 268435456))]
    rwa [hRearr]
  exact qle_lt hTrail (qlt_le hStrict hLow)

end Sums

section Rows

variable {criterion : Criterion} {dimension : Dimension} {actions : Nat}

def Fresh (criterion : Criterion)
    (controller : Controller (criterion.config .control) dimension actions) (row : Fin actions)
    (frame : ActiveSet dimension) (age : Nat) : Prop :=
  (∀ slot ∈ frame.indices,
      slot ∈ (controller.learners.get row).state.transient.eligible ∧
        (slotOf (controller.learners.get row).state slot).z = freshChain criterion age) ∧
    ∀ slot, slot ∉ frame.indices →
      slot ∉ (controller.learners.get row).state.transient.eligible

theorem fresh_laid {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (row : Action actions) (fits : features.indices.length ≤ 1999)
    (empty : ∀ slot, slot ∉ (controller.learners.get row).state.transient.eligible) :
    Fresh criterion (controller.step features row .zero).1 row features 0 := by
  unfold Fresh
  obtain ⟨δ, delta, stepped⟩ := quiet_step_row quiet features row
  rw [stepped row, ite_eq_left rfl]
  have first := quiet_first_loop (controller.learners.get row).state history row (quiet.rows row)
    (row_unique controller row) (row_supported controller row) delta quiet.vDelta
  have entry := quiet_first_entry (controller.learners.get row).state history row
    (quiet.rows row) (row_unique controller row) (row_supported controller row) delta
    quiet.vDelta
  have out : ∀ slot, slot ∉ ((controller.learners.get row).state.learnFirstLoop
      (criterion.config .control) δ controller.vDelta (decayOf criterion)).transient.eligible :=
    fun slot => (first_loop_dormant _ δ controller.vDelta (decayOf criterion) slot
      (row_unique controller row) (empty slot) ((quiet.rows row).slots slot).weight).1
  have cleared := fun slot => first.2.2 slot (out slot)
  obtain ⟨noOvershoot, -⟩ := quiet_entry _ features fits entry
  have total : (Binary32.sumFrom .zero (features.indices.map fun idx =>
      (((controller.learners.get row).state.learnFirstLoop (criterion.config .control) δ
        controller.vDelta (decayOf criterion)).transient.z.get idx).value)).isZero = true := by
    rw [Binary32.sumFrom_def]
    apply zeroWord_foldlAdd _ _ zero_isZero_tc
    intro value member
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp member
    have zero := (cleared slot).zero
    rw [slotOf_z] at zero
    rw [zero]
    exact zero_isZero_tc
  have result := second_loop_slots (fun _ words => Cleared criterion words)
    (fun _ words => words.z = stepWord) (fun _ => True)
    (StepSizeRails.ofConfig (criterion.config .control)) _ features .zero ?_ first.1 trivial
    (fun idx _ => cleared idx)
  · refine ⟨fun slot held => ⟨?_, result.2.2.1 slot held⟩, fun slot absent => ?_⟩
    · rw [← Array.mem_toList_iff, second_loop_eligible]
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨held, ?_⟩)
      have zero := (cleared slot).zero
      rw [slotOf_z] at zero
      rw [zero]
      exact zero_isZero_tc
    · rw [← Array.mem_toList_iff, second_loop_eligible]
      intro member
      rcases List.mem_append.mp member with old | fresh
      · exact out slot (Array.mem_toList_iff.mp old)
      · exact absent (List.mem_filter.mp fresh).1
  · intro current vd idx _ _ pre
    dsimp only
    rw [noOvershoot, ite_eq_right Bool.false_ne_true]
    obtain ⟨words, _⟩ := quiet_second current idx _ vd pre.quiet.beta
    rw [words]
    refine ⟨?_, trivial⟩
    change (slotOf current idx).z.add (stepWord.mul (Binary32.one.sub _)) = stepWord
    rw [pre.zero, one_sub_zero total]
    rfl

theorem fresh_after {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (action row : Action actions) (frame : ActiveSet dimension) (age : Nat)
    (fresh : Fresh criterion controller row frame age) (other : action ≠ row)
    (above : numerical32 pruneWord < numerical32 (freshChain criterion (age + 1))) :
    Fresh criterion (controller.step features action .zero).1 row frame (age + 1) := by
  unfold Fresh
  obtain ⟨δ, delta, stepped⟩ := quiet_step_row quiet features action
  rw [stepped row, ite_eq_right other]
  have facts := freshChain_facts criterion age
  have result := first_loop_slots
    (fun _ words => SlotQuiet criterion words ∧ words.z = freshChain criterion age)
    (fun _ words => words.z = freshChain criterion (age + 1))
    (fun idx _ => idx ∉ frame.indices) δ controller.vDelta (decayOf criterion)
    (StepSizeRails.ofConfig (criterion.config .control)) ?_
    (controller.learners.get row).state (quiet.rows row).rails (row_unique controller row)
    (fun idx member => ⟨(quiet.rows row).slots idx,
      (fresh.1 idx (by_contra fun absent => fresh.2 idx absent member)).2⟩)
    (fun idx absent inside => absent (fresh.1 idx inside).1)
  · refine ⟨fun slot held => ?_, fun slot absent => ?_⟩
    · have member : slot ∈ ((controller.learners.get row).state.learnFirstLoop
          (criterion.config .control) δ controller.vDelta
          (decayOf criterion)).transient.eligible :=
        by_contra fun gone => result.2.2.2 slot gone held
      exact ⟨member, result.2.2.1 slot member⟩
    · exact (first_loop_dormant _ δ controller.vDelta (decayOf criterion) slot
        (row_unique controller row) (fresh.2 slot absent) ((quiet.rows row).slots slot).weight).1
  · intro current idx sameRails pre
    obtain ⟨words, same⟩ := pre
    obtain ⟨_, _, z, _, _, lastAlpha, _, _, _, _, _, prune⟩ :=
      quiet_first current idx sameRails delta quiet.vDelta words
    have lowered := mul_le_self facts.1 (small_decay criterion) facts.2.1 (decay_le_one criterion)
    have nonzero : (slotOf current idx).z.isZero = false := by
      apply Bool.eq_false_iff.mpr
      intro zero
      have zeroRead := zero_reads zero
      rw [same] at zeroRead
      have prunePositive : 0 ≤ numerical32 pruneWord := prune_nonneg
      change numerical32 pruneWord <
        numerical32 ((freshChain criterion age).mul (decayOf criterion)) at above
      exact not_lt_of_ge (qle (qle lowered (le_of_eq zeroRead)) prunePositive) above
    have threshold := words.reference nonzero
    have keep : (current.firstLoopElement idx δ controller.vDelta (decayOf criterion)).2 =
        false := by
      rw [prune, threshold, prune_eq, same, finite_lessOrEqual _ _
        (mul_small facts.1 (small_decay criterion)).1 prune_fin_tc]
      exact decide_eq_false (not_le_of_gt above)
    refine ⟨fun pruned => absurd (keep ▸ pruned) Bool.false_ne_true, fun _ => ?_⟩
    rw [z, same]
    rfl

theorem fresh_total {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (row : Fin actions)
    (frame : ActiveSet dimension) (age : Nat) (fresh : Fresh criterion controller row frame age)
    (features : ActiveSet dimension) (fits : features.indices.length ≤ 1999) :
    numerical32 (traceTotal controller features row) =
      numerical32 (repeatSum (freshChain criterion age)
        (features.indices.countP fun slot => decide (slot ∈ frame.indices))) := by
  unfold traceTotal
  have bounded : ∀ slots : List (FeatIdx dimension), slots.length ≤ features.indices.length →
      numerical32 (Binary32.sumFrom .zero (slots.map fun slot =>
        ((controller.learners.get row).state.transient.z.get slot).value)) =
      numerical32 (repeatSum (freshChain criterion age)
        (slots.countP fun slot => decide (slot ∈ frame.indices))) := by
    intro slots
    induction slots using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton slots last ih =>
      intro short
      rw [List.length_append, List.length_singleton] at short
      have hSlotsLe : slots.length ≤ features.indices.length := Nat.le_of_succ_le short
      have hSlotsFits : slots.length ≤ 1999 := Nat.le_trans hSlotsLe fits
      have previous := ih hSlotsLe
      have leftFinite := (traces_sum_small quiet row slots hSlotsFits).1.1
      have counted : slots.countP (fun slot => decide (slot ∈ frame.indices)) ≤ 1999 :=
        Nat.le_trans List.countP_le_length hSlotsFits
      have rightFinite := (freshSum_small criterion age _ counted).1.1
      rw [List.map_append, List.map_cons, List.map_nil, Binary32.sumFrom_append,
        List.countP_append, List.countP_cons, List.countP_nil]
      have hAdd : ∀ acc x : Binary32, acc.sumFrom [x] = acc.add x := fun acc x => by
        rw [Binary32.sumFrom_def]
        rfl
      rw [hAdd]
      change numerical32 ((Binary32.sumFrom .zero (slots.map fun slot =>
        ((controller.learners.get row).state.transient.z.get slot).value)).add
          (slotOf (controller.learners.get row).state last).z) = _
      by_cases inside : last ∈ frame.indices
      · rw [decide_eq_true inside, ite_eq_left rfl, Nat.zero_add,
          repeatSum_succ, (fresh.1 last inside).2]
        exact add_same_value _ _ _ leftFinite rightFinite (freshChain_facts criterion age).1.1
          previous
      · rw [decide_eq_false inside, ite_eq_right Bool.false_ne_true, Nat.add_zero,
          slotOf_z, registers_zero_trace _ last
            (row_supported controller row last (fresh.2 last inside))]
        exact (add_zero_same _ _ leftFinite zero_isZero_tc).trans previous
  exact bounded features.indices le_rfl

end Rows

section Lead

theorem fresh_one : freshChain .discounted 1 = ⟨0x383adb37⟩ := rfl

theorem fresh_one_value :
    numerical32 (freshChain .discounted 1) = 12245815 * (2 : ℚ) ^ (-38 : Int) := by
  rw [fresh_one]
  change (1 : ℚ) * 12245815 * (2 : ℚ) ^ (-38 : Int) = _
  rw [one_mul]

theorem share_counts (fewer copies : Nat) (share : 223 * fewer < 250 * copies)
    (positive : 1 ≤ copies) : fewer * 391898848 + 8828861 < copies * 439772032 := by
  by_cases hle : fewer ≤ copies
  · have h1 := Nat.mul_le_mul_right 391898848 hle
    have hGap : 8828861 < copies * 47873184 :=
      Nat.lt_of_lt_of_le (by decide : 8828861 < 1 * 47873184)
        (Nat.mul_le_mul_right 47873184 positive)
    have h2 : copies * 391898848 + 8828861 < copies * 439772032 := by
      rw [show (439772032 : Nat) = 391898848 + 47873184 from by decide, Nat.mul_add]
      exact Nat.add_lt_add_left hGap _
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 _) h2
  · have hGt : copies + 1 ≤ fewer := Nat.lt_of_not_le hle
    by_cases h1 : fewer = copies + 1
    · subst h1
      have hGe9 : 9 ≤ copies := by
        have hS : 223 * copies + 223 < 223 * copies + 27 * copies := by
          rw [← Nat.mul_add_one, ← Nat.add_mul]
          exact share
        have h223 : 223 < 27 * copies := Nat.lt_of_add_lt_add_left hS
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans (by decide : 27 * 8 < 223) h223)
      have hGap : 400727709 < copies * 47873184 :=
        Nat.lt_of_lt_of_le (by decide : 400727709 < 9 * 47873184)
          (Nat.mul_le_mul_right 47873184 hGe9)
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc,
        show (439772032 : Nat) = 391898848 + 47873184 from by decide, Nat.mul_add]
      exact Nat.add_lt_add_left hGap _
    · have hGe2 : copies + 2 ≤ fewer := Nat.lt_of_le_of_ne hGt (fun e => h1 e.symm)
      have hGe17 : 17 ≤ copies := by
        have hS : 223 * copies + 446 < 223 * copies + 27 * copies := by
          rw [show 223 * copies + 446 = 223 * (copies + 2) from by rw [Nat.mul_add],
            ← Nat.add_mul]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 223 hGe2) share
        have h446 : 446 < 27 * copies := Nat.lt_of_add_lt_add_left hS
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans (by decide : 27 * 16 < 446) h446)
      apply Nat.lt_of_mul_lt_mul_left (a := 223)
      have hA : 223 * (fewer * 391898848 + 8828861) + 391898848 ≤
          copies * 97974712000 + 1968836003 := by
        have hStep : (223 * fewer + 1) * 391898848 ≤ (250 * copies) * 391898848 :=
          Nat.mul_le_mul_right 391898848 (Nat.succ_le_of_lt share)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 250] at hStep
        rw [Nat.mul_add, Nat.add_right_comm, ← Nat.mul_assoc,
          show 223 * 8828861 = 1968836003 from by decide]
        have hR : 250 * (copies * 391898848) = copies * 97974712000 := by
          rw [Nat.mul_left_comm, show 250 * 391898848 = 97974712000 from by decide]
        rw [hR] at hStep
        exact Nat.add_le_add_right hStep 1968836003
      have hB : copies * 97974712000 + 1968836003 <
          223 * (copies * 439772032) + 391898848 := by
        have hL : 223 * (copies * 439772032) = copies * 97974712000 + copies * 94451136 := by
          rw [Nat.mul_left_comm, show 223 * 439772032 = 97974712000 + 94451136 from by decide,
            Nat.mul_add]
        rw [hL, Nat.add_assoc]
        exact Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le (by decide : 1968836003 < 17 * 94451136 + 391898848)
            (Nat.add_le_add_right (Nat.mul_le_mul_right 94451136 hGe17) _)) _
      exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt hA hB)

theorem recent_leads (copies fewer age : Nat) (old : 1 ≤ age) (positive : 1 ≤ copies)
    (share : 223 * fewer < 250 * copies) :
    Leads stepWord copies (freshChain .discounted age) fewer := by
  have hCast : (fewer : ℚ) * 391898848 + 8828861 < (copies : ℚ) * 439772032 := by
    have h := Nat.cast_lt (α := ℚ).mpr (share_counts fewer copies share positive)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_ofNat] at h
    exact h
  have counts : ((fewer : ℚ) * 391898848 + 8828861) * (1 / 8796093022208) <
      ((copies : ℚ) * 439772032) * (1 / 8796093022208) :=
    mul_lt_mul_of_pos_right hCast tcC.1.1.2.1.1.1
  have below : numerical32 (freshChain .discounted age) ≤
      numerical32 (freshChain .discounted 1) :=
    Nat.add_sub_cancel' old ▸ freshChain_antitone .discounted 1 (age - 1)
  have scaled := qmul_l below (Nat.cast_nonneg (α := ℚ) fewer)
  rw [fresh_one_value, tcC.1.1.1.1.2.2.1] at scaled
  unfold Leads
  rw [step_value_rat, tie_value_rat, tcC.1.1.1.1.2.1, add_mul, add_mul, one_mul]
  have hc1 := tcC.1.2.2.1.2.2.2
  have hc2 := tcC.1.2.2.2.1.1
  have hc3 := tcC.1.2.2.2.1.2.1
  rw [add_mul, mul_assoc, mul_assoc, ← hc1, ← hc2, ← hc3, mul_add, mul_sub] at counts
  have h1 : (fewer : ℚ) * numerical32 (freshChain .discounted age) +
      8796093 * (1 / 8796093022208) +
      ((copies : ℚ) * (1 / 268435456) + (fewer : ℚ) * (1 / 268435456) + 1 / 268435456) ≤
      (fewer : ℚ) * (12245815 * (1 / 274877906944)) + 8796093 * (1 / 8796093022208) +
      ((copies : ℚ) * (1 / 268435456) + (fewer : ℚ) * (1 / 268435456) + 1 / 268435456) :=
    add_le_add_left (add_le_add_left scaled _) _
  have hEq : (fewer : ℚ) * (12245815 * (1 / 274877906944)) + (fewer : ℚ) * (1 / 268435456) +
      (8796093 * (1 / 8796093022208) + 1 / 268435456) + (copies : ℚ) * (1 / 268435456) =
      (fewer : ℚ) * (12245815 * (1 / 274877906944)) + 8796093 * (1 / 8796093022208) +
      ((copies : ℚ) * (1 / 268435456) + (fewer : ℚ) * (1 / 268435456) + 1 / 268435456) := by
    rw [← add_assoc, add_right_comm ((fewer : ℚ) * (12245815 * (1 / 274877906944))),
      add_assoc ((fewer : ℚ) * (12245815 * (1 / 274877906944)) + 8796093 * (1 / 8796093022208)),
      add_assoc ((fewer : ℚ) * (12245815 * (1 / 274877906944)) + 8796093 * (1 / 8796093022208)),
      add_comm ((fewer : ℚ) * (1 / 268435456) + 1 / 268435456),
      add_assoc ((copies : ℚ) * (1 / 268435456))]
  exact qle_lt h1 (hEq ▸ lt_sub_iff_add_lt.mp counts)

theorem fresh_lead (fewer copies : Nat) (order : fewer ≤ copies) (positive : 1 ≤ copies)
    (fits : copies ≤ 1999) :
    (repeatSum (freshChain .discounted 1) fewer).key <
      ((repeatSum stepWord copies).sub tieWindow).key :=
  counted_lead stepWord (freshChain .discounted 1) small_step.1 (fresh_word .discounted 1).1
    step_nonneg (fresh_word .discounted 1).2.1 step_bound (fresh_word .discounted 1).2.2 copies
    fewer fits (Nat.le_trans order fits)
    (recent_leads copies fewer 1 le_rfl positive (nat_223_lt_250 order positive))

theorem fresh_fourteen (age : Nat) (recent : age ≤ 14) :
    (99 : ℚ) / 10000000 ≤ numerical32 (freshChain .discounted age) := by
  have low := (fresh_bounds 14 (by decide)).1
  rw [tcC.1.1.1.1.2.2.1] at low
  have hPow := pow_le_pow_left₀ tcC.2.1.1 tcC.2.1.2.1 14
  have hConst : (99 : ℚ) / 10000000 ≤
      (89099 / 100000 : ℚ) ^ 14 * (13743900 * (1 / 274877906944)) :=
    qle tcC.2.1.2.2 (qmul_r hPow (by rw [← step_value_rat]; exact step_nonneg))
  have far := Nat.add_sub_of_le recent ▸ freshChain_antitone .discounted age (14 - age)
  exact qle hConst (qle low far)

theorem own_alone (age copies : Nat) (recent : age ≤ 14) (positive : 1 ≤ copies) :
    Leads (freshChain .discounted age) copies .zero 0 := by
  have word := fresh_fourteen age recent
  have atLeast : (1 : ℚ) ≤ copies := Nat.one_le_cast.mpr positive
  unfold Leads
  rw [tie_value_rat, tcC.1.1.1.1.2.1, Nat.cast_zero, zero_mul, zero_add, add_zero, add_mul, one_mul]
  have h1 : 99 / 10000000 - 1 / 268435456 ≤
      (copies : ℚ) * (numerical32 (freshChain .discounted age) - 1 / 268435456) := by
    have hsub := sub_le_sub_right word (1 / 268435456)
    have hmul := mul_le_mul atLeast hsub
      tcC.1.2.1.1.2.1 (qle zero_le_one atLeast)
    rwa [one_mul] at hmul
  have h2 := qlt_le tcC.1.2.2.2.1.2.2 h1
  rw [mul_sub, lt_sub_iff_add_lt, add_assoc, add_comm (1 / 268435456 : ℚ)] at h2
  exact h2

theorem earlier_leads (age more copies fewer : Nat) (recent : age ≤ 14) (older : 1 ≤ more)
    (positive : 1 ≤ copies) (order : fewer ≤ copies) :
    Leads (freshChain .discounted age) copies (freshChain .discounted (age + more)) fewer := by
  have word := fresh_fourteen age recent
  have step := (fresh_ratio age 1 (Nat.add_le_add_right (Nat.le_trans recent (by decide)) 1)).2
  rw [pow_one] at step
  have far : numerical32 (freshChain .discounted (age + more)) ≤
      numerical32 (freshChain .discounted (age + 1)) := by
    have h := freshChain_antitone .discounted (age + 1) (more - 1)
    rwa [Nat.add_assoc, Nat.add_sub_cancel' older] at h
  have trailNonneg := (fresh_word .discounted (age + more)).2.1
  have atLeast : (1 : ℚ) ≤ copies := Nat.one_le_cast.mpr positive
  have ordered : (fewer : ℚ) ≤ copies := Nat.cast_le.mpr order
  have copiesNonneg : (0 : ℚ) ≤ copies := Nat.cast_nonneg copies
  have hTrail : (fewer : ℚ) * numerical32 (freshChain .discounted (age + more)) ≤
      (copies : ℚ) * ((89101 / 100000 : ℚ) * numerical32 (freshChain .discounted age)) :=
    qle (qmul_r ordered trailNonneg) (qmul_l (qle far step) copiesNonneg)
  unfold Leads
  rw [tie_value_rat, tcC.1.1.1.1.2.1, add_mul, add_mul, one_mul]
  have hErr : (copies : ℚ) * (1 / 268435456) + (fewer : ℚ) * (1 / 268435456) ≤
      (copies : ℚ) * (2 * (1 / 268435456)) := by
    rw [← mul_assoc, mul_comm (copies : ℚ) 2, two_mul, add_mul]
    exact add_le_add_right (qmul_r ordered tcC.1.1.1.2.2.2.1) _
  have hDiff : (1 - 89101 / 100000 : ℚ) * (99 / 10000000) - 2 * (1 / 268435456) ≤
      (copies : ℚ) * ((1 - 89101 / 100000) * numerical32 (freshChain .discounted age) -
        2 * (1 / 268435456)) := by
    have hIn : (1 - 89101 / 100000 : ℚ) * (99 / 10000000) - 2 * (1 / 268435456) ≤
        (1 - 89101 / 100000) * numerical32 (freshChain .discounted age) - 2 * (1 / 268435456) :=
      sub_le_sub_right (qmul_l word tcC.1.1.2.2.2.2.1) _
    have hmul := mul_le_mul atLeast hIn tcC.1.2.1.1.2.2.1 copiesNonneg
    rwa [one_mul] at hmul
  have hStrict := qlt_le tcC.1.2.2.2.2.1 hDiff
  rw [mul_sub, sub_mul, one_mul, mul_sub, lt_sub_iff_add_lt, lt_sub_iff_add_lt] at hStrict
  have hLhs : (fewer : ℚ) * numerical32 (freshChain .discounted (age + more)) +
      8796093 * (1 / 8796093022208) +
      ((copies : ℚ) * (1 / 268435456) + (fewer : ℚ) * (1 / 268435456) + 1 / 268435456) ≤
      8796093 * (1 / 8796093022208) + 1 / 268435456 + (copies : ℚ) * (2 * (1 / 268435456)) +
        (copies : ℚ) * ((89101 / 100000) * numerical32 (freshChain .discounted age)) := by
    have h1 := qadd (add_le_add_left hTrail (8796093 * (1 / 8796093022208 : ℚ)))
      (add_le_add_left hErr (1 / 268435456))
    have hEq : (copies : ℚ) * ((89101 / 100000) * numerical32 (freshChain .discounted age)) +
        8796093 * (1 / 8796093022208) +
        ((copies : ℚ) * (2 * (1 / 268435456)) + 1 / 268435456) =
        8796093 * (1 / 8796093022208) + 1 / 268435456 + (copies : ℚ) * (2 * (1 / 268435456)) +
          (copies : ℚ) * ((89101 / 100000) * numerical32 (freshChain .discounted age)) := by
      rw [add_comm ((copies : ℚ) * ((89101 / 100000) * numerical32 (freshChain .discounted age))),
        add_comm ((copies : ℚ) * (2 * (1 / 268435456))),
        add_assoc (8796093 * (1 / 8796093022208 : ℚ)),
        add_comm ((copies : ℚ) * ((89101 / 100000) * numerical32 (freshChain .discounted age))),
        ← add_assoc (8796093 * (1 / 8796093022208 : ℚ)),
        ← add_assoc (8796093 * (1 / 8796093022208 : ℚ))]
    rwa [hEq] at h1
  exact qle_lt hLhs hStrict

theorem later_leads (age more copies fewer : Nat) (recent : age ≤ 14) (newer : 1 ≤ more)
    (within : more ≤ age) (positive : 1 ≤ copies)
    (share : fewer * 100 ^ more ≤ 89 ^ more * (copies - 1)) :
    Leads (freshChain .discounted age) copies (freshChain .discounted (age - more)) fewer := by
  have word := fresh_fourteen age recent
  have hSubAdd : age - more + more = age := Nat.sub_add_cancel within
  have ratio := hSubAdd ▸ (fresh_ratio (age - more) more
    (hSubAdd.symm ▸ Nat.le_trans recent (by decide))).1
  have trailNonneg := (fresh_word .discounted (age - more)).2.1
  have atLeast : (1 : ℚ) ≤ copies := Nat.one_le_cast.mpr positive
  have restNonneg : (0 : ℚ) ≤ (copies : ℚ) - 1 := sub_nonneg.mpr atLeast
  have cast : (fewer : ℚ) * (100 : ℚ) ^ more ≤ (89 : ℚ) ^ more * ((copies : ℚ) - 1) := by
    have h := Nat.cast_le (α := ℚ).mpr share
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub positive,
      Nat.cast_one] at h
    exact h
  have shareLe : (fewer : ℚ) ≤ (89 / 100 : ℚ) ^ more * ((copies : ℚ) - 1) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos tcC.1.1.2.2.1.1 more)]
    exact cast
  have powLe : (89 / 100 : ℚ) ^ more ≤ 1 :=
    pow_le_one₀ tcC.1.1.2.1.2.2.1 tcC.1.1.2.1.2.2.2
  have fewerLe : (fewer : ℚ) ≤ (copies : ℚ) - 1 :=
    qle shareLe (mul_le_of_le_one_left restNonneg powLe)
  have split : (89 / 100 : ℚ) ^ more =
      (89000 / 89099 : ℚ) ^ more * (89099 / 100000) ^ more := by
    rw [← mul_pow]
    exact congrArg (· ^ more) tcC.1.1.2.2.2.1
  have shrink : (89000 / 89099 : ℚ) ^ more ≤ 89000 / 89099 :=
    pow_le_of_le_one tcC.1.1.2.2.1.2.1 tcC.1.1.2.2.1.2.2 (Nat.ne_of_gt newer)
  have key : (89 / 100 : ℚ) ^ more * numerical32 (freshChain .discounted (age - more)) ≤
      89000 / 89099 * numerical32 (freshChain .discounted age) := by
    rw [split, mul_assoc]
    exact mul_le_mul shrink ratio
      (mul_nonneg (pow_nonneg tcC.1.1.2.1.1.2 more) trailNonneg) tcC.1.1.2.2.1.2.1
  have hMid : (fewer : ℚ) * numerical32 (freshChain .discounted (age - more)) ≤
      ((copies : ℚ) - 1) * (89000 / 89099 * numerical32 (freshChain .discounted age)) := by
    have h1 := qmul_r shareLe trailNonneg
    rw [mul_assoc, mul_left_comm] at h1
    exact qle h1 (qmul_l key restNonneg)
  unfold Leads
  rw [tie_value_rat, tcC.1.1.1.1.2.1]
  let w := numerical32 (freshChain .discounted age)
  have hErr : ((copies : ℚ) + fewer + 1) * (1 / 268435456) ≤
      ((copies : ℚ) - 1) * (2 * (1 / 268435456)) + 2 * (1 / 268435456) := by
    have hc : (copies : ℚ) + fewer + 1 ≤ ((copies : ℚ) - 1) * 2 + 2 := by
      have h1 := add_le_add_left (add_le_add_right fewerLe (copies : ℚ)) 1
      have hEq : (copies : ℚ) + ((copies : ℚ) - 1) + 1 = ((copies : ℚ) - 1) * 2 + 2 := by
        rw [add_assoc (copies : ℚ), sub_add_cancel, mul_two, ← one_add_one_eq_two,
          ← add_assoc (((copies : ℚ) - 1) + ((copies : ℚ) - 1)),
          add_assoc ((copies : ℚ) - 1), sub_add_cancel, add_right_comm, sub_add_cancel]
      rwa [hEq] at h1
    have h2 := qmul_r hc tcC.1.1.1.2.2.2.1
    rw [add_mul (((copies : ℚ) - 1) * 2) 2, mul_assoc] at h2
    exact h2
  have hRest : ((copies : ℚ) - 1) * (2 * (1 / 268435456)) ≤
      ((copies : ℚ) - 1) * ((1 - 89000 / 89099) * w) :=
    qmul_l (qle tcC.1.2.2.2.2.2.2 (qmul_l word tcC.1.1.2.2.2.2.2)) restNonneg
  have hBase : 8796093 * (1 / 8796093022208) + 2 * (1 / 268435456) < w :=
    qlt_le tcC.1.2.2.2.2.2.1 word
  have hSum : (fewer : ℚ) * numerical32 (freshChain .discounted (age - more)) +
      8796093 * (1 / 8796093022208) + ((copies : ℚ) + fewer + 1) * (1 / 268435456) <
      ((copies : ℚ) - 1) * (89000 / 89099 * w) +
        ((copies : ℚ) - 1) * ((1 - 89000 / 89099) * w) + w := by
    have hA := qadd (add_le_add_left hMid (8796093 * (1 / 8796093022208 : ℚ))) hErr
    have hB := add_lt_add_of_le_of_lt
      (add_le_add_right hRest (((copies : ℚ) - 1) * (89000 / 89099 * w))) hBase
    have hEq1 : ((copies : ℚ) - 1) * (89000 / 89099 * w) + 8796093 * (1 / 8796093022208) +
        (((copies : ℚ) - 1) * (2 * (1 / 268435456)) + 2 * (1 / 268435456)) =
        ((copies : ℚ) - 1) * (89000 / 89099 * w) + ((copies : ℚ) - 1) * (2 * (1 / 268435456)) +
        (8796093 * (1 / 8796093022208) + 2 * (1 / 268435456)) := by
      rw [add_assoc, add_left_comm (8796093 * (1 / 8796093022208 : ℚ)), ← add_assoc,
        ← add_assoc]
    exact qle_lt (hEq1 ▸ hA) hB
  have hRhs : ((copies : ℚ) - 1) * (89000 / 89099 * w) +
      ((copies : ℚ) - 1) * ((1 - 89000 / 89099) * w) + w = (copies : ℚ) * w := by
    rw [← mul_add, ← add_mul, add_sub_cancel, one_mul, sub_mul, one_mul, sub_add_cancel]
  rwa [hRhs] at hSum

theorem slack_needed :
    0 < 9 * numerical32 (freshChain .discounted 1) - 8 * numerical32 stepWord ∧
      9 * numerical32 (freshChain .discounted 1) - 8 * numerical32 stepWord <
        numerical32 tieWindow := by
  rw [fresh_one_value, step_value, tie_value, tcC.1.1.1.1.2.2.1, tcC.1.1.1.1.2.2.2]
  exact tcC.2.2.1

end Lead

section Candidate

variable {count : Word.Count}

theorem margin_candidate (snapshot : PolicySnapshot count) (winner : Action count.word.toNat)
    (lead : Binary32) (copies : Nat) (leadFinite : lead.Finite)
    (leadNonneg : 0 ≤ numerical32 lead) (leadSmall : numerical32 lead ≤ (2 : ℚ) ^ (-14 : Int))
    (fits : copies ≤ 1999) (finite : ∀ action, (snapshot.values.get action).Finite)
    (leads : numerical32 (snapshot.values.get winner) = numerical32 (repeatSum lead copies))
    (trails : ∀ action, action ≠ winner → ∃ (trail : Binary32) (fewer : Nat),
      trail.Finite ∧ 0 ≤ numerical32 trail ∧ numerical32 trail ≤ (2 : ℚ) ^ (-14 : Int) ∧
        fewer ≤ 1999 ∧
        numerical32 (snapshot.values.get action) ≤ numerical32 (repeatSum trail fewer) ∧
        Leads lead copies trail fewer) :
    snapshot.candidates = [winner] ∧ ∀ rng, (snapshot.greedy rng).1 = winner := by
  have sumFinite : (repeatSum lead copies).Finite :=
    (repeatSum_near lead leadFinite leadNonneg leadSmall copies fits).1
  have key : (snapshot.values.get winner).key = (repeatSum lead copies).key :=
    le_antisymm ((numerical32_order _ _ (finite winner) sumFinite).mp leads.le)
      ((numerical32_order _ _ sumFinite (finite winner)).mp leads.ge)
  have threshold : (snapshot.values.get winner).sub tieWindow =
      (repeatSum lead copies).sub tieWindow := by
    rcases key_inj _ _ key with equal | ⟨leftZero, rightZero⟩
    · rw [equal]
    · exact zero_sub_tie _ _ leftZero rightZero
  apply candidates_of_gap snapshot winner (finite winner)
  intro action other
  obtain ⟨trail, fewer, trailFinite, trailNonneg, trailSmall, fitsFewer, below, margin⟩ :=
    trails action other
  have lessFinite := (repeatSum_near trail trailFinite trailNonneg trailSmall fewer fitsFewer).1
  have belowKey := (numerical32_order _ _ (finite action) lessFinite).mp below
  have gap := counted_lead lead trail leadFinite trailFinite leadNonneg trailNonneg leadSmall
    trailSmall copies fewer fits fitsFewer margin
  rw [threshold]
  exact ⟨finite_not_isNaN (finite action), (sub_tie_le _ sumFinite).1,
    lt_of_le_of_lt belowKey gap⟩

theorem counted_candidate (snapshot : PolicySnapshot count) (winner : Action count.word.toNat)
    (copies : Nat) (positive : 1 ≤ copies) (fits : copies ≤ 1999)
    (finite : ∀ action, (snapshot.values.get action).Finite)
    (leads : numerical32 (snapshot.values.get winner) = numerical32 (repeatSum stepWord copies))
    (trails : ∀ action, action ≠ winner → ∃ fewer, fewer ≤ copies ∧
      numerical32 (snapshot.values.get action) ≤
        numerical32 (repeatSum (freshChain .discounted 1) fewer)) :
    snapshot.candidates = [winner] ∧ ∀ rng, (snapshot.greedy rng).1 = winner := by
  have once := fresh_word .discounted 1
  refine margin_candidate snapshot winner stepWord copies small_step.1 step_nonneg step_bound
    fits finite leads fun action other => ?_
  obtain ⟨fewer, order, below⟩ := trails action other
  exact ⟨freshChain .discounted 1, fewer, once.1, once.2.1, once.2.2, Nat.le_trans order fits,
    below, recent_leads copies fewer 1 le_rfl positive (nat_223_lt_250 order positive)⟩

theorem stale_candidate (snapshot : PolicySnapshot count) (earlier : Action count.word.toNat)
    (age : Nat) (old : 15 ≤ age) (near : age ≤ 80)
    (finite : ∀ action, (snapshot.values.get action).Finite)
    (top : ∀ action, numerical32 (snapshot.values.get action) ≤
      numerical32 (repeatSum (freshChain .discounted age) 1))
    (second : numerical32 (snapshot.values.get earlier) =
      numerical32 (repeatSum (freshChain .discounted (age + 1)) 1)) :
    earlier ∈ snapshot.candidates := by
  obtain ⟨⟨best, bestIs⟩, keys⟩ := best_bounds snapshot finite
  have bestFinite : snapshot.best.Finite := bestIs ▸ finite best
  have upper : numerical32 snapshot.best ≤ numerical32 (freshChain .discounted age) := by
    rw [bestIs, ← repeatSum_one _ (fresh_word .discounted age).1]
    exact top best
  have lower : numerical32 (snapshot.values.get earlier) ≤ numerical32 snapshot.best :=
    (numerical32_order _ _ (finite earlier) bestFinite).mpr (keys earlier)
  rw [repeatSum_one _ (fresh_word .discounted (age + 1)).1] at second
  have step := (fresh_step age near).1
  have far := Nat.add_sub_of_le old ▸ freshChain_antitone .discounted 15 (age - 15)
  have high := (fresh_bounds 15 (by decide)).2
  rw [tcC.1.1.1.1.2.2.1] at high
  have nonneg := (fresh_word .discounted (age + 1)).2.1
  have hPowHi := pow_le_pow_left₀ tcC.1.1.2.1.2.1 tcC.2.2.2.1 15
  have h15Hi : (89101 / 100000 : ℚ) ^ 15 * (13743900 * (1 / 274877906944)) ≤ 886 / 100000000 :=
    qle (qmul_r hPowHi (by rw [← step_value_rat]; exact step_nonneg)) tcC.2.2.2.2.1
  have hAgeHi : numerical32 (freshChain .discounted age) ≤ 886 / 100000000 :=
    qle far (qle high h15Hi)
  have hBestNn : 0 ≤ numerical32 snapshot.best := qle nonneg (second ▸ lower)
  have hSubLt : |numerical32 snapshot.best - numerical32 tieWindow| < (2 : ℚ) ^ (-3 : Int) := by
    rw [tcC.1.1.1.2.1.2]
    have hBestAbs : |numerical32 snapshot.best| ≤ 886 / 100000000 := by
      rw [abs_of_nonneg hBestNn]
      exact qle upper hAgeHi
    have hTieAbs : |numerical32 tieWindow| = 8796093 * (1 / 8796093022208) := by
      rw [tie_value_rat]
      exact abs_of_nonneg tcC.1.2.1.1.1.2
    exact qle_lt (qle (abs_sub _ _) (qadd hBestAbs (le_of_eq hTieAbs))) tcC.2.2.2.2.2.1
  obtain ⟨gapFinite, gapNear⟩ := binary32_sub_finite_strict_error snapshot.best tieWindow
    bestFinite tie_fin_tc (-3) neg3_le_33_tc hSubLt
  rw [tcC.1.1.1.2.2.1, tie_value_rat] at gapNear
  rw [PolicySnapshot.candidates_def]
  dsimp only
  refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨finite_not_isNaN gapFinite,
    finite_not_isNaN (finite earlier), ?_⟩⟩
  apply (numerical32_order _ _ gapFinite (finite earlier)).mp
  have hGap := q_ge_of_abs_sub gapNear
  have hCut : (1 - 89099 / 100000 : ℚ) * numerical32 (freshChain .discounted age) ≤
      8796093 * (1 / 8796093022208) - 1 / 268435456 :=
    qle (qmul_l hAgeHi tcC.1.2.1.1.1.1) tcC.2.2.2.2.2.2.1
  have hMid : numerical32 (freshChain .discounted age) - 8796093 * (1 / 8796093022208) +
      1 / 268435456 ≤ (89099 / 100000 : ℚ) * numerical32 (freshChain .discounted age) := by
    rw [sub_mul, one_mul, sub_le_sub_iff] at hCut
    rw [sub_add_eq_add_sub, sub_le_iff_le_add']
    exact hCut
  rw [second]
  exact qle hGap (qle (add_le_add_left (sub_le_sub_right upper _) _) (qle hMid step))

end Candidate

section Shared

variable {dimension : Dimension}

def shared (frame laid : ActiveSet dimension) : Nat :=
  frame.indices.countP fun slot => decide (slot ∈ laid.indices)

theorem shared_le (frame laid : ActiveSet dimension) :
    shared frame laid ≤ frame.indices.length :=
  List.countP_le_length

theorem shared_self (frame : ActiveSet dimension) :
    shared frame frame = frame.indices.length :=
  List.countP_eq_length.mpr fun _ member => decide_eq_true member

end Shared

section Run

open AcornVerif.CurrentFirstCredit AcornVerif.CurrentExplorer AcornVerif.CurrentGridWorld

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {dimension : Dimension} {planning : PlanningSelection}

theorem loop_fresh (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (laid : Nat) :
    ∀ gap : Nat, gap ≤ 80 →
      agent.clock.toNat + (laid + 1 + gap) ≤ config.tester.maturity →
      (∀ earlier, earlier < laid + 1 + gap →
        (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero) →
      (∀ earlier, earlier < laid + 1 + gap →
        (laidAt agent world start earlier).features.indices.length ≤ 1999) →
      (∀ other, other < laid + 1 + gap → other ≠ laid →
        laid ≤ other + creditReach .discounted →
        Kernel.actionAt world (executedAgent agent) start other ≠
          Kernel.actionAt world (executedAgent agent) start laid) →
      Fresh .discounted
        (controlOf (Kernel.memoryAt world (executedAgent agent) start (laid + 1 + gap)))
        (laidAt agent world start laid).row (laidAt agent world start laid).features gap := by
  intro gap
  induction gap with
  | zero =>
    intro _ young silent fits once
    obtain ⟨ctrlLaid, equation⟩ := loop_silent primitive perStep agent [] quiet ctrl world
      start laid young silent fits
    rw [List.nil_append] at ctrlLaid
    change Fresh .discounted
      (controlOf (Kernel.memoryAt world (executedAgent agent) start (laid + 1))) _ _ 0
    rw [equation]
    refine fresh_laid ctrlLaid _ _ (fits laid (Nat.lt_succ_self laid)) fun slot => ?_
    exact (ctrlQuiet_dormant ctrlLaid _ slot (unlaid_window agent world start laid _ _ slot
      fun earlier early within same => absurd (same.trans (laidAt_row agent world start laid))
        (once earlier (Nat.lt_succ_of_lt early) (Nat.ne_of_lt early) within))).1
  | succ gap ih =>
    intro near young silent fits once
    have hPrev : laid + 1 + gap < laid + 1 + (gap + 1) := Nat.lt_succ_self _
    have before := ih (Nat.le_of_succ_le near)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) young)
      (fun earlier early => silent earlier (Nat.lt_trans early hPrev))
      (fun earlier early => fits earlier (Nat.lt_trans early hPrev))
      (fun other early apart within => once other (Nat.lt_trans early hPrev) apart within)
    obtain ⟨ctrlHere, equation⟩ := loop_silent primitive perStep agent [] quiet ctrl world
      start (laid + 1 + gap) young silent fits
    rw [List.nil_append] at ctrlHere
    change Fresh .discounted
      (controlOf (Kernel.memoryAt world (executedAgent agent) start (laid + 1 + gap + 1))) _ _
      (gap + 1)
    rw [equation]
    refine fresh_after ctrlHere _ _ _ _ gap before ?_
      (freshChain_above .discounted (gap + 1) near)
    rw [laidAt_row, laidAt_row]
    exact once (laid + 1 + gap) hPrev
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self laid) (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_add_right laid 1)
        (Nat.le_trans (Nat.le_add_right _ gap) (Nat.le_add_right _ _)))

theorem loop_totals (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999) :
    (∀ earlier age, earlier + age = last →
      numerical32 (traceTotal
          (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1))) frame
          (Kernel.actionAt world (executedAgent agent) start earlier)) =
        numerical32 (repeatSum (freshChain .discounted age) (frame.indices.countP fun slot =>
          decide (slot ∈ (laidAt agent world start earlier).features.indices)))) ∧
      ∀ action, (∀ earlier, earlier < last + 1 →
          Kernel.actionAt world (executedAgent agent) start earlier ≠ action) →
        (traceTotal (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1)))
          frame action).isZero = true := by
  obtain ⟨-, ctrlPaid⟩ := loop_quiet primitive perStep agent [] quiet ctrl world start
    (last + 1) young silent fits
  rw [List.nil_append] at ctrlPaid
  refine ⟨fun earlier age sum => ?_, fun action untaken => ?_⟩
  · subst sum
    have hSwap : earlier + 1 + age = earlier + age + 1 := Nat.add_right_comm earlier 1 age
    have fresh := loop_fresh primitive perStep agent quiet ctrl world start earlier age
      (Nat.le_trans (Nat.le_add_left age earlier) near) (hSwap.symm ▸ young)
      (fun other early => silent other (hSwap ▸ early))
      (fun other early => fits other (hSwap ▸ early))
      (fun other early apart _ => distinct other earlier (hSwap ▸ early)
        (Nat.lt_succ_of_le (Nat.le_add_right earlier age)) apart)
    rw [laidAt_row, hSwap] at fresh
    exact fresh_total ctrlPaid _ _ age fresh frame fitsFrame
  · exact unlaid_total ctrlPaid frame action fun held _ =>
      unlaid_window agent world start (last + 1) _ action held
        fun earlier early _ same => absurd same (untaken earlier early)

theorem paid_candidates (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (paid : Nat)
    (young : agent.clock.toNat + paid < config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent agent) start paid).reward = .one)
    (fits : ∀ earlier, earlier < paid →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999)
    (epsilon : SwiftTd.ExploreRate) :
    ((controlOf (Kernel.memoryAt world (executedAgent agent) start (paid + 1))).snapshot frame
        epsilon).candidates =
      (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start paid)) frame
        epsilon).candidates := by
  obtain ⟨-, ctrlPaid⟩ := loop_quiet primitive perStep agent [] quiet ctrl world start paid
    (Nat.le_of_lt young) silent fits
  rw [List.nil_append] at ctrlPaid
  rw [loop_paid primitive perStep agent world start paid young pays]
  exact reward_candidates ctrlPaid _ _ frame fitsFrame epsilon

theorem leading_candidate (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999)
    (taken : Nat) (early : taken ≤ last)
    (alone : Leads (freshChain .discounted (last - taken))
      (shared frame (laidAt agent world start taken).features) .zero 0)
    (margin : ∀ other, other ≤ last → other ≠ taken →
      Leads (freshChain .discounted (last - taken))
        (shared frame (laidAt agent world start taken).features)
        (freshChain .discounted (last - other))
        (shared frame (laidAt agent world start other).features))
    (epsilon : SwiftTd.ExploreRate) :
    (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1))) frame
        epsilon).candidates = [Kernel.actionAt world (executedAgent agent) start taken] ∧
      ∀ rng, ((tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start
        (last + 1))) frame epsilon).greedy rng).1 =
          Kernel.actionAt world (executedAgent agent) start taken := by
  obtain ⟨-, ctrlPaid⟩ := loop_quiet primitive perStep agent [] quiet ctrl world start
    (last + 1) young silent fits
  rw [List.nil_append] at ctrlPaid
  obtain ⟨totals, untaken⟩ := loop_totals primitive perStep agent quiet ctrl world start last
    near young silent fits distinct frame fitsFrame
  have word := fresh_word .discounted
  have counted : ∀ laid : ActiveSet dimension, shared frame laid ≤ 1999 :=
    fun laid => Nat.le_trans (shared_le frame laid) fitsFrame
  refine margin_candidate _ _ (freshChain .discounted (last - taken))
    (shared frame (laidAt agent world start taken).features) (word _).1 (word _).2.1
    (word _).2.2 (counted _) (fun action => ?_) ?_ fun action other => ?_
  · rw [tracePolicy_value]
    exact (traces_sum_small ctrlPaid action frame.indices fitsFrame).1.1
  · rw [tracePolicy_value]
    exact totals taken (last - taken) (Nat.add_sub_of_le early)
  · rw [tracePolicy_value]
    by_cases once : ∃ earlier, earlier < last + 1 ∧
        Kernel.actionAt world (executedAgent agent) start earlier = action
    · obtain ⟨earlier, before, rfl⟩ := once
      have hLe : earlier ≤ last := Nat.le_of_lt_succ before
      have apart : earlier ≠ taken := fun same => other (by rw [same])
      exact ⟨freshChain .discounted (last - earlier),
        shared frame (laidAt agent world start earlier).features, (word _).1, (word _).2.1,
        (word _).2.2, counted _, le_of_eq (totals earlier (last - earlier) (Nat.add_sub_of_le hLe)),
        margin earlier hLe apart⟩
    · refine ⟨.zero, 0, zero_fin_tc, le_of_eq zero_value.symm, ?_, Nat.zero_le _, ?_, alone⟩
      · rw [zero_value, tcC.1.1.1.1.1.1]
        exact tcC.1.1.1.2.2.2.2
      · rw [zero_reads (untaken action fun earlier before same =>
            once ⟨earlier, before, same⟩),
          repeatSum_zero, zero_value]

theorem first_choice_leading (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) < config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent agent) start (last + 1)).reward = .one)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (fitsNext : (laidAt agent world start (last + 2)).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (taken : Nat) (early : taken ≤ last)
    (alone : Leads (freshChain .discounted (last - taken))
      (shared (laidAt agent world start (last + 2)).features
        (laidAt agent world start taken).features) .zero 0)
    (margin : ∀ other, other ≤ last → other ≠ taken →
      Leads (freshChain .discounted (last - taken))
        (shared (laidAt agent world start (last + 2)).features
          (laidAt agent world start taken).features)
        (freshChain .discounted (last - other))
        (shared (laidAt agent world start (last + 2)).features
          (laidAt agent world start other).features))
    (unserved : ((explorerOf agent.control).after (last + 2)).run.bind ExploratoryRun.serve =
      none)
    (calm : (beginExploration interface.actions declaredRate
      ((explorerOf agent.control).after (last + 2)).rng).1 = none) :
    Kernel.actionAt world (executedAgent agent) start (last + 2) =
      Kernel.actionAt world (executedAgent agent) start taken := by
  have chosen := first_choice primitive perStep declared agent [] quiet ctrl world start
    (last + 1) young silent pays fits fitsNext
  have greedy := Explorer.stepOver_greedy ((explorerOf agent.control).after (last + 2))
    (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1)))
      (laidAt agent world start (last + 2)).features declaredRate) unserved calm
  have candidate := (leading_candidate primitive perStep agent quiet ctrl world start last near
    (Nat.le_of_lt young) silent fits distinct (laidAt agent world start (last + 2)).features
    fitsNext taken early alone margin declaredRate).2
  rw [chosen, greedy]
  exact candidate _

theorem recent_candidate (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999)
    (shares : 1 ≤ shared frame (laidAt agent world start last).features)
    (most : ∀ earlier, earlier < last →
      223 * shared frame (laidAt agent world start earlier).features <
        250 * shared frame (laidAt agent world start last).features)
    (epsilon : SwiftTd.ExploreRate) :
    (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1))) frame
        epsilon).candidates = [Kernel.actionAt world (executedAgent agent) start last] ∧
      ∀ rng, ((tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start
        (last + 1))) frame epsilon).greedy rng).1 =
          Kernel.actionAt world (executedAgent agent) start last := by
  refine leading_candidate primitive perStep agent quiet ctrl world start last near young silent
    fits distinct frame fitsFrame last le_rfl ?_ (fun other before apart => ?_) epsilon
  · rw [Nat.sub_self]
    exact own_alone 0 _ (Nat.zero_le 14) shares
  · rw [Nat.sub_self]
    have hLt : other < last := Nat.lt_of_le_of_ne before apart
    exact recent_leads _ _ (last - other) (Nat.sub_pos_of_lt hLt) shares (most other hLt)

theorem overlap_candidate (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999)
    (most : 223 * frame.indices.length <
      250 * shared frame (laidAt agent world start last).features)
    (epsilon : SwiftTd.ExploreRate) :
    (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1))) frame
        epsilon).candidates = [Kernel.actionAt world (executedAgent agent) start last] ∧
      ∀ rng, ((tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start
        (last + 1))) frame epsilon).greedy rng).1 =
          Kernel.actionAt world (executedAgent agent) start last :=
  recent_candidate primitive perStep agent quiet ctrl world start last near young silent fits
    distinct frame fitsFrame
    (Nat.pos_of_ne_zero fun hz => by
      rw [hz, Nat.mul_zero] at most
      exact Nat.not_lt_zero _ most)
    (fun earlier _ =>
      Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left 223
          (shared_le frame (laidAt agent world start earlier).features)) most)
    epsilon

theorem last_candidate (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999)
    (shares : 1 ≤ frame.indices.countP fun slot =>
      decide (slot ∈ (laidAt agent world start last).features.indices))
    (most : ∀ earlier, earlier < last →
      (frame.indices.countP fun slot =>
        decide (slot ∈ (laidAt agent world start earlier).features.indices)) ≤
      frame.indices.countP fun slot =>
        decide (slot ∈ (laidAt agent world start last).features.indices))
    (epsilon : SwiftTd.ExploreRate) :
    (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1))) frame
        epsilon).candidates = [Kernel.actionAt world (executedAgent agent) start last] ∧
      ∀ rng, ((tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start
        (last + 1))) frame epsilon).greedy rng).1 =
          Kernel.actionAt world (executedAgent agent) start last :=
  recent_candidate primitive perStep agent quiet ctrl world start last near young silent fits
    distinct frame fitsFrame shares
    (fun earlier before => nat_223_lt_250 (most earlier before) shares)
    epsilon

theorem first_choice_recent (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) < config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent agent) start (last + 1)).reward = .one)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (fitsNext : (laidAt agent world start (last + 2)).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (shares : 1 ≤ shared (laidAt agent world start (last + 2)).features
      (laidAt agent world start last).features)
    (most : ∀ earlier, earlier < last →
      223 * shared (laidAt agent world start (last + 2)).features
          (laidAt agent world start earlier).features <
        250 * shared (laidAt agent world start (last + 2)).features
          (laidAt agent world start last).features)
    (unserved : ((explorerOf agent.control).after (last + 2)).run.bind ExploratoryRun.serve =
      none)
    (calm : (beginExploration interface.actions declaredRate
      ((explorerOf agent.control).after (last + 2)).rng).1 = none) :
    Kernel.actionAt world (executedAgent agent) start (last + 2) =
      Kernel.actionAt world (executedAgent agent) start last := by
  have chosen := first_choice primitive perStep declared agent [] quiet ctrl world start
    (last + 1) young silent pays fits fitsNext
  have greedy := Explorer.stepOver_greedy ((explorerOf agent.control).after (last + 2))
    (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1)))
      (laidAt agent world start (last + 2)).features declaredRate) unserved calm
  have candidate := (recent_candidate primitive perStep agent quiet ctrl world start last near
    (Nat.le_of_lt young) silent fits distinct (laidAt agent world start (last + 2)).features
    fitsNext shares most declaredRate).2
  rw [chosen, greedy]
  exact candidate _

theorem first_choice_last (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) < config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent agent) start (last + 1)).reward = .one)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (fitsNext : (laidAt agent world start (last + 2)).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (shares : 1 ≤ (laidAt agent world start (last + 2)).features.indices.countP fun slot =>
      decide (slot ∈ (laidAt agent world start last).features.indices))
    (most : ∀ earlier, earlier < last →
      ((laidAt agent world start (last + 2)).features.indices.countP fun slot =>
        decide (slot ∈ (laidAt agent world start earlier).features.indices)) ≤
      (laidAt agent world start (last + 2)).features.indices.countP fun slot =>
        decide (slot ∈ (laidAt agent world start last).features.indices))
    (unserved : ((explorerOf agent.control).after (last + 2)).run.bind ExploratoryRun.serve =
      none)
    (calm : (beginExploration interface.actions declaredRate
      ((explorerOf agent.control).after (last + 2)).rng).1 = none) :
    Kernel.actionAt world (executedAgent agent) start (last + 2) =
      Kernel.actionAt world (executedAgent agent) start last :=
  first_choice_recent primitive perStep declared agent quiet ctrl world start last near young
    silent pays fits fitsNext distinct shares
    (fun earlier before => nat_223_lt_250 (most earlier before) shares)
    unserved calm

theorem own_candidate (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (last : Nat) (near : last ≤ 80)
    (young : agent.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world (executedAgent agent) start one ≠
        Kernel.actionAt world (executedAgent agent) start two)
    (taken : Nat) (early : taken ≤ last) (recent : last ≤ taken + 14)
    (holds : 1 ≤ (laidAt agent world start taken).features.indices.length)
    (later : ∀ more, 1 ≤ more → taken + more ≤ last →
      shared (laidAt agent world start taken).features
          (laidAt agent world start (taken + more)).features * 100 ^ more ≤
        89 ^ more * ((laidAt agent world start taken).features.indices.length - 1))
    (epsilon : SwiftTd.ExploreRate) :
    (tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start (last + 1)))
        (laidAt agent world start taken).features epsilon).candidates =
          [Kernel.actionAt world (executedAgent agent) start taken] ∧
      ∀ rng, ((tracePolicy (controlOf (Kernel.memoryAt world (executedAgent agent) start
        (last + 1))) (laidAt agent world start taken).features epsilon).greedy rng).1 =
          Kernel.actionAt world (executedAgent agent) start taken := by
  have hSub14 : last - taken ≤ 14 := Nat.sub_le_of_le_add (Nat.add_comm taken 14 ▸ recent)
  refine leading_candidate primitive perStep agent quiet ctrl world start last near young silent
    fits distinct _ (fits taken (Nat.lt_succ_of_le early)) taken early ?_
    (fun other before apart => ?_) epsilon
  · rw [shared_self]
    exact own_alone _ _ hSub14 holds
  · rw [shared_self]
    rcases Nat.lt_or_gt_of_ne apart with below | above
    · have lead := earlier_leads (last - taken) (taken - other)
        (laidAt agent world start taken).features.indices.length
        (shared (laidAt agent world start taken).features (laidAt agent world start other).features)
        hSub14 (Nat.sub_pos_of_lt below) holds (shared_le _ _)
      have hSum : last - taken + (taken - other) = last - other := by
        rw [← Nat.add_sub_assoc (Nat.le_of_lt below), Nat.sub_add_cancel early]
      rwa [hSum] at lead
    · have hAdd : taken + (other - taken) = other := Nat.add_sub_of_le (Nat.le_of_lt above)
      have share := later (other - taken) (Nat.sub_pos_of_lt above) (hAdd.symm ▸ before)
      rw [hAdd] at share
      have hWithin : other - taken ≤ last - taken := Nat.sub_le_sub_right before taken
      have lead := later_leads (last - taken) (other - taken) _ _ hSub14
        (Nat.sub_pos_of_lt above) hWithin holds share
      have hDiff : last - taken - (other - taken) = last - other := by
        rw [Nat.sub_sub, hAdd]
      rwa [hDiff] at lead

end Run

end AcornVerif.CurrentTraceCounts
