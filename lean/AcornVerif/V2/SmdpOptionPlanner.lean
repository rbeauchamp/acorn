module

public import AcornPrimitives.AmortizedPlanner
public import AcornPrimitives.LatentActionModel
public import AcornPrimitives.SmdpOptionPlanner
public import AcornVerif.Intent.OneStream
public import AcornVerif.PortableActivationError
public import AcornVerif.V2.ModelPlanWorlds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public section

namespace AcornVerif.V2.SmdpOptionPlanner

open Acorn Acorn.Checkpoint
open Acorn.V2 Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError AcornVerif.Intent
open AcornVerif.V2.ModelPlanWorlds
open Float.Model (Format UnpackedFloat)

private theorem qtr {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem qel {a b c : ℚ} (h1 : a = b) (h2 : b ≤ c) : a ≤ c := le_of_eq_of_le h1 h2
private theorem qle {a b c : ℚ} (h1 : a ≤ b) (h2 : b = c) : a ≤ c := le_of_le_of_eq h1 h2
private theorem qadd {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem qadd_l {a b c : ℚ} (h : a ≤ b) : a + c ≤ b + c := add_le_add h le_rfl
private theorem qadd_r {a b c : ℚ} (h : b ≤ c) : a + b ≤ a + c := add_le_add le_rfl h
private theorem qmul_l {a b c : ℚ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private theorem qmul_r {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private theorem qmul {a b c d : ℚ} : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d := mul_le_mul
private theorem qmul_nn {a b : ℚ} : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := mul_nonneg
private theorem q0le1 : (0 : ℚ) ≤ 1 := zero_le_one
private theorem q0le2 : (0 : ℚ) ≤ 2 := zero_le_two
private theorem q0lt2 : (0 : ℚ) < 2 := two_pos
private theorem q1le2 : (1 : ℚ) ≤ 2 := one_le_two
private theorem q1lt2 : (1 : ℚ) < 2 := one_lt_two
private theorem q2ne0 : (2 : ℚ) ≠ 0 := two_ne_zero
private theorem qabs_nn (a : ℚ) : 0 ≤ |a| := abs_nonneg a
private theorem qabs_of_nn {a : ℚ} : 0 ≤ a → |a| = a := abs_of_nonneg
private theorem qabs_of_pos {a : ℚ} : 0 < a → |a| = a := abs_of_pos
private theorem qabs_mul (a b : ℚ) : |a * b| = |a| * |b| := abs_mul a b
private theorem qabs_add (a b : ℚ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem qabs_sub (a b : ℚ) : |a - b| ≤ |a| + |b| := abs_sub a b
private theorem qabs_le {a b : ℚ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le
private theorem qabs_zero : |(0 : ℚ)| = 0 := abs_zero
private theorem qabs_one : |(1 : ℚ)| = 1 := abs_one
private theorem qabs_sub_comm (a b : ℚ) : |a - b| = |b - a| := abs_sub_comm a b
private theorem qsub_self (a : ℚ) : a - a = 0 := sub_self a
private theorem qsub_nn {a b : ℚ} : 0 ≤ a - b ↔ b ≤ a := sub_nonneg
private theorem qsub_np {a b : ℚ} : a - b ≤ 0 ↔ a ≤ b := sub_nonpos
private theorem qsub_le_self (a : ℚ) {b : ℚ} : 0 ≤ b → a - b ≤ a := sub_le_self a
private theorem qsub_le_sub {a b c d : ℚ} : a ≤ b → c ≤ d → a - d ≤ b - c := sub_le_sub
private theorem qsub_le_sub_r {a b : ℚ} (h : a ≤ b) (c : ℚ) : a - c ≤ b - c := sub_le_sub_right h c
private theorem qone_mul (a : ℚ) : 1 * a = a := one_mul a
private theorem qmul_one (a : ℚ) : a * 1 = a := mul_one a
private theorem qmul_zero (a : ℚ) : a * 0 = 0 := mul_zero a
private theorem qzero_mul (a : ℚ) : 0 * a = 0 := zero_mul a
private theorem qle_of_lt {a b : ℚ} : a < b → a ≤ b := le_of_lt
private theorem qlt_of_eq_lt {a b c : ℚ} : a = b → b < c → a < c := lt_of_eq_of_lt
private theorem qlt_of_lt_le {a b c : ℚ} : a < b → b ≤ c → a < c := lt_of_lt_of_le
private theorem qlt_of_le_ne {a b : ℚ} : a ≤ b → a ≠ b → a < b := lt_of_le_of_ne
private theorem q2_pos (k : Int) : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos q0lt2 k
private theorem q2_nn (k : Int) : (0 : ℚ) ≤ (2 : ℚ) ^ k := (q2_pos k).le
private theorem q2_le {a b : Int} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  zpow_le_zpow_right₀ q1le2 h
private theorem q2_le_dec {a b : Int} (h : decide (a ≤ b) = true := by rfl) :
    (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b := q2_le (of_decide_eq_true h)
private theorem q2_lt_dec {a b : Int} (h : decide (a < b) = true := by rfl) :
    (2 : ℚ) ^ a < (2 : ℚ) ^ b := (zpow_lt_zpow_iff_right₀ q1lt2).mpr (of_decide_eq_true h)
private theorem rtr {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem rel {a b c : ℝ} (h1 : a = b) (h2 : b ≤ c) : a ≤ c := le_of_eq_of_le h1 h2
private theorem rle {a b c : ℝ} (h1 : a ≤ b) (h2 : b = c) : a ≤ c := le_of_le_of_eq h1 h2
private theorem radd {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem rmul_l {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private theorem rmul {a b c d : ℝ} : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d := mul_le_mul
private theorem rmul_nn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := mul_nonneg
private theorem r0le1 : (0 : ℝ) ≤ 1 := zero_le_one
private theorem r0le2 : (0 : ℝ) ≤ 2 := zero_le_two
private theorem r0lt2 : (0 : ℝ) < 2 := two_pos
private theorem rabs_nn (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private theorem rabs_mul (a b : ℝ) : |a * b| = |a| * |b| := abs_mul a b
private theorem rabs_le {a b : ℝ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le
private theorem rsub_nn {a b : ℝ} : 0 ≤ a - b ↔ b ≤ a := sub_nonneg
private theorem rsub_np {a b : ℝ} : a - b ≤ 0 ↔ a ≤ b := sub_nonpos
private theorem rsub_le_self (a : ℝ) {b : ℝ} : 0 ≤ b → a - b ≤ a := sub_le_self a
private theorem rmul_one (a : ℝ) : a * 1 = a := mul_one a
private theorem rle_of_lt {a b : ℝ} : a < b → a ≤ b := le_of_lt
private theorem rc_0 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
private theorem rc_1 : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
private theorem rc_neg (a : ℚ) : ((-a : ℚ) : ℝ) = -(a : ℝ) := Rat.cast_neg a
private theorem rc_sub (a b : ℚ) : ((a - b : ℚ) : ℝ) = (a : ℝ) - (b : ℝ) := Rat.cast_sub a b
private theorem rc_mul (a b : ℚ) : ((a * b : ℚ) : ℝ) = (a : ℝ) * (b : ℝ) := Rat.cast_mul a b
private theorem rc_div (a b : ℚ) : ((a / b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := Rat.cast_div a b
private theorem rc_abs (a : ℚ) : ((|a| : ℚ) : ℝ) = |(a : ℝ)| := Rat.cast_abs a
private theorem rc_le {a b : ℚ} : (a : ℝ) ≤ (b : ℝ) ↔ a ≤ b := Rat.cast_le
private theorem rc_lt {a b : ℚ} : (a : ℝ) < (b : ℝ) ↔ a < b := Rat.cast_lt
private theorem rc_nn {a : ℚ} : (0 : ℝ) ≤ (a : ℝ) ↔ 0 ≤ a := Rat.cast_nonneg
private theorem rc_pos {a : ℚ} : (0 : ℝ) < (a : ℝ) ↔ 0 < a := Rat.cast_pos
private theorem rc_inj {a b : ℚ} : (a : ℝ) = (b : ℝ) ↔ a = b := Rat.cast_inj
private theorem r_zpow_cast (n : Int) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n :=
  (Rat.cast_zpow (2 : ℚ) n).trans (congrArg (· ^ n) (Rat.cast_ofNat (α := ℝ) 2))
private theorem real_quad_err {s sr e : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsr0 : 0 < sr) (hsr1 : sr < 1) (he : |s - sr| ≤ e) (he0 : 0 ≤ e) :
    |s * (1 - s) - sr * (1 - sr)| ≤ e := by
  have hD : |1 - s - sr| ≤ 1 := by
    refine rabs_le.mpr ⟨?_, rtr (rsub_le_self _ (rle_of_lt hsr0)) (rsub_le_self _ hs0)⟩
    rw [sub_sub, le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add, one_add_one_eq_two]
    exact rle (radd hs1 (rle_of_lt hsr1)) one_add_one_eq_two
  have hId : s * (1 - s) - sr * (1 - sr) = (s - sr) * (1 - s - sr) := by
    rw [mul_sub sr 1 sr, rmul_one, sub_mul, mul_sub s (1 - s) sr,
      mul_sub sr (1 - s) sr, mul_sub sr 1 s, rmul_one,
      mul_comm sr s, sub_right_comm sr (s * sr) (sr * sr), sub_sub_sub_cancel_right]
  exact rel ((congrArg (fun x : ℝ => |x|) hId).trans (rabs_mul _ _))
    (rle (rmul he hD (rabs_nn _) he0) (rmul_one _))
private theorem real_sech_err {t tr e : ℝ} (htlo : -1 ≤ t) (hthi : t ≤ 1)
    (htrlo : -1 < tr) (htrhi : tr < 1) (he : |t - tr| ≤ e) (he0 : 0 ≤ e) :
    |(1 - t * t) - (1 - tr ^ 2)| ≤ e * 2 := by
  have hS : |t + tr| ≤ 2 := rabs_le.mpr
    ⟨rel ((congrArg Neg.neg one_add_one_eq_two.symm).trans (neg_add (1 : ℝ) 1))
      (radd htlo (rle_of_lt htrlo)),
     rle (radd hthi (rle_of_lt htrhi)) one_add_one_eq_two⟩
  have hId : (1 - t * t) - (1 - tr ^ 2) = -(t - tr) * (t + tr) := by
    rw [sub_sub_sub_cancel_left, ← sq, neg_mul, mul_comm (t - tr), ← sq_sub_sq, neg_sub]
  exact rel ((congrArg (fun x : ℝ => |x|) hId).trans ((rabs_mul _ _).trans
    (congrArg (· * |t + tr|) (abs_neg _)))) (rmul he hS (rabs_nn _) he0)
private theorem real_tr_sq_bounds {tr : ℝ} (hlo : -1 < tr) (hhi : tr < 1) :
    0 ≤ tr ^ 2 ∧ tr ^ 2 ≤ 1 :=
  have hA : |tr| ≤ 1 := rabs_le.mpr ⟨rle_of_lt hlo, rle_of_lt hhi⟩
  ⟨sq_nonneg _,
    rel ((sq_abs tr).symm.trans (sq _)) (rle (rmul hA hA (rabs_nn _) r0le1) (one_mul _))⟩
private theorem int_max_51 (k : Int) (h : 1 ≤ k) :
    max ((k + 1) + 1 - (53 : Int)) (-1074) = k - 51 := by omega
private theorem int_1_add_sub51 (k : Int) : 1 + (k - 51) = k - 50 := by omega

private theorem smdp_q_all :
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1) ∧
    ((1 : ℚ) * 16760832 * (2 : ℚ) ^ (-24 : Int) = 1023 / 1024) ∧
    ((1023 / 1024 : ℚ) < 1) ∧
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1) ∧
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1) ∧
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64) ∧
    ((1023 / 1024 : ℚ) ≤ 1) ∧
    ((1 / 137438953472 : ℚ) ≤ 1 / 100000000000) ∧
    ((1 : ℚ) + 1 / 100000000000 ≤ 2) ∧
    ((2 : ℚ) ≤ 65536) ∧
    ((1 / 137438953472 : ℚ) + 1 * (1 / 100000000000) ≤ 2 / 100000000000) ∧
    ((1 / 4 : ℚ) + 2 / 100000000000 ≤ 1 / 2) ∧
    ((1 / 137438953472 : ℚ) + 1 * (2 / 100000000000) ≤ 1 / 10000000000) ∧
    ((1 / 4 : ℚ) + 1 / 10000000000 ≤ 1) ∧
    ((1 : ℚ) + 2 / 100000000000 ≤ 3 / 2) ∧
    ((1 : ℚ) + 1 / 10000000000 ≤ 2) ∧
    ((1023 / 1024 : ℚ) * (1 / 4) = 1023 / 4096) ∧
    ((1 / 131072 : ℚ) + 67 / 137438953472 ≤ 1 / 65536) ∧
    ((1 / 2 : ℚ) * (1 / 2) = 1 / 4) ∧
    ((1 / 2 : ℚ) + 1 / 2 = 1) := by norm_num

private theorem smdp_q_all2 :
    ((65 : ℚ) + 66 / 137438953472 ≤ 65536) ∧
    ((65 : ℚ) + 67 / 137438953472 ≤ 128) ∧
    ((1 / 137438953472 : ℚ) + (1 / 137438953472) * 64 = 65 / 137438953472) ∧
    ((65 / 137438953472 : ℚ) + 1 / 137438953472 = 66 / 137438953472) ∧
    ((1 / 137438953472 : ℚ) + 66 / 137438953472 = 67 / 137438953472) ∧
    ((1 / 8388608 : ℚ) + 1 / 137438953472 ≤ 1 / 4194304) ∧
    ((1 / 4194304 : ℚ) + 1 * (1 / 4194304) ≤ 1 / 1048576) ∧
    ((1 / 4194304 : ℚ) + 1 / 34359738368 ≤ 1 / 2097152) ∧
    ((0 : ℚ) ≤ 1 / 34359738368) ∧
    ((0 : ℚ) ≤ 1 / 1048576) ∧
    ((0 : ℚ) ≤ 1 / 2097152) ∧
    ((0 : ℚ) ≤ 1 / 4194304) ∧
    ((0 : ℚ) ≤ 1 / 4) ∧
    ((0 : ℚ) ≤ 65536) ∧
    ((1 : ℚ) + 2 ≤ 3) ∧
    ((3 : ℚ) ≤ 65536) ∧
    ((3 / 2 : ℚ) ≤ 2) ∧
    ((2 : ℚ) * 64 ≤ 65536) ∧
    ((64 : ℚ) + 1 = 65) ∧
    ((-64 : ℚ) ≤ 64) ∧
    ((4 : ℚ)⁻¹ = (2 : ℚ) ^ (-2 : Int)) ∧
    ((1 : ℚ) < (3 / 4 : ℚ) * 2) ∧
    ((0 : ℚ) ≤ 3 / 4) ∧
    ((1 : ℚ) - 1 / 4 = 3 / 4) := by norm_num

private theorem zero32_fin : (Binary32.zero).Finite := of_decide_eq_true rfl
private theorem zero32_val : numerical32 (.zero : Binary32) = 0 := rfl

private theorem one32_val : Binary32.one.Finite ∧ numerical32 .one = 1 :=
  ⟨of_decide_eq_true rfl, smdp_q_all.1⟩

private theorem maxGamma32_val :
    (⟨0x3f7fc000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3f7fc000⟩ = 1023 / 1024 :=
  ⟨of_decide_eq_true rfl, smdp_q_all.2.1⟩

private theorem strictDiscount_bounds (g : StrictDiscount) :
    g.value.Finite ∧ 0 ≤ numerical32 g.value ∧ numerical32 g.value ≤ 1023 / 1024 := by
  have hLo := (numerical32_order strictDiscountRange.lower g.value
    strictDiscountRange.lowerFinite g.legal.1).mpr g.legal.2.1
  have hHi := (numerical32_order g.value strictDiscountRange.upper
    g.legal.1 strictDiscountRange.upperFinite).mpr g.legal.2.2
  change numerical32 .zero ≤ numerical32 g.value at hLo
  change numerical32 g.value ≤ numerical32 ⟨0x3f7fc000⟩ at hHi
  rw [zero32_val] at hLo; rw [maxGamma32_val.2] at hHi
  exact ⟨g.legal.1, hLo, hHi⟩

private theorem discountedCoord_abs_le (bound : StrictDiscount) (x : Binary32)
    (hContains : (discountedCoordRange bound).Contains x) :
    x.Finite ∧ |numerical32 x| ≤ numerical32 bound.value := by
  have hBound := strictDiscount_bounds bound
  have hLo : -bound.value.key ≤ x.key := by
    have h : bound.value.negate.key ≤ x.key := hContains.2.1
    rwa [binary32_negate_key] at h
  have hHi : x.key ≤ bound.value.key := hContains.2.2
  have hMag : x.magnitude ≤ bound.value.magnitude := by
    have hBoundNonneg : (0 : Int) ≤ bound.value.key := bound.legal.2.1
    simp only [Binary32.key_eq_negative] at hLo hHi hBoundNonneg
    cases hx : x.negative <;> cases hb : bound.value.negative <;>
      simp only [hx, hb, Bool.false_eq_true, ↓reduceIte] at hLo hHi hBoundNonneg <;> omega
  have hAbs := (numerical32_magnitude_order x bound.value hContains.1 hBound.1).mpr hMag
  rw [abs_of_nonneg hBound.2.1] at hAbs
  exact ⟨hContains.1, hAbs⟩

theorem optionDiscount_strict_contraction (gamma : StrictDiscount) (d : OptionDiscount gamma) :
    d.value.Finite ∧ 0 ≤ numerical32 d.value ∧ numerical32 d.value ≤ numerical32 gamma.value ∧
      numerical32 gamma.value ≤ 1023 / 1024 ∧ numerical32 d.value < 1 := by
  have hG := strictDiscount_bounds gamma
  have hLo := (numerical32_order (optionDiscountRange gamma).lower d.value
    (optionDiscountRange gamma).lowerFinite d.legal.1).mpr d.legal.2.1
  have hHi := (numerical32_order d.value (optionDiscountRange gamma).upper
    d.legal.1 (optionDiscountRange gamma).upperFinite).mpr d.legal.2.2
  change numerical32 .zero ≤ numerical32 d.value at hLo
  change numerical32 d.value ≤ numerical32 gamma.value at hHi
  rw [zero32_val] at hLo
  exact ⟨d.legal.1, hLo, hHi, hG.2.2, lt_of_le_of_lt (qtr hHi hG.2.2) smdp_q_all.2.2.1⟩

theorem smdpGammaTauTarget_strict_contraction (gamma : StrictDiscount) (termProb : UnitProb)
    (nextGammaTau : OptionDiscount gamma) :
    let out := smdpGammaTauTarget gamma termProb nextGammaTau
    out.value.Finite ∧ 0 ≤ numerical32 out.value ∧
      numerical32 out.value ≤ numerical32 gamma.value ∧
      numerical32 gamma.value ≤ 1023 / 1024 ∧ numerical32 out.value < 1 :=
  optionDiscount_strict_contraction gamma (smdpGammaTauTarget gamma termProb nextGammaTau)

theorem smdpOptionPrediction_finite_and_contractive {d : Nat} {gamma : StrictDiscount}
    (pred : SmdpOptionPrediction d gamma) :
    pred.reward.value.Finite ∧ pred.gammaTau.value.Finite ∧
      0 ≤ numerical32 pred.gammaTau.value ∧
      numerical32 pred.gammaTau.value ≤ numerical32 gamma.value ∧
      numerical32 pred.gammaTau.value ≤ 1023 / 1024 ∧ numerical32 pred.gammaTau.value < 1 ∧
      ∀ i : Fin d, (pred.discountedLatent.get i).value.Finite ∧
        |numerical32 (pred.discountedLatent.get i).value| ≤ numerical32 pred.gammaTau.value ∧
        |numerical32 (pred.discountedLatent.get i).value| < 1 := by
  have hGt := optionDiscount_strict_contraction gamma pred.gammaTau
  refine ⟨pred.reward.legal.1, hGt.1, hGt.2.1, hGt.2.2.1,
    le_trans hGt.2.2.1 hGt.2.2.2.1, hGt.2.2.2.2, fun i => ?_⟩
  have hC := discountedCoord_abs_le pred.gammaTau.toStrictDiscount
    (pred.discountedLatent.get i).value (pred.discountedLatentBound i)
  exact ⟨hC.1, hC.2, lt_of_le_of_lt hC.2 hGt.2.2.2.2⟩

theorem smdpOptionModel_lastGammaTau_contractive {d actionCount : Nat}
    (m : SmdpOptionModel d actionCount) :
    m.gamma.value.Finite ∧ m.lastGammaTau.value.Finite ∧
      0 ≤ numerical32 m.lastGammaTau.value ∧
      numerical32 m.lastGammaTau.value ≤ numerical32 m.gamma.value ∧
      numerical32 m.gamma.value ≤ 1023 / 1024 ∧ numerical32 m.lastGammaTau.value < 1 :=
  let hOpt := optionDiscount_strict_contraction m.gamma
    (OptionDiscount.ofStrictDiscount m.lastGammaTau m.lastGammaTauLe)
  ⟨m.gamma.legal.1, hOpt.1, hOpt.2.1, hOpt.2.2.1, hOpt.2.2.2.1, hOpt.2.2.2.2⟩

@[expose] def SmdpOptionSliceAllFinite {d : Nat} (s : SmdpOptionSlice d) : Prop :=
  (∀ i : Fin d, (s.rewardWeights.get i).value.Finite ∧ (s.gammaTauWeights.get i).value.Finite ∧
    (s.outcomeDiag.get i).value.Finite ∧ (s.outcomeBias.get i).value.Finite ∧
    (s.trace.get i).value.Finite ∧ (s.gammaTauTrace.get i).value.Finite ∧
    (s.outcomeDiagTrace.get i).value.Finite ∧ (s.outcomeBiasTrace.get i).value.Finite) ∧
  s.rewardBias.value.Finite ∧ s.gammaTauBias.value.Finite ∧ s.biasTrace.value.Finite ∧
  s.gammaTauBiasTrace.value.Finite

@[expose] def SmdpPlannerStateAllFinite {cfg : PlannerConfig}
    (s : SmdpPlannerState cfg) : Prop :=
  (∀ a : Fin cfg.model.actionCount,
    (∀ i : Fin cfg.model.latentDim, ((s.transitions.get a).diagWeights.get i).value.Finite ∧
      ((s.transitions.get a).rankIn.get i).value.Finite ∧
      ((s.transitions.get a).rankOut.get i).value.Finite ∧
      ((s.transitions.get a).bias.get i).value.Finite ∧
      ((s.transitions.get a).rewardWeights.get i).value.Finite) ∧
    (s.transitions.get a).rewardBias.value.Finite) ∧
  (∀ o : Fin cfg.model.optionCount,
    (s.smdpOptions.get o).gamma.value.Finite ∧ (s.smdpOptions.get o).lastTraceCoeff.value.Finite ∧
      (s.smdpOptions.get o).lastGammaTau.value.Finite ∧
      ∀ a : Fin cfg.model.actionCount,
        SmdpOptionSliceAllFinite ((s.smdpOptions.get o).slices.get a)) ∧
  (∀ g : Fin cfg.model.gvfCount,
    (∀ i : Fin cfg.model.latentDim, ((s.gvfs.get g).weights.get i).value.Finite ∧
      ((s.gvfs.get g).trace.get i).value.Finite) ∧
    (s.gvfs.get g).bias.value.Finite ∧ (s.gvfs.get g).prediction.value.Finite) ∧
  (∀ q : Fin cfg.queryCapacity, ∀ i : Fin cfg.model.latentDim,
    ((s.queries.entries.get q).latent.get i).value.Finite) ∧
  ((∀ i : Fin cfg.model.latentDim, (s.stateValue.weights.get i).value.Finite ∧
      (s.stateValueTrace.weights.get i).value.Finite) ∧
    s.stateValue.bias.value.Finite ∧ s.stateValueTrace.bias.value.Finite) ∧
  (∀ a : Fin cfg.model.actionCount,
    (∀ i : Fin cfg.model.latentDim, ((s.actionValues.get a).weights.get i).value.Finite ∧
      ((s.actionValueTraces.get a).weights.get i).value.Finite) ∧
    (s.actionValues.get a).bias.value.Finite ∧ (s.actionValueTraces.get a).bias.value.Finite) ∧
  (∀ o : Fin cfg.model.optionCount,
    (∀ i : Fin cfg.model.latentDim, ((s.optionValues.get o).weights.get i).value.Finite) ∧
    (s.optionValues.get o).bias.value.Finite)

theorem smdpPlannerState_allFinite {cfg : PlannerConfig} (s : SmdpPlannerState cfg) :
    SmdpPlannerStateAllFinite s :=
  ⟨fun a => ⟨fun i => ⟨((s.transitions.get a).diagWeights.get i).legal.1,
      ((s.transitions.get a).rankIn.get i).legal.1, ((s.transitions.get a).rankOut.get i).legal.1,
      ((s.transitions.get a).bias.get i).legal.1,
      ((s.transitions.get a).rewardWeights.get i).legal.1⟩,
      (s.transitions.get a).rewardBias.legal.1⟩,
   fun o => ⟨(s.smdpOptions.get o).gamma.legal.1, (s.smdpOptions.get o).lastTraceCoeff.legal.1,
      (s.smdpOptions.get o).lastGammaTau.legal.1, fun a =>
        ⟨fun i => ⟨(((s.smdpOptions.get o).slices.get a).rewardWeights.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).gammaTauWeights.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).outcomeDiag.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).outcomeBias.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).trace.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).gammaTauTrace.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).outcomeDiagTrace.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).outcomeBiasTrace.get i).legal.1⟩,
         ((s.smdpOptions.get o).slices.get a).rewardBias.legal.1,
         ((s.smdpOptions.get o).slices.get a).gammaTauBias.legal.1,
         ((s.smdpOptions.get o).slices.get a).biasTrace.legal.1,
         ((s.smdpOptions.get o).slices.get a).gammaTauBiasTrace.legal.1⟩⟩,
   fun g => ⟨fun i => ⟨((s.gvfs.get g).weights.get i).legal.1,
      ((s.gvfs.get g).trace.get i).legal.1⟩,
      (s.gvfs.get g).bias.legal.1, (s.gvfs.get g).prediction.legal.1⟩,
   fun q i => ((s.queries.entries.get q).latent.get i).legal.1,
   ⟨fun i => ⟨(s.stateValue.weights.get i).legal.1, (s.stateValueTrace.weights.get i).legal.1⟩,
    s.stateValue.bias.legal.1, s.stateValueTrace.bias.legal.1⟩,
   fun a => ⟨fun i => ⟨((s.actionValues.get a).weights.get i).legal.1,
      ((s.actionValueTraces.get a).weights.get i).legal.1⟩,
      (s.actionValues.get a).bias.legal.1, (s.actionValueTraces.get a).bias.legal.1⟩,
   fun o => ⟨fun i => ((s.optionValues.get o).weights.get i).legal.1,
      (s.optionValues.get o).bias.legal.1⟩⟩

theorem smdpOutputs_allFinite {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model)
    (z : LatentVec cfg.model.latentDim) (opt : Fin cfg.model.optionCount)
    (a : Fin cfg.model.actionCount) (policyProbs : Vector UnitProb cfg.model.actionCount) :
    let expPred := ((state.smdpOptions.get opt).expectedPredictCosted z policyProbs).val
    SmdpPlannerStateAllFinite (smdpLearnAndPlan state optionPolicy input).1 ∧
      SmdpPlannerStateAllFinite (smdpDynaBackupStep state optionPolicy) ∧
      ((smdpBellmanTargetCosted state.stateValue
        ((state.smdpOptions.get opt).predictCosted z a).val).val).value.Finite ∧
      expPred.reward.value.Finite ∧ expPred.gammaTau.value.Finite :=
  ⟨smdpPlannerState_allFinite _, smdpPlannerState_allFinite _,
   (smdpBellmanTargetCosted state.stateValue _).val.legal.1,
   ((state.smdpOptions.get opt).expectedPredictCosted z policyProbs).val.reward.legal.1,
   ((state.smdpOptions.get opt).expectedPredictCosted z policyProbs).val.gammaTau.legal.1⟩
@[expose] def smdpGammaTauTargetRat (gamma beta nextGammaTau : ℚ) : ℚ :=
  gamma * (1 - beta) * nextGammaTau + gamma * beta
@[expose] def smdpRewardTargetRat (gamma beta r nextR : ℚ) : ℚ :=
  r + gamma * (1 - beta) * nextR
@[expose] def smdpOutcomeCoordTargetRat (gamma beta zNext nextP : ℚ) : ℚ :=
  gamma * beta * zNext + gamma * (1 - beta) * nextP
theorem smdpGammaTauTargetRat_bounds {gamma beta nextGammaTau : ℚ}
    (hG0 : 0 ≤ gamma) (hGMax : gamma ≤ 1023 / 1024)
    (hB0 : 0 ≤ beta) (hB1 : beta ≤ 1) (hN0 : 0 ≤ nextGammaTau) (hN1 : nextGammaTau ≤ 1) :
    0 ≤ smdpGammaTauTargetRat gamma beta nextGammaTau ∧
      smdpGammaTauTargetRat gamma beta nextGammaTau ≤ gamma ∧
      smdpGammaTauTargetRat gamma beta nextGammaTau ≤ 1023 / 1024 ∧
      smdpGammaTauTargetRat gamma beta nextGammaTau < 1 := by
  dsimp only [smdpGammaTauTargetRat]
  have h1B : 0 ≤ 1 - beta := sub_nonneg.mpr hB1
  have hHi : gamma * (1 - beta) * nextGammaTau + gamma * beta ≤ gamma :=
    qle (qadd_l (qle (qmul_l hN1 (mul_nonneg hG0 h1B)) (mul_one _)))
      (by rw [mul_sub, mul_one, sub_add_cancel])
  exact ⟨add_nonneg (mul_nonneg (mul_nonneg hG0 h1B) hN0) (mul_nonneg hG0 hB0), hHi,
    qtr hHi hGMax, lt_of_le_of_lt (qtr hHi hGMax) smdp_q_all.2.2.1⟩
theorem smdpGammaTauTargetRat_term_cont (gamma nextGammaTau : ℚ) :
    smdpGammaTauTargetRat gamma 1 nextGammaTau = gamma ∧
      smdpGammaTauTargetRat gamma 0 nextGammaTau = gamma * nextGammaTau :=
  ⟨by dsimp only [smdpGammaTauTargetRat]; rw [sub_self, mul_zero, zero_mul, zero_add, mul_one],
   by dsimp only [smdpGammaTauTargetRat]; rw [sub_zero, mul_one, mul_zero, add_zero]⟩
theorem smdpGammaTauTargetRat_contraction {gamma beta e1 e2 : ℚ}
    (hG0 : 0 ≤ gamma) (hB0 : 0 ≤ beta) (hB1 : beta ≤ 1) :
    |smdpGammaTauTargetRat gamma beta e1 - smdpGammaTauTargetRat gamma beta e2| =
        gamma * (1 - beta) * |e1 - e2| ∧
      |smdpGammaTauTargetRat gamma beta e1 - smdpGammaTauTargetRat gamma beta e2| ≤
        gamma * |e1 - e2| := by
  dsimp only [smdpGammaTauTargetRat]
  have h1B : 0 ≤ 1 - beta := sub_nonneg.mpr hB1
  have hEq : gamma * (1 - beta) * e1 + gamma * beta - (gamma * (1 - beta) * e2 + gamma * beta) =
      gamma * (1 - beta) * (e1 - e2) := by rw [add_sub_add_right_eq_sub, ← mul_sub]
  rw [hEq, abs_mul, abs_of_nonneg (mul_nonneg hG0 h1B)]
  exact ⟨rfl, qmul_r (qle (qmul_l (sub_le_self 1 hB0) hG0) (mul_one _)) (abs_nonneg _)⟩
@[expose] def smdpGammaTauUnrollRat (gamma : ℚ) : Nat → ℚ
  | 0 => smdpGammaTauTargetRat gamma 1 0
  | k + 1 => smdpGammaTauTargetRat gamma 0 (smdpGammaTauUnrollRat gamma k)
theorem smdpGammaTauUnrollRat_exact (gamma : ℚ) (k : Nat) :
    smdpGammaTauUnrollRat gamma k = gamma ^ (k + 1) := by
  induction k with
  | zero =>
    dsimp only [smdpGammaTauUnrollRat, smdpGammaTauTargetRat]
    rw [mul_zero, zero_add, mul_one, pow_one]
  | succ k ih =>
    dsimp only [smdpGammaTauUnrollRat, smdpGammaTauTargetRat]
    rw [ih, sub_zero, mul_one, mul_zero, add_zero, ← pow_succ']
theorem smdpGammaTauTargetRat_geometric_fixedPoint {gamma beta : ℚ}
    (hG0 : 0 ≤ gamma) (hG1 : gamma < 1) (hB0 : 0 < beta) (hB1 : beta ≤ 1) :
    let eStar := gamma * beta / (1 - gamma * (1 - beta))
    smdpGammaTauTargetRat gamma beta eStar = eStar ∧ 0 ≤ eStar ∧ eStar ≤ gamma := by
  have hProdLt : gamma * (1 - beta) < 1 :=
    lt_of_le_of_lt (qle (qmul_l (sub_le_self 1 (le_of_lt hB0)) hG0) (mul_one _)) hG1
  have hDenPos : 0 < 1 - gamma * (1 - beta) := sub_pos.mpr hProdLt
  have hDenNe : 1 - gamma * (1 - beta) ≠ 0 := ne_of_gt hDenPos
  dsimp only [smdpGammaTauTargetRat]
  refine ⟨?_, div_nonneg (mul_nonneg hG0 (le_of_lt hB0)) (le_of_lt hDenPos), ?_⟩
  · apply mul_right_cancel₀ hDenNe
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hDenNe,
      mul_sub (gamma * beta) 1, mul_one, mul_comm (gamma * beta) (gamma * (1 - beta)),
      ← add_sub_assoc, add_sub_cancel_left]
  · rw [div_le_iff₀ hDenPos]
    have hNonneg : 0 ≤ gamma * (1 - beta) * (1 - gamma) :=
      mul_nonneg (mul_nonneg hG0 (sub_nonneg.mpr hB1)) (sub_nonneg.mpr (le_of_lt hG1))
    have hDiff : gamma * (1 - beta) * (1 - gamma) =
        gamma * (1 - gamma * (1 - beta)) - gamma * beta := by
      rw [mul_sub (gamma * (1 - beta)), mul_one, mul_sub gamma 1 (gamma * (1 - beta)), mul_one,
        mul_comm (gamma * (1 - beta)) gamma, mul_sub gamma 1 beta, mul_one, sub_right_comm]
    exact sub_nonneg.mp (qle hNonneg hDiff)
theorem smdpRewardTargetRat_exact {gamma beta r r1 r2 : ℚ}
    (hG0 : 0 ≤ gamma) (hB1 : beta ≤ 1) :
    smdpRewardTargetRat gamma 1 r r1 = r ∧ smdpRewardTargetRat gamma 0 r r1 = r + gamma * r1 ∧
      |smdpRewardTargetRat gamma beta r r1 - smdpRewardTargetRat gamma beta r r2| =
        gamma * (1 - beta) * |r1 - r2| := by
  dsimp only [smdpRewardTargetRat]
  refine ⟨by rw [sub_self, mul_zero, zero_mul, add_zero], by rw [sub_zero, mul_one], ?_⟩
  have hEq : r + gamma * (1 - beta) * r1 - (r + gamma * (1 - beta) * r2) =
      gamma * (1 - beta) * (r1 - r2) := by rw [add_sub_add_left_eq_sub, ← mul_sub]
  rw [hEq, abs_mul, abs_of_nonneg (mul_nonneg hG0 (sub_nonneg.mpr hB1))]
theorem smdpOutcomeCoordTargetRat_exact {gamma beta zNext nextP nextGammaTau : ℚ}
    (hG0 : 0 ≤ gamma) (hB0 : 0 ≤ beta) (hB1 : beta ≤ 1)
    (hZ : |zNext| ≤ 1) (hP : |nextP| ≤ nextGammaTau) :
    smdpOutcomeCoordTargetRat gamma 1 zNext nextP = gamma * zNext ∧
      smdpOutcomeCoordTargetRat gamma 0 zNext nextP = gamma * nextP ∧
      smdpOutcomeCoordTargetRat gamma beta 1 nextGammaTau =
        smdpGammaTauTargetRat gamma beta nextGammaTau ∧
      |smdpOutcomeCoordTargetRat gamma beta zNext nextP| ≤
        smdpGammaTauTargetRat gamma beta nextGammaTau := by
  dsimp only [smdpOutcomeCoordTargetRat, smdpGammaTauTargetRat]
  refine ⟨by rw [mul_one, sub_self, mul_zero, zero_mul, add_zero],
    by rw [mul_zero, zero_mul, sub_zero, mul_one, zero_add],
    by rw [mul_one, add_comm], ?_⟩
  have h1B : 0 ≤ 1 - beta := sub_nonneg.mpr hB1
  have hAbs : |gamma * beta * zNext| + |gamma * (1 - beta) * nextP| =
      gamma * beta * |zNext| + gamma * (1 - beta) * |nextP| := by
    rw [abs_mul (gamma * beta), abs_mul (gamma * (1 - beta)),
      abs_of_nonneg (mul_nonneg hG0 hB0), abs_of_nonneg (mul_nonneg hG0 h1B)]
  exact qtr (qle (abs_add_le _ _) hAbs) (qle
    (qadd (qmul_l hZ (mul_nonneg hG0 hB0)) (qmul_l hP (mul_nonneg hG0 h1B)))
    (by rw [mul_one, add_comm]))
@[expose] def dotSumRat {d : Nat} (w z : Fin d → ℚ) : ℚ :=
  (List.finRange d).foldl (fun acc i => acc + w i * z i) 0
@[expose] def linearValueRat {d : Nat} (w : Fin d → ℚ) (b : ℚ) (z : Fin d → ℚ) : ℚ :=
  dotSumRat w z + b
@[expose] def smdpBellmanTargetRat {d : Nat} (w : Fin d → ℚ) (b rOpt gammaTau : ℚ)
    (pOpt : Fin d → ℚ) : ℚ :=
  rOpt + dotSumRat w pOpt + b * gammaTau

private theorem foldl_sum_shift {α : Type} (xs : List α) (f : α → ℚ) (init : ℚ) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => exact (add_zero init).symm
  | cons hd tl ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (init + f hd), ih (0 + f hd), zero_add, add_assoc]

private theorem dotSumRat_linear {d : Nat} (c1 c2 : ℚ) (w z1 z2 : Fin d → ℚ) :
    dotSumRat w (fun i => c1 * z1 i + c2 * z2 i) = c1 * dotSumRat w z1 + c2 * dotSumRat w z2 := by
  dsimp only [dotSumRat]
  suffices h : ∀ (xs : List (Fin d)),
      xs.foldl (fun acc i => acc + w i * (c1 * z1 i + c2 * z2 i)) 0 =
        c1 * xs.foldl (fun acc i => acc + w i * z1 i) 0 +
          c2 * xs.foldl (fun acc i => acc + w i * z2 i) 0 from h (List.finRange d)
  intro xs
  induction xs with
  | nil => rw [List.foldl_nil, List.foldl_nil, List.foldl_nil, mul_zero, mul_zero, add_zero]
  | cons hd tl ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
      foldl_sum_shift tl (fun i => w i * (c1 * z1 i + c2 * z2 i)),
      foldl_sum_shift tl (fun i => w i * z1 i), foldl_sum_shift tl (fun i => w i * z2 i), ih,
      zero_add, zero_add, zero_add, mul_add (w hd), mul_add c1, mul_add c2,
      mul_left_comm (w hd) c1, mul_left_comm (w hd) c2, add_add_add_comm]
private theorem dotSumRat_sub_weights {d : Nat} (w1 w2 p : Fin d → ℚ) :
    dotSumRat w1 p - dotSumRat w2 p = dotSumRat (fun i => w1 i - w2 i) p := by
  dsimp only [dotSumRat]
  suffices h : ∀ (xs : List (Fin d)),
      xs.foldl (fun acc i => acc + w1 i * p i) 0 - xs.foldl (fun acc i => acc + w2 i * p i) 0 =
        xs.foldl (fun acc i => acc + (w1 i - w2 i) * p i) 0 from h (List.finRange d)
  intro xs; induction xs with
  | nil => rw [List.foldl_nil, List.foldl_nil, List.foldl_nil, sub_self]
  | cons hd tl ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
      foldl_sum_shift tl (fun i => w1 i * p i), foldl_sum_shift tl (fun i => w2 i * p i),
      foldl_sum_shift tl (fun i => (w1 i - w2 i) * p i), ← ih, zero_add, zero_add, zero_add,
      sub_mul, add_sub_add_comm]
@[expose] def l1WeightDiffRat {d : Nat} (w1 w2 : Fin d → ℚ) : ℚ :=
  (List.finRange d).foldl (fun acc i => acc + |w1 i - w2 i|) 0
private theorem dotSumRat_abs_le_gammaTau {d : Nat} (u p : Fin d → ℚ) (gammaTau : ℚ)
    (hP : ∀ i : Fin d, |p i| ≤ gammaTau) :
    |dotSumRat u p| ≤ gammaTau * (List.finRange d).foldl (fun acc i => acc + |u i|) 0 := by
  dsimp only [dotSumRat]
  suffices h : ∀ (xs : List (Fin d)),
      |xs.foldl (fun acc i => acc + u i * p i) 0| ≤
        gammaTau * xs.foldl (fun acc i => acc + |u i|) 0 from h (List.finRange d)
  intro xs; induction xs with
  | nil => exact qel (abs_zero (α := ℚ)) (le_of_eq (mul_zero gammaTau).symm)
  | cons hd tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      foldl_sum_shift tl (fun i => u i * p i), foldl_sum_shift tl (fun i => |u i|), zero_add,
      zero_add]
    exact qtr (qle (abs_add_le _ _) (congrArg (· + _) (abs_mul (u hd) (p hd))))
      (qle (qadd (qmul_l (hP hd) (abs_nonneg _)) ih)
        (by rw [mul_add, mul_comm |u hd| gammaTau]))
structure SmdpOutcomeBranch (d : Nat) where
  prob : ℚ
  duration : Nat
  cumReward : ℚ
  termLatent : Fin d → ℚ
@[expose] def expectedOutcomeReward {d : Nat} : List (SmdpOutcomeBranch d) → ℚ
  | [] => 0
  | br :: rest => br.prob * br.cumReward + expectedOutcomeReward rest
@[expose] def expectedOutcomeGammaTau {d : Nat} (gamma : ℚ) : List (SmdpOutcomeBranch d) → ℚ
  | [] => 0
  | br :: rest => br.prob * gamma ^ br.duration + expectedOutcomeGammaTau gamma rest
@[expose] def expectedOutcomeLatent {d : Nat} (gamma : ℚ) :
    List (SmdpOutcomeBranch d) → Fin d → ℚ
  | [], _ => 0
  | br :: rest, i =>
      br.prob * gamma ^ br.duration * br.termLatent i + expectedOutcomeLatent gamma rest i
@[expose] def expectedOutcomeBellman {d : Nat} (gamma : ℚ) (w : Fin d → ℚ) (b : ℚ) :
    List (SmdpOutcomeBranch d) → ℚ
  | [] => 0
  | br :: rest =>
      br.prob * (br.cumReward + gamma ^ br.duration * linearValueRat w b br.termLatent) +
        expectedOutcomeBellman gamma w b rest
theorem smdpBellmanTargetRat_eq_expected_linearValue {d : Nat} (gamma : ℚ)
    (w : Fin d → ℚ) (b : ℚ) (branches : List (SmdpOutcomeBranch d)) :
    smdpBellmanTargetRat w b (expectedOutcomeReward branches)
        (expectedOutcomeGammaTau gamma branches) (expectedOutcomeLatent gamma branches) =
      expectedOutcomeBellman gamma w b branches := by
  induction branches with
  | nil =>
    have hZ : dotSumRat w (fun _ => 0) = 0 := by
      have hL := dotSumRat_linear 0 0 w (fun _ => 0) (fun _ => 0)
      rw [zero_mul, zero_mul, add_zero] at hL; exact hL
    dsimp only [smdpBellmanTargetRat, expectedOutcomeReward, expectedOutcomeGammaTau,
      expectedOutcomeLatent, expectedOutcomeBellman]
    rw [hZ, mul_zero, add_zero, add_zero]
  | cons br rest ih =>
    dsimp only [smdpBellmanTargetRat, expectedOutcomeReward, expectedOutcomeGammaTau,
      expectedOutcomeLatent, expectedOutcomeBellman, linearValueRat] at ih ⊢
    have hLat : dotSumRat w (fun i =>
          br.prob * gamma ^ br.duration * br.termLatent i + expectedOutcomeLatent gamma rest i) =
        br.prob * gamma ^ br.duration * dotSumRat w br.termLatent +
          dotSumRat w (expectedOutcomeLatent gamma rest) := by
      have hL := dotSumRat_linear (br.prob * gamma ^ br.duration) 1 w br.termLatent
        (expectedOutcomeLatent gamma rest)
      rw [one_mul] at hL
      have hFn : (fun i => br.prob * gamma ^ br.duration * br.termLatent i +
          1 * expectedOutcomeLatent gamma rest i) =
          fun i => br.prob * gamma ^ br.duration * br.termLatent i +
            expectedOutcomeLatent gamma rest i := funext fun _ => by rw [one_mul]
      rw [hFn] at hL; exact hL
    rw [hLat, ← ih, mul_add b, add_add_add_comm (br.prob * br.cumReward),
      add_add_add_comm (br.prob * br.cumReward + _), mul_add br.prob, mul_add (gamma ^ br.duration),
      mul_add br.prob, ← mul_assoc br.prob, ← mul_assoc br.prob, mul_comm b, add_assoc,
      ← add_assoc (br.prob * br.cumReward + _), add_assoc (br.prob * br.cumReward)]
theorem smdpBellmanTargetRat_oneStep_reduction {d : Nat} (gamma r : ℚ)
    (w z' : Fin d → ℚ) (b : ℚ) :
    smdpBellmanTargetRat w b r gamma (fun i => gamma * z' i) =
      r + gamma * linearValueRat w b z' := by
  dsimp only [smdpBellmanTargetRat, linearValueRat]
  have hS := dotSumRat_linear gamma 0 w z' (fun _ => 0)
  have hFn : (fun i => gamma * z' i + (0 : ℚ) * 0) = fun i => gamma * z' i :=
    funext fun _ => by rw [zero_mul, add_zero]
  rw [hFn, zero_mul, add_zero] at hS; rw [hS, mul_add, add_assoc, mul_comm b gamma]
theorem smdpBellmanTargetRat_oneStep_recursion {d : Nat} (gamma beta r rNext gtNext : ℚ)
    (w z' pNext : Fin d → ℚ) (b : ℚ) :
    smdpBellmanTargetRat w b (smdpRewardTargetRat gamma beta r rNext)
        (smdpGammaTauTargetRat gamma beta gtNext)
        (fun i => smdpOutcomeCoordTargetRat gamma beta (z' i) (pNext i)) =
      r + gamma * beta * linearValueRat w b z' +
        gamma * (1 - beta) * smdpBellmanTargetRat w b rNext gtNext pNext := by
  dsimp only [smdpBellmanTargetRat, smdpRewardTargetRat, smdpGammaTauTargetRat,
    smdpOutcomeCoordTargetRat, linearValueRat]
  rw [dotSumRat_linear (gamma * beta) (gamma * (1 - beta)) w z' pNext,
    mul_add b, mul_add (gamma * beta), mul_add (gamma * (1 - beta)),
    mul_add (gamma * (1 - beta)), mul_comm b (gamma * (1 - beta) * gtNext),
    mul_comm b (gamma * beta), mul_assoc (gamma * (1 - beta)) gtNext b, mul_comm gtNext b,
    add_assoc r, add_assoc r, add_left_comm (gamma * (1 - beta) * rNext),
    add_assoc (gamma * beta * dotSumRat w z'),
    ← add_assoc (gamma * (1 - beta) * rNext + gamma * (1 - beta) * dotSumRat w pNext),
    add_comm (gamma * (1 - beta) * rNext + gamma * (1 - beta) * dotSumRat w pNext + _)
      (gamma * beta * b),
    ← add_assoc (gamma * beta * dotSumRat w z'), ← add_assoc r]
theorem smdpBellmanTargetRat_shift_contraction {d : Nat} (w pOpt : Fin d → ℚ)
    (b c rOpt gammaTau : ℚ) (hGt : 0 ≤ gammaTau) :
    |smdpBellmanTargetRat w (b + c) rOpt gammaTau pOpt -
        smdpBellmanTargetRat w b rOpt gammaTau pOpt| = gammaTau * |c| := by
  dsimp only [smdpBellmanTargetRat]
  have hEq : rOpt + dotSumRat w pOpt + (b + c) * gammaTau -
      (rOpt + dotSumRat w pOpt + b * gammaTau) = gammaTau * c := by
    rw [add_sub_add_left_eq_sub, add_mul, add_sub_cancel_left, mul_comm]
  rw [hEq, abs_mul, abs_of_nonneg hGt]
theorem smdpBellmanTargetRat_l1_contraction {d : Nat} (w1 w2 pOpt : Fin d → ℚ)
    (b1 b2 rOpt gammaTau : ℚ) (hGt : 0 ≤ gammaTau) (hP : ∀ i : Fin d, |pOpt i| ≤ gammaTau) :
    |smdpBellmanTargetRat w1 b1 rOpt gammaTau pOpt -
        smdpBellmanTargetRat w2 b2 rOpt gammaTau pOpt| ≤
      gammaTau * (l1WeightDiffRat w1 w2 + |b1 - b2|) := by
  dsimp only [smdpBellmanTargetRat, l1WeightDiffRat]
  have hEq : rOpt + dotSumRat w1 pOpt + b1 * gammaTau -
      (rOpt + dotSumRat w2 pOpt + b2 * gammaTau) =
      dotSumRat (fun i => w1 i - w2 i) pOpt + (b1 - b2) * gammaTau := by
    rw [← dotSumRat_sub_weights, sub_mul, add_sub_add_comm, add_sub_add_left_eq_sub]
  rw [hEq]
  have hDot := dotSumRat_abs_le_gammaTau (fun i => w1 i - w2 i) pOpt gammaTau hP
  exact qtr (qle (abs_add_le _ _) (congrArg (_ + ·) ((abs_mul _ _).trans
    (congrArg (|b1 - b2| * ·) (abs_of_nonneg hGt)))))
    (qle (qadd_l hDot) (by rw [mul_add, mul_comm |b1 - b2| gammaTau]))
@[expose] def smdpActiveTraceRat (gamma : ℚ) (beta c phi : Nat → ℚ) : Nat → ℚ
  | 0 => phi 0
  | t + 1 => gamma * (1 - beta t) * c (t + 1) * smdpActiveTraceRat gamma beta c phi t + phi (t + 1)
@[expose] def smdpStoredTraceRat (gamma : ℚ) (beta c phi : Nat → ℚ) (t : Nat) : ℚ :=
  gamma * (1 - beta t) * smdpActiveTraceRat gamma beta c phi t
theorem smdpTraceRat_eq_munosWeightedSum (gamma : ℚ) (beta c phi : Nat → ℚ) (t : Nat) :
    smdpActiveTraceRat gamma beta c phi t =
      munosEq25Sum gamma (fun j => (1 - beta (j - 1)) * c j) phi t := by
  have hRec : ∀ n, smdpActiveTraceRat gamma beta c phi n =
      streamingTraceRat gamma (fun j => (1 - beta (j - 1)) * c j) phi n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      simp only [smdpActiveTraceRat, streamingTraceRat, ih, Nat.add_sub_cancel, mul_assoc]
  rw [hRec t, streamingTraceRat_eq_munosEq25]
theorem smdpTraceRat_termination_and_offPolicy_cut (gamma : ℚ) (beta c phi : Nat → ℚ) (t : Nat) :
    (beta t = 1 → smdpStoredTraceRat gamma beta c phi t = 0 ∧
      smdpActiveTraceRat gamma beta c phi (t + 1) = phi (t + 1)) ∧
    (c (t + 1) = 0 → smdpActiveTraceRat gamma beta c phi (t + 1) = phi (t + 1)) :=
  ⟨fun hBeta => by
      simp only [smdpStoredTraceRat, smdpActiveTraceRat, hBeta, sub_self, mul_zero, zero_mul,
        zero_add, and_self],
   fun hC => by simp only [smdpActiveTraceRat, hC, mul_zero, zero_mul, zero_add]⟩

private theorem binary32_zero_not_less_of_num_zero (x : Binary32)
    (hFin : x.Finite) (hZero : numerical32 x = 0) : Binary32.zero.less x = false := by
  rw [numerical32_less .zero x zero32_fin hFin, zero32_val, hZero]
  exact decide_eq_false (lt_irrefl _)
private theorem binary32_not_less_one_of_num_one (x : Binary32)
    (hFin : x.Finite) (hOne : numerical32 x = 1) : x.less .one = false := by
  rw [numerical32_less x .one hFin one32_val.1, one32_val.2, hOne]
  exact decide_eq_false (lt_irrefl _)
private theorem vector_get_ofFn_eq {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
private theorem vector_get_map_eq {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt
private theorem vector_get_mapFinIdx_eq {α β : Type} {n : Nat} (v : Vector α n)
    (f : (idx : Nat) → α → idx < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt
private theorem storeTrace_term (g : StrictDiscount) (b : UnitProb) (t : ModelTrace)
    (h : b.value.less .one = false) : storeTraceAfterTermination g b t = zeroTrace := by
  dsimp only [storeTraceAfterTermination]; rw [h, Bool.and_false]; rfl
private theorem storeTrace_zero_gamma (g : StrictDiscount) (b : UnitProb) (t : ModelTrace)
    (h : Binary32.zero.less g.value = false) : storeTraceAfterTermination g b t = zeroTrace := by
  dsimp only [storeTraceAfterTermination]; rw [h]; rfl
private theorem activateTrace_zero_nontaken (tc : UnitProb) (st : ModelTrace) (f : LatentScalar)
    (h : Binary32.zero.less tc.value = false) : activateTraceEntry tc st f false = zeroTrace := by
  dsimp only [activateTraceEntry]; rw [h]; rfl
private theorem activateWeightedTrace_zero_nontaken (tc : UnitProb) (st : ModelTrace)
    (jac : UnitProb) (f : LatentScalar) (h : Binary32.zero.less tc.value = false) :
    activateWeightedTraceEntry tc st jac f false = zeroTrace := by
  dsimp only [activateWeightedTraceEntry]; rw [h]; rfl
private theorem safeUpdate_zero (s : UnitProb) (e : Binary64) (w : ModelWeight) :
    safeUpdateWeight64 s e w zeroTrace = w := by
  dsimp only [safeUpdateWeight64]; rw [show zeroTrace.value.magnitudeEq 0 = true from rfl]; rfl
private theorem b32_zero_not_less_zeroUnit : Binary32.zero.less zeroUnit.value = false := rfl

private theorem activateSliceTracesCosted_val {d : Nat} (slice : SmdpOptionSlice d)
    (tc : UnitProb) (prevLatent : LatentVec d) (taken : Bool)
    (gtJac : UnitProb) (outJacs : Vector UnitProb d) :
    (activateSliceTracesCosted slice tc prevLatent taken gtJac outJacs).val =
      ⟨Vector.ofFn fun idx =>
          activateTraceEntry tc (slice.trace.get idx) (prevLatent.get idx) taken,
        activateBiasTrace tc slice.biasTrace taken,
        Vector.ofFn fun idx => activateWeightedTraceEntry tc (slice.gammaTauTrace.get idx) gtJac
          (prevLatent.get idx) taken,
        activateWeightedBiasTrace tc slice.gammaTauBiasTrace gtJac taken,
        Vector.ofFn fun idx => activateWeightedTraceEntry tc (slice.outcomeDiagTrace.get idx)
          (outJacs.get idx) (prevLatent.get idx) taken,
        Vector.ofFn fun idx => activateWeightedBiasTrace tc (slice.outcomeBiasTrace.get idx)
          (outJacs.get idx) taken⟩ := by
  simp only [activateSliceTracesCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.op_val, CostedWith.pure_val]

private theorem applyTd_zeroCoeff_nontaken_noWeightUpdate {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (stepSize termProb : UnitProb) (prevLatent : LatentVec d)
    (gtJac : UnitProb) (outJacs : Vector UnitProb d)
    (dR dG : Binary64) (dL : Vector Binary64 d) :
    let next := (slice.applyTdCosted gamma stepSize zeroUnit termProb prevLatent false
      gtJac outJacs dR dG dL).val
    next.rewardWeights = slice.rewardWeights ∧ next.rewardBias = slice.rewardBias ∧
      next.gammaTauWeights = slice.gammaTauWeights ∧ next.gammaTauBias = slice.gammaTauBias ∧
      next.outcomeDiag = slice.outcomeDiag ∧ next.outcomeBias = slice.outcomeBias := by
  let act := (activateSliceTracesCosted slice zeroUnit prevLatent false gtJac outJacs).val
  have hAct := activateSliceTracesCosted_val slice zeroUnit prevLatent false gtJac outJacs
  have hRVec : ∀ i : Fin d, act.rewardTrace.get i = zeroTrace := fun i => by
    dsimp only [act]; rw [hAct, vector_get_ofFn_eq]
    exact activateTrace_zero_nontaken _ _ _ b32_zero_not_less_zeroUnit
  have hRBias : act.rewardBiasTrace = zeroTrace := by
    dsimp only [act]; rw [hAct]; dsimp only [activateBiasTrace]
    exact activateTrace_zero_nontaken _ _ _ b32_zero_not_less_zeroUnit
  have hGtVec : ∀ i : Fin d, act.gammaTauTrace.get i = zeroTrace := fun i => by
    dsimp only [act]; rw [hAct, vector_get_ofFn_eq]
    exact activateWeightedTrace_zero_nontaken _ _ _ _ b32_zero_not_less_zeroUnit
  have hGtBias : act.gammaTauBiasTrace = zeroTrace := by
    dsimp only [act]; rw [hAct]; dsimp only [activateWeightedBiasTrace]
    exact activateWeightedTrace_zero_nontaken _ _ _ _ b32_zero_not_less_zeroUnit
  have hOdVec : ∀ i : Fin d, act.outcomeDiagTrace.get i = zeroTrace := fun i => by
    dsimp only [act]; rw [hAct, vector_get_ofFn_eq]
    exact activateWeightedTrace_zero_nontaken _ _ _ _ b32_zero_not_less_zeroUnit
  have hObVec : ∀ i : Fin d, act.outcomeBiasTrace.get i = zeroTrace := fun i => by
    dsimp only [act]; rw [hAct, vector_get_ofFn_eq]; dsimp only [activateWeightedBiasTrace]
    exact activateWeightedTrace_zero_nontaken _ _ _ _ b32_zero_not_less_zeroUnit
  have hHead : ∀ (ws : Vector ModelWeight d) (b : ModelWeight) (delta : Binary64)
      (tr : Vector ModelTrace d) (hTr : ∀ i : Fin d, tr.get i = zeroTrace),
      (updateSliceScalarHeadCosted ws b stepSize delta tr zeroTrace).val = (ws, b) := by
    intro ws b delta tr hTr
    simp only [updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.op_val, CostedWith.pure_val, safeUpdate_zero]
    refine Prod.ext (Vector.ext fun i hi => ?_) rfl
    rw [Vector.getElem_ofFn, hTr ⟨i, hi⟩, safeUpdate_zero]; rfl
  have hOut : ∀ (trD trB : Vector ModelTrace d) (hD : ∀ i : Fin d, trD.get i = zeroTrace)
      (hB : ∀ i : Fin d, trB.get i = zeroTrace),
      (updateSliceOutcomeCosted slice.outcomeDiag slice.outcomeBias stepSize dL trD trB).val =
        (slice.outcomeDiag, slice.outcomeBias) := by
    intro trD trB hD hB
    simp only [updateSliceOutcomeCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.op_val, CostedWith.pure_val]
    refine Prod.ext (Vector.ext fun i hi => ?_) (Vector.ext fun i hi => ?_)
    · rw [Vector.getElem_ofFn, hD ⟨i, hi⟩, safeUpdate_zero]; rfl
    · rw [Vector.getElem_ofFn, hB ⟨i, hi⟩, safeUpdate_zero]; rfl
  dsimp only
  simp only [SmdpOptionSlice.applyTdCosted, CostedWith.bind_val, CostedWith.op_val]
  change (updateSliceScalarHeadCosted slice.rewardWeights slice.rewardBias stepSize dR
      act.rewardTrace act.rewardBiasTrace).val.1 = slice.rewardWeights ∧
    (updateSliceScalarHeadCosted slice.rewardWeights slice.rewardBias stepSize dR
      act.rewardTrace act.rewardBiasTrace).val.2 = slice.rewardBias ∧
    (updateSliceScalarHeadCosted slice.gammaTauWeights slice.gammaTauBias stepSize dG
      act.gammaTauTrace act.gammaTauBiasTrace).val.1 = slice.gammaTauWeights ∧
    (updateSliceScalarHeadCosted slice.gammaTauWeights slice.gammaTauBias stepSize dG
      act.gammaTauTrace act.gammaTauBiasTrace).val.2 = slice.gammaTauBias ∧
    (updateSliceOutcomeCosted slice.outcomeDiag slice.outcomeBias stepSize dL
      act.outcomeDiagTrace act.outcomeBiasTrace).val.1 = slice.outcomeDiag ∧
    (updateSliceOutcomeCosted slice.outcomeDiag slice.outcomeBias stepSize dL
      act.outcomeDiagTrace act.outcomeBiasTrace).val.2 = slice.outcomeBias
  rw [hRBias, hGtBias, hHead slice.rewardWeights slice.rewardBias dR act.rewardTrace hRVec,
    hHead slice.gammaTauWeights slice.gammaTauBias dG act.gammaTauTrace hGtVec,
    hOut act.outcomeDiagTrace act.outcomeBiasTrace hOdVec hObVec]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem storeSliceTracesCosted_val {d : Nat} (gamma : StrictDiscount)
    (termProb : UnitProb) (active : SliceActiveTraces d) :
    (storeSliceTracesCosted gamma termProb active).val =
      ⟨Vector.ofFn fun idx =>
          storeTraceAfterTermination gamma termProb (active.rewardTrace.get idx),
        storeTraceAfterTermination gamma termProb active.rewardBiasTrace,
        Vector.ofFn fun idx =>
          storeTraceAfterTermination gamma termProb (active.gammaTauTrace.get idx),
        storeTraceAfterTermination gamma termProb active.gammaTauBiasTrace,
        Vector.ofFn fun idx =>
          storeTraceAfterTermination gamma termProb (active.outcomeDiagTrace.get idx),
        Vector.ofFn fun idx =>
          storeTraceAfterTermination gamma termProb (active.outcomeBiasTrace.get idx)⟩ := by
  simp only [storeSliceTracesCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val,
    CostedWith.pure_val]

private theorem smdpOption_store_cuts_all_heads {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb)
    (hCut : ∀ tr, storeTraceAfterTermination optModel.gamma termProb tr = zeroTrace)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    let updated := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    (∀ coord : Fin d, updated.trace.get coord = zeroTrace ∧
        updated.gammaTauTrace.get coord = zeroTrace ∧
        updated.outcomeDiagTrace.get coord = zeroTrace ∧
        updated.outcomeBiasTrace.get coord = zeroTrace) ∧
      updated.biasTrace = zeroTrace ∧ updated.gammaTauBiasTrace = zeroTrace := by
  dsimp only
  simp only [SmdpOptionModel.updateCosted, SmdpOptionSlice.applyTdCosted,
    storeSliceTracesCosted_val, CostedWith.bind_val, CostedWith.mapFinIdx_val, CostedWith.op_val,
    vector_get_mapFinIdx_eq]
  refine ⟨fun coord => ⟨?_, ?_, ?_, ?_⟩, hCut _, hCut _⟩ <;> rw [vector_get_ofFn_eq, hCut]

theorem smdpOption_terminal_cuts_all_head_traces {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb) (hTerm : numerical32 termProb.value = 1)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    let updated := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    (∀ coord : Fin d, updated.trace.get coord = zeroTrace ∧
        updated.gammaTauTrace.get coord = zeroTrace ∧
        updated.outcomeDiagTrace.get coord = zeroTrace ∧
        updated.outcomeBiasTrace.get coord = zeroTrace) ∧
      updated.biasTrace = zeroTrace ∧ updated.gammaTauBiasTrace = zeroTrace :=
  smdpOption_store_cuts_all_heads optModel mode lambda stepSize piProb muProb termProb
    (fun tr => storeTrace_term _ _ tr (binary32_not_less_one_of_num_one _ termProb.legal.1 hTerm))
    nextPolicyProbs prevLatent nextLatent action reward a

theorem smdpOption_terminal_cuts_all_action_traces {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb) (hTerm : numerical32 termProb.value = 1)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    let updated := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    (∀ coord : Fin d, updated.trace.get coord = zeroTrace) ∧ updated.biasTrace = zeroTrace :=
  let h := smdpOption_terminal_cuts_all_head_traces optModel mode lambda stepSize piProb muProb
    termProb hTerm nextPolicyProbs prevLatent nextLatent action reward a
  ⟨fun coord => (h.1 coord).1, h.2.1⟩

theorem smdpOption_zero_gamma_cuts_all_action_traces {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (hZeroGamma : numerical32 optModel.gamma.value = 0)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    let updated := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    (∀ coord : Fin d, updated.trace.get coord = zeroTrace) ∧ updated.biasTrace = zeroTrace :=
  let h := smdpOption_store_cuts_all_heads optModel mode lambda stepSize piProb muProb termProb
    (fun tr => storeTrace_zero_gamma _ _ tr
      (binary32_zero_not_less_of_num_zero _ optModel.gamma.legal.1 hZeroGamma))
    nextPolicyProbs prevLatent nextLatent action reward a
  ⟨fun coord => (h.1 coord).1, h.2.1⟩

theorem smdpOption_zeroTarget_nontaken_noWeightUpdate {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb) (hZeroTarget : numerical32 piProb.value = 0)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) (hNe : a ≠ action) :
    let prevSlice := optModel.slices.get a
    let nextSlice := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    nextSlice.rewardWeights = prevSlice.rewardWeights ∧
      nextSlice.rewardBias = prevSlice.rewardBias ∧
      nextSlice.gammaTauWeights = prevSlice.gammaTauWeights ∧
      nextSlice.gammaTauBias = prevSlice.gammaTauBias ∧
      nextSlice.outcomeDiag = prevSlice.outcomeDiag ∧
      nextSlice.outcomeBias = prevSlice.outcomeBias ∧
      (optModel.updateCosted mode lambda stepSize piProb muProb termProb
        nextPolicyProbs prevLatent nextLatent action reward).val.lastTraceCoeff = zeroUnit := by
  have hCoeff : offPolicyTraceWeight mode lambda piProb muProb = zeroUnit :=
    offPolicyTraceWeight_not_pos_target mode lambda piProb muProb
      (binary32_zero_not_less_of_num_zero piProb.value piProb.legal.1 hZeroTarget)
  have hNeVal : (a.val == action.val) = false := beq_false_of_ne (fun h => hNe (Fin.ext h))
  dsimp only
  simp only [SmdpOptionModel.updateCosted, hCoeff, CostedWith.bind_val, CostedWith.mapFinIdx_val,
    CostedWith.op_val, vector_get_mapFinIdx_eq, hNeVal]
  have hNo := applyTd_zeroCoeff_nontaken_noWeightUpdate (optModel.slices.get a) optModel.gamma
    stepSize termProb prevLatent
  exact ⟨(hNo _ _ _ _ _).1, (hNo _ _ _ _ _).2.1, (hNo _ _ _ _ _).2.2.1, (hNo _ _ _ _ _).2.2.2.1,
    (hNo _ _ _ _ _).2.2.2.2.1, (hNo _ _ _ _ _).2.2.2.2.2, trivial⟩

theorem smdpOption_treeBackup_independent_of_behaviorProb {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount)
    (lambda stepSize piProb mu1 mu2 termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward) :
    (optModel.updateCosted .treeBackup lambda stepSize piProb mu1 termProb nextPolicyProbs
      prevLatent nextLatent action reward).val =
    (optModel.updateCosted .treeBackup lambda stepSize piProb mu2 termProb nextPolicyProbs
      prevLatent nextLatent action reward).val := by
  unfold SmdpOptionModel.updateCosted offPolicyTraceWeight; rfl

theorem hasDerivAt_realSigmoid (u : ℝ) :
    HasDerivAt realSigmoid (realSigmoid u * (1 - realSigmoid u)) u := by
  have hNe : 1 + Real.exp (-u) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-u)))
  have hInv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
      (-(Real.exp (-u) * (-1)) / (1 + Real.exp (-u)) ^ 2) u :=
    (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).const_add 1).inv hNe
  have hEq : -(Real.exp (-u) * (-1)) / (1 + Real.exp (-u)) ^ 2 =
      realSigmoid u * (1 - realSigmoid u) := by
    dsimp only [realSigmoid]
    have hSqNe : (1 + Real.exp (-u)) ^ 2 ≠ 0 := pow_ne_zero 2 hNe
    apply mul_right_cancel₀ hSqNe
    have hM1 : (1 + Real.exp (-u))⁻¹ * (1 + Real.exp (-u)) ^ 2 = 1 + Real.exp (-u) := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hNe, one_mul]
    rw [div_mul_cancel₀ _ hSqNe, mul_neg_one, neg_neg, mul_sub, mul_one, sub_mul, hM1,
      mul_assoc, hM1, inv_mul_cancel₀ hNe, add_sub_cancel_left]
  rw [hEq] at hInv; exact hInv

theorem hasDerivAt_gamma_realSigmoid (g u : ℝ) :
    HasDerivAt (fun x : ℝ => g * realSigmoid x)
      (g * (realSigmoid u * (1 - realSigmoid u))) u :=
  (hasDerivAt_realSigmoid u).const_mul g

theorem hasDerivAt_gammaTau_affine (g c a b : ℝ) :
    HasDerivAt (fun w : ℝ => g * realSigmoid (w * c + b))
      (g * (realSigmoid (a * c + b) * (1 - realSigmoid (a * c + b))) * c) a :=
  have hAff : HasDerivAt (fun w : ℝ => w * c + b) c a := by
    have h1 := ((hasDerivAt_id a).mul_const c).add_const b; rw [one_mul] at h1; exact h1
  show HasDerivAt ((fun x : ℝ => g * realSigmoid x) ∘ fun w : ℝ => w * c + b) _ a from
    (hasDerivAt_gamma_realSigmoid g (a * c + b)).comp a hAff

theorem hasDerivAt_realTanh (v : ℝ) :
    HasDerivAt realTanh (1 - realTanh v ^ 2) v := by
  have hDenNe : Real.exp v + Real.exp (-v) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos v) (Real.exp_pos (-v)))
  have hNegExp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-v) * (-1)) v :=
    (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)
  have hDiv : HasDerivAt realTanh
      (((Real.exp v - Real.exp (-v) * (-1)) * (Real.exp v + Real.exp (-v)) -
        (Real.exp v - Real.exp (-v)) * (Real.exp v + Real.exp (-v) * (-1))) /
        (Real.exp v + Real.exp (-v)) ^ 2) v :=
    ((Real.hasDerivAt_exp v).sub hNegExp).div ((Real.hasDerivAt_exp v).add hNegExp) hDenNe
  have hEq : ((Real.exp v - Real.exp (-v) * (-1)) * (Real.exp v + Real.exp (-v)) -
      (Real.exp v - Real.exp (-v)) * (Real.exp v + Real.exp (-v) * (-1))) /
      (Real.exp v + Real.exp (-v)) ^ 2 = 1 - realTanh v ^ 2 := by
    dsimp only [realTanh]
    have hSqNe : (Real.exp v + Real.exp (-v)) ^ 2 ≠ 0 := pow_ne_zero 2 hDenNe
    apply mul_right_cancel₀ hSqNe
    rw [div_mul_cancel₀ _ hSqNe, mul_neg_one, sub_neg_eq_add, ← sub_eq_add_neg, ← sq, ← sq,
      sub_mul (1 : ℝ), one_mul, div_pow, div_mul_cancel₀ _ hSqNe]
  rw [hEq] at hDiv; exact hDiv

theorem hasDerivAt_gammaTau_realTanh (gt v : ℝ) :
    HasDerivAt (fun x : ℝ => gt * realTanh x) (gt * (1 - realTanh v ^ 2)) v :=
  (hasDerivAt_realTanh v).const_mul gt

theorem hasDerivAt_outcome_affine (gt c a b : ℝ) :
    HasDerivAt (fun w : ℝ => gt * realTanh (w * c + b))
      (gt * (1 - realTanh (a * c + b) ^ 2) * c) a :=
  have hAff : HasDerivAt (fun w : ℝ => w * c + b) c a := by
    have h1 := ((hasDerivAt_id a).mul_const c).add_const b; rw [one_mul] at h1; exact h1
  show HasDerivAt ((fun x : ℝ => gt * realTanh x) ∘ fun w : ℝ => w * c + b) _ a from
    (hasDerivAt_gammaTau_realTanh gt (a * c + b)).comp a hAff

private theorem b64_one_fin : binary64One.Finite := of_decide_eq_true rfl
private theorem b64_one_num : numerical64 binary64One = 1 := smdp_q_all.2.2.2.1
private theorem b64_zero_fin : binary64Zero.Finite := of_decide_eq_true rfl
private theorem b64_zero_num : numerical64 binary64Zero = 0 := rfl
private theorem q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  qtr (qle (sub_le_iff_le_add.mp (qtr (abs_sub_abs_le_abs_sub x y) h)) (add_comm e |y|))
    (qadd_l hy)
private theorem zpow_lt_bin32_lim (k : Int) (hk : k ≤ 127) :
    (2 : ℝ) ^ k < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by
  have hp1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (127 : Int) := zpow_le_zpow_right₀ one_le_two hk
  have hLt : (2 : ℝ) ^ (-24 : Int) < (2 : ℝ) ^ (0 : Int) :=
    (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (of_decide_eq_true rfl)
  rw [zpow_zero] at hLt
  have h3 : (1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int) :=
    lt_sub_iff_add_lt.mpr (lt_of_lt_of_eq (add_lt_add_right hLt 1) one_add_one_eq_two)
  rw [← zpow_natCast]
  exact lt_of_le_of_lt hp1 (lt_of_eq_of_lt (one_mul _).symm
    (mul_lt_mul_of_pos_right h3 (zpow_pos zero_lt_two _)))
private theorem narrow_lim_2 :
    (2 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) :=
  lt_of_eq_of_lt (zpow_one (2 : ℝ)).symm (zpow_lt_bin32_lim 1 (of_decide_eq_true rfl))
private theorem narrow_finite_of_abs_le_two (y : Binary64) (hy : y.Finite)
    (hB : |numerical64 y| ≤ 2) : (Conversion.narrow y).Finite :=
  narrow_finite_of_abs_lt y hy (lt_of_le_of_lt (rel (Rat.cast_abs _).symm
    (rle ((Rat.cast_le (K := ℝ)).mpr hB) (Rat.cast_ofNat (α := ℝ) 2))) narrow_lim_2)
private theorem ulp_bin32_two_le :
    ulp Format.binary32 ((2 : ℝ) ^ (1 : Int)) ≤ (2 : ℝ) ^ (-22 : Int) :=
  le_of_eq ((ulp_zpow Format.binary32 1).trans
    (congrArg ((2 : ℝ) ^ ·) (rfl : Format.binary32.targetExponent (1 + 1) = -22)))
private theorem ulp_bin32_one_le :
    ulp Format.binary32 ((2 : ℝ) ^ (0 : Int)) ≤ (2 : ℝ) ^ (-23 : Int) :=
  le_of_eq ((ulp_zpow Format.binary32 0).trans
    (congrArg ((2 : ℝ) ^ ·) (rfl : Format.binary32.targetExponent (0 + 1) = -23)))
private theorem smdp_r_consts :
    ((1023 / 4096 + 1 / 10000000000 : ℚ) : ℝ) + (2 : ℝ) ^ (-23 : Int) ≤ ((1 / 4 : ℚ) : ℝ) ∧
    (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int) ∧
    (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ (2 : ℝ) ^ (-23 : Int) ∧
    (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-14 : Int) ∧
    (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ (2 : ℝ) ^ (-23 : Int) ∧
    (2 : ℝ) ^ (-23 : Int) + (1 : ℝ) / 10000000000 + (2 : ℝ) ^ (-23 : Int) ≤ (2 : ℝ) ^ (-20 : Int) ∧
    (2 : ℝ) ^ (-23 : Int) + (1 : ℝ) / 10000000000 + (2 : ℝ) ^ (-22 : Int) ≤ (2 : ℝ) ^ (-20 : Int) ∧
    (2 : ℝ) ^ (-23 : Int) * 2 = (2 : ℝ) ^ (-22 : Int) ∧
    (2 : ℝ) ^ (-23 : Int) = ((1 / 8388608 : ℚ) : ℝ) ∧
    (2 : ℝ) ^ (-22 : Int) / 2 ≤ (2 : ℝ) ^ (-23 : Int) ∧
    ((128 : ℝ) = (2 : ℝ) ^ (7 : Int)) ∧
    ((2 : ℝ) ^ (-16 : Int) / 2 ≤ ((1 / 131072 : ℚ) : ℝ)) ∧
    (((1 / 10000000000 : ℚ) : ℝ) = (1 : ℝ) / 10000000000) := by norm_num
private theorem narrow_error_of_abs_le_two (y : Binary64) (hy : y.Finite)
    (hB : |numerical64 y| ≤ 2) :
    |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (-23 : Int) := by
  have hF := narrow_finite_of_abs_le_two y hy hB
  have h2 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (1 : Int) :=
    rel (rc_abs _).symm (rle (rc_le.mpr hB)
      ((Rat.cast_ofNat (α := ℝ) 2).trans (zpow_one (2 : ℝ)).symm))
  have hUlp : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-22 : Int) :=
    rel (ulp_abs Format.binary32 _).symm
      (rtr (ulp_mono Format.binary32 (rabs_nn _) h2) ulp_bin32_two_le)
  rw [narrow_roundNearestEven y hy hF]
  exact rtr (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
    (rtr (div_le_div_of_nonneg_right hUlp r0le2) smdp_r_consts.2.2.2.2.2.2.2.2.2.1)
private theorem project_optionDiscount_error (g : StrictDiscount) (x : Binary32) (hx : x.Finite)
    (t : ℝ) (ht0 : 0 ≤ t) (htg : t ≤ (numerical32 g.value : ℝ)) :
    |(numerical32 (Bounded32.project (optionDiscountRange g) x).value : ℝ) - t| ≤
      |(numerical32 x : ℝ) - t| := by
  have hNN : x.isNaN = false := Binary32.finite_not_nan x hx
  change |(numerical32 ((optionDiscountRange g).saturate x) : ℝ) - t| ≤ _
  rw [Interval32.saturate, Binary32.saturate_eq_less, hNN, Bool.false_or]
  by_cases hL : x.less (optionDiscountRange g).lower = true
  · rw [ite_eq_left hL]
    have hLt : numerical32 x < 0 := lt_of_lt_of_eq
      (of_decide_eq_true
        ((numerical32_less x _ hx (optionDiscountRange g).lowerFinite).symm.trans hL))
      zero32_val
    have hLtR : (numerical32 x : ℝ) < 0 := lt_of_lt_of_eq (rc_lt.mpr hLt) rc_0
    change |(numerical32 Binary32.zero : ℝ) - t| ≤ _
    rw [zero32_val, rc_0, abs_of_nonpos (rsub_np.mpr ht0),
      abs_of_nonpos (rsub_np.mpr (rtr (rle_of_lt hLtR) ht0))]
    exact neg_le_neg (sub_le_sub_right (rle_of_lt hLtR) t)
  · rw [ite_eq_right hL]
    by_cases hU : (optionDiscountRange g).upper.less x = true
    · rw [ite_eq_left hU]
      have hGt : numerical32 g.value < numerical32 x :=
        of_decide_eq_true
          ((numerical32_less _ x (optionDiscountRange g).upperFinite hx).symm.trans hU)
      have hGtR : (numerical32 g.value : ℝ) < (numerical32 x : ℝ) := rc_lt.mpr hGt
      change |(numerical32 g.value : ℝ) - t| ≤ _
      rw [abs_of_nonneg (rsub_nn.mpr htg),
        abs_of_nonneg (rsub_nn.mpr (rtr htg (rle_of_lt hGtR)))]
      exact sub_le_sub_right (rle_of_lt hGtR) t
    · rw [ite_eq_right hU]

private theorem saturate_unitInterval_bounds (x : Binary32) :
    let s := Acorn.Poly.unitInterval.saturate x
    s.Finite ∧ 0 ≤ numerical32 s ∧ numerical32 s ≤ 1 := by
  have hC := (Bounded32.project Acorn.Poly.unitInterval x).legal
  have hLo := (numerical32_order _ _ Acorn.Poly.unitInterval.lowerFinite hC.1).mpr hC.2.1
  have hHi := (numerical32_order _ _ hC.1 Acorn.Poly.unitInterval.upperFinite).mpr hC.2.2
  exact ⟨hC.1, qel zero32_val.symm hLo, qle hHi one32_val.2⟩

private theorem q_sub_mul_err {a b c d e1 e2 M : ℚ}
    (h1 : |a - b * c| ≤ e1) (h2 : |c - d| ≤ e2) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a - b * d| ≤ e1 + M * e2 := by
  rw [← sub_add_sub_cancel a (b * c) (b * d), ← mul_sub]
  exact qtr (abs_add_le _ _) (qadd h1 (qel ((abs_mul b _).trans
    (congrArg (· * |c - d|) (abs_of_nonneg hb0))) (mul_le_mul hbM h2 (abs_nonneg _) (qtr hb0 hbM))))

private theorem q_sub_mul_err_left {a b c d e1 e2 M : ℚ}
    (h1 : |a - b * d| ≤ e1) (h2 : |b - c| ≤ e2) (hdM : |d| ≤ M) :
    |a - c * d| ≤ e1 + e2 * M := by
  rw [← sub_add_sub_cancel a (b * d) (c * d), ← sub_mul]
  exact qtr (abs_add_le _ _) (qadd h1 (qel (abs_mul _ d)
    (mul_le_mul h2 hdM (abs_nonneg _) (qtr (abs_nonneg _) h2))))

private theorem q_tri_err {a b c e1 e2 : ℚ} (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - c| ≤ e1 + e2 :=
  qel (congrArg (fun x : ℚ => |x|) (sub_add_sub_cancel a b c).symm)
    (qtr (abs_add_le _ _) (qadd h1 h2))

private theorem q_add_sub_err {a b c d e1 e2 : ℚ} (h1 : |a - c| ≤ e1) (h2 : |b - d| ≤ e2) :
    |a + b - (c + d)| ≤ e1 + e2 :=
  qel (congrArg (fun x : ℚ => |x|) (add_sub_add_comm a b c d))
    (qtr (abs_add_le _ _) (qadd h1 h2))

private theorem q_quad_le_quarter (s : ℚ) : s * (1 - s) ≤ 1 / 4 := by
  have hH := smdp_q_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hEq : (s - 1 / 2) ^ 2 = (1 / 4 : ℚ) - s * (1 - s) := by
    rw [sq, sub_mul, mul_sub, mul_sub, hH.1, mul_comm (1 / 2 : ℚ) s, ← sub_add, sub_sub,
      ← mul_add, hH.2, mul_one, mul_sub s 1 s, mul_one, ← sub_add, sub_add_comm]
  exact sub_nonneg.mp (qle (sq_nonneg _) hEq)

private theorem r_tri3_mul_err {a b c d g e1 e2 e3 : ℝ}
    (h1 : |a - b| ≤ e1) (h2 : |b - g * c| ≤ e2) (h3 : |c - d| ≤ e3)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    |a - g * d| ≤ e1 + e2 + e3 := by
  have hbc : |b - g * d| ≤ e2 + e3 := by
    rw [← sub_add_sub_cancel b (g * c) (g * d), ← mul_sub]
    exact rtr (abs_add_le _ _) (radd h2 (rel ((abs_mul g _).trans
      (congrArg (· * |c - d|) (abs_of_nonneg hg0)))
      (rtr (mul_le_mul_of_nonneg_right hg1 (abs_nonneg _)) (rel (one_mul _) h3))))
  rw [← sub_add_sub_cancel a b (g * d), add_assoc]
  exact rtr (abs_add_le _ _) (radd h1 hbc)

private theorem gammaTauJacobian_step_error (gamma : StrictDiscount) (s : Binary32)
    (hSF : s.Finite) (hS0 : 0 ≤ numerical32 s) (hS1 : numerical32 s ≤ 1) :
    let s64 := Conversion.widen s
    let jac64 := (Conversion.widen gamma.value).mul (s64.mul (binary64One.sub s64))
    jac64.Finite ∧ |numerical64 jac64| ≤ 1 ∧
      |numerical64 jac64 - numerical32 gamma.value * (numerical32 s * (1 - numerical32 s))| ≤
        1 / 10000000000 := by
  have hQ := smdp_q_all.2.2.2.2.2.2.2
  have hG := strictDiscount_bounds gamma
  have hGF := Conversion.widen_finite gamma.value hG.1
  have hGN := numerical_widen_exact gamma.value hG.1
  have hSF64 := Conversion.widen_finite s hSF
  have hSN := numerical_widen_exact s hSF
  have h1sB : |1 - numerical32 s| ≤ 1 := qel (qabs_of_nn (qsub_nn.mpr hS1)) (qsub_le_self 1 hS0)
  have hSub := binary64_sub_finite_error binary64One (Conversion.widen s) b64_one_fin hSF64
    (qel (by rw [b64_one_num, hSN]) (qtr h1sB (qtr q1le2 hQ.2.2.2.1)))
  let d1 := binary64One.sub (Conversion.widen s)
  have hSubE : |numerical64 d1 - (1 - numerical32 s)| ≤ 1 / 100000000000 := by
    rw [b64_one_num, hSN] at hSub; exact qtr hSub.2 hQ.2.1
  have hD1Abs : |numerical64 d1| ≤ 2 := qtr (q_abs_le_of_sub hSubE h1sB) hQ.2.2.1
  have hMul1B : |numerical64 (Conversion.widen s) * numerical64 d1| ≤ 2 :=
    qel (by rw [hSN, qabs_mul, qabs_of_nn hS0])
      (qle (qmul hS1 hD1Abs (qabs_nn _) q0le1) (qone_mul _))
  have hMul1 := binary64_mul_finite_error (Conversion.widen s) d1 hSF64 hSub.1
    (qtr hMul1B hQ.2.2.2.1)
  let drv := (Conversion.widen s).mul d1
  have hDrvE : |numerical64 drv - numerical32 s * (1 - numerical32 s)| ≤ 2 / 100000000000 :=
    qtr (q_sub_mul_err (by rw [hSN] at hMul1; exact hMul1.2) hSubE hS0 hS1) hQ.2.2.2.2.1
  have hQuad0 : 0 ≤ numerical32 s * (1 - numerical32 s) := qmul_nn hS0 (qsub_nn.mpr hS1)
  have hQuadHi : numerical32 s * (1 - numerical32 s) ≤ 1 / 4 := q_quad_le_quarter (numerical32 s)
  have hDrvAbs : |numerical64 drv| ≤ 1 / 2 :=
    qtr (q_abs_le_of_sub hDrvE (qel (qabs_of_nn hQuad0) hQuadHi)) hQ.2.2.2.2.2.1
  have hG1 : numerical32 gamma.value ≤ 1 := qtr hG.2.2 hQ.1
  have hMul2B : |numerical64 (Conversion.widen gamma.value) * numerical64 drv| ≤ 1 / 2 :=
    qel (by rw [hGN, qabs_mul, qabs_of_nn hG.2.1])
      (qle (qmul hG1 hDrvAbs (qabs_nn _) q0le1) (qone_mul _))
  have hMul2 := binary64_mul_finite_error (Conversion.widen gamma.value) drv hGF hMul1.1
    (qtr hMul2B (qtr (qtr (half_le_self q0le1) q1le2) hQ.2.2.2.1))
  let jac := (Conversion.widen gamma.value).mul drv
  have hJacE : |numerical64 jac - numerical32 gamma.value * (numerical32 s * (1 - numerical32 s))| ≤
      1 / 10000000000 :=
    qtr (q_sub_mul_err (by rw [hGN] at hMul2; exact hMul2.2) hDrvE hG.2.1 hG1)
      hQ.2.2.2.2.2.2.1
  have hExactAbs : |numerical32 gamma.value * (numerical32 s * (1 - numerical32 s))| ≤ 1 / 4 :=
    qel (qabs_of_nn (qmul_nn hG.2.1 hQuad0))
      (qle (qmul hG1 hQuadHi hQuad0 q0le1) (qone_mul _))
  exact ⟨hMul2.1, qtr (q_abs_le_of_sub hJacE hExactAbs) hQ.2.2.2.2.2.2.2.1, hJacE⟩

theorem gammaTauJacobian_finite_and_bounds (gamma : StrictDiscount) (sig32 : Binary32) :
    let j := gammaTauJacobian gamma sig32
    j.value.Finite ∧ 0 ≤ numerical32 j.value ∧
      numerical32 j.value ≤ numerical32 gamma.value ∧
      numerical32 j.value ≤ 1 / 4 ∧ numerical32 j.value < 1 := by
  have hC := optionDiscount_strict_contraction gamma (gammaTauJacobian gamma sig32)
  have hG := strictDiscount_bounds gamma
  have hS := saturate_unitInterval_bounds sig32
  let s := Acorn.Poly.unitInterval.saturate sig32
  have hSt := gammaTauJacobian_step_error gamma s hS.1 hS.2.1 hS.2.2
  have hQuad0 : 0 ≤ numerical32 s * (1 - numerical32 s) := qmul_nn hS.2.1 (qsub_nn.mpr hS.2.2)
  have hExactLe :
      numerical32 gamma.value * (numerical32 s * (1 - numerical32 s)) ≤ 1023 / 4096 :=
    qle (qmul hG.2.2 (q_quad_le_quarter (numerical32 s)) hQuad0 (qtr hG.2.1 hG.2.2))
      smdp_q_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let jac64 := (Conversion.widen gamma.value).mul
    ((Conversion.widen s).mul (binary64One.sub (Conversion.widen s)))
  have hJacLe : numerical64 jac64 ≤ 1023 / 4096 + 1 / 10000000000 :=
    qtr (sub_le_iff_le_add'.mp (qabs_le.mp hSt.2.2).2) (qadd_l hExactLe)
  have hNarE := narrow_error_of_abs_le_two jac64 hSt.1 (qtr hSt.2.1 q1le2)
  have hNarF := narrow_finite_of_abs_le_two jac64 hSt.1 (qtr hSt.2.1 q1le2)
  have hNarLe : numerical32 (Conversion.narrow jac64) ≤ 1 / 4 :=
    rc_le.mp (rtr (rtr (sub_le_iff_le_add'.mp (rabs_le.mp hNarE).2)
      (radd (rc_le.mpr hJacLe) le_rfl)) smdp_r_consts.1)
  have hProjLe : numerical32 (gammaTauJacobian gamma sig32).value ≤ 1 / 4 := by
    have hNN : (Conversion.narrow jac64).isNaN = false := Binary32.finite_not_nan _ hNarF
    change numerical32 ((optionDiscountRange gamma).saturate (Conversion.narrow jac64)) ≤ 1 / 4
    rw [Interval32.saturate, Binary32.saturate_eq_less, hNN, Bool.false_or]
    by_cases hL : (Conversion.narrow jac64).less (optionDiscountRange gamma).lower = true
    · rw [ite_eq_left hL]; exact qel zero32_val smdp_q_all2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [ite_eq_right hL]
      by_cases hU : (optionDiscountRange gamma).upper.less (Conversion.narrow jac64) = true
      · rw [ite_eq_left hU]
        have hGt : numerical32 gamma.value < numerical32 (Conversion.narrow jac64) :=
          of_decide_eq_true ((numerical32_less _ _ hG.1 hNarF).symm.trans hU)
        exact qtr (qle_of_lt hGt) hNarLe
      · rw [ite_eq_right hU]; exact hNarLe
  exact ⟨hC.1, hC.2.1, hC.2.2.1, hProjLe, hC.2.2.2.2⟩

private theorem b64_mul_zero_r_local (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy
    (qel (by rw [hy0, mul_zero, abs_zero]) smdp_q_all2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

private theorem narrow_zero_local (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 := by
  have hF := narrow_finite_of_abs_le_two y hy (qel (by rw [hy0, abs_zero]) zero_le_two)
  have hR := narrow_roundNearestEven y hy hF
  rw [hy0, Rat.cast_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

private theorem project_optionDiscount_zero (g : StrictDiscount) (x : Binary32)
    (hx : x.Finite) (h0 : numerical32 x = 0) :
    numerical32 (Bounded32.project (optionDiscountRange g) x).value = 0 := by
  have hG := strictDiscount_bounds g
  have hC : (optionDiscountRange g).Contains x :=
    ⟨hx, (numerical32_order _ _ (optionDiscountRange g).lowerFinite hx).mp
        (qel zero32_val (le_of_eq h0.symm)),
      (numerical32_order _ _ hx (optionDiscountRange g).upperFinite).mp (qel h0 hG.2.1)⟩
  change numerical32 ((optionDiscountRange g).saturate x) = 0
  rw [(optionDiscountRange g).saturate_identity x hC, h0]

theorem gammaTauJacobian_saturation (gamma : StrictDiscount) :
    numerical32 (gammaTauJacobian gamma .zero).value = 0 ∧
      numerical32 (gammaTauJacobian gamma .one).value = 0 := by
  have hGF := Conversion.widen_finite gamma.value (strictDiscount_bounds gamma).1
  have hD0 : (Conversion.widen (Acorn.Poly.unitInterval.saturate .zero)).mul
      (binary64One.sub (Conversion.widen (Acorn.Poly.unitInterval.saturate .zero))) =
      binary64Zero := of_decide_eq_true rfl
  have hD1 : (Conversion.widen (Acorn.Poly.unitInterval.saturate .one)).mul
      (binary64One.sub (Conversion.widen (Acorn.Poly.unitInterval.saturate .one))) =
      binary64Zero := of_decide_eq_true rfl
  have hM := b64_mul_zero_r_local _ binary64Zero hGF b64_zero_fin b64_zero_num
  have hN := narrow_zero_local _ hM.1 hM.2
  have hP := project_optionDiscount_zero gamma _ hN.1 hN.2
  exact ⟨by dsimp only [gammaTauJacobian]; rw [hD0]; exact hP,
    by dsimp only [gammaTauJacobian]; rw [hD1]; exact hP⟩

theorem gammaTauJacobian_approx_realDeriv (gamma : StrictDiscount) (u : Binary32) (hU : u.Finite) :
    |(numerical32 (gammaTauJacobian gamma (Portable.sigmoid u)).value : ℝ) -
      (numerical32 gamma.value : ℝ) *
        (realSigmoid (numerical32 u : ℝ) * (1 - realSigmoid (numerical32 u : ℝ)))| ≤
      (2 : ℝ) ^ (-20 : Int) := by
  have hR := smdp_r_consts; have hG := strictDiscount_bounds gamma; have hSig := sigmoid_error u hU
  let s := Portable.sigmoid u
  have hSatEq : Acorn.Poly.unitInterval.saturate s = s :=
    Acorn.Poly.unitInterval.saturate_identity _
      ⟨hSig.1, (numerical32_order _ _ Acorn.Poly.unitInterval.lowerFinite hSig.1).mp
          (qel zero32_val hSig.2.1),
        (numerical32_order _ _ hSig.1 Acorn.Poly.unitInterval.upperFinite).mp
          (qle hSig.2.2.1 one32_val.2.symm)⟩
  have hSt := gammaTauJacobian_step_error gamma s hSig.1 hSig.2.1 hSig.2.2.1
  let jac64 := (Conversion.widen gamma.value).mul
    ((Conversion.widen s).mul (binary64One.sub (Conversion.widen s)))
  have hNarF := narrow_finite_of_abs_le_two jac64 hSt.1 (qtr hSt.2.1 q1le2)
  have hNarE := narrow_error_of_abs_le_two jac64 hSt.1 (qtr hSt.2.1 q1le2)
  let sr : ℝ := realSigmoid (numerical32 u : ℝ)
  have hSrB := realSigmoid_bounds (numerical32 u : ℝ)
  have hUlp1 : ulp Format.binary32 sr ≤ (2 : ℝ) ^ (-23 : Int) :=
    rtr (ulp_mono Format.binary32 (rle_of_lt hSrB.1)
      (rle (rle_of_lt hSrB.2) (zpow_zero (2 : ℝ)).symm)) ulp_bin32_one_le
  have hSigErr : |(numerical32 s : ℝ) - sr| ≤ (2 : ℝ) ^ (-23 : Int) :=
    rtr hSig.2.2.2.1 (rtr (rmul_l hUlp1 hR.2.1) hR.2.2.1)
  have hQuadErr : |(numerical32 s : ℝ) * (1 - (numerical32 s : ℝ)) - sr * (1 - sr)| ≤
      (2 : ℝ) ^ (-23 : Int) :=
    real_quad_err (rc_nn.mpr hSig.2.1) (rle (rc_le.mpr hSig.2.2.1) rc_1)
      hSrB.1 hSrB.2 hSigErr (rle_of_lt (zpow_pos r0lt2 _))
  have hG0R : (0 : ℝ) ≤ (numerical32 gamma.value : ℝ) := rc_nn.mpr hG.2.1
  have hG1R : (numerical32 gamma.value : ℝ) ≤ 1 :=
    rle (rc_le.mpr (qtr hG.2.2 smdp_q_all.2.2.2.2.2.2.2.1)) rc_1
  have hTargetB : 0 ≤ (numerical32 gamma.value : ℝ) * (sr * (1 - sr)) ∧
      (numerical32 gamma.value : ℝ) * (sr * (1 - sr)) ≤ (numerical32 gamma.value : ℝ) :=
    ⟨rmul_nn hG0R (rmul_nn (rle_of_lt hSrB.1) (rsub_nn.mpr (rle_of_lt hSrB.2))),
      rle (rmul_l (rle (rmul (rle_of_lt hSrB.2) (rsub_le_self 1 (rle_of_lt hSrB.1))
        (rsub_nn.mpr (rle_of_lt hSrB.2)) r0le1) (rmul_one _)) hG0R) (rmul_one _)⟩
  have hJacER : |(numerical64 jac64 : ℝ) -
      (numerical32 gamma.value : ℝ) * ((numerical32 s : ℝ) * (1 - (numerical32 s : ℝ)))| ≤
      (1 : ℝ) / 10000000000 := by
    have hQ := rc_le.mpr hSt.2.2
    rw [rc_abs, rc_sub, rc_mul, rc_mul, rc_sub, rc_1,
      hR.2.2.2.2.2.2.2.2.2.2.2.2] at hQ
    exact hQ
  have hTotal := rtr (r_tri3_mul_err hNarE hJacER hQuadErr hG0R hG1R) hR.2.2.2.2.2.1
  dsimp only [gammaTauJacobian]; rw [hSatEq]
  exact rtr (project_optionDiscount_error gamma (Conversion.narrow jac64) hNarF _
    hTargetB.1 hTargetB.2) hTotal

private theorem outcomeCoordJacobian_step_error (gammaTau : StrictDiscount) (t : Binary32)
    (hTF : t.Finite) (hTLo : -1 ≤ numerical32 t) (hTHi : numerical32 t ≤ 1) :
    let t64 := Conversion.widen t
    let jac64 := (Conversion.widen gammaTau.value).mul (binary64One.sub (t64.mul t64))
    jac64.Finite ∧ |numerical64 jac64| ≤ 2 ∧
      |numerical64 jac64 - numerical32 gammaTau.value * (1 - numerical32 t * numerical32 t)| ≤
        1 / 10000000000 := by
  have hQ := smdp_q_all.2.2.2.2.2.2.2
  have hQ2 := smdp_q_all2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hG := strictDiscount_bounds gammaTau
  have hGF := Conversion.widen_finite gammaTau.value hG.1
  have hGN := numerical_widen_exact gammaTau.value hG.1
  have hTF64 := Conversion.widen_finite t hTF
  have hTN := numerical_widen_exact t hTF
  have hTAbs : |numerical32 t| ≤ 1 := qabs_le.mpr ⟨hTLo, hTHi⟩
  have hSqAbs : |numerical64 (Conversion.widen t) * numerical64 (Conversion.widen t)| ≤ 1 :=
    qel (by rw [hTN, qabs_mul]) (qle (qmul hTAbs hTAbs (qabs_nn _) q0le1) (qone_mul _))
  have hMul1 := binary64_mul_finite_error (Conversion.widen t) (Conversion.widen t) hTF64 hTF64
    (qtr hSqAbs (qtr q1le2 hQ.2.2.2.1))
  let t2 := (Conversion.widen t).mul (Conversion.widen t)
  have hT2E : |numerical64 t2 - numerical32 t * numerical32 t| ≤ 1 / 100000000000 :=
    qtr (by rw [hTN] at hMul1; exact hMul1.2) hQ.2.1
  have hT2Abs : |numerical64 t2| ≤ 2 :=
    qtr (q_abs_le_of_sub hT2E (qel (by rw [← hTN]) hSqAbs)) hQ.2.2.1
  have hSubB : |numerical64 binary64One - numerical64 t2| ≤ 3 :=
    qel (by rw [b64_one_num]) (qtr (qabs_sub 1 (numerical64 t2))
      (qel (congrArg (· + _) qabs_one) (qtr (qadd_r hT2Abs) hQ2.1)))
  have hSub := binary64_sub_finite_error binary64One t2 b64_one_fin hMul1.1 (qtr hSubB hQ2.2.1)
  let sech := binary64One.sub t2
  have hSechE : |numerical64 sech - (1 - numerical32 t * numerical32 t)| ≤ 2 / 100000000000 := by
    have hE := hSub.2; rw [b64_one_num] at hE
    have h1 : |(1 - numerical64 t2) - (1 - numerical32 t * numerical32 t)| ≤ 1 / 100000000000 := by
      rw [sub_sub_sub_cancel_left, qabs_sub_comm]; exact hT2E
    exact qtr (q_tri_err hE h1)
      (qel (congrArg ((1 / 137438953472 : ℚ) + ·) (qone_mul (1 / 100000000000 : ℚ)).symm)
        hQ.2.2.2.2.1)
  have hSechExact : 0 ≤ 1 - numerical32 t * numerical32 t ∧
      1 - numerical32 t * numerical32 t ≤ 1 := by
    have h0 : 0 ≤ numerical32 t * numerical32 t := mul_self_nonneg _
    have h1 : numerical32 t * numerical32 t ≤ 1 := by
      have hA := hSqAbs; rw [hTN, qabs_of_nn h0] at hA; exact hA
    exact ⟨qsub_nn.mpr h1, qsub_le_self 1 h0⟩
  have hSechAbs : |numerical64 sech| ≤ 3 / 2 :=
    qtr (q_abs_le_of_sub hSechE (qel (qabs_of_nn hSechExact.1) hSechExact.2))
      hQ.2.2.2.2.2.2.2.2.1
  have hG1 : numerical32 gammaTau.value ≤ 1 := qtr hG.2.2 hQ.1
  have hMul2B : |numerical64 (Conversion.widen gammaTau.value) * numerical64 sech| ≤ 3 / 2 :=
    qel (by rw [hGN, qabs_mul, qabs_of_nn hG.2.1])
      (qle (qmul hG1 hSechAbs (qabs_nn _) q0le1) (qone_mul _))
  have hMul2 := binary64_mul_finite_error (Conversion.widen gammaTau.value) sech hGF hSub.1
    (qtr hMul2B (qtr hQ2.2.2.1 hQ.2.2.2.1))
  let jac := (Conversion.widen gammaTau.value).mul sech
  have hJacE :
      |numerical64 jac - numerical32 gammaTau.value * (1 - numerical32 t * numerical32 t)| ≤
      1 / 10000000000 :=
    qtr (q_sub_mul_err (by rw [hGN] at hMul2; exact hMul2.2) hSechE hG.2.1 hG1)
      hQ.2.2.2.2.2.2.1
  have hExactAbs : |numerical32 gammaTau.value * (1 - numerical32 t * numerical32 t)| ≤ 1 :=
    qel (qabs_of_nn (qmul_nn hG.2.1 hSechExact.1))
      (qle (qmul hG1 hSechExact.2 hSechExact.1 q0le1) (qone_mul _))
  exact ⟨hMul2.1, qtr (q_abs_le_of_sub hJacE hExactAbs) hQ.2.2.2.2.2.2.2.2.2.1, hJacE⟩

theorem outcomeCoordJacobian_finite_and_bounds (gammaTau : StrictDiscount) (tanh32 : Binary32) :
    let j := outcomeCoordJacobian gammaTau tanh32
    j.value.Finite ∧ 0 ≤ numerical32 j.value ∧
      numerical32 j.value ≤ numerical32 gammaTau.value ∧
      numerical32 gammaTau.value ≤ 1023 / 1024 ∧ numerical32 j.value < 1 :=
  optionDiscount_strict_contraction gammaTau (outcomeCoordJacobian gammaTau tanh32)

theorem outcomeCoordJacobian_saturation_and_origin (gammaTau : StrictDiscount) :
    numerical32 (outcomeCoordJacobian gammaTau .one).value = 0 ∧
      numerical32 (outcomeCoordJacobian gammaTau Binary32.one.negate).value = 0 ∧
      numerical32 (outcomeCoordJacobian gammaTau .zero).value = numerical32 gammaTau.value := by
  have hG := strictDiscount_bounds gammaTau
  have hGF := Conversion.widen_finite gammaTau.value hG.1
  have hGN := numerical_widen_exact gammaTau.value hG.1
  have hM := b64_mul_zero_r_local _ binary64Zero hGF b64_zero_fin b64_zero_num
  have hN := narrow_zero_local _ hM.1 hM.2
  have hP := project_optionDiscount_zero gammaTau _ hN.1 hN.2
  have hD1 : binary64One.sub
      ((Conversion.widen (Acorn.Poly.unitSigned.saturate .one)).mul
        (Conversion.widen (Acorn.Poly.unitSigned.saturate .one))) =
      binary64Zero := of_decide_eq_true rfl
  have hDN : binary64One.sub
      ((Conversion.widen (Acorn.Poly.unitSigned.saturate Binary32.one.negate)).mul
        (Conversion.widen (Acorn.Poly.unitSigned.saturate Binary32.one.negate))) =
      binary64Zero := of_decide_eq_true rfl
  have hD0 : binary64One.sub
      ((Conversion.widen (Acorn.Poly.unitSigned.saturate .zero)).mul
        (Conversion.widen (Acorn.Poly.unitSigned.saturate .zero))) =
      binary64One := of_decide_eq_true rfl
  refine ⟨by dsimp only [outcomeCoordJacobian]; rw [hD1]; exact hP,
    by dsimp only [outcomeCoordJacobian]; rw [hDN]; exact hP, ?_⟩
  dsimp only [outcomeCoordJacobian]; rw [hD0]
  have hG1 : numerical32 gammaTau.value ≤ 1 := qtr hG.2.2 smdp_q_all.2.2.2.2.2.2.2.1
  have hMulF := (binary64_mul_finite_error _ binary64One hGF b64_one_fin
    (qel (by rw [hGN, b64_one_num, qmul_one, qabs_of_nn hG.2.1])
      (qtr hG1 (qtr q1le2 smdp_q_all.2.2.2.2.2.2.2.2.2.2.1)))).1
  have hMulR := binary64_mul_roundNearestEven _ binary64One hGF b64_one_fin hMulF
  rw [b64_one_num, rc_1, rmul_one, roundNearestEven_exact64 _ hGF] at hMulR
  have hMulN : numerical64 ((Conversion.widen gammaTau.value).mul binary64One) =
      numerical32 gammaTau.value := (rc_inj.mp hMulR).trans hGN
  have hNarF := narrow_finite_of_abs_le_two _ hMulF
    (qel (by rw [hMulN, qabs_of_nn hG.2.1]) (qtr hG1 q1le2))
  have hNarR := narrow_roundNearestEven _ hMulF hNarF
  rw [hMulN, roundNearestEven_exact32 gammaTau.value hG.1] at hNarR
  have hNarN :
      numerical32 (Conversion.narrow ((Conversion.widen gammaTau.value).mul binary64One)) =
      numerical32 gammaTau.value := rc_inj.mp hNarR
  have hC : (optionDiscountRange gammaTau).Contains
      (Conversion.narrow ((Conversion.widen gammaTau.value).mul binary64One)) :=
    ⟨hNarF,
      (numerical32_order _ _ (optionDiscountRange gammaTau).lowerFinite hNarF).mp
        (qel zero32_val (qle hG.2.1 hNarN.symm)),
      (numerical32_order _ _ hNarF (optionDiscountRange gammaTau).upperFinite).mp
        (le_of_eq hNarN)⟩
  change numerical32 ((optionDiscountRange gammaTau).saturate _) = _
  rw [(optionDiscountRange gammaTau).saturate_identity _ hC, hNarN]

theorem outcomeCoordJacobian_approx_realDeriv (gammaTau : StrictDiscount)
    (v : Binary32) (hV : v.Finite) :
    |(numerical32 (outcomeCoordJacobian gammaTau (Portable.tanh v)).value : ℝ) -
      (numerical32 gammaTau.value : ℝ) * (1 - realTanh (numerical32 v : ℝ) ^ 2)| ≤
      (2 : ℝ) ^ (-20 : Int) := by
  have hR := smdp_r_consts; have hG := strictDiscount_bounds gammaTau; have hTanh := tanh_error v hV
  let t := Portable.tanh v
  have hSatEq : Acorn.Poly.unitSigned.saturate t = t :=
    Acorn.Poly.unitSigned.saturate_identity _
      ⟨hTanh.1, (numerical32_order _ _ Acorn.Poly.unitSigned.lowerFinite hTanh.1).mp
          (qel smdp_q_all.2.2.2.2.1 hTanh.2.1),
        (numerical32_order _ _ hTanh.1 Acorn.Poly.unitSigned.upperFinite).mp
          (qle hTanh.2.2.1 one32_val.2.symm)⟩
  have hSt := outcomeCoordJacobian_step_error gammaTau t hTanh.1 hTanh.2.1 hTanh.2.2.1
  let jac64 := (Conversion.widen gammaTau.value).mul
    (binary64One.sub ((Conversion.widen t).mul (Conversion.widen t)))
  have hNarF := narrow_finite_of_abs_le_two jac64 hSt.1 hSt.2.1
  have hNarE := narrow_error_of_abs_le_two jac64 hSt.1 hSt.2.1
  let tr : ℝ := realTanh (numerical32 v : ℝ)
  have hTrB := realTanh_bounds (numerical32 v : ℝ)
  have hUlp1 : ulp Format.binary32 tr ≤ (2 : ℝ) ^ (-23 : Int) :=
    rel (ulp_abs Format.binary32 _).symm
      (rtr (ulp_mono Format.binary32 (rabs_nn _)
        (rle (rabs_le.mpr ⟨rle_of_lt hTrB.1, rle_of_lt hTrB.2⟩) (zpow_zero (2 : ℝ)).symm))
        ulp_bin32_one_le)
  have hTanhErr : |(numerical32 t : ℝ) - tr| ≤ (2 : ℝ) ^ (-23 : Int) :=
    rtr hTanh.2.2.2.1 (rtr (rmul_l hUlp1 hR.2.2.2.1) hR.2.2.2.2.1)
  have hSechErr : |(1 - (numerical32 t : ℝ) * (numerical32 t : ℝ)) - (1 - tr ^ 2)| ≤
      (2 : ℝ) ^ (-22 : Int) :=
    rle (real_sech_err
      (rel ((rc_neg 1).trans (congrArg Neg.neg rc_1)).symm (rc_le.mpr hTanh.2.1))
      (rle (rc_le.mpr hTanh.2.2.1) rc_1) hTrB.1 hTrB.2 hTanhErr (rle_of_lt (zpow_pos r0lt2 _)))
      hR.2.2.2.2.2.2.2.1
  have hG0R : (0 : ℝ) ≤ (numerical32 gammaTau.value : ℝ) := rc_nn.mpr hG.2.1
  have hG1R : (numerical32 gammaTau.value : ℝ) ≤ 1 :=
    rle (rc_le.mpr (qtr hG.2.2 smdp_q_all.2.2.2.2.2.2.2.1)) rc_1
  have hTrSq := real_tr_sq_bounds hTrB.1 hTrB.2
  have hTargetB : 0 ≤ (numerical32 gammaTau.value : ℝ) * (1 - tr ^ 2) ∧
      (numerical32 gammaTau.value : ℝ) * (1 - tr ^ 2) ≤ (numerical32 gammaTau.value : ℝ) :=
    ⟨rmul_nn hG0R (rsub_nn.mpr hTrSq.2),
      rle (rmul_l (rsub_le_self 1 hTrSq.1) hG0R) (rmul_one _)⟩
  have hJacER : |(numerical64 jac64 : ℝ) -
      (numerical32 gammaTau.value : ℝ) * (1 - (numerical32 t : ℝ) * (numerical32 t : ℝ))| ≤
      (1 : ℝ) / 10000000000 := by
    have hQ := rc_le.mpr hSt.2.2
    rw [rc_abs, rc_sub, rc_mul, rc_sub, rc_1, rc_mul,
      hR.2.2.2.2.2.2.2.2.2.2.2.2] at hQ
    exact hQ
  have hTotal := rtr (r_tri3_mul_err hNarE hJacER hSechErr hG0R hG1R) hR.2.2.2.2.2.2.1
  dsimp only [outcomeCoordJacobian]; rw [hSatEq]
  exact rtr (project_optionDiscount_error gammaTau (Conversion.narrow jac64) hNarF _
    hTargetB.1 hTargetB.2) hTotal

private def outcomeJacVal {d : Nat} {gamma : StrictDiscount}
    (p : SmdpOptionPredictionWithJac d gamma) (i : Fin d) : Binary32 :=
  (p.outcomeJacs.get i).value

private theorem predictWithJac_outcomeJacs_val {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (z : LatentVec d) (i : Fin d) :
    ((slice.predictWithJacCosted gamma z).val.outcomeJacs.get i).value =
      (outcomeCoordJacobian (slice.predictWithJacCosted gamma z).val.pred.gammaTau.toStrictDiscount
        (Portable.tanh (Conversion.narrow
          (((Conversion.widen (slice.outcomeDiag.get i).value).mul
            (Conversion.widen (z.get i).value)).add
            (Conversion.widen (slice.outcomeBias.get i).value))))).value := by
  change outcomeJacVal (slice.predictWithJacCosted gamma z).val i = _
  have hGt : (slice.predictWithJacCosted gamma z).val.pred.gammaTau =
      (slice.predictGammaTauWithJacCosted gamma z).val.1 := by
    simp only [SmdpOptionSlice.predictWithJacCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.attach_val, CostedWith.ofFn_val, CostedWith.op_val]
  rw [hGt]
  simp only [SmdpOptionSlice.predictWithJacCosted, CostedWith.bind_val, CostedWith.mapSite_val,
    CostedWith.attach_val, CostedWith.ofFn_val, CostedWith.op_val]
  simp only [outcomeJacVal, vector_get_ofFn_eq]
  rfl

private theorem updateSliceScalarHeadCosted_val {d : Nat} (ws : Vector ModelWeight d)
    (b : ModelWeight) (stepSize : UnitProb) (d0 : Binary64) (tr : Vector ModelTrace d)
    (tb : ModelTrace) :
    (updateSliceScalarHeadCosted ws b stepSize d0 tr tb).val =
      (Vector.ofFn fun idx => safeUpdateWeight64 stepSize d0 (ws.get idx) (tr.get idx),
       safeUpdateWeight64 stepSize d0 b tb) := by
  simp only [updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.op_val, CostedWith.pure_val]

private theorem updateSliceOutcomeCosted_val {d : Nat} (od ob : Vector ModelWeight d)
    (stepSize : UnitProb) (dL : Vector Binary64 d) (td tb : Vector ModelTrace d) :
    (updateSliceOutcomeCosted od ob stepSize dL td tb).val =
      (Vector.ofFn fun idx => safeUpdateWeight64 stepSize (dL.get idx) (od.get idx) (td.get idx),
       Vector.ofFn fun idx =>
         safeUpdateWeight64 stepSize (dL.get idx) (ob.get idx) (tb.get idx)) := by
  simp only [updateSliceOutcomeCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.op_val, CostedWith.pure_val]

theorem smdpOption_taken_jacobian_traces_eq {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward) :
    let sl := optModel.slices.get action
    let predW := (sl.predictWithJacCosted optModel.gamma prevLatent).val
    let predNext := (optModel.expectedPredictCosted nextLatent nextPolicyProbs).val
    let tc := offPolicyTraceWeight mode lambda piProb muProb
    let deltaGt64 := (Conversion.widen
      (smdpGammaTauTarget optModel.gamma termProb predNext.gammaTau).value).sub
      (Conversion.widen predW.pred.gammaTau.value)
    let deltaLat64 := fun i : Fin d =>
      (smdpOutcomeCoordTarget64 optModel.gamma termProb (nextLatent.get i)
        (predNext.discountedLatent.get i)).sub
        (Conversion.widen (predW.pred.discountedLatent.get i).value)
    let actGtBias := activateWeightedBiasTrace tc sl.gammaTauBiasTrace
      predW.gammaTauJac.toUnitProb true
    let actGtTrace := fun i : Fin d =>
      activateWeightedTraceEntry tc (sl.gammaTauTrace.get i)
        predW.gammaTauJac.toUnitProb (prevLatent.get i) true
    let actOutDiagTrace := fun i : Fin d =>
      activateWeightedTraceEntry tc (sl.outcomeDiagTrace.get i)
        (predW.outcomeJacs.get i).toUnitProb (prevLatent.get i) true
    let actOutBiasTrace := fun i : Fin d =>
      activateWeightedBiasTrace tc (sl.outcomeBiasTrace.get i)
        (predW.outcomeJacs.get i).toUnitProb true
    let upd := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get action
    predW.pred = (optModel.predictCosted prevLatent action).val ∧
      predW.gammaTauJac = gammaTauJacobian optModel.gamma
        (Portable.sigmoid (Conversion.narrow
          (affineWideCosted sl.gammaTauWeights sl.gammaTauBias prevLatent).val)) ∧
      (∀ i : Fin d,
        predW.outcomeJacs.get i = outcomeCoordJacobian predW.pred.gammaTau.toStrictDiscount
          (Portable.tanh (Conversion.narrow
            (((Conversion.widen (sl.outcomeDiag.get i).value).mul
              (Conversion.widen (prevLatent.get i).value)).add
              (Conversion.widen (sl.outcomeBias.get i).value))))) ∧
      upd.gammaTauBias = safeUpdateWeight64 stepSize deltaGt64 sl.gammaTauBias actGtBias ∧
      upd.gammaTauBiasTrace = storeTraceAfterTermination optModel.gamma termProb actGtBias ∧
      (∀ i : Fin d,
        upd.gammaTauWeights.get i =
          safeUpdateWeight64 stepSize deltaGt64 (sl.gammaTauWeights.get i) (actGtTrace i) ∧
        upd.outcomeDiag.get i =
          safeUpdateWeight64 stepSize (deltaLat64 i) (sl.outcomeDiag.get i) (actOutDiagTrace i) ∧
        upd.outcomeBias.get i =
          safeUpdateWeight64 stepSize (deltaLat64 i) (sl.outcomeBias.get i) (actOutBiasTrace i) ∧
        upd.gammaTauTrace.get i =
          storeTraceAfterTermination optModel.gamma termProb (actGtTrace i) ∧
        upd.outcomeDiagTrace.get i =
          storeTraceAfterTermination optModel.gamma termProb (actOutDiagTrace i) ∧
        upd.outcomeBiasTrace.get i =
          storeTraceAfterTermination optModel.gamma termProb (actOutBiasTrace i)) := by
  have hEqAct : (action.val == action.val) = true := beq_self_eq_true _
  dsimp only
  have hUpd : (optModel.updateCosted mode lambda stepSize piProb muProb termProb nextPolicyProbs
      prevLatent nextLatent action reward).val.slices.get action =
      let sl := optModel.slices.get action
      let predW := (sl.predictWithJacCosted optModel.gamma prevLatent).val
      let predNext := (optModel.expectedPredictCosted nextLatent nextPolicyProbs).val
      let tc := offPolicyTraceWeight mode lambda piProb muProb
      let outcomeJacs := predW.outcomeJacs.map OptionDiscount.toUnitProb
      let deltaRew64 := (smdpRewardTarget64 optModel.gamma termProb reward predNext.reward).sub
        (Conversion.widen predW.pred.reward.value)
      let deltaGt64 := (Conversion.widen
        (smdpGammaTauTarget optModel.gamma termProb predNext.gammaTau).value).sub
        (Conversion.widen predW.pred.gammaTau.value)
      let deltaLat64 := Vector.ofFn fun idx : Fin d =>
        (smdpOutcomeCoordTarget64 optModel.gamma termProb (nextLatent.get idx)
          (predNext.discountedLatent.get idx)).sub
          (Conversion.widen (predW.pred.discountedLatent.get idx).value)
      let act := (activateSliceTracesCosted sl tc prevLatent true
        predW.gammaTauJac.toUnitProb outcomeJacs).val
      let rewPair := (updateSliceScalarHeadCosted sl.rewardWeights sl.rewardBias stepSize
        deltaRew64 act.rewardTrace act.rewardBiasTrace).val
      let gtPair := (updateSliceScalarHeadCosted sl.gammaTauWeights sl.gammaTauBias stepSize
        deltaGt64 act.gammaTauTrace act.gammaTauBiasTrace).val
      let outPair := (updateSliceOutcomeCosted sl.outcomeDiag sl.outcomeBias stepSize
        deltaLat64 act.outcomeDiagTrace act.outcomeBiasTrace).val
      let st := (storeSliceTracesCosted optModel.gamma termProb act).val
      ⟨rewPair.1, rewPair.2, gtPair.1, gtPair.2, outPair.1, outPair.2,
        st.rewardTrace, st.rewardBiasTrace, st.gammaTauTrace, st.gammaTauBiasTrace,
        st.outcomeDiagTrace, st.outcomeBiasTrace⟩ := by
    simp only [SmdpOptionModel.updateCosted, SmdpOptionSlice.applyTdCosted, CostedWith.bind_val,
      CostedWith.mapVector_val, CostedWith.mapFinIdx_val, CostedWith.ofFn_val, CostedWith.op_val,
      vector_get_mapFinIdx_eq, hEqAct]
  dsimp only at hUpd
  rw [updateSliceScalarHeadCosted_val, updateSliceScalarHeadCosted_val,
    updateSliceOutcomeCosted_val, storeSliceTracesCosted_val, activateSliceTracesCosted_val] at hUpd
  refine ⟨(optModel.slices.get action).predictWithJacCosted_pred_eq optModel.gamma prevLatent,
    ?_, fun i => ?_, ?_, ?_, fun i => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [SmdpOptionSlice.predictWithJacCosted, SmdpOptionSlice.predictGammaTauWithJacCosted,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  · let sl := optModel.slices.get action
    let predW := (sl.predictWithJacCosted optModel.gamma prevLatent).val
    have hVal := predictWithJac_outcomeJacs_val sl optModel.gamma prevLatent i
    cases hL : predW.outcomeJacs.get i
    cases hR : outcomeCoordJacobian predW.pred.gammaTau.toStrictDiscount
      (Portable.tanh (Conversion.narrow
        (((Conversion.widen (sl.outcomeDiag.get i).value).mul
          (Conversion.widen (prevLatent.get i).value)).add
          (Conversion.widen (sl.outcomeBias.get i).value))))
    rw [hL, hR] at hVal; dsimp only at hVal; cases hVal; rfl
  · rw [hUpd]
  · rw [hUpd]
  · rw [hUpd]; rw [vector_get_ofFn_eq, vector_get_ofFn_eq]
  · rw [hUpd]
    rw [vector_get_ofFn_eq, vector_get_ofFn_eq, vector_get_ofFn_eq, vector_get_map_eq]
  · rw [hUpd]
    rw [vector_get_ofFn_eq, vector_get_ofFn_eq, vector_get_ofFn_eq, vector_get_map_eq]
  · rw [hUpd]; rw [vector_get_ofFn_eq, vector_get_ofFn_eq]
  · rw [hUpd]; rw [vector_get_ofFn_eq, vector_get_ofFn_eq, vector_get_map_eq]
  · rw [hUpd]; rw [vector_get_ofFn_eq, vector_get_ofFn_eq, vector_get_map_eq]

theorem realTransitionWeight_bounds (mode : OffPolicyTraceMode) (piProb muProb : UnitProb) :
    let rho := realTransitionWeight mode piProb muProb
    rho.value.Finite ∧ 0 ≤ numerical32 rho.value ∧ numerical32 rho.value ≤ 1 ∧
      (numerical32 piProb.value = 0 → rho = zeroUnit) ∧
      (mode = .retrace → numerical32 muProb.value = 0 → rho = zeroUnit) ∧
      (mode = .treeBackup → ∀ mu2 : UnitProb,
        realTransitionWeight .treeBackup piProb muProb =
          realTransitionWeight .treeBackup piProb mu2) := by
  let rho := realTransitionWeight mode piProb muProb
  have hLo := (numerical32_order _ _ Acorn.Poly.unitInterval.lowerFinite rho.legal.1).mpr
    rho.legal.2.1
  have hHi := (numerical32_order _ _ rho.legal.1 Acorn.Poly.unitInterval.upperFinite).mpr
    rho.legal.2.2
  change numerical32 .zero ≤ numerical32 rho.value at hLo
  change numerical32 rho.value ≤ numerical32 .one at hHi
  rw [zero32_val] at hLo; rw [one32_val.2] at hHi
  refine ⟨rho.legal.1, hLo, hHi, fun hPi => ?_, fun hMode hMu => ?_, fun _ _ => rfl⟩
  · exact offPolicyTraceWeight_not_pos_target mode oneUnit piProb muProb
      (binary32_zero_not_less_of_num_zero piProb.value piProb.legal.1 hPi)
  · subst hMode
    unfold realTransitionWeight offPolicyTraceWeight retraceWeight
    rw [binary32_zero_not_less_of_num_zero muProb.value muProb.legal.1 hMu]
    simp only [Bool.not_false, Bool.true_or, ↓reduceIte]

@[expose] def smdpRealStateTraceRat (gamma : ℚ) (c rho phi : Nat → ℚ) : Nat → ℚ
  | 0 => rho 0 * phi 0
  | t + 1 => gamma * c (t + 1) * smdpRealStateTraceRat gamma c rho phi t + rho (t + 1) * phi (t + 1)

theorem smdpRealStateTraceRat_eq_munosEq25 (gamma : ℚ) (c rho phi : Nat → ℚ) (t : Nat) :
    smdpRealStateTraceRat gamma c rho phi t =
      munosEq25Sum gamma c (fun k => rho k * phi k) t := by
  have hRec : ∀ n, smdpRealStateTraceRat gamma c rho phi n =
      streamingTraceRat gamma c (fun k => rho k * phi k) n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp only [smdpRealStateTraceRat, streamingTraceRat, ih]
  rw [hRec t, streamingTraceRat_eq_munosEq25]

theorem smdpOptionBackup_uses_optionPolicy_expectedPredict {cfg : PlannerConfig}
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (latent : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount) :
    let opt : Fin cfg.model.optionCount :=
      ⟨state.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
    let expPred := ((state.smdpOptions.get opt).expectedPredictCosted
      latent (optionPolicy opt latent)).val
    let target := (smdpBellmanTargetCosted state.stateValue expPred).val
    let res := (smdpOptionBackupCosted state optionPolicy latent).val
    res.1 = target ∧ res.2.2 = true ∧
      res.2.1.get opt = ((state.optionValues.get opt).updateCosted
        cfg.planStepSize latent target).val ∧
      (∀ o : Fin cfg.model.optionCount, o ≠ opt → res.2.1.get o = state.optionValues.get o) ∧
      (∀ (hPop : 0 < state.queries.populatedCount),
        (state.queries.nextPopulatedQuery hPop).2.1.latent = latent →
        (smdpDynaBackupStep state optionPolicy).optionValues = res.2.1) := by
  have hRes : (smdpOptionBackupCosted state optionPolicy latent).val =
      let opt : Fin cfg.model.optionCount :=
        ⟨state.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
      let target := (smdpBellmanTargetCosted state.stateValue
        ((state.smdpOptions.get opt).expectedPredictCosted latent
          (optionPolicy opt latent)).val).val
      (target, state.optionValues.set opt.val
        ((state.optionValues.get opt).updateCosted cfg.planStepSize latent target).val opt.isLt,
        true) := by
    simp only [smdpOptionBackupCosted, CostedWith.dite_val, dite_eq_left hOpt, CostedWith.bind_val,
      CostedWith.op_val, CostedWith.mapSite_val]
  refine ⟨by rw [hRes], by rw [hRes], ?_, fun o hNe => ?_, fun hPop hLat => ?_⟩
  · rw [hRes]; exact Vector.getElem_set_self (Nat.mod_lt _ hOpt)
  · have hNeVal : (state.totalBackups.toNat % cfg.model.optionCount) ≠ o.val :=
      fun h => hNe (Fin.ext h.symm)
    rw [hRes]; exact Vector.getElem_set_ne (hi := Nat.mod_lt _ hOpt) (hj := o.isLt) hNeVal
  · simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
      dite_eq_left hPop, CostedWith.bind_val, CostedWith.op_val, hLat]

theorem smdpDynaBackupStep_unpopulated_noop {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (hEmpty : state.queries.populatedCount = 0) :
    smdpDynaBackupStep state optionPolicy = state := by
  have hNotPos : ¬ (0 < state.queries.populatedCount) := by omega
  simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
    dite_eq_right hNotPos, CostedWith.op_val]
private theorem smdpDynaBackupStep_fields {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) :
    (smdpDynaBackupStep state optionPolicy).queries.populatedCount = state.queries.populatedCount ∧
      (smdpDynaBackupStep state optionPolicy).track = state.track ∧
      (smdpDynaBackupStep state optionPolicy).smdpOptions = state.smdpOptions ∧
      (0 < state.queries.populatedCount →
        (smdpDynaBackupStep state optionPolicy).queries.readCursor.val =
          (state.queries.readCursor.val + 1) % state.queries.populatedCount ∧
        (smdpDynaBackupStep state optionPolicy).totalBackups = state.totalBackups + 1) := by
  by_cases hPop : 0 < state.queries.populatedCount
  · simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val, hPop,
      ↓reduceDIte, CostedWith.bind_val, CostedWith.op_val, QuerySet.nextPopulatedQuery,
      true_implies, and_self]
  · refine ⟨?_, ?_, ?_, fun h => absurd h hPop⟩ <;>
      simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
        dite_eq_right hPop, CostedWith.op_val]
private theorem smdpDynaBackupStep_preserves_populatedSatisfies {cfg : PlannerConfig}
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P) :
    (smdpDynaBackupStep state optionPolicy).queries.PopulatedSatisfies P := by
  by_cases hPop : 0 < state.queries.populatedCount
  · have hEq : (smdpDynaBackupStep state optionPolicy).queries =
        (state.queries.nextPopulatedQuery hPop).2.2 := by
      simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
        dite_eq_left hPop, CostedWith.bind_val, CostedWith.op_val]
    rw [hEq]; exact (state.queries.nextPopulatedQuery_satisfies hPop P hSat).2
  · rw [smdpDynaBackupStep_unpopulated_noop state optionPolicy (by omega)]; exact hSat
private theorem foldl_smdpBackups_invariants {cfg : PlannerConfig} (items : List Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (count : Nat) (hPop : 0 < state.queries.populatedCount) :
    let res := items.foldl (fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
      if 0 < acc.1.queries.populatedCount then (smdpDynaBackupStep acc.1 optionPolicy, acc.2 + 1)
      else acc) (state, count)
    res.2 = count + items.length ∧
      res.1.queries.readCursor.val =
        (if items.length = 0 then state.queries.readCursor.val
         else (state.queries.readCursor.val + items.length) % state.queries.populatedCount) ∧
      res.1.totalBackups = state.totalBackups + items.length.toUInt64 ∧
      res.1.track = state.track ∧ res.1.smdpOptions = state.smdpOptions ∧
      res.1.queries.populatedCount = state.queries.populatedCount := by
  induction items generalizing state count with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, ↓reduceIte, Nat.toUInt64]
    exact ⟨rfl, trivial, (UInt64.add_zero _).symm, trivial, trivial, trivial⟩
  | cons _ tail ih =>
    simp only [List.foldl_cons, List.length_cons, hPop, ↓reduceIte]
    have hF := smdpDynaBackupStep_fields state optionPolicy
    have hNextPop : 0 < (smdpDynaBackupStep state optionPolicy).queries.populatedCount := by
      rw [hF.1]; exact hPop
    have hRest := ih (smdpDynaBackupStep state optionPolicy) (count + 1) hNextPop
    have hPos := hF.2.2.2 hPop
    refine ⟨by omega, ?_, ?_, by rw [hRest.2.2.2.1, hF.2.1], by rw [hRest.2.2.2.2.1, hF.2.2.1],
      by rw [hRest.2.2.2.2.2, hF.1]⟩
    · rw [ite_eq_right (Nat.succ_ne_zero tail.length)]
      cases tail with
      | nil =>
        simp only [List.length_nil, ↓reduceIte] at hRest; rw [hRest.2.1, hPos.1]; rfl
      | cons _ tl =>
        simp only [List.length_cons] at hRest
        rw [ite_eq_right (Nat.succ_ne_zero tl.length)] at hRest
        rw [hRest.2.1, hF.1, hPos.1, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1,
          List.length_cons]
    · rw [hRest.2.2.1, hPos.2, UInt64.add_assoc, UInt64.add_comm 1]
      exact congrArg (state.totalBackups + ·) (UInt64.ofNat_add tail.length 1).symm
private theorem foldl_smdpBackups_preserves_sat {cfg : PlannerConfig} (items : List Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model) (count : Nat)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P) :
    (items.foldl (fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
      if 0 < acc.1.queries.populatedCount then (smdpDynaBackupStep acc.1 optionPolicy, acc.2 + 1)
      else acc) (state, count)).1.queries.PopulatedSatisfies P := by
  induction items generalizing state count with
  | nil => exact hSat
  | cons _ tail ih =>
    simp only [List.foldl_cons]; split
    · exact ih _ _ (smdpDynaBackupStep_preserves_populatedSatisfies state optionPolicy P hSat)
    · exact ih state count hSat
@[expose] def afterSmdpLearn {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (input : SmdpTransitionInput cfg.model) : SmdpPlannerState cfg :=
  let learned := (smdpModelLearnCosted state input).val
  let target := bellmanTarget cfg.gamma input.reward
    (learned.stateValue.evalCosted input.nextLatent).val
  let realRho := realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb
  let realTraceCoeff := offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
    input.targetProb input.behaviorProb
  let qRes := (updateRealActionValuesCosted cfg.gamma cfg.planStepSize realTraceCoeff
    learned.actionValues learned.actionValueTraces input.prevLatent input.action target).val
  let vRes := (updateRealStateValueCosted cfg.gamma cfg.planStepSize realTraceCoeff realRho
    learned.stateValue learned.stateValueTrace input.prevLatent target).val
  { learned with
    queries := learned.queries.push cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩
    stateValue := vRes.1
    stateValueTrace := vRes.2
    actionValues := qRes.1
    actionValueTraces := qRes.2 }
private theorem runSmdpBackups_eq_foldl {cfg : PlannerConfig} (budget : Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model) :
    runSmdpBackups budget state optionPolicy = (List.range budget).foldl
      (fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
        if 0 < acc.1.queries.populatedCount then (smdpDynaBackupStep acc.1 optionPolicy, acc.2 + 1)
        else acc) (state, 0) := by
  simp only [runSmdpBackups, runSmdpBackupsCosted, CostedWith.bind_val, CostedWith.range_val,
    CostedWith.foldl_val, CostedWith.dite_val, CostedWith.pure_val, smdpDynaBackupStep,
    dite_eq_ite]
theorem smdpLearnAndPlan_eq_run {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    smdpLearnAndPlan state optionPolicy input =
      let planned := runSmdpBackups cfg.planBudget (afterSmdpLearn state input) optionPolicy
      (planned.1, ⟨planned.2, .learnCurrent :: List.replicate planned.2 .planBackup⟩) := by
  simp only [smdpLearnAndPlan, smdpLearnAndPlanCosted, afterSmdpLearn, runSmdpBackups,
    CostedWith.bind_val, CostedWith.op_val, CostedWith.mapSite_val]

private theorem traceRange_bounds (t : ModelTrace) :
    t.value.Finite ∧ -64 ≤ numerical32 t.value ∧ numerical32 t.value ≤ 64 :=
  ⟨t.legal.1,
    qel smdp_q_all.2.2.2.2.2.1.symm
      ((numerical32_order traceRange.lower t.value traceRange.lowerFinite t.legal.1).mpr
        t.legal.2.1),
    qle ((numerical32_order t.value traceRange.upper t.legal.1 traceRange.upperFinite).mpr
      t.legal.2.2) smdp_q_all.2.2.2.2.2.2.1⟩

private theorem unitProb_bounds (p : UnitProb) :
    p.value.Finite ∧ 0 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 1 :=
  ⟨p.legal.1,
    qel zero32_val.symm ((numerical32_order Acorn.Poly.unitInterval.lower p.value
      Acorn.Poly.unitInterval.lowerFinite p.legal.1).mpr p.legal.2.1),
    qle ((numerical32_order p.value Acorn.Poly.unitInterval.upper
      p.legal.1 Acorn.Poly.unitInterval.upperFinite).mpr p.legal.2.2) one32_val.2⟩

private theorem latentScalar_bounds (f : LatentScalar) :
    f.value.Finite ∧ -1 ≤ numerical32 f.value ∧ numerical32 f.value ≤ 1 :=
  ⟨f.legal.1,
    qel smdp_q_all.2.2.2.2.1.symm ((numerical32_order Acorn.Poly.unitSigned.lower f.value
      Acorn.Poly.unitSigned.lowerFinite f.legal.1).mpr f.legal.2.1),
    qle ((numerical32_order f.value Acorn.Poly.unitSigned.upper
      f.legal.1 Acorn.Poly.unitSigned.upperFinite).mpr f.legal.2.2) one32_val.2⟩

private theorem narrow_finite_of_abs_le_128 (y : Binary64) (hy : y.Finite)
    (hB : |numerical64 y| ≤ 128) : (Conversion.narrow y).Finite :=
  narrow_finite_of_abs_lt y hy (lt_of_le_of_lt
    (rel (Rat.cast_abs _).symm
      (rle ((Rat.cast_le (K := ℝ)).mpr hB) (Rat.cast_ofNat (α := ℝ) 128)))
    (lt_of_eq_of_lt smdp_r_consts.2.2.2.2.2.2.2.2.2.2.1
      (zpow_lt_bin32_lim 7 (of_decide_eq_true rfl))))

private theorem ulp_bin32_128_le :
    ulp Format.binary32 ((2 : ℝ) ^ (7 : Int)) ≤ (2 : ℝ) ^ (-16 : Int) :=
  le_of_eq ((ulp_zpow Format.binary32 7).trans
    (congrArg ((2 : ℝ) ^ ·) (rfl : Format.binary32.targetExponent (7 + 1) = -16)))

private theorem narrow_error_of_abs_le_128 (y : Binary64) (hy : y.Finite)
    (hB : |numerical64 y| ≤ 128) :
    |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 131072 := by
  have hF := narrow_finite_of_abs_le_128 y hy hB
  have h128 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (7 : Int) :=
    rel (Rat.cast_abs _).symm (rle ((Rat.cast_le (K := ℝ)).mpr hB)
      ((Rat.cast_ofNat (α := ℝ) 128).trans smdp_r_consts.2.2.2.2.2.2.2.2.2.2.1))
  have hUlp : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-16 : Int) :=
    rel (ulp_abs Format.binary32 _).symm
      (rtr (ulp_mono Format.binary32 (abs_nonneg _) h128) ulp_bin32_128_le)
  have hErrR : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
      ((1 / 131072 : ℚ) : ℝ) := by
    rw [narrow_roundNearestEven y hy hF]
    exact rtr (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (rtr (div_le_div_of_nonneg_right hUlp zero_le_two)
        smdp_r_consts.2.2.2.2.2.2.2.2.2.2.2.1)
  rw [← Rat.cast_sub, ← Rat.cast_abs] at hErrR
  exact (Rat.cast_le (K := ℝ)).mp hErrR

private theorem clamp_interval_lip (lo hi x y : ℚ) :
    |max lo (min hi x) - max lo (min hi y)| ≤ |x - y| := by
  have hMin : |min hi x - min hi y| ≤ |x - y| := by
    rcases le_total hi x with hx | hx <;> rcases le_total hi y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy),
        abs_of_nonneg (sub_nonneg.mpr (qtr hy hx))]
      exact sub_le_sub_right hx y
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr (qtr hx hy)), neg_sub, neg_sub]
      exact sub_le_sub_right hy x
    · rw [min_eq_right hx, min_eq_right hy]
  have hMax : ∀ a b : ℚ, |max lo a - max lo b| ≤ |a - b| := fun a b => by
    rcases le_total lo a with ha | ha <;> rcases le_total lo b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (sub_nonneg.mpr ha),
        abs_of_nonneg (sub_nonneg.mpr (qtr hb ha))]
      exact sub_le_sub_left hb a
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (sub_nonpos.mpr hb),
        abs_of_nonpos (sub_nonpos.mpr (qtr ha hb)), neg_sub, neg_sub]
      exact sub_le_sub_left ha b
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact qtr (hMax _ _) hMin

private theorem project_traceRange_eq_clamp (x : Binary32) (hx : x.Finite) :
    numerical32 (Bounded32.project traceRange x).value = max (-64) (min 64 (numerical32 x)) := by
  have hNN : x.isNaN = false := Binary32.finite_not_nan x hx
  have hLoV : numerical32 traceRange.lower = -64 := smdp_q_all.2.2.2.2.2.1
  have hHiV : numerical32 traceRange.upper = 64 := smdp_q_all.2.2.2.2.2.2.1
  change numerical32 (traceRange.saturate x) = _
  rw [Interval32.saturate, Binary32.saturate_eq_less, hNN, Bool.false_or]
  by_cases hL : x.less traceRange.lower = true
  · simp only [hL, ↓reduceIte, hLoV]
    have hLt : numerical32 x < -64 := lt_of_lt_of_eq (of_decide_eq_true
      ((numerical32_less x _ hx traceRange.lowerFinite).symm.trans hL)) hLoV
    rw [min_eq_right (qtr (le_of_lt hLt) smdp_q_all2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      max_eq_left (le_of_lt hLt)]
  · rw [Bool.eq_false_iff.mpr hL]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hGe : -64 ≤ numerical32 x := by
      have hF := Bool.eq_false_iff.mpr hL
      rw [numerical32_less x _ hx traceRange.lowerFinite, hLoV, decide_eq_false_iff_not] at hF
      exact not_lt.mp hF
    by_cases hU : traceRange.upper.less x = true
    · simp only [hU, ↓reduceIte, hHiV]
      have hGt : 64 < numerical32 x := lt_of_eq_of_lt hHiV.symm (of_decide_eq_true
        ((numerical32_less _ x traceRange.upperFinite hx).symm.trans hU))
      rw [min_eq_left (le_of_lt hGt),
        max_eq_right smdp_q_all2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [Bool.eq_false_iff.mpr hU]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hLe : numerical32 x ≤ 64 := by
        have hF := Bool.eq_false_iff.mpr hU
        rw [numerical32_less _ x traceRange.upperFinite hx, hHiV, decide_eq_false_iff_not] at hF
        exact not_lt.mp hF
      rw [min_eq_right hLe, max_eq_right hGe]

private theorem project_unitInterval_eq_clamp (x : Binary32) (hx : x.Finite) :
    numerical32 (Bounded32.project Acorn.Poly.unitInterval x).value =
      max 0 (min 1 (numerical32 x)) := by
  have hNN : x.isNaN = false := Binary32.finite_not_nan x hx
  change numerical32 (Acorn.Poly.unitInterval.saturate x) = _
  rw [Interval32.saturate, Binary32.saturate_eq_less, hNN, Bool.false_or]
  by_cases hL : x.less Acorn.Poly.unitInterval.lower = true
  · simp only [hL, ↓reduceIte]
    have hLt : numerical32 x < 0 := lt_of_lt_of_eq (of_decide_eq_true
      ((numerical32_less x _ hx Acorn.Poly.unitInterval.lowerFinite).symm.trans hL)) zero32_val
    change numerical32 Binary32.zero = _; rw [zero32_val]
    rw [min_eq_right (qtr (le_of_lt hLt) zero_le_one), max_eq_left (le_of_lt hLt)]
  · rw [Bool.eq_false_iff.mpr hL]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hGe : 0 ≤ numerical32 x := by
      have hF := Bool.eq_false_iff.mpr hL
      rw [numerical32_less x _ hx Acorn.Poly.unitInterval.lowerFinite,
        decide_eq_false_iff_not] at hF
      exact not_lt.mp (by change ¬ numerical32 x < numerical32 Binary32.zero at hF
                          rw [zero32_val] at hF; exact hF)
    by_cases hU : Acorn.Poly.unitInterval.upper.less x = true
    · simp only [hU, ↓reduceIte]
      have hGt : 1 < numerical32 x := lt_of_eq_of_lt one32_val.2.symm (of_decide_eq_true
        ((numerical32_less _ x Acorn.Poly.unitInterval.upperFinite hx).symm.trans hU))
      change numerical32 Binary32.one = _; rw [one32_val.2]
      rw [min_eq_left (le_of_lt hGt), max_eq_right zero_le_one]
    · rw [Bool.eq_false_iff.mpr hU]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hLe : numerical32 x ≤ 1 := by
        have hF := Bool.eq_false_iff.mpr hU
        rw [numerical32_less _ x Acorn.Poly.unitInterval.upperFinite hx,
          decide_eq_false_iff_not] at hF
        exact not_lt.mp (by change ¬ numerical32 Binary32.one < numerical32 x at hF
                            rw [one32_val.2] at hF; exact hF)
      rw [min_eq_right hLe, max_eq_right hGe]

theorem updateStateTraceEntry_pos_approx_rat (gamma : StrictDiscount)
    (traceCoeff rho : UnitProb) (prevTrace : ModelTrace) (feature : LatentScalar)
    (hRhoPos : 0 < numerical32 rho.value) :
    let exact := numerical32 gamma.value * numerical32 traceCoeff.value *
      numerical32 prevTrace.value + numerical32 rho.value * numerical32 feature.value
    |numerical32 (updateStateTraceEntry gamma traceCoeff rho prevTrace feature).value -
        max (-64) (min 64 exact)| ≤ 1 / 65536 := by
  have hQ := smdp_q_all.2.2.2.2.2.2.2; have hQ2 := smdp_q_all2
  have hQ2t := hQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hG := strictDiscount_bounds gamma; have hC := unitProb_bounds traceCoeff
  have hR := unitProb_bounds rho; have hP := traceRange_bounds prevTrace
  have hF := latentScalar_bounds feature
  have hRhoLess : Binary32.zero.less rho.value = true := by
    rw [numerical32_less .zero rho.value zero32_fin hR.1, zero32_val]; exact decide_eq_true hRhoPos
  have hG1 : numerical32 gamma.value ≤ 1 := qtr hG.2.2 hQ.1
  have hPAbs : |numerical32 prevTrace.value| ≤ 64 := qabs_le.mpr ⟨hP.2.1, hP.2.2⟩
  have hFAbs : |numerical32 feature.value| ≤ 1 := qabs_le.mpr ⟨hF.2.1, hF.2.2⟩
  have hGF := Conversion.widen_finite gamma.value hG.1
  have hGN := numerical_widen_exact gamma.value hG.1
  have hCF := Conversion.widen_finite traceCoeff.value hC.1
  have hCN := numerical_widen_exact traceCoeff.value hC.1
  have hRF := Conversion.widen_finite rho.value hR.1
  have hRN := numerical_widen_exact rho.value hR.1
  have hPF := Conversion.widen_finite prevTrace.value hP.1
  have hPN := numerical_widen_exact prevTrace.value hP.1
  have hFF := Conversion.widen_finite feature.value hF.1
  have hFN := numerical_widen_exact feature.value hF.1
  have hGC1 : numerical32 gamma.value * numerical32 traceCoeff.value ≤ 1 :=
    qle (qmul hG1 hC.2.2 hC.2.1 q0le1) (qone_mul _)
  have hDecay := binary64_mul_finite_error _ _ hGF hCF
    (qel (by rw [hGN, hCN, qabs_of_nn (qmul_nn hG.2.1 hC.2.1)])
      (qtr hGC1 (qtr q1le2 hQ.2.2.2.1)))
  let decay64 := (Conversion.widen gamma.value).mul (Conversion.widen traceCoeff.value)
  have hDecayE : |numerical64 decay64 - numerical32 gamma.value * numerical32 traceCoeff.value| ≤
      1 / 137438953472 := by rw [hGN, hCN] at hDecay; exact hDecay.2
  have hDecayAbs : |numerical64 decay64| ≤ 2 :=
    qtr (q_abs_le_of_sub hDecayE (qel (qabs_of_nn (qmul_nn hG.2.1 hC.2.1)) hGC1))
      (qtr (qadd_r hQ.2.1) hQ.2.2.1)
  have hDecayed := binary64_mul_finite_error decay64 (Conversion.widen prevTrace.value) hDecay.1 hPF
    (qel (by rw [hPN, qabs_mul]) (qtr (qmul hDecayAbs hPAbs (qabs_nn _) q0le2) hQ2t.1))
  let decayed64 := decay64.mul (Conversion.widen prevTrace.value)
  have hDecayedE : |numerical64 decayed64 -
      numerical32 gamma.value * numerical32 traceCoeff.value * numerical32 prevTrace.value| ≤
      65 / 137438953472 :=
    qle (q_sub_mul_err_left (by rw [hPN] at hDecayed; exact hDecayed.2) hDecayE hPAbs) hQ2.2.2.1
  have hCur1 : |numerical32 rho.value * numerical32 feature.value| ≤ 1 :=
    qel ((qabs_mul _ _).trans (congrArg (· * |numerical32 feature.value|) (qabs_of_nn hR.2.1)))
      (qle (qmul hR.2.2 hFAbs (qabs_nn _) q0le1) (qone_mul _))
  have hCur := binary64_mul_finite_error _ _ hRF hFF
    (qel (by rw [hRN, hFN]) (qtr hCur1 (qtr q1le2 hQ.2.2.2.1)))
  let current64 := (Conversion.widen rho.value).mul (Conversion.widen feature.value)
  have hCurE : |numerical64 current64 - numerical32 rho.value * numerical32 feature.value| ≤
      1 / 137438953472 := by rw [hRN, hFN] at hCur; exact hCur.2
  have hExactAbs : |numerical32 gamma.value * numerical32 traceCoeff.value *
      numerical32 prevTrace.value + numerical32 rho.value * numerical32 feature.value| ≤ 65 :=
    qtr (qabs_add _ _) (qle (qadd (qel ((qabs_mul _ _).trans
      (congrArg (· * |numerical32 prevTrace.value|) (qabs_of_nn (qmul_nn hG.2.1 hC.2.1))))
      (qle (qmul hGC1 hPAbs (qabs_nn _) q0le1) (qone_mul _))) hCur1) hQ2t.2.1)
  have hSumDiff : |numerical64 decayed64 + numerical64 current64 -
      (numerical32 gamma.value * numerical32 traceCoeff.value * numerical32 prevTrace.value +
        numerical32 rho.value * numerical32 feature.value)| ≤ 66 / 137438953472 :=
    qle (q_add_sub_err hDecayedE hCurE) hQ2.2.2.2.1
  have hNext := binary64_add_finite_error decayed64 current64 hDecayed.1 hCur.1
    (qtr (q_abs_le_of_sub hSumDiff hExactAbs) hQ2.1)
  let next64 := decayed64.add current64
  have hNextE : |numerical64 next64 -
      (numerical32 gamma.value * numerical32 traceCoeff.value * numerical32 prevTrace.value +
        numerical32 rho.value * numerical32 feature.value)| ≤ 67 / 137438953472 :=
    qle (q_tri_err hNext.2 hSumDiff) hQ2.2.2.2.2.1
  have hNextAbs128 : |numerical64 next64| ≤ 128 :=
    qtr (q_abs_le_of_sub hNextE hExactAbs) hQ2.2.1
  have hNarF := narrow_finite_of_abs_le_128 next64 hNext.1 hNextAbs128
  have hNarE := narrow_error_of_abs_le_128 next64 hNext.1 hNextAbs128
  have hPreErr := qtr (q_tri_err hNarE hNextE) hQ.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [updateStateTraceEntry]; rw [ite_eq_left hRhoLess]
  rw [project_traceRange_eq_clamp (Conversion.narrow next64) hNarF]
  exact qtr (clamp_interval_lip (-64) 64 _ _) hPreErr

private theorem b32_pos_min_subnormal (x : Binary32) (hx : x.Finite) (hPos : 0 < numerical32 x) :
    (2 : ℚ) ^ (-149 : Int) ≤ numerical32 x := by
  have hMinF : (⟨1⟩ : Binary32).Finite := of_decide_eq_true rfl
  have hMinV : numerical32 ⟨1⟩ = (2 : ℚ) ^ (-149 : Int) := by
    change (1 : ℚ) * 1 * (2 : ℚ) ^ (-149 : Int) = (2 : ℚ) ^ (-149 : Int); rw [qone_mul, qone_mul]
  have hLt : Binary32.zero.less x = true := by
    rw [numerical32_less .zero x zero32_fin hx, zero32_val]; exact decide_eq_true hPos
  rw [Binary32.less_finite .zero x zero32_fin hx] at hLt
  have hOrd := (numerical32_order ⟨1⟩ x hMinF hx).mpr
    (show (1 : Int) ≤ x.key from Int.add_one_le_iff.mpr (of_decide_eq_true hLt))
  exact qel hMinV.symm hOrd

private theorem retrace_clipped64_approx (piProb muProb : UnitProb)
    (hPiPos : 0 < numerical32 piProb.value) (hMuPos : 0 < numerical32 muProb.value) :
    let ratio64 := (Conversion.widen piProb.value).div (Conversion.widen muProb.value)
    let clipped64 := if binary64One.less ratio64 then binary64One else ratio64
    clipped64.Finite ∧ 0 ≤ numerical64 clipped64 ∧ numerical64 clipped64 ≤ 1 ∧
      |numerical64 clipped64 - min 1 (numerical32 piProb.value / numerical32 muProb.value)| ≤
        1 / 34359738368 := by
  have hQ2 := smdp_q_all2; have hPi := unitProb_bounds piProb; have hMu := unitProb_bounds muProb
  have hQ2_0 : (0 : ℚ) ≤ 1 / 34359738368 := hQ2.2.2.2.2.2.2.2.2.1
  have hQ2t := hQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPiF := Conversion.widen_finite piProb.value hPi.1
  have hPiN := numerical_widen_exact piProb.value hPi.1
  have hMuF := Conversion.widen_finite muProb.value hMu.1
  have hMuN := numerical_widen_exact muProb.value hMu.1
  have hMuNe : numerical64 (Conversion.widen muProb.value) ≠ 0 := by
    rw [hMuN]; exact ne_of_gt hMuPos
  have hRatPos : 0 < numerical32 piProb.value / numerical32 muProb.value := div_pos hPiPos hMuPos
  let ratio64 := (Conversion.widen piProb.value).div (Conversion.widen muProb.value)
  by_cases hSmall : numerical32 piProb.value / numerical32 muProb.value ≤ 2
  · have hDiv := binary64_div_finite_error _ _ hPiF hMuF hMuNe
      (qel (by rw [hPiN, hMuN, qabs_of_pos hRatPos])
        (qtr hSmall smdp_q_all.2.2.2.2.2.2.2.2.2.2.1))
    have hDivE : |numerical64 ratio64 - numerical32 piProb.value / numerical32 muProb.value| ≤
        1 / 34359738368 := by rw [hPiN, hMuN] at hDiv; exact hDiv.2
    have hNonneg : 0 ≤ numerical64 ratio64 := by
      have hRd := binary64_div_roundNearestEven _ _ hPiF hMuF hMuNe hDiv.1
      rw [hPiN, hMuN] at hRd
      exact rc_nn.mp (rel (roundNearestEven_zero Format.binary64).symm
        (rle (roundNearestEven_mono Format.binary64
          (rle (rc_nn.mpr (qle_of_lt hRatPos)) (rc_div _ _))) hRd.symm))
    dsimp only
    by_cases hGt1 : binary64One.less ratio64 = true
    · rw [ite_eq_left hGt1]
      have h1Lt : 1 < numerical64 ratio64 := qlt_of_eq_lt b64_one_num.symm
        (of_decide_eq_true ((numerical64_less _ _ b64_one_fin hDiv.1).symm.trans hGt1))
      refine ⟨b64_one_fin, qle q0le1 b64_one_num.symm, le_of_eq b64_one_num, ?_⟩
      rw [b64_one_num]
      rcases le_total 1 (numerical32 piProb.value / numerical32 muProb.value) with h1 | h1
      · rw [min_eq_left h1, qsub_self, qabs_zero]; exact hQ2_0
      · rw [min_eq_right h1, qabs_of_nn (qsub_nn.mpr h1)]
        exact qtr (qsub_le_sub_r (qle_of_lt h1Lt) _) (qabs_le.mp hDivE).2
    · rw [ite_eq_right hGt1]
      have hLe1 : numerical64 ratio64 ≤ 1 := by
        have hGtF := Bool.eq_false_iff.mpr hGt1
        rw [numerical64_less _ _ b64_one_fin hDiv.1, b64_one_num, decide_eq_false_iff_not] at hGtF
        exact le_of_not_gt hGtF
      refine ⟨hDiv.1, hNonneg, hLe1, ?_⟩
      rcases le_total 1 (numerical32 piProb.value / numerical32 muProb.value) with h1 | h1
      · rw [min_eq_left h1, abs_of_nonpos (qsub_np.mpr hLe1), neg_sub]
        exact sub_le_iff_le_add.mpr (qtr h1 (qle (neg_le_sub_iff_le_add.mp (qabs_le.mp hDivE).1)
          (add_comm _ _)))
      · rw [min_eq_right h1]; exact hDivE
  · have hGt2 : 2 < numerical32 piProb.value / numerical32 muProb.value := not_le.mp hSmall
    have hRatHi : numerical32 piProb.value / numerical32 muProb.value ≤ (2 : ℚ) ^ (149 : Int) :=
      qle (div_le_div₀ q0le1 hPi.2.2 (q2_pos _)
        (b32_pos_min_subnormal muProb.value hMu.1 hMuPos))
        (by rw [one_div, zpow_neg, inv_inv])
    have hRatRPos : (0 : ℝ) < ((numerical32 piProb.value / numerical32 muProb.value : ℚ) : ℝ) :=
      rc_pos.mpr hRatPos
    obtain ⟨k, hkLo, hkHi⟩ := exists_binade _ (ne_of_gt hRatRPos)
    rw [abs_of_pos hRatRPos] at hkLo hkHi
    have hkLoQ : (2 : ℚ) ^ k ≤ numerical32 piProb.value / numerical32 muProb.value :=
      rc_le.mp (rel (r_zpow_cast k) hkLo)
    have hkHiQ : numerical32 piProb.value / numerical32 muProb.value < (2 : ℚ) ^ (k + 1) :=
      rc_lt.mp (lt_of_lt_of_eq hkHi (r_zpow_cast (k + 1)).symm)
    have hkGe1 : (1 : Int) ≤ k := by
      by_contra hLt
      exact not_lt_of_ge (qle (q2_le (Int.add_one_le_iff.mpr (Int.not_le.mp hLt))) (zpow_one _))
        (lt_trans hGt2 hkHiQ)
    have hkLe149 : k ≤ 149 := by
      by_contra hGt
      exact not_lt_of_ge (qtr hkLoQ hRatHi)
        (qlt_of_lt_le (q2_lt_dec (a := 149) (b := 150))
          (q2_le (Int.add_one_le_iff.mpr (Int.not_le.mp hGt))))
    have hLNorm := (model_unpack_format Format.binary64 (Nat.le_of_ble_eq_true rfl)
      (Conversion.widen piProb.value).bits.toBitVec ((model_decoded64_finite _).mpr hPiF)).1
    have hRNorm := (model_unpack_format Format.binary64 (Nat.le_of_ble_eq_true rfl)
      (Conversion.widen muProb.value).bits.toBitVec ((model_decoded64_finite _).mpr hMuF)).1
    have hLocal := model_div_dyadic_local Format.binary64
      (decoded64 (Conversion.widen piProb.value)) (decoded64 (Conversion.widen muProb.value))
      hLNorm hRNorm hMuNe (k + 1) (by
        change |numerical64 (Conversion.widen piProb.value) /
          numerical64 (Conversion.widen muProb.value)| ≤ (2 : ℚ) ^ (k + 1)
        rw [hPiN, hMuN, qabs_of_pos hRatPos]; exact qle_of_lt hkHiQ)
    have hMaxExp : max ((k + 1) + 1 - Format.binary64.mantissaBits)
        Format.binary64.minExponent = k - 51 := int_max_51 k hkGe1
    have hRad : 2 * (2 : ℚ) ^ (k - 51) = (2 : ℚ) ^ (k - 50) :=
      (zpow_one_add₀ q2ne0 (k - 51)).symm.trans (congrArg ((2 : ℚ) ^ ·) (int_1_add_sub51 k))
    have hUnpE : |unpackedValue (UnpackedFloat.div Format.binary64
        (decoded64 (Conversion.widen piProb.value))
        (decoded64 (Conversion.widen muProb.value))) -
        numerical32 piProb.value / numerical32 muProb.value| ≤ (2 : ℚ) ^ (k - 50) := by
      have hE := hLocal.2
      change |unpackedValue _ - numerical64 (Conversion.widen piProb.value) /
        numerical64 (Conversion.widen muProb.value)| ≤ _ at hE
      rw [hPiN, hMuN, hMaxExp, hRad] at hE; exact hE
    have hErrSmall : (2 : ℚ) ^ (k - 50) ≤ (2 : ℚ) ^ k / 4 := by
      rw [Int.sub_eq_add_neg, zpow_add₀ q2ne0, div_eq_mul_inv]
      exact qmul_l (qle (q2_le_dec (a := -50) (b := -2)) hQ2t.1.symm) (q2_nn k)
    have hPowKPos : (2 : ℚ) ≤ (2 : ℚ) ^ k := qel (zpow_one (2 : ℚ)).symm (q2_le hkGe1)
    have hFits : ModelFits Format.binary64 (UnpackedFloat.div Format.binary64
        (decoded64 (Conversion.widen piProb.value))
        (decoded64 (Conversion.widen muProb.value))) := by
      apply model_fits_of_value_bound Format.binary64 _
        (model_normalized_finite _ _ hLocal.1) 152 (of_decide_eq_true rfl)
      have hSum : (2 : ℚ) ^ (149 : Int) + (2 : ℚ) ^ (149 : Int) ≤ (2 : ℚ) ^ (152 : Int) :=
        qel ((two_mul _).symm.trans (zpow_one_add₀ q2ne0 149).symm)
          (q2_le_dec (a := 150) (b := 152))
      exact qtr (q_abs_le_of_sub hUnpE (qel (qabs_of_pos hRatPos) hRatHi))
        (qtr (qadd_r (q2_le (Int.le_trans (Int.sub_le_self k (of_decide_eq_true rfl)) hkLe149)))
          hSum)
    have hDec := model_div64_decoded _ _ hPiF hMuF hLocal.1 hFits
    have hFin : ratio64.Finite := (model_decoded64_finite _).mp (by
      rw [hDec]; exact model_normalized_finite _ _ hLocal.1)
    have hNumE : |numerical64 ratio64 - numerical32 piProb.value / numerical32 muProb.value| ≤
        (2 : ℚ) ^ (k - 50) := by
      change |unpackedValue (decoded64 ratio64) - _| ≤ _; rw [hDec]; exact hUnpE
    have hGt1 : 1 < numerical64 ratio64 := by
      have hSub : (2 : ℚ) ^ k - (2 : ℚ) ^ k / 4 ≤ numerical64 ratio64 :=
        qtr (qsub_le_sub hkLoQ hErrSmall)
          (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (qabs_le.mp hNumE).1))
      have h34 : (3 / 4 : ℚ) * (2 : ℚ) ^ k = (2 : ℚ) ^ k - (2 : ℚ) ^ k / 4 := by
        rw [← hQ2t.2.2.2, sub_mul, qone_mul, one_div_mul_eq_div]
      exact qlt_of_lt_le hQ2t.2.1 (qtr (qmul_l hPowKPos hQ2t.2.2.1) (qel h34 hSub))
    have hLess1 : binary64One.less ratio64 = true := by
      rw [numerical64_less _ _ b64_one_fin hFin, b64_one_num]; exact decide_eq_true hGt1
    dsimp only; rw [ite_eq_left hLess1, min_eq_left (qtr q1le2 (qle_of_lt hGt2))]
    refine ⟨b64_one_fin, qle q0le1 b64_one_num.symm, le_of_eq b64_one_num, ?_⟩
    rw [b64_one_num, qsub_self, qabs_zero]; exact hQ2_0

private theorem narrow_unit_mul_approx (a : UnitProb) (b64 : Binary64)
    (hbF : b64.Finite) (hb0 : 0 ≤ numerical64 b64) (hb1 : numerical64 b64 ≤ 1) :
    |numerical32 (Bounded32.project Acorn.Poly.unitInterval
        (Conversion.narrow ((Conversion.widen a.value).mul b64))).value -
        numerical32 a.value * numerical64 b64| ≤ 1 / 4194304 := by
  have hQ := smdp_q_all.2.2.2.2.2.2.2; have hQ2 := smdp_q_all2; have hA := unitProb_bounds a
  have hAF := Conversion.widen_finite a.value hA.1; have hAN := numerical_widen_exact a.value hA.1
  have hProd0 : 0 ≤ numerical32 a.value * numerical64 b64 := qmul_nn hA.2.1 hb0
  have hProd1 : numerical32 a.value * numerical64 b64 ≤ 1 :=
    qle (qmul hA.2.2 hb1 hb0 q0le1) (qone_mul _)
  have hMul := binary64_mul_finite_error _ _ hAF hbF
    (qel (by rw [hAN, qabs_of_nn hProd0]) (qtr hProd1 (qtr q1le2 hQ.2.2.2.1)))
  let p64 := (Conversion.widen a.value).mul b64
  have hMulE : |numerical64 p64 - numerical32 a.value * numerical64 b64| ≤ 1 / 137438953472 := by
    rw [hAN] at hMul; exact hMul.2
  have hP64Abs : |numerical64 p64| ≤ 2 :=
    qtr (q_abs_le_of_sub hMulE (qel (qabs_of_nn hProd0) hProd1)) (qtr (qadd_r hQ.2.1) hQ.2.2.1)
  have hNarF := narrow_finite_of_abs_le_two p64 hMul.1 hP64Abs
  have hNarER := narrow_error_of_abs_le_two p64 hMul.1 hP64Abs
  have hNarEQ : |numerical32 (Conversion.narrow p64) - numerical64 p64| ≤ 1 / 8388608 := by
    rw [smdp_r_consts.2.2.2.2.2.2.2.2.1, ← rc_sub, ← rc_abs] at hNarER
    exact rc_le.mp hNarER
  have hTot := qtr (q_tri_err hNarEQ hMulE) hQ2.2.2.2.2.2.1
  rw [project_unitInterval_eq_clamp (Conversion.narrow p64) hNarF]
  have hClampEq : max 0 (min 1 (numerical32 a.value * numerical64 b64)) =
      numerical32 a.value * numerical64 b64 := by rw [min_eq_right hProd1, max_eq_right hProd0]
  rw [← hClampEq]; exact qtr (clamp_interval_lip 0 1 _ _) hTot

theorem realTraceCoeff_approx_lambda_mul_rho (mode : OffPolicyTraceMode)
    (lambda piProb muProb : UnitProb) :
    let tc := offPolicyTraceWeight mode lambda piProb muProb
    let rho := realTransitionWeight mode piProb muProb
    |numerical32 tc.value - numerical32 lambda.value * numerical32 rho.value| ≤ 1 / 1048576 ∧
      (mode = .retrace →
        |numerical32 rho.value -
          (if 0 < numerical32 piProb.value ∧ 0 < numerical32 muProb.value then
            min 1 (numerical32 piProb.value / numerical32 muProb.value) else 0)| ≤ 1 / 2097152) ∧
      (mode = .treeBackup →
        |numerical32 rho.value - numerical32 piProb.value| ≤ 1 / 4194304) := by
  have hQ2t := smdp_q_all2.2.2.2.2.2.2
  have hL := unitProb_bounds lambda; have hPi := unitProb_bounds piProb
  have hMu := unitProb_bounds muProb; have hOneN : numerical32 oneUnit.value = 1 := one32_val.2
  cases mode with
  | retrace =>
    by_cases hPos : 0 < numerical32 piProb.value ∧ 0 < numerical32 muProb.value
    · have hPiL : Binary32.zero.less piProb.value = true := by
        rw [numerical32_less .zero _ zero32_fin hPi.1, zero32_val]; exact decide_eq_true hPos.1
      have hMuL : Binary32.zero.less muProb.value = true := by
        rw [numerical32_less .zero _ zero32_fin hMu.1, zero32_val]; exact decide_eq_true hPos.2
      have hClip := retrace_clipped64_approx piProb muProb hPos.1 hPos.2
      let ratio64 := (Conversion.widen piProb.value).div (Conversion.widen muProb.value)
      let clipped64 := if binary64One.less ratio64 then binary64One else ratio64
      have hTcEq : offPolicyTraceWeight .retrace lambda piProb muProb =
          Bounded32.project Acorn.Poly.unitInterval
            (Conversion.narrow ((Conversion.widen lambda.value).mul clipped64)) := by
        dsimp only [offPolicyTraceWeight, retraceWeight]; rw [hPiL, hMuL]; rfl
      have hRhoEq : realTransitionWeight .retrace piProb muProb =
          Bounded32.project Acorn.Poly.unitInterval
            (Conversion.narrow ((Conversion.widen oneUnit.value).mul clipped64)) := by
        dsimp only [realTransitionWeight, offPolicyTraceWeight, retraceWeight]; rw [hPiL, hMuL]; rfl
      have hTcA := narrow_unit_mul_approx lambda clipped64 hClip.1 hClip.2.1 hClip.2.2.1
      have hRhoA := narrow_unit_mul_approx oneUnit clipped64 hClip.1 hClip.2.1 hClip.2.2.1
      rw [hOneN, qone_mul] at hRhoA
      refine ⟨?_, fun _ => ?_, fun h => nomatch h⟩
      · rw [hTcEq, hRhoEq]; rw [qabs_sub_comm] at hRhoA
        exact qtr (q_sub_mul_err hTcA hRhoA hL.2.1 hL.2.2) hQ2t.1
      · rw [hRhoEq, ite_eq_left hPos]
        exact qtr (q_tri_err hRhoA hClip.2.2.2) hQ2t.2.1
    · have hGuard : (!(Binary32.zero.less muProb.value) || !(Binary32.zero.less piProb.value)) =
          true := by
        by_cases hPi0 : numerical32 piProb.value = 0
        · rw [binary32_zero_not_less_of_num_zero piProb.value hPi.1 hPi0,
            Bool.not_false, Bool.or_true]
        · have hMu0 : numerical32 muProb.value = 0 := by
            have hPiPos : 0 < numerical32 piProb.value := qlt_of_le_ne hPi.2.1 (Ne.symm hPi0)
            by_contra hMuNe
            exact hPos ⟨hPiPos, qlt_of_le_ne hMu.2.1 (Ne.symm hMuNe)⟩
          rw [binary32_zero_not_less_of_num_zero muProb.value hMu.1 hMu0]; rfl
      have hTcZ : offPolicyTraceWeight .retrace lambda piProb muProb = zeroUnit := by
        dsimp only [offPolicyTraceWeight, retraceWeight]; rw [hGuard]; rfl
      have hRhoZ : realTransitionWeight .retrace piProb muProb = zeroUnit := by
        dsimp only [realTransitionWeight, offPolicyTraceWeight, retraceWeight]; rw [hGuard]; rfl
      refine ⟨?_, fun _ => ?_, fun h => nomatch h⟩
      · rw [hTcZ, hRhoZ]
        change |numerical32 .zero - numerical32 lambda.value * numerical32 .zero| ≤ _
        rw [zero32_val, qmul_zero, qsub_self, qabs_zero]; exact hQ2t.2.2.2.1
      · rw [hRhoZ, ite_eq_right hPos]; change |numerical32 .zero - 0| ≤ _
        rw [zero32_val, qsub_self, qabs_zero]; exact hQ2t.2.2.2.2.1
  | treeBackup =>
    by_cases hPi0 : numerical32 piProb.value = 0
    · have hPiF := binary32_zero_not_less_of_num_zero piProb.value hPi.1 hPi0
      have hTcZ := offPolicyTraceWeight_not_pos_target .treeBackup lambda piProb muProb hPiF
      have hRhoZ : realTransitionWeight .treeBackup piProb muProb = zeroUnit :=
        offPolicyTraceWeight_not_pos_target .treeBackup oneUnit piProb muProb hPiF
      refine ⟨?_, (fun h => nomatch h), fun _ => ?_⟩
      · rw [hTcZ, hRhoZ]
        change |numerical32 .zero - numerical32 lambda.value * numerical32 .zero| ≤ _
        rw [zero32_val, qmul_zero, qsub_self, qabs_zero]; exact hQ2t.2.2.2.1
      · rw [hRhoZ, hPi0]; change |numerical32 .zero - 0| ≤ _
        rw [zero32_val, qsub_self, qabs_zero]; exact hQ2t.2.2.2.2.2.1
    · have hPiPos : 0 < numerical32 piProb.value := qlt_of_le_ne hPi.2.1 (Ne.symm hPi0)
      have hPiL : Binary32.zero.less piProb.value = true := by
        rw [numerical32_less .zero _ zero32_fin hPi.1, zero32_val]; exact decide_eq_true hPiPos
      have hOneL : Binary32.zero.less oneUnit.value = true := rfl
      have hRhoEq : realTransitionWeight .treeBackup piProb muProb =
          Bounded32.project Acorn.Poly.unitInterval
            (Conversion.narrow ((Conversion.widen oneUnit.value).mul
              (Conversion.widen piProb.value))) := by
        dsimp only [realTransitionWeight, offPolicyTraceWeight, treeBackupWeight]
        rw [hOneL, hPiL]; rfl
      have hPiWF := Conversion.widen_finite piProb.value hPi.1
      have hPiWN := numerical_widen_exact piProb.value hPi.1
      have hPiW0 : 0 ≤ numerical64 (Conversion.widen piProb.value) := qle hPi.2.1 hPiWN.symm
      have hPiW1 : numerical64 (Conversion.widen piProb.value) ≤ 1 := qel hPiWN hPi.2.2
      have hRhoA := narrow_unit_mul_approx oneUnit (Conversion.widen piProb.value)
        hPiWF hPiW0 hPiW1
      rw [hOneN, qone_mul, hPiWN] at hRhoA
      refine ⟨?_, (fun h => nomatch h), fun _ => by rw [hRhoEq]; exact hRhoA⟩
      by_cases hLam0 : numerical32 lambda.value = 0
      · have hLamF := binary32_zero_not_less_of_num_zero lambda.value hL.1 hLam0
        have hTcZ : offPolicyTraceWeight .treeBackup lambda piProb muProb = zeroUnit := by
          dsimp only [offPolicyTraceWeight, treeBackupWeight]; rw [hLamF]; rfl
        rw [hTcZ, hLam0]; change |numerical32 .zero - 0 * _| ≤ _
        rw [zero32_val, qzero_mul, qsub_self, qabs_zero]; exact hQ2t.2.2.2.1
      · have hLamPos : 0 < numerical32 lambda.value := qlt_of_le_ne hL.2.1 (Ne.symm hLam0)
        have hLamL : Binary32.zero.less lambda.value = true := by
          rw [numerical32_less .zero _ zero32_fin hL.1, zero32_val]; exact decide_eq_true hLamPos
        have hTcEq : offPolicyTraceWeight .treeBackup lambda piProb muProb =
            Bounded32.project Acorn.Poly.unitInterval
              (Conversion.narrow ((Conversion.widen lambda.value).mul
                (Conversion.widen piProb.value))) := by
          dsimp only [offPolicyTraceWeight, treeBackupWeight]; rw [hLamL, hPiL]; rfl
        have hTcA := narrow_unit_mul_approx lambda (Conversion.widen piProb.value)
          hPiWF hPiW0 hPiW1
        rw [hPiWN] at hTcA; rw [hTcEq, hRhoEq]; rw [qabs_sub_comm] at hRhoA
        exact qtr (q_sub_mul_err hTcA hRhoA hL.2.1 hL.2.2) hQ2t.1

private theorem updateRealStateValueCosted_val {d : Nat} (gamma : StrictDiscount)
    (stepSize traceCoeff rho : UnitProb) (head : LinearHead d) (trace : LinearTrace d)
    (prevLatent : LatentVec d) (target : ValueScalar) :
    let pred := (head.evalCosted prevLatent).val
    let err64 := (Conversion.widen target.value).sub (Conversion.widen pred.value)
    let nextTrW := Vector.ofFn fun idx : Fin d =>
      updateStateTraceEntry gamma traceCoeff rho (trace.weights.get idx) (prevLatent.get idx)
    let nextTrB := updateStateTraceEntry gamma traceCoeff rho trace.bias oneLatent
    (updateRealStateValueCosted gamma stepSize traceCoeff rho head trace prevLatent target).val =
      (⟨Vector.ofFn fun idx =>
          safeUpdateWeight64 stepSize err64 (head.weights.get idx) (nextTrW.get idx),
        safeUpdateWeight64 stepSize err64 head.bias nextTrB⟩,
      ⟨nextTrW, nextTrB⟩) := by
  simp only [updateRealStateValueCosted, updateSliceScalarHeadCosted, CostedWith.bind_val,
    CostedWith.mapSite_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]

private theorem updateRealActionValuesCosted_get_val {d actionCount : Nat} (gamma : StrictDiscount)
    (stepSize traceCoeff : UnitProb) (heads : Vector (LinearHead d) actionCount)
    (traces : Vector (LinearTrace d) actionCount) (prevLatent : LatentVec d)
    (action : Fin actionCount) (target : ValueScalar) (a : Fin actionCount) :
    let qPrev := ((heads.get action).evalCosted prevLatent).val
    let deltaQ64 := (Conversion.widen target.value).sub (Conversion.widen qPrev.value)
    let nextTrW := Vector.ofFn fun idx : Fin d =>
      updateActionTraceEntry gamma traceCoeff ((traces.get a).weights.get idx)
        (prevLatent.get idx) (a.val == action.val)
    let nextTrB := updateActionTraceEntry gamma traceCoeff (traces.get a).bias oneLatent
      (a.val == action.val)
    let res := (updateRealActionValuesCosted gamma stepSize traceCoeff heads traces
      prevLatent action target).val
    res.1.get a = ⟨Vector.ofFn fun idx =>
        safeUpdateWeight64 stepSize deltaQ64 ((heads.get a).weights.get idx) (nextTrW.get idx),
      safeUpdateWeight64 stepSize deltaQ64 (heads.get a).bias nextTrB⟩ ∧
    res.2.get a = ⟨nextTrW, nextTrB⟩ := by
  refine ⟨?_, ?_⟩ <;>
    simp only [updateRealActionValuesCosted, updateRealActionSliceCosted,
      updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.mapFinIdx_val, CostedWith.mapVector_val, CostedWith.ofFn_val, CostedWith.op_val,
      CostedWith.pure_val, vector_get_map_eq, vector_get_mapFinIdx_eq]

theorem smdpRealUpdate_step_eq {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (input : SmdpTransitionInput cfg.model) :
    let after := afterSmdpLearn state input
    let target := bellmanTarget cfg.gamma input.reward
      (state.stateValue.evalCosted input.nextLatent).val
    let realRho := realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb
    let realTc := offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
      input.targetProb input.behaviorProb
    let deltaV64 := (Conversion.widen target.value).sub
      (Conversion.widen (state.stateValue.evalCosted input.prevLatent).val.value)
    let deltaQ64 := (Conversion.widen target.value).sub
      (Conversion.widen
        ((state.actionValues.get input.action).evalCosted input.prevLatent).val.value)
    after.stateValueTrace.bias =
        updateStateTraceEntry cfg.gamma realTc realRho state.stateValueTrace.bias oneLatent ∧
      (∀ i : Fin cfg.model.latentDim,
        after.stateValueTrace.weights.get i =
          updateStateTraceEntry cfg.gamma realTc realRho
            (state.stateValueTrace.weights.get i) (input.prevLatent.get i)) ∧
      after.stateValue.bias =
        safeUpdateWeight64 cfg.planStepSize deltaV64 state.stateValue.bias
          after.stateValueTrace.bias ∧
      (∀ i : Fin cfg.model.latentDim,
        after.stateValue.weights.get i =
          safeUpdateWeight64 cfg.planStepSize deltaV64 (state.stateValue.weights.get i)
            (after.stateValueTrace.weights.get i)) ∧
      (∀ a : Fin cfg.model.actionCount,
        (after.actionValueTraces.get a).bias =
          updateActionTraceEntry cfg.gamma realTc (state.actionValueTraces.get a).bias
            oneLatent (a.val == input.action.val) ∧
        (∀ i : Fin cfg.model.latentDim,
          (after.actionValueTraces.get a).weights.get i =
            updateActionTraceEntry cfg.gamma realTc
              ((state.actionValueTraces.get a).weights.get i)
              (input.prevLatent.get i) (a.val == input.action.val)) ∧
        (after.actionValues.get a).bias =
          safeUpdateWeight64 cfg.planStepSize deltaQ64 (state.actionValues.get a).bias
            (after.actionValueTraces.get a).bias ∧
        (∀ i : Fin cfg.model.latentDim,
          (after.actionValues.get a).weights.get i =
            safeUpdateWeight64 cfg.planStepSize deltaQ64
              ((state.actionValues.get a).weights.get i)
              ((after.actionValueTraces.get a).weights.get i))) ∧
      (0 < numerical32 realRho.value →
        |numerical32 after.stateValueTrace.bias.value -
          max (-64) (min 64 (numerical32 cfg.gamma.value * numerical32 realTc.value *
            numerical32 state.stateValueTrace.bias.value +
            numerical32 realRho.value * numerical32 oneLatent.value))| ≤ 1 / 65536 ∧
        ∀ i : Fin cfg.model.latentDim,
          |numerical32 (after.stateValueTrace.weights.get i).value -
            max (-64) (min 64 (numerical32 cfg.gamma.value * numerical32 realTc.value *
              numerical32 (state.stateValueTrace.weights.get i).value +
              numerical32 realRho.value * numerical32 (input.prevLatent.get i).value))| ≤
            1 / 65536) := by
  have hL : (smdpModelLearnCosted state input).val.stateValue = state.stateValue ∧
      (smdpModelLearnCosted state input).val.stateValueTrace = state.stateValueTrace ∧
      (smdpModelLearnCosted state input).val.actionValues = state.actionValues ∧
      (smdpModelLearnCosted state input).val.actionValueTraces = state.actionValueTraces := by
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.op_val, and_self]
  dsimp only
  have hVVal := updateRealStateValueCosted_val cfg.gamma cfg.planStepSize
    (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda input.targetProb input.behaviorProb)
    (realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb)
    state.stateValue state.stateValueTrace input.prevLatent
    (bellmanTarget cfg.gamma input.reward (state.stateValue.evalCosted input.nextLatent).val)
  dsimp only at hVVal
  have hV1 : (afterSmdpLearn state input).stateValue =
      (updateRealStateValueCosted cfg.gamma cfg.planStepSize
        (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
          input.targetProb input.behaviorProb)
        (realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb)
        state.stateValue state.stateValueTrace input.prevLatent
        (bellmanTarget cfg.gamma input.reward
          (state.stateValue.evalCosted input.nextLatent).val)).val.1 := by
    simp only [afterSmdpLearn, hL.1, hL.2.1]
  have hV2 : (afterSmdpLearn state input).stateValueTrace =
      (updateRealStateValueCosted cfg.gamma cfg.planStepSize
        (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
          input.targetProb input.behaviorProb)
        (realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb)
        state.stateValue state.stateValueTrace input.prevLatent
        (bellmanTarget cfg.gamma input.reward
          (state.stateValue.evalCosted input.nextLatent).val)).val.2 := by
    simp only [afterSmdpLearn, hL.1, hL.2.1]
  rw [hVVal] at hV1 hV2
  have hTrB : (afterSmdpLearn state input).stateValueTrace.bias =
      updateStateTraceEntry cfg.gamma
        (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
          input.targetProb input.behaviorProb)
        (realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb)
        state.stateValueTrace.bias oneLatent := by rw [hV2]
  have hTrW : ∀ i : Fin cfg.model.latentDim,
      (afterSmdpLearn state input).stateValueTrace.weights.get i =
        updateStateTraceEntry cfg.gamma
          (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
            input.targetProb input.behaviorProb)
          (realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb)
          (state.stateValueTrace.weights.get i) (input.prevLatent.get i) := fun i => by
    rw [hV2]; exact vector_get_ofFn_eq _ i
  refine ⟨hTrB, hTrW, by rw [hV1, hV2], fun i => by rw [hV1, hV2]; exact vector_get_ofFn_eq _ i,
    fun a => ?_, fun hRhoPos => ⟨?_, fun i => ?_⟩⟩
  · have hQ := updateRealActionValuesCosted_get_val cfg.gamma cfg.planStepSize
      (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
        input.targetProb input.behaviorProb)
      state.actionValues state.actionValueTraces input.prevLatent input.action
      (bellmanTarget cfg.gamma input.reward (state.stateValue.evalCosted input.nextLatent).val) a
    dsimp only at hQ
    have hQ1 : (afterSmdpLearn state input).actionValues.get a =
        (updateRealActionValuesCosted cfg.gamma cfg.planStepSize
          (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
            input.targetProb input.behaviorProb)
          state.actionValues state.actionValueTraces input.prevLatent input.action
          (bellmanTarget cfg.gamma input.reward
            (state.stateValue.evalCosted input.nextLatent).val)).val.1.get a := by
      simp only [afterSmdpLearn, hL.1, hL.2.2.1, hL.2.2.2]
    have hQ2 : (afterSmdpLearn state input).actionValueTraces.get a =
        (updateRealActionValuesCosted cfg.gamma cfg.planStepSize
          (offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
            input.targetProb input.behaviorProb)
          state.actionValues state.actionValueTraces input.prevLatent input.action
          (bellmanTarget cfg.gamma input.reward
            (state.stateValue.evalCosted input.nextLatent).val)).val.2.get a := by
      simp only [afterSmdpLearn, hL.1, hL.2.2.1, hL.2.2.2]
    rw [hQ.1] at hQ1; rw [hQ.2] at hQ2
    exact ⟨by rw [hQ2], fun i => by rw [hQ2]; exact vector_get_ofFn_eq _ i,
      by rw [hQ1, hQ2], fun i => by rw [hQ1, hQ2]; exact vector_get_ofFn_eq _ i⟩
  · rw [hTrB]; exact updateStateTraceEntry_pos_approx_rat cfg.gamma _ _ _ oneLatent hRhoPos
  · rw [hTrW i]; exact updateStateTraceEntry_pos_approx_rat cfg.gamma _ _ _ _ hRhoPos

theorem smdpRealUpdate_zeroTarget_preserves_stateValue_and_cuts_traces {cfg : PlannerConfig}
    (state : SmdpPlannerState cfg) (input : SmdpTransitionInput cfg.model)
    (hZeroTarget : numerical32 input.targetProb.value = 0) :
    let after := afterSmdpLearn state input
    after.stateValue = state.stateValue ∧
      after.stateValueTrace = LinearTrace.zero cfg.model.latentDim ∧
      ∀ a : Fin cfg.model.actionCount, a ≠ input.action →
        after.actionValues.get a = state.actionValues.get a ∧
          after.actionValueTraces.get a = LinearTrace.zero cfg.model.latentDim := by
  have hNotPos : Binary32.zero.less input.targetProb.value = false :=
    binary32_zero_not_less_of_num_zero input.targetProb.value input.targetProb.legal.1 hZeroTarget
  have hRho :
      realTransitionWeight cfg.model.traceMode input.targetProb input.behaviorProb = zeroUnit :=
    offPolicyTraceWeight_not_pos_target _ oneUnit _ _ hNotPos
  have hTc :
      offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda input.targetProb
        input.behaviorProb = zeroUnit :=
    offPolicyTraceWeight_not_pos_target _ _ _ _ hNotPos
  have hStZero : ∀ (tr : ModelTrace) (f : LatentScalar),
      updateStateTraceEntry cfg.gamma zeroUnit zeroUnit tr f = zeroTrace := fun tr f => by
    simp only [updateStateTraceEntry, b32_zero_not_less_zeroUnit, Bool.false_eq_true, ↓reduceIte]
  have hActZero : ∀ (tr : ModelTrace) (f : LatentScalar),
      updateActionTraceEntry cfg.gamma zeroUnit tr f false = zeroTrace := fun tr f => by
    simp only [updateActionTraceEntry, b32_zero_not_less_zeroUnit, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  have hStep := smdpRealUpdate_step_eq state input
  dsimp only at hStep ⊢
  rw [hRho, hTc] at hStep
  have hVTr : (afterSmdpLearn state input).stateValueTrace =
      LinearTrace.zero cfg.model.latentDim := by
    cases hEq : (afterSmdpLearn state input).stateValueTrace with
    | mk ws bs =>
      unfold LinearTrace.zero; congr 1
      · ext i hi
        have hW := hStep.2.1 ⟨i, hi⟩
        rw [hEq, hStZero] at hW
        rw [Vector.getElem_replicate]; exact hW
      · have hB := hStep.1; rw [hEq, hStZero] at hB; exact hB
  have hVHead : (afterSmdpLearn state input).stateValue = state.stateValue := by
    cases hEq : (afterSmdpLearn state input).stateValue with
    | mk ws bs =>
      cases hS : state.stateValue with
      | mk sws sbs =>
        congr 1
        · ext i hi
          have hW := hStep.2.2.2.1 ⟨i, hi⟩
          rw [hEq, hS, hVTr] at hW
          have hZ : (LinearTrace.zero cfg.model.latentDim).weights.get ⟨i, hi⟩ = zeroTrace :=
            Vector.getElem_replicate hi
          rw [hZ, safeUpdate_zero] at hW
          exact hW
        · have hB := hStep.2.2.1
          rw [hEq, hS, hVTr] at hB
          change bs = safeUpdateWeight64 _ _ sbs zeroTrace at hB
          rw [safeUpdate_zero] at hB; exact hB
  refine ⟨hVHead, hVTr, fun a hNe => ?_⟩
  have hNeVal : (a.val == input.action.val) = false := beq_false_of_ne (fun h => hNe (Fin.ext h))
  have hA := hStep.2.2.2.2.1 a
  rw [hNeVal] at hA
  have hATr : (afterSmdpLearn state input).actionValueTraces.get a =
      LinearTrace.zero cfg.model.latentDim := by
    cases hEq : (afterSmdpLearn state input).actionValueTraces.get a with
    | mk ws bs =>
      unfold LinearTrace.zero; congr 1
      · ext i hi
        have hW := hA.2.1 ⟨i, hi⟩
        rw [hEq, hActZero] at hW
        rw [Vector.getElem_replicate]; exact hW
      · have hB := hA.1; rw [hEq, hActZero] at hB; exact hB
  refine ⟨?_, hATr⟩
  cases hEq : (afterSmdpLearn state input).actionValues.get a with
  | mk ws bs =>
    cases hS : state.actionValues.get a with
    | mk sws sbs =>
      congr 1
      · ext i hi
        have hW := hA.2.2.2 ⟨i, hi⟩
        rw [hEq, hS, hATr] at hW
        have hZ : (LinearTrace.zero cfg.model.latentDim).weights.get ⟨i, hi⟩ = zeroTrace :=
          Vector.getElem_replicate hi
        rw [hZ, safeUpdate_zero] at hW
        exact hW
      · have hB := hA.2.2.1
        rw [hEq, hS, hATr] at hB
        change bs = safeUpdateWeight64 _ _ sbs zeroTrace at hB
        rw [safeUpdate_zero] at hB; exact hB

theorem smdpLearnAndPlan_treeBackup_independent_of_behaviorProb {cfg : PlannerConfig}
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (input : SmdpTransitionInput cfg.model) (hMode : cfg.model.traceMode = .treeBackup)
    (mu2 : UnitProb) :
    smdpLearnAndPlan state optionPolicy input =
      smdpLearnAndPlan state optionPolicy { input with behaviorProb := mu2 } := by
  have hML : (smdpModelLearnCosted state input).val =
      (smdpModelLearnCosted state { input with behaviorProb := mu2 }).val := by
    unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.attach_val,
      CostedWith.mapFinIdx_val, CostedWith.mapVector_val, CostedWith.op_val, hMode]
    congr 1
    ext i hi
    simp only [Vector.getElem_mapFinIdx]
    exact GvfHeadState.updateCosted_treeBackup_independent_of_behaviorProb _ _ _ _ _ _ _ _ _ _
  have hAfter : afterSmdpLearn state input =
      afterSmdpLearn state { input with behaviorProb := mu2 } := by
    unfold afterSmdpLearn realTransitionWeight offPolicyTraceWeight
    simp only [hMode, hML]
  rw [smdpLearnAndPlan_eq_run, smdpLearnAndPlan_eq_run, hAfter]
private theorem afterSmdpLearn_popPos {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (input : SmdpTransitionInput cfg.model) :
    0 < (afterSmdpLearn state input).queries.populatedCount :=
  QuerySet.push_populatedCount_pos _ cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩
private theorem smdpLearnAndPlan_foldl_inv {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    let res := smdpLearnAndPlan state optionPolicy input
    res.2.backupsExecuted = cfg.planBudget ∧
      res.2.updates = .learnCurrent :: List.replicate cfg.planBudget .planBackup ∧
      res.1.queries.readCursor.val =
        (state.queries.readCursor.val + cfg.planBudget) %
          min (state.queries.populatedCount + 1) cfg.queryCapacity ∧
      res.1.totalBackups = state.totalBackups + cfg.planBudget.toUInt64 ∧
      res.1.track = advanceTrack state.track input.optionTermProbs input.trackEvent ∧
      res.1.smdpOptions = (afterSmdpLearn state input).smdpOptions ∧
      res.1.queries.populatedCount = min (state.queries.populatedCount + 1) cfg.queryCapacity := by
  rw [smdpLearnAndPlan_eq_run]; dsimp only; rw [runSmdpBackups_eq_foldl]
  have hInv := foldl_smdpBackups_invariants (List.range cfg.planBudget)
    (afterSmdpLearn state input) optionPolicy 0 (afterSmdpLearn_popPos state input)
  have hNe : cfg.planBudget ≠ 0 := Nat.ne_of_gt cfg.planBudgetPos
  simp only [List.length_range, Nat.zero_add, hNe, ↓reduceIte] at hInv
  have hML : (smdpModelLearnCosted state input).val.queries = state.queries ∧
      (smdpModelLearnCosted state input).val.totalBackups = state.totalBackups ∧
      (smdpModelLearnCosted state input).val.track =
        advanceTrack state.track input.optionTermProbs input.trackEvent := by
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.op_val, and_self]
  refine ⟨hInv.1, by rw [hInv.1], ?_, ?_, ?_, hInv.2.2.2.2.1, ?_⟩
  · simpa only [afterSmdpLearn, QuerySet.push, hML.1] using hInv.2.1
  · simpa only [afterSmdpLearn, hML.2.1] using hInv.2.2.1
  · simpa only [afterSmdpLearn, hML.2.2] using hInv.2.2.2.1
  · simpa only [afterSmdpLearn, QuerySet.push, hML.1] using hInv.2.2.2.2.2
theorem smdpLearnAndPlan_updates {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    (smdpLearnAndPlan state optionPolicy input).2.updates =
      .learnCurrent :: List.replicate cfg.planBudget .planBackup :=
  (smdpLearnAndPlan_foldl_inv state optionPolicy input).2.1
theorem smdpPlanner_plansEveryStep_exact {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    (smdpLearnAndPlan state optionPolicy input).2.backupsExecuted = cfg.planBudget ∧
      (smdpLearnAndPlan state optionPolicy input).1.queries.readCursor.val =
        (state.queries.readCursor.val + cfg.planBudget) %
          min (state.queries.populatedCount + 1) cfg.queryCapacity ∧
      (smdpLearnAndPlan state optionPolicy input).1.totalBackups =
        state.totalBackups + cfg.planBudget.toUInt64 ∧
      PlannerUpdateKind.planBackup ∈ (smdpLearnAndPlan state optionPolicy input).2.updates :=
  let h := smdpLearnAndPlan_foldl_inv state optionPolicy input
  ⟨h.1, h.2.2.1, h.2.2.2.1, by
    rw [h.2.1]
    exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt cfg.planBudgetPos, rfl⟩)⟩
theorem smdpLearnAndPlan_track_legal {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    let next := (smdpLearnAndPlan state optionPolicy input).1
    next.track = advanceTrack state.track input.optionTermProbs input.trackEvent ∧
      ¬ (next.track.isExecuting = true ∧ next.track.isFollowing = true) ∧
      next.track.Valid cfg.model.optionCount ∧
      (∀ o1 o2, state.track = .executing o1 → next.track ≠ .following o2) ∧
      (∀ o1 o2, state.track = .following o1 → next.track ≠ .executing o2) ∧
      (∀ opt : Fin cfg.model.optionCount,
        (state.track = .executing opt.val ∨ state.track = .following opt.val) →
        numerical32 (input.optionTermProbs.get opt).value = 1 → next.track = .idle) := by
  have hTrk := (smdpLearnAndPlan_foldl_inv state optionPolicy input).2.2.2.2.1
  refine ⟨hTrk, optionTrack_exclusive _,
    (smdpLearnAndPlan state optionPolicy input).1.trackValid, ?_, ?_, ?_⟩
  · intro o1 o2 hEq; rw [hTrk, hEq]; unfold advanceTrack; split
    · exact OptionTrack.noConfusion
    · cases input.trackEvent <;> exact OptionTrack.noConfusion
  · intro o1 o2 hEq; rw [hTrk, hEq]; unfold advanceTrack; split
    · exact OptionTrack.noConfusion
    · cases input.trackEvent <;> exact OptionTrack.noConfusion
  · intro opt hCur hBeta
    have hNL := binary32_not_less_one_of_num_one _ (input.optionTermProbs.get opt).legal.1 hBeta
    rw [hTrk]
    rcases hCur with h | h <;>
      simp only [h, advanceTrack, optionMustTerminate, opt.isLt, ↓reduceDIte, hNL, Bool.not_false,
        ↓reduceIte]
theorem smdpLearnAndPlan_option_get {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model)
    (opt : Fin cfg.model.optionCount) :
    (smdpLearnAndPlan state optionPolicy input).1.smdpOptions.get opt =
      ((state.smdpOptions.get opt).updateCosted cfg.model.traceMode cfg.model.lambda
        cfg.model.stepSize (input.optionTargetProbs.get opt) input.behaviorProb
        (input.optionTermProbs.get opt) (input.optionNextPolicies.get opt)
        input.prevLatent input.nextLatent input.action input.reward).val := by
  rw [(smdpLearnAndPlan_foldl_inv state optionPolicy input).2.2.2.2.2.1]
  simp only [afterSmdpLearn, smdpModelLearnCosted, CostedWith.bind_val, CostedWith.attach_val,
    CostedWith.mapFinIdx_val, CostedWith.op_val, vector_get_mapFinIdx_eq]
theorem smdpDynaBackup_samples_only_populated {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop) :
    (∀ hPop : 0 < state.queries.populatedCount,
      (state.queries.nextPopulatedQuery hPop).1.val < state.queries.populatedCount ∧
        (state.queries.PopulatedSatisfies P → P (state.queries.nextPopulatedQuery hPop).2.1)) ∧
    (state.queries.populatedCount = 0 → smdpDynaBackupStep state optionPolicy = state) ∧
    (0 < (smdpLearnAndPlan state optionPolicy input).1.queries.populatedCount ∧
      (smdpLearnAndPlan state optionPolicy input).1.queries.populatedCount =
        min (state.queries.populatedCount + 1) cfg.queryCapacity) ∧
    (state.queries.PopulatedSatisfies P → P ⟨input.prevLatent, input.action⟩ →
      (smdpLearnAndPlan state optionPolicy input).1.queries.PopulatedSatisfies P) := by
  have hPopEq := (smdpLearnAndPlan_foldl_inv state optionPolicy input).2.2.2.2.2.2
  refine ⟨fun hPop => ⟨state.queries.nextPopulatedQuery_slot_lt hPop,
      fun hSat => (state.queries.nextPopulatedQuery_satisfies hPop P hSat).1⟩,
    smdpDynaBackupStep_unpopulated_noop state optionPolicy,
    ⟨by rw [hPopEq]; have := cfg.queryCapacityPos; omega, hPopEq⟩, fun hSat hCur => ?_⟩
  rw [smdpLearnAndPlan_eq_run]; dsimp only; rw [runSmdpBackups_eq_foldl]
  apply foldl_smdpBackups_preserves_sat
  have hQ : (smdpModelLearnCosted state input).val.queries = state.queries := by
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.op_val]
  change ((smdpModelLearnCosted state input).val.queries.push cfg.queryCapacityPos
    ⟨input.prevLatent, input.action⟩).PopulatedSatisfies P
  rw [hQ]; exact state.queries.push_populatedSatisfies cfg.queryCapacityPos _ P hSat hCur

private theorem smdpChooseFoldStep_val_true {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a]'a.isLt = true } × ValueScalar))
    (c : Fin cfg.model.actionCount) (h : allowed[c]'c.isLt = true) :
    (smdpChooseFoldStep state z allowed acc c).val =
      pickBetterAction acc ⟨c, h⟩ ((state.actionValues.get c).evalCosted z).val := by
  unfold smdpChooseFoldStep
  rw [CostedWith.dite_val, dite_eq_left h, CostedWith.bind_val,
    CostedWith.mapSite_val, CostedWith.op_val]

private theorem smdpChooseFoldStep_val_false {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a]'a.isLt = true } × ValueScalar))
    (c : Fin cfg.model.actionCount) (h : ¬ allowed[c]'c.isLt = true) :
    (smdpChooseFoldStep state z allowed acc c).val = acc := by
  unfold smdpChooseFoldStep
  rw [CostedWith.dite_val, dite_eq_right h, CostedWith.op_val]

private theorem smdpChooseFold_spec {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount) :
    ∀ (items : List (Fin cfg.model.actionCount))
      (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a]'a.isLt = true } × ValueScalar)),
      (∀ p, acc = some p → p.2 = ((state.actionValues.get p.1.val).evalCosted z).val) →
      ∀ res, items.foldl (fun a c => (smdpChooseFoldStep state z allowed a c).val) acc = some res →
        res.2 = ((state.actionValues.get res.1.val).evalCosted z).val ∧
        (∀ p, acc = some p → p.2.value.key ≤ res.2.value.key) ∧
        (∀ a ∈ items, allowed[a]'a.isLt = true →
          (((state.actionValues.get a).evalCosted z).val).value.key ≤ res.2.value.key)
  | [], acc, hAcc, res, hRes => by
    refine ⟨hAcc res hRes, fun p hp => ?_, fun _ hm => nomatch hm⟩
    rw [hp] at hRes; cases hRes; exact Int.le_refl _
  | head :: tail, acc, hAcc, res, hRes => by
    change tail.foldl _ (smdpChooseFoldStep state z allowed acc head).val = some res at hRes
    by_cases hHead : allowed[head]'head.isLt = true
    · rw [smdpChooseFoldStep_val_true state z allowed acc head hHead] at hRes
      let vH := ((state.actionValues.get head).evalCosted z).val
      cases acc with
      | none =>
        have ih := smdpChooseFold_spec state z allowed tail (some (⟨head, hHead⟩, vH))
          (fun p hp => by cases hp; rfl) res hRes
        refine ⟨ih.1, (fun _ hp => nomatch hp), fun a hm ha => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hTail
        · exact ih.2.1 (⟨a, ha⟩, vH) rfl
        · exact ih.2.2 a hTail ha
      | some prev =>
        dsimp only [pickBetterAction] at hRes
        by_cases hL : prev.2.value.less vH.value = true
        · rw [ite_eq_left hL] at hRes
          have ih := smdpChooseFold_spec state z allowed tail (some (⟨head, hHead⟩, vH))
            (fun p hp => by cases hp; rfl) res hRes
          have hLt : prev.2.value.key < vH.value.key :=
            of_decide_eq_true ((Binary32.less_finite _ _ prev.2.legal.1 vH.legal.1).symm.trans hL)
          refine ⟨ih.1, fun p hp => ?_, fun a hm ha => ?_⟩
          · cases hp; exact Int.le_trans (Int.le_of_lt hLt) (ih.2.1 (⟨head, hHead⟩, vH) rfl)
          · rcases List.mem_cons.mp hm with rfl | hTail
            · exact ih.2.1 (⟨a, ha⟩, vH) rfl
            · exact ih.2.2 a hTail ha
        · rw [ite_eq_right hL] at hRes
          have ih := smdpChooseFold_spec state z allowed tail (some prev) hAcc res hRes
          have hLe : vH.value.key ≤ prev.2.value.key := by
            have hF := Bool.eq_false_iff.mpr hL
            rw [Binary32.less_finite _ _ prev.2.legal.1 vH.legal.1,
              decide_eq_false_iff_not] at hF
            exact Int.not_lt.mp hF
          refine ⟨ih.1, ih.2.1, fun a hm ha => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hTail
          · exact Int.le_trans hLe (ih.2.1 prev rfl)
          · exact ih.2.2 a hTail ha
    · rw [smdpChooseFoldStep_val_false state z allowed acc head hHead] at hRes
      have ih := smdpChooseFold_spec state z allowed tail acc hAcc res hRes
      refine ⟨ih.1, ih.2.1, fun a hm ha => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hTail
      · exact absurd ha hHead
      · exact ih.2.2 a hTail ha

theorem smdpChooseAction_legal_and_optimal {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a]'a.isLt = true) :
    let chosen := smdpChooseAction state z allowed hNonempty
    allowed[chosen]'chosen.isLt = true ∧
      ∀ a : Fin cfg.model.actionCount, allowed[a]'a.isLt = true →
        numerical32 ((state.actionValues.get a).evalCosted z).val.value ≤
          numerical32 ((state.actionValues.get chosen).evalCosted z).val.value := by
  refine ⟨smdpChooseAction_legal state z allowed hNonempty, fun a ha => ?_⟩
  have hIsSome := smdpChooseFold_isSome state z allowed (List.finRange cfg.model.actionCount) none
    (Or.inr (let ⟨a0, ha0⟩ := hNonempty; ⟨a0, List.mem_finRange a0, ha0⟩))
  cases hFold : (List.finRange cfg.model.actionCount).foldl
      (fun acc c => (smdpChooseFoldStep state z allowed acc c).val) none with
  | none => rw [hFold] at hIsSome; exact Bool.noConfusion hIsSome
  | some res =>
    have hSpec := smdpChooseFold_spec state z allowed (List.finRange cfg.model.actionCount) none
      (fun _ hp => nomatch hp) res hFold
    have hChosen : smdpChooseAction state z allowed hNonempty = res.1.val := by
      simp only [smdpChooseAction, smdpChooseActionCosted, CostedWith.bind_val]
      have hBestVal : (CostedWith.attach (CostedWith.foldl (smdpChooseFoldStep state z allowed)
          none (CostedWith.attach (@CostedWith.finRange SmdpSite _
            cfg.model.actionCount)).val.val)).val.val = some res := by
        rw [CostedWith.attach_val, CostedWith.foldl_val, CostedWith.attach_val,
          CostedWith.finRange_val, hFold]
      split
      · rename_i pair hEq; rw [hBestVal] at hEq; cases hEq; rw [CostedWith.pure_val]
      · rename_i hEq; rw [hBestVal] at hEq; contradiction
    have hKeyLe : ((state.actionValues.get a).evalCosted z).val.value.key ≤
        ((state.actionValues.get
          (smdpChooseAction state z allowed hNonempty)).evalCosted z).val.value.key := by
      rw [hChosen, ← hSpec.1]; exact hSpec.2.2 a (List.mem_finRange a) ha
    exact (numerical32_order _ _ ((state.actionValues.get a).evalCosted z).val.legal.1
      ((state.actionValues.get _).evalCosted z).val.legal.1).mpr hKeyLe

private def sliceToWords {d : Nat} (s : SmdpOptionSlice d) : List Binary32 :=
  s.rewardWeights.toList.map Bounded32.value ++ [s.rewardBias.value] ++
    s.gammaTauWeights.toList.map Bounded32.value ++ [s.gammaTauBias.value] ++
    s.outcomeDiag.toList.map Bounded32.value ++ s.outcomeBias.toList.map Bounded32.value ++
    s.trace.toList.map Bounded32.value ++ [s.biasTrace.value] ++
    s.gammaTauTrace.toList.map Bounded32.value ++ [s.gammaTauBiasTrace.value] ++
    s.outcomeDiagTrace.toList.map Bounded32.value ++ s.outcomeBiasTrace.toList.map Bounded32.value
private theorem sliceToWords_spec {d : Nat} (s : SmdpOptionSlice d) :
    (smdpOptionSliceFormat d).encode s = (sliceToWords s).flatMap smdpBinary32Format.encode ∧
      (sliceToWords s).length = 8 * d + 4 ∧ ∀ w ∈ sliceToWords s, w.Finite := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [smdpOptionSliceFormat, smdpWeightFormat, smdpTraceFormat, Checkpoint.Format.map,
      Checkpoint.Format.pair, Checkpoint.Format.vector, smdpBounded32Format,
      Checkpoint.Format.filterMap, sliceToWords]
    simp only [List.flatMap_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  · dsimp only [sliceToWords]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
      Vector.length_toList]; omega
  · intro w hw
    dsimp only [sliceToWords] at hw
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (((((((((((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩) | rfl) | ⟨x, _, rfl⟩) |
      ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | rfl) | ⟨x, _, rfl⟩) | rfl) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩)
    · exact x.legal.1
    · exact s.rewardBias.legal.1
    · exact x.legal.1
    · exact s.gammaTauBias.legal.1
    · exact x.legal.1
    · exact x.legal.1
    · exact x.legal.1
    · exact s.biasTrace.legal.1
    · exact x.legal.1
    · exact s.gammaTauBiasTrace.legal.1
    · exact x.legal.1
    · exact x.legal.1
private def smdpOptionModelToWords {d actionCount : Nat}
    (m : SmdpOptionModel d actionCount) : List Binary32 :=
  [m.gamma.value] ++ m.slices.toList.flatMap sliceToWords ++
    [m.lastTraceCoeff.value, m.lastGammaTau.value]
private theorem flatMap_sliceToWords_length {d : Nat} (xs : List (SmdpOptionSlice d)) :
    (xs.flatMap sliceToWords).length = xs.length * (8 * d + 4) := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.length_append, (sliceToWords_spec hd).2.1, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]
private theorem flatMap_sliceToWords_encode {d : Nat} (xs : List (SmdpOptionSlice d)) :
    xs.flatMap (smdpOptionSliceFormat d).encode =
      (xs.flatMap sliceToWords).flatMap smdpBinary32Format.encode := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, (sliceToWords_spec hd).1, ih]
private theorem smdpOptionModelToWords_spec {d actionCount : Nat}
    (m : SmdpOptionModel d actionCount) :
    (smdpOptionModelFormat d actionCount).encode m =
        (smdpOptionModelToWords m).flatMap smdpBinary32Format.encode ∧
      (smdpOptionModelToWords m).length = smdpOptionModelWords d actionCount ∧
      ∀ w ∈ smdpOptionModelToWords m, w.Finite := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [smdpOptionModelFormat, smdpStrictDiscountFormat, smdpUnitProbFormat,
      smdpBounded32Format, Checkpoint.Format.filterMap, Checkpoint.Format.pair,
      Checkpoint.Format.vector, smdpOptionModelToWords]
    rw [flatMap_sliceToWords_encode]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
  · dsimp only [smdpOptionModelToWords, smdpOptionModelWords]
    simp only [List.length_append, List.length_cons, List.length_nil,
      flatMap_sliceToWords_length, Vector.length_toList]; omega
  · intro w hw
    dsimp only [smdpOptionModelToWords] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hw
    rcases hw with ((rfl | ⟨sl, _, hsl⟩) | rfl | rfl)
    · exact m.gamma.legal.1
    · exact (sliceToWords_spec sl).2.2 w hsl
    · exact m.lastTraceCoeff.legal.1
    · exact m.lastGammaTau.legal.1
private theorem flatMap_b32_length (words : List Binary32) :
    (words.flatMap smdpBinary32Format.encode).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [smdpBinary32Format, Checkpoint.Codec.format] at ih ⊢
    rw [List.flatMap_cons, List.length_append, Checkpoint.Codec.binary32Codec_length hd, ih,
      List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
private theorem envelope_invalidPayload_of_decode_none {α : Type} (spec : EnvelopeSpec)
    (fmt : Checkpoint.Format α) (payload : List UInt8)
    (hLen : payload.length ≤ spec.maxPayloadBytes) (hNone : fmt.decode payload = none) :
    let header := envelopeHeaderFormat.encode
      ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩
    decodeEnvelopeExact spec fmt (header ++ payload) = .error .invalidPayload := by
  let env : Envelope spec := ⟨payload, hLen⟩
  have hEnvBytes := (decodeEnvelopeBytes_ok_iff spec ((envelopeFormat spec).encode env ++ [])
    env []).mpr ((envelopeFormat_exact spec).lawful env [])
  have hEncEq : (envelopeFormat spec).encode env ++ [] =
      envelopeHeaderFormat.encode ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩ ++
        payload := by
    simp only [envelopeFormat, admittedEnvelopeHeaderFormat, Checkpoint.Format.filterMap,
      List.append_nil, env]
  rw [hEncEq] at hEnvBytes
  simp only [decodeEnvelopeExact, hEnvBytes, decodeEnvelopePayloadExact, env, hNone, bind,
    Except.bind, List.isEmpty_nil, ↓reduceIte]

theorem smdpOptionModel_refuses_nonfinite (d actionCount : Nat) (words : List Binary32)
    (hLen : words.length = smdpOptionModelWords d actionCount)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      (smdpOptionModelFormat d actionCount).decode
        (words.flatMap smdpBinary32Format.encode ++ suffix) = none) ∧
    (∀ hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32,
      let payload := words.flatMap smdpBinary32Format.encode
      let header := envelopeHeaderFormat.encode
        ⟨smdpOptionModelVersion, smdpOptionModelSchemaTag, payload.length.toUInt32⟩
      decodeEnvelopeExact (smdpOptionModelEnvelopeSpec d actionCount hFits)
        (smdpOptionModelFormat d actionCount) (header ++ payload) = .error .invalidPayload) := by
  have hRaw : ∀ suffix : List UInt8,
      (smdpOptionModelFormat d actionCount).decode
        (words.flatMap smdpBinary32Format.encode ++ suffix) = none := by
    intro suffix
    cases hDec : (smdpOptionModelFormat d actionCount).decode
        (words.flatMap smdpBinary32Format.encode ++ suffix) with
    | none => rfl
    | some found =>
      obtain ⟨m, rest⟩ := found
      have hBytes :=
        (smdpOptionModelFormat_boundedExact d actionCount).exact.canonical _ m rest hDec
      rw [(smdpOptionModelToWords_spec m).1] at hBytes
      have hL := Checkpoint.Format.decodeInto_lawful
        smdpBinary32Format_boundedExact.exact.lawful words suffix []
      have hR := Checkpoint.Format.decodeInto_lawful
        smdpBinary32Format_boundedExact.exact.lawful (smdpOptionModelToWords m) rest []
      rw [hLen, hBytes] at hL
      rw [(smdpOptionModelToWords_spec m).2.1] at hR
      rw [hL] at hR
      simp only [List.reverse_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hR
      obtain ⟨w, hwMem, hwNonFin⟩ := hBad
      exact False.elim (hwNonFin ((smdpOptionModelToWords_spec m).2.2 w (hR.1 ▸ hwMem)))
  refine ⟨hRaw, fun hFits => ?_⟩
  have hPayLen : (words.flatMap smdpBinary32Format.encode).length ≤
      (smdpOptionModelEnvelopeSpec d actionCount hFits).maxPayloadBytes := by
    rw [flatMap_b32_length, hLen]; exact Nat.le_refl _
  exact envelope_invalidPayload_of_decode_none (smdpOptionModelEnvelopeSpec d actionCount hFits)
    (smdpOptionModelFormat d actionCount) _ hPayLen (by simpa only [List.append_nil] using hRaw [])

theorem smdpOptionModel_refuses_outOfRange_discounts (d actionCount : Nat) :
    (∀ (raw : Binary32) (tail : List UInt8), ¬ strictDiscountRange.Contains raw →
      (smdpOptionModelFormat d actionCount).decode (binary32Codec.encode raw ++ tail) = none) ∧
    (∀ (gamma : StrictDiscount) (slices : Vector (SmdpOptionSlice d) actionCount)
        (tc : UnitProb) (gt : StrictDiscount) (suffix : List UInt8),
      gamma.value.less gt.value = true →
      let rawBody := smdpStrictDiscountFormat.encode gamma ++
        ((smdpOptionSliceFormat d).vector actionCount).encode slices ++
        smdpUnitProbFormat.encode tc ++ smdpStrictDiscountFormat.encode gt
      (smdpOptionModelFormat d actionCount).decode (rawBody ++ suffix) = none ∧
      (∀ hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32,
        let header := envelopeHeaderFormat.encode
          ⟨smdpOptionModelVersion, smdpOptionModelSchemaTag, rawBody.length.toUInt32⟩
        decodeEnvelopeExact (smdpOptionModelEnvelopeSpec d actionCount hFits)
          (smdpOptionModelFormat d actionCount) (header ++ rawBody) = .error .invalidPayload)) := by
  refine ⟨fun raw tail hBad => ?_, fun gamma slices tc gt suffix hGt => ?_⟩
  · have hDec := binary32Codec.roundtrip raw tail
    have hAdm := (Bounded32.admit_refuses strictDiscountRange raw).mpr hBad
    simp only [smdpOptionModelFormat, smdpStrictDiscountFormat, smdpBounded32Format,
      smdpBinary32Format, Checkpoint.Format.filterMap, Checkpoint.Format.pair,
      Checkpoint.Codec.format, bind, Option.bind, hDec, hAdm]
  · let rawFmt := (smdpBounded32Format strictDiscountRange).pair
      (((smdpOptionSliceFormat d).vector actionCount).pair
        ((smdpBounded32Format Acorn.Poly.unitInterval).pair
          (smdpBounded32Format strictDiscountRange)))
    let hRawBe : rawFmt.BoundedExact := Checkpoint.Format.pair_boundedExact
      (smdpBounded32Format_boundedExact strictDiscountRange)
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.vector_boundedExact (smdpOptionSliceFormat_boundedExact d) actionCount)
        (Checkpoint.Format.pair_boundedExact
          (smdpBounded32Format_boundedExact Acorn.Poly.unitInterval)
          (smdpBounded32Format_boundedExact strictDiscountRange)))
    have hEncRaw : smdpStrictDiscountFormat.encode gamma ++
        ((smdpOptionSliceFormat d).vector actionCount).encode slices ++
        smdpUnitProbFormat.encode tc ++ smdpStrictDiscountFormat.encode gt =
        rawFmt.encode (gamma, (slices, (tc, gt))) := by
      simp only [rawFmt, smdpStrictDiscountFormat, smdpUnitProbFormat,
        Checkpoint.Format.pair, List.append_assoc]
    have hRawNone : ∀ rest : List UInt8,
        (smdpOptionModelFormat d actionCount).decode
          (rawFmt.encode (gamma, (slices, (tc, gt))) ++ rest) = none := by
      intro rest
      have hRaw := hRawBe.exact.lawful (gamma, (slices, (tc, gt))) rest
      simp only [smdpOptionModelFormat, smdpStrictDiscountFormat, smdpUnitProbFormat,
        Checkpoint.Format.filterMap]
      rw [hRaw]; simp only [bind, Option.bind, hGt, Bool.true_eq_false, ↓reduceDIte]
    dsimp only; rw [hEncRaw]
    refine ⟨hRawNone suffix, fun hFits => ?_⟩
    have hLen : (rawFmt.encode (gamma, (slices, (tc, gt)))).length ≤
        (smdpOptionModelEnvelopeSpec d actionCount hFits).maxPayloadBytes :=
      Nat.le_trans (hRawBe.encodedBounded _)
        (Nat.le_of_eq (smdpOptionModelFormat_maxBytes d actionCount))
    exact envelope_invalidPayload_of_decode_none (smdpOptionModelEnvelopeSpec d actionCount hFits)
      (smdpOptionModelFormat d actionCount) _ hLen
      (by simpa only [List.append_nil] using hRawNone [])

theorem smdpOptionModelEnvelope_certified (d actionCount : Nat)
    (hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32) :
    let spec := smdpOptionModelEnvelopeSpec d actionCount hFits
    (smdpOptionModelFormat d actionCount).Exact ∧
      (smdpOptionModelEnvelopeFormat d actionCount hFits).Exact ∧
      (∀ m : SmdpOptionModel d actionCount,
        decodeEnvelopeExact spec (smdpOptionModelFormat d actionCount)
          (encodeEnvelope spec (smdpOptionModelFormat d actionCount) m) = .ok m) ∧
      (∀ bytes m,
        decodeEnvelopeExact spec (smdpOptionModelFormat d actionCount) bytes = .ok m →
          bytes = encodeEnvelope spec (smdpOptionModelFormat d actionCount) m) := by
  let be := smdpOptionModelFormat_boundedExact d actionCount
  have hLe : be.bounds.maxBytes ≤
      (smdpOptionModelEnvelopeSpec d actionCount hFits).maxPayloadBytes :=
    Nat.le_of_eq (smdpOptionModelFormat_maxBytes d actionCount)
  exact ⟨be.exact, (smdpOptionModelEnvelopeFormat_boundedExact d actionCount hFits).exact,
    fun m => decodeEnvelopeExact_roundtrip _ be hLe m,
    fun bytes m h => decodeEnvelopeExact_canonical _ be hLe bytes m h⟩
theorem smdpPlannerStateFormat_certified (cfg : PlannerConfig) :
    (smdpPlannerStateFormat cfg).Exact ∧
      (∀ (state : SmdpPlannerState cfg) (suffix : List UInt8),
        (smdpPlannerStateFormat cfg).decode
          ((smdpPlannerStateFormat cfg).encode state ++ suffix) = some (state, suffix)) ∧
      (∀ (bytes : List UInt8) (state : SmdpPlannerState cfg) (rest : List UInt8),
        (smdpPlannerStateFormat cfg).decode bytes = some (state, rest) →
          bytes = (smdpPlannerStateFormat cfg).encode state ++ rest) ∧
      (∀ state : SmdpPlannerState cfg,
        ((smdpPlannerStateFormat cfg).encode state).length ≤ smdpPlannerMaxBytes cfg) :=
  let be := smdpPlannerStateFormat_boundedExact cfg
  ⟨be.exact, be.exact.lawful, be.exact.canonical, be.encodedBounded⟩
theorem smdpPlannerEnvelope_certified (cfg : PlannerConfig)
    (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32) :
    let spec := smdpPlannerEnvelopeSpec cfg hFits
    (smdpPlannerEnvelopeFormat cfg hFits).Exact ∧
      (∀ state : SmdpPlannerState cfg,
        decodeEnvelopeExact spec (smdpPlannerStateFormat cfg)
          (encodeEnvelope spec (smdpPlannerStateFormat cfg) state) = .ok state) ∧
      (∀ bytes state,
        decodeEnvelopeExact spec (smdpPlannerStateFormat cfg) bytes = .ok state →
          bytes = encodeEnvelope spec (smdpPlannerStateFormat cfg) state) :=
  let be := smdpPlannerStateFormat_boundedExact cfg
  ⟨(smdpPlannerEnvelopeFormat_boundedExact cfg hFits).exact,
   fun s => decodeEnvelopeExact_roundtrip _ be (Nat.le_refl _) s,
   fun bs s h => decodeEnvelopeExact_canonical _ be (Nat.le_refl _) bs s h⟩
theorem smdpPlanner_refuses_badGamma_and_nonfinite (cfg : PlannerConfig) (raw : Binary32)
    (hBad : ¬ raw.Finite ∨ ¬ strictDiscountRange.Contains raw ∨ raw ≠ cfg.gamma.value)
    (tail : List UInt8) :
    (smdpPlannerStateFormat cfg).decode (binary32Codec.encode raw ++ tail) = none ∧
    (∀ (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32),
      (binary32Codec.encode raw ++ tail).length ≤ smdpPlannerMaxBytes cfg →
      let payload := binary32Codec.encode raw ++ tail
      let header := envelopeHeaderFormat.encode
        ⟨smdpPlannerVersion, smdpPlannerSchemaTag, payload.length.toUInt32⟩
      decodeEnvelopeExact (smdpPlannerEnvelopeSpec cfg hFits)
        (smdpPlannerStateFormat cfg) (header ++ payload) = .error .invalidPayload) := by
  have hRaw : (smdpPlannerStateFormat cfg).decode (binary32Codec.encode raw ++ tail) = none := by
    have hDec := binary32Codec.roundtrip raw tail
    simp only [smdpPlannerStateFormat, smdpModelsBundleFormat, exactGammaFormat,
      smdpStrictDiscountFormat, smdpBounded32Format, smdpBinary32Format, Checkpoint.Format.map,
      Checkpoint.Format.filterMap, Checkpoint.Format.pair, Checkpoint.Codec.format,
      bind, Option.bind, hDec]
    cases hAdm : Bounded32.admit strictDiscountRange raw with
    | none => rfl
    | some g =>
      have hEx := Bounded32.admit_exact strictDiscountRange raw g hAdm
      have hNe : g ≠ cfg.gamma := by
        intro hEq; subst hEq
        rcases hBad with hNF | hNC | hNV
        · exact hNF hEx.2.1
        · exact hNC hEx.2
        · exact hNV hEx.1.symm
      simp only [hNe, ↓reduceIte]
  exact ⟨hRaw, fun hFits hLen =>
    envelope_invalidPayload_of_decode_none (smdpPlannerEnvelopeSpec cfg hFits)
      (smdpPlannerStateFormat cfg) _ hLen hRaw⟩
@[expose] def resumeSmdpPlannerState {cfg : PlannerConfig} (state : SmdpPlannerState cfg) :
    SmdpPlannerState cfg :=
  match (smdpPlannerStateFormat cfg).decode ((smdpPlannerStateFormat cfg).encode state) with
  | some (restored, []) => restored
  | _ => SmdpPlannerState.initial cfg
theorem resumeSmdpPlannerState_roundtrip {cfg : PlannerConfig} (state : SmdpPlannerState cfg) :
    resumeSmdpPlannerState state = state := by
  have hRt := (smdpPlannerStateFormat_boundedExact cfg).exact.lawful state []
  rw [List.append_nil] at hRt; dsimp only [resumeSmdpPlannerState]; rw [hRt]
private def allBytes : List UInt8 := (List.range 256).map UInt8.ofNat
private theorem mem_allBytes (b : UInt8) : b ∈ allBytes :=
  List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr b.toNat_lt, UInt8.ofNat_toNat⟩
private def byteListsOfLength : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 => allBytes.flatMap fun b => (byteListsOfLength n).map fun rest => b :: rest
private theorem mem_byteListsOfLength : ∀ (xs : List UInt8), xs ∈ byteListsOfLength xs.length
  | [] => List.mem_cons_self
  | b :: rest => by
    simp only [List.length_cons, byteListsOfLength, List.mem_flatMap, List.mem_map]
    exact ⟨b, mem_allBytes b, rest, mem_byteListsOfLength rest, rfl⟩
private def byteListsUpTo : Nat → List (List UInt8)
  | 0 => byteListsOfLength 0
  | n + 1 => byteListsUpTo n ++ byteListsOfLength (n + 1)
private theorem mem_byteListsUpTo :
    ∀ (n : Nat) (xs : List UInt8), xs.length ≤ n → xs ∈ byteListsUpTo n
  | 0, xs, h => by
    cases xs with
    | nil => exact List.mem_cons_self
    | cons _ _ => simp only [List.length_cons] at h; omega
  | n + 1, xs, h => by
    unfold byteListsUpTo; rw [List.mem_append]
    by_cases hEq : xs.length = n + 1
    · right; rw [← hEq]; exact mem_byteListsOfLength xs
    · left; exact mem_byteListsUpTo n xs (by omega)
private def allSmdpPlannerStates (cfg : PlannerConfig) : List (SmdpPlannerState cfg) :=
  (byteListsUpTo (smdpPlannerMaxBytes cfg)).filterMap fun bs =>
    match (smdpPlannerStateFormat cfg).decode bs with
    | some (s, []) => some s
    | _ => none
theorem smdpPlannerState_finite_enumeration (cfg : PlannerConfig) :
    ∃ L : List (SmdpPlannerState cfg), ∀ s : SmdpPlannerState cfg, s ∈ L := by
  refine ⟨allSmdpPlannerStates cfg, fun state => List.mem_filterMap.mpr
    ⟨(smdpPlannerStateFormat cfg).encode state,
      mem_byteListsUpTo _ _ ((smdpPlannerStateFormat_boundedExact cfg).encodedBounded state), ?_⟩⟩
  have hDec := (smdpPlannerStateFormat_boundedExact cfg).exact.lawful state []
  rw [List.append_nil] at hDec; rw [hDec]

abbrev SmdpActionMask (cfg : PlannerConfig) : Type :=
  { mask : Vector Bool cfg.model.actionCount //
      ∃ a : Fin cfg.model.actionCount, mask[a]'a.isLt = true }
@[expose] def coupledSmdpPlannerAgentMasked (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act) : WorldInterface.Agent W.Obs W.Act where
  Memory := SmdpPlannerState cfg
  initial := SmdpPlannerState.initial cfg
  act state pair :=
    let inp := mkInput state pair; let res := smdpLearnAndPlan state optionPolicy inp
    let mask := mkMask state pair
    (decodeAct (smdpChooseAction res.1 inp.nextLatent mask.val mask.property), res.1)
@[expose] noncomputable def smdpLearnAndPlanActualWork {cfg : PlannerConfig}
    (κ : CostsOf SmdpSite) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
    (i : SmdpTransitionInput cfg.model) : Nat :=
  Classical.choose ((smdpLearnAndPlanCosted s optPol i).single κ)
theorem smdpLearnAndPlanActualWork_le_bound {cfg : PlannerConfig} (κ : CostsOf SmdpSite)
    (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
    (i : SmdpTransitionInput cfg.model) :
    smdpLearnAndPlanActualWork κ s optPol i ≤ smdpLearnAndPlanWorkBound cfg κ :=
  smdpLearnAndPlanCosted_within s optPol i κ _
    (Classical.choose_spec ((smdpLearnAndPlanCosted s optPol i).single κ)).1
@[expose] noncomputable def smdpChooseActionActualWork {cfg : PlannerConfig}
    (κ : CostsOf SmdpSite) (s : SmdpPlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (h : ∃ a : Fin cfg.model.actionCount, allowed[a]'a.isLt = true) : Nat :=
  Classical.choose ((smdpChooseActionCosted s z allowed h).single κ)
theorem smdpChooseActionActualWork_le_bound {cfg : PlannerConfig} (κ : CostsOf SmdpSite)
    (s : SmdpPlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (h : ∃ a : Fin cfg.model.actionCount, allowed[a]'a.isLt = true) :
    smdpChooseActionActualWork κ s z allowed h ≤ smdpChooseActionWorkBound cfg κ :=
  smdpChooseActionCosted_within s z allowed h κ _
    (Classical.choose_spec ((smdpChooseActionCosted s z allowed h).single κ)).1
@[expose] noncomputable def coupledSmdpPlannerLearnerMasked (W : WorldInterface.World)
    (cfg : PlannerConfig) (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act) : OneStream.Learner :=
  OneStream.learner W (coupledSmdpPlannerAgentMasked W cfg optionPolicy mkInput mkMask decodeAct)
    (fun s pair =>
      (smdpLearnAndPlan s optionPolicy (mkInput s pair)).2.updates.map toOneStreamUpdate)
    (fun s pair =>
      let inp := mkInput s pair; let res := smdpLearnAndPlan s optionPolicy inp
      let mask := mkMask s pair
      smdpLearnAndPlanActualWork (fun _ => 1) s optionPolicy inp +
        smdpChooseActionActualWork (fun _ => 1) res.1 inp.nextLatent mask.val mask.property)
    resumeSmdpPlannerState
@[expose] noncomputable def coupledSmdpPlannerLearner (W : WorldInterface.World)
    (cfg : PlannerConfig) (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (decodeAct : Fin cfg.model.actionCount → W.Act) : OneStream.Learner :=
  coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput (fun _ _ => allActionsMask cfg)
    decodeAct
theorem coupledSmdpPlannerMasked_meets_oneStream (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act) :
    OneStream.oneStream.Meets
      (coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput mkMask decodeAct) := by
  refine OneStream.learner_meets W
    (coupledSmdpPlannerAgentMasked W cfg optionPolicy mkInput mkMask decodeAct) _ _
    resumeSmdpPlannerState ?_ ?_ ?_ (smdpPlannerState_finite_enumeration cfg) ?_ ?_ ?_
    resumeSmdpPlannerState_roundtrip
  · intro m o
    change SmdpPlannerState cfg at m
    rw [smdpLearnAndPlan_updates]
    simp only [List.map_cons, List.map_replicate, toOneStreamUpdate,
      OneStream.learnCount_cons_learn, OneStream.learnCount_replicate_plan]
    decide
  · intro m o d hMem; change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates] at hMem
    simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
      List.mem_replicate] at hMem
    rcases hMem with hEq | ⟨_, hEq⟩
    · exact OneStream.Update.learn.inj hEq
    · exact OneStream.Update.noConfusion hEq
  · refine ⟨max (smdpLearnAndPlanWorkBound cfg (fun _ => 1) +
        smdpChooseActionWorkBound cfg (fun _ => 1)) (cfg.planBudget + 1), fun m o => ?_⟩
    change SmdpPlannerState cfg at m
    have hL := smdpLearnAndPlanActualWork_le_bound (fun _ => 1) m optionPolicy (mkInput m o)
    have hC := smdpChooseActionActualWork_le_bound (fun _ => 1)
      (smdpLearnAndPlan m optionPolicy (mkInput m o)).1 (mkInput m o).nextLatent
      (mkMask m o).val (mkMask m o).property
    have hLen :
        ((smdpLearnAndPlan m optionPolicy (mkInput m o)).2.updates.map toOneStreamUpdate).length =
        cfg.planBudget + 1 := by
      rw [smdpLearnAndPlan_updates]
      simp only [List.length_map, List.length_cons, List.length_replicate]
    exact ⟨le_trans (Nat.add_le_add hL hC) (le_max_left _ _),
      le_trans (le_of_eq hLen) (le_max_right _ _)⟩
  · exact Or.inl fun m o => ⟨.stream 0, by
      change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates]; exact List.mem_cons_self⟩
  · exact Or.inl fun m o => by
      change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates]
      simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
        List.mem_replicate]
      exact Or.inr ⟨Nat.ne_of_gt cfg.planBudgetPos, trivial⟩
  · intro m o hMem; change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates] at hMem
    simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
      List.mem_replicate] at hMem
    rcases hMem with hEq | ⟨_, hEq⟩ <;> exact OneStream.Update.noConfusion hEq
theorem coupledSmdpPlanner_meets_oneStream (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (decodeAct : Fin cfg.model.actionCount → W.Act) :
    OneStream.oneStream.Meets (coupledSmdpPlannerLearner W cfg optionPolicy mkInput decodeAct) :=
  coupledSmdpPlannerMasked_meets_oneStream W cfg optionPolicy mkInput
    (fun _ _ => allActionsMask cfg) decodeAct
theorem coupledSmdpPlannerMasked_answersAvailable (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act)
    (hAvail : ∀ s m a, (mkMask m (W.observe s, W.reward s)).val[a]'a.isLt = true →
      W.available s (decodeAct a)) :
    WorldInterface.answersAvailable.holds
      (coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput mkMask decodeAct).toSystem :=
  fun _ _ s m _ => hAvail s m _ (smdpChooseAction_legal _ _ _ _)
theorem coupledSmdpPlannerMasked_meets_worldInterface (W : WorldInterface.World)
    (cfg : PlannerConfig) (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act)
    (hAvail : ∀ s m o a, (mkMask m o).val[a]'a.isLt = true → W.available s (decodeAct a)) :
    WorldInterface.worldInterface.Meets
      (coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput mkMask decodeAct).toSystem :=
  WorldInterface.couple_meets W
    (coupledSmdpPlannerAgentMasked W cfg optionPolicy mkInput mkMask decodeAct)
    fun s m => hAvail s m (W.observe s, W.reward s) _ (smdpChooseAction_legal _ _ _ _)
theorem smdpPlanner_plans_while_option_active {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) (opt : Nat)
    (_hActive : state.track = .executing opt ∨ state.track = .following opt) :
    (smdpLearnAndPlan state optionPolicy input).2.backupsExecuted = cfg.planBudget ∧
      OneStream.Update.plan ∈
        ((smdpLearnAndPlan state optionPolicy input).2.updates.map toOneStreamUpdate) := by
  refine ⟨(smdpPlanner_plansEveryStep_exact state optionPolicy input).1, ?_⟩
  rw [smdpLearnAndPlan_updates]
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate]
  exact Or.inr ⟨Nat.ne_of_gt cfg.planBudgetPos, trivial⟩
theorem smdpPlanBackupsWorkBound_linear (budget actionCount d : Nat) :
    smdpPlanBackupsWorkBound budget actionCount d (fun _ => 1) =
      budget * (11 * actionCount * d + 20 * actionCount + 34 * d + 52) + 2 := by
  dsimp only [smdpPlanBackupsWorkBound, smdpSingleBackupWork, smdpOptionBackupWork,
    smdpExpectedPredictWork, policySumWork, weightedScalarWork, expectedOutcomeVecWork,
    smdpSlicePredictWork, smdpPredictGammaTauWork, smdpBellmanTargetWork, transitionPredictWork,
    linearEvalWork, linearUpdateWork, affineWideWork, dotProductWideWork, Library.work,
    Library.control, Library.passes]; ring
theorem smdpOptionModelUpdateWork_exact (actionCount d : Nat) :
    smdpOptionModelUpdateWork actionCount d (fun _ => 1) =
      actionCount * (35 * d + 40) + 21 * d + 30 := by
  dsimp only [smdpOptionModelUpdateWork, smdpSlicePredictWithJacWork, smdpSlicePredictWork,
    smdpPredictGammaTauWork, smdpExpectedPredictWork, policySumWork, weightedScalarWork,
    expectedOutcomeVecWork, smdpSliceApplyTdWork, sliceActiveTracesWork, sliceVecScalarWork,
    updateSliceOutcomeWork, affineWideWork, dotProductWideWork, Library.work,
    Library.control, Library.passes]; ring
private theorem smdp_step_work_poly (b a d o g : Nat) (hA : 0 < a) (hB : b ≤ 64) :
    b * (11 * a * d + 20 * a + 34 * d + 52) +
      (7 * (a * d) + 16 * a + 37 * d + 35 * (o * (a * d)) + 40 * (o * a) + 21 * (o * d) +
        31 * o + 10 * (g * d) + 14 * g + 47) ≤
    4608 * (a * d) + 1536 * a + 768 * d + 3072 * (o * (a * d)) + 1536 * (o * a) +
      768 * (o * d) + 768 * o + 768 * (g * d) + 768 * g + 4268 := by
  have hB1 : b * (11 * a * d + 20 * a + 34 * d + 52) ≤ 64 * (11 * a * d + 20 * a + 34 * d + 52) :=
    Nat.mul_le_mul_right _ hB
  have hEq : 64 * (11 * a * d + 20 * a + 34 * d + 52) +
      (7 * (a * d) + 16 * a + 37 * d + 35 * (o * (a * d)) + 40 * (o * a) + 21 * (o * d) +
        31 * o + 10 * (g * d) + 14 * g + 47) =
      (711 * (a * d) + 1296 * a + 2213 * d) + 35 * (o * (a * d)) + 40 * (o * a) +
        21 * (o * d) + 31 * o + 10 * (g * d) + 14 * g + 3375 := by ring
  refine Nat.le_trans (Nat.add_le_add_right hB1 _) (Nat.le_trans (le_of_eq hEq) ?_)
  have hAd : d ≤ a * d := Nat.le_mul_of_pos_left d hA
  have h1 : 711 * (a * d) + 1296 * a + 2213 * d ≤ 4608 * (a * d) + 1536 * a + 768 * d := by omega
  have hM : ∀ {x y : Nat} (z : Nat), decide (x ≤ y) = true → x * z ≤ y * z :=
    fun _ h => Nat.mul_le_mul_right _ (of_decide_eq_true h)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add h1 (hM _ rfl)) (hM _ rfl)) (hM _ rfl))
    (hM _ rfl)) (hM _ rfl)) (hM _ rfl)) (of_decide_eq_true rfl)

theorem smdpStep_work_linear_in_params (cfg : PlannerConfig) :
    smdpLearnAndPlanWorkBound cfg (fun _ => 1) + smdpChooseActionWorkBound cfg (fun _ => 1) ≤
      768 * smdpParamCount cfg + 3500 := by
  dsimp only [smdpLearnAndPlanWorkBound, smdpModelLearnWork, smdpChooseActionWorkBound,
    smdpParamCount]
  rw [smdpPlanBackupsWorkBound_linear, smdpOptionModelUpdateWork_exact]
  dsimp only [transitionUpdateWork, transitionPredictWork, gvfPredictWork, gvfHeadUpdateWork,
    realActionValuesUpdateWork, realActionSliceUpdateWork, realStateValueUpdateWork,
    sliceVecScalarWork, linearEvalWork, affineWideWork, dotProductWideWork,
    Library.work, Library.control, Library.passes]
  refine Nat.le_trans (le_of_eq (by ring))
    (Nat.le_trans (smdp_step_work_poly cfg.planBudget cfg.model.actionCount cfg.model.latentDim
      cfg.model.optionCount cfg.model.gvfCount cfg.model.actionCountPos cfg.planBudgetBound)
      (le_of_eq (by ring)))

private theorem smdp_choose_opt_param_lb (d A O G : Nat) (hA : 0 < A) :
    O * d + 3 * O + d + 1 ≤
      A * (5 * d + 1) + O * A * (4 * d + 2) + G * (d + 1) + (1 + A + O) * (d + 1) := by
  have hOA : O ≤ O * A := Nat.le_mul_of_pos_right O hA
  have h1 : O * 2 ≤ O * A * (4 * d + 2) := Nat.mul_le_mul hOA (Nat.le_add_left 2 (4 * d))
  have h2 : (1 + O) * (d + 1) ≤ (1 + A + O) * (d + 1) :=
    Nat.mul_le_mul_right (d + 1) (by omega)
  have h3 : O * A * (4 * d + 2) ≤ A * (5 * d + 1) + O * A * (4 * d + 2) + G * (d + 1) :=
    Nat.le_trans (Nat.le_add_left _ (A * (5 * d + 1))) (Nat.le_add_right _ (G * (d + 1)))
  exact Nat.le_trans (le_of_eq (by ring)) (Nat.add_le_add (Nat.le_trans h1 h3) h2)

theorem smdpChooseOption_work_linear_in_params (cfg : PlannerConfig) :
    smdpChooseOptionWorkBound cfg (fun _ => 1) ≤ 6 * smdpParamCount cfg + 12 := by
  have hP := smdp_choose_opt_param_lb cfg.model.latentDim cfg.model.actionCount
    cfg.model.optionCount cfg.model.gvfCount cfg.model.actionCountPos
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hP) 12)
  dsimp only [smdpChooseOptionWorkBound, linearEvalWork, affineWideWork, dotProductWideWork,
    Library.work, Library.control, Library.passes]
  simp only [Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega
@[expose] def SmdpOptionPlannerCertified : Prop :=
  (∀ (g : StrictDiscount) (b : UnitProb) (gt : OptionDiscount g),
    let out := smdpGammaTauTarget g b gt
    out.value.Finite ∧ 0 ≤ numerical32 out.value ∧ numerical32 out.value ≤ numerical32 g.value ∧
      numerical32 g.value ≤ 1023 / 1024 ∧ numerical32 out.value < 1) ∧
  (∀ {d : Nat} {g : StrictDiscount} (p : SmdpOptionPrediction d g),
    p.reward.value.Finite ∧ p.gammaTau.value.Finite ∧ 0 ≤ numerical32 p.gammaTau.value ∧
      numerical32 p.gammaTau.value ≤ numerical32 g.value ∧ numerical32 p.gammaTau.value < 1 ∧
      ∀ i : Fin d, (p.discountedLatent.get i).value.Finite ∧
        |numerical32 (p.discountedLatent.get i).value| ≤ numerical32 p.gammaTau.value) ∧
  (∀ {d : Nat} (g : ℚ) (w : Fin d → ℚ) (b : ℚ) (bs : List (SmdpOutcomeBranch d)),
    smdpBellmanTargetRat w b (expectedOutcomeReward bs) (expectedOutcomeGammaTau g bs)
      (expectedOutcomeLatent g bs) = expectedOutcomeBellman g w b bs) ∧
  (∀ {d aCount : Nat} (m : SmdpOptionModel d aCount) (mode : OffPolicyTraceMode)
      (lam ss pi mu tp : UnitProb) (np : Vector UnitProb aCount) (pl nl : LatentVec d)
      (act : Fin aCount) (r : ModelReward),
    (numerical32 tp.value = 1 → ∀ a : Fin aCount,
      let u := (m.updateCosted mode lam ss pi mu tp np pl nl act r).val.slices.get a
      (∀ i : Fin d, u.trace.get i = zeroTrace ∧ u.gammaTauTrace.get i = zeroTrace ∧
        u.outcomeDiagTrace.get i = zeroTrace ∧ u.outcomeBiasTrace.get i = zeroTrace) ∧
        u.biasTrace = zeroTrace ∧ u.gammaTauBiasTrace = zeroTrace) ∧
    (numerical32 pi.value = 0 → ∀ a : Fin aCount, a ≠ act →
      let p := m.slices.get a
      let n := (m.updateCosted mode lam ss pi mu tp np pl nl act r).val.slices.get a
      n.rewardWeights = p.rewardWeights ∧ n.rewardBias = p.rewardBias ∧
        n.gammaTauWeights = p.gammaTauWeights ∧ n.gammaTauBias = p.gammaTauBias ∧
        n.outcomeDiag = p.outcomeDiag ∧ n.outcomeBias = p.outcomeBias)) ∧
  (∀ {d aCount : Nat} (m : SmdpOptionModel d aCount) (mode : OffPolicyTraceMode)
      (lam ss pi mu tp : UnitProb) (np : Vector UnitProb aCount) (pl nl : LatentVec d)
      (act : Fin aCount) (r : ModelReward),
    let sl := m.slices.get act
    let predW := (sl.predictWithJacCosted m.gamma pl).val
    let predNext := (m.expectedPredictCosted nl np).val
    let tc := offPolicyTraceWeight mode lam pi mu
    let deltaGt64 := (Conversion.widen (smdpGammaTauTarget m.gamma tp predNext.gammaTau).value).sub
      (Conversion.widen predW.pred.gammaTau.value)
    let deltaLat64 := fun i : Fin d =>
      (smdpOutcomeCoordTarget64 m.gamma tp (nl.get i) (predNext.discountedLatent.get i)).sub
        (Conversion.widen (predW.pred.discountedLatent.get i).value)
    let actGtBias := activateWeightedBiasTrace tc sl.gammaTauBiasTrace
      predW.gammaTauJac.toUnitProb true
    let actGtTrace := fun i : Fin d =>
      activateWeightedTraceEntry tc (sl.gammaTauTrace.get i)
        predW.gammaTauJac.toUnitProb (pl.get i) true
    let actOutDiagTrace := fun i : Fin d =>
      activateWeightedTraceEntry tc (sl.outcomeDiagTrace.get i)
        (predW.outcomeJacs.get i).toUnitProb (pl.get i) true
    let actOutBiasTrace := fun i : Fin d =>
      activateWeightedBiasTrace tc (sl.outcomeBiasTrace.get i)
        (predW.outcomeJacs.get i).toUnitProb true
    let upd := (m.updateCosted mode lam ss pi mu tp np pl nl act r).val.slices.get act
    predW.pred = (m.predictCosted pl act).val ∧
      predW.gammaTauJac = gammaTauJacobian m.gamma
        (Portable.sigmoid (Conversion.narrow
          (affineWideCosted sl.gammaTauWeights sl.gammaTauBias pl).val)) ∧
      (∀ i : Fin d,
        predW.outcomeJacs.get i = outcomeCoordJacobian predW.pred.gammaTau.toStrictDiscount
          (Portable.tanh (Conversion.narrow
            (((Conversion.widen (sl.outcomeDiag.get i).value).mul
              (Conversion.widen (pl.get i).value)).add
              (Conversion.widen (sl.outcomeBias.get i).value))))) ∧
      upd.gammaTauBias = safeUpdateWeight64 ss deltaGt64 sl.gammaTauBias actGtBias ∧
      upd.gammaTauBiasTrace = storeTraceAfterTermination m.gamma tp actGtBias ∧
      (∀ i : Fin d,
        upd.gammaTauWeights.get i =
          safeUpdateWeight64 ss deltaGt64 (sl.gammaTauWeights.get i) (actGtTrace i) ∧
        upd.outcomeDiag.get i =
          safeUpdateWeight64 ss (deltaLat64 i) (sl.outcomeDiag.get i) (actOutDiagTrace i) ∧
        upd.outcomeBias.get i =
          safeUpdateWeight64 ss (deltaLat64 i) (sl.outcomeBias.get i) (actOutBiasTrace i) ∧
        upd.gammaTauTrace.get i = storeTraceAfterTermination m.gamma tp (actGtTrace i) ∧
        upd.outcomeDiagTrace.get i = storeTraceAfterTermination m.gamma tp (actOutDiagTrace i) ∧
        upd.outcomeBiasTrace.get i = storeTraceAfterTermination m.gamma tp (actOutBiasTrace i))) ∧
  (∀ (d aCount : Nat) (hFits : smdpOptionModelMaxBytes d aCount < 2 ^ 32),
    let spec := smdpOptionModelEnvelopeSpec d aCount hFits
    (smdpOptionModelEnvelopeFormat d aCount hFits).Exact ∧
      (∀ m, decodeEnvelopeExact spec (smdpOptionModelFormat d aCount)
        (encodeEnvelope spec (smdpOptionModelFormat d aCount) m) = .ok m) ∧
      (∀ ws : List Binary32, ws.length = smdpOptionModelWords d aCount → (∃ w ∈ ws, ¬ w.Finite) →
        let pl := ws.flatMap smdpBinary32Format.encode
        let hdr := envelopeHeaderFormat.encode
          ⟨smdpOptionModelVersion, smdpOptionModelSchemaTag, pl.length.toUInt32⟩
        decodeEnvelopeExact spec (smdpOptionModelFormat d aCount) (hdr ++ pl) =
          .error .invalidPayload)) ∧
  (∀ (cfg : PlannerConfig) (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32),
    let spec := smdpPlannerEnvelopeSpec cfg hFits
    (smdpPlannerEnvelopeFormat cfg hFits).Exact ∧
      (∀ s, decodeEnvelopeExact spec (smdpPlannerStateFormat cfg)
        (encodeEnvelope spec (smdpPlannerStateFormat cfg) s) = .ok s)) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
      (inp : SmdpTransitionInput cfg.model),
    let next := (smdpLearnAndPlan s optPol inp).1
    (smdpLearnAndPlan s optPol inp).2.backupsExecuted = cfg.planBudget ∧
      next.track = advanceTrack s.track inp.optionTermProbs inp.trackEvent ∧
      ¬ (next.track.isExecuting = true ∧ next.track.isFollowing = true) ∧
      next.track.Valid cfg.model.optionCount ∧
      (∀ o1 o2, s.track = .executing o1 → next.track ≠ .following o2) ∧
      (∀ o1 o2, s.track = .following o1 → next.track ≠ .executing o2) ∧
      (∀ opt : Fin cfg.model.optionCount,
        (s.track = .executing opt.val ∨ s.track = .following opt.val) →
        numerical32 (inp.optionTermProbs.get opt).value = 1 → next.track = .idle)) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
      (inp : SmdpTransitionInput cfg.model) (opt : Fin cfg.model.optionCount),
    (smdpLearnAndPlan s optPol inp).1.smdpOptions.get opt =
      ((s.smdpOptions.get opt).updateCosted cfg.model.traceMode cfg.model.lambda
        cfg.model.stepSize (inp.optionTargetProbs.get opt) inp.behaviorProb
        (inp.optionTermProbs.get opt) (inp.optionNextPolicies.get opt)
        inp.prevLatent inp.nextLatent inp.action inp.reward).val) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
      (z : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount),
    let opt : Fin cfg.model.optionCount :=
      ⟨s.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
    let expPred := ((s.smdpOptions.get opt).expectedPredictCosted z (optPol opt z)).val
    let target := (smdpBellmanTargetCosted s.stateValue expPred).val
    let res := (smdpOptionBackupCosted s optPol z).val
    res.1 = target ∧ res.2.2 = true ∧
      res.2.1.get opt = ((s.optionValues.get opt).updateCosted cfg.planStepSize z target).val ∧
      (∀ o : Fin cfg.model.optionCount, o ≠ opt → res.2.1.get o = s.optionValues.get o) ∧
      (∀ (hPop : 0 < s.queries.populatedCount),
        (s.queries.nextPopulatedQuery hPop).2.1.latent = z →
        (smdpDynaBackupStep s optPol).optionValues = res.2.1)) ∧
  (∀ (W : WorldInterface.World) (cfg : PlannerConfig) (optPol : OptionPolicyFn cfg.model)
      (mkIn : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
      (mkM : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
      (dec : Fin cfg.model.actionCount → W.Act),
    OneStream.oneStream.Meets (coupledSmdpPlannerLearnerMasked W cfg optPol mkIn mkM dec)) ∧
  (∀ cfg : PlannerConfig,
    smdpLearnAndPlanWorkBound cfg (fun _ => 1) + smdpChooseActionWorkBound cfg (fun _ => 1) ≤
      768 * smdpParamCount cfg + 3500) ∧
  (∀ (g : StrictDiscount) (u : Binary32), u.Finite →
    |(numerical32 (gammaTauJacobian g (Portable.sigmoid u)).value : ℝ) -
      (numerical32 g.value : ℝ) *
        (realSigmoid (numerical32 u : ℝ) * (1 - realSigmoid (numerical32 u : ℝ)))| ≤
      (2 : ℝ) ^ (-20 : Int)) ∧
  (∀ (gt : StrictDiscount) (v : Binary32), v.Finite →
    |(numerical32 (outcomeCoordJacobian gt (Portable.tanh v)).value : ℝ) -
      (numerical32 gt.value : ℝ) * (1 - realTanh (numerical32 v : ℝ) ^ 2)| ≤
      (2 : ℝ) ^ (-20 : Int)) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (inp : SmdpTransitionInput cfg.model),
    numerical32 inp.targetProb.value = 0 →
    let after := afterSmdpLearn s inp
    after.stateValue = s.stateValue ∧ after.stateValueTrace = LinearTrace.zero cfg.model.latentDim ∧
      ∀ a : Fin cfg.model.actionCount, a ≠ inp.action →
        after.actionValues.get a = s.actionValues.get a ∧
          after.actionValueTraces.get a = LinearTrace.zero cfg.model.latentDim) ∧
  (∀ (mode : OffPolicyTraceMode) (lam pi mu : UnitProb),
    let tc := offPolicyTraceWeight mode lam pi mu
    let rho := realTransitionWeight mode pi mu
    |numerical32 tc.value - numerical32 lam.value * numerical32 rho.value| ≤ 1 / 1048576 ∧
      (mode = .retrace →
        |numerical32 rho.value -
          (if 0 < numerical32 pi.value ∧ 0 < numerical32 mu.value then
            min 1 (numerical32 pi.value / numerical32 mu.value) else 0)| ≤ 1 / 2097152) ∧
      (mode = .treeBackup →
        |numerical32 rho.value - numerical32 pi.value| ≤ 1 / 4194304)) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
      (inp : SmdpTransitionInput cfg.model),
    (smdpLearnAndPlan s optPol inp).1 =
      (runSmdpBackups cfg.planBudget (afterSmdpLearn s inp) optPol).1) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
      (inp : SmdpTransitionInput cfg.model),
    cfg.model.traceMode = .treeBackup →
    ∀ mu2 : UnitProb,
      smdpLearnAndPlan s optPol inp =
        smdpLearnAndPlan s optPol { inp with behaviorProb := mu2 }) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (inp : SmdpTransitionInput cfg.model),
    let after := afterSmdpLearn s inp
    let target := bellmanTarget cfg.gamma inp.reward
      (s.stateValue.evalCosted inp.nextLatent).val
    let realRho := realTransitionWeight cfg.model.traceMode inp.targetProb inp.behaviorProb
    let realTc := offPolicyTraceWeight cfg.model.traceMode cfg.model.lambda
      inp.targetProb inp.behaviorProb
    let deltaV64 := (Conversion.widen target.value).sub
      (Conversion.widen (s.stateValue.evalCosted inp.prevLatent).val.value)
    let deltaQ64 := (Conversion.widen target.value).sub
      (Conversion.widen ((s.actionValues.get inp.action).evalCosted inp.prevLatent).val.value)
    after.stateValueTrace.bias =
        updateStateTraceEntry cfg.gamma realTc realRho s.stateValueTrace.bias oneLatent ∧
      after.stateValue.bias =
        safeUpdateWeight64 cfg.planStepSize deltaV64 s.stateValue.bias after.stateValueTrace.bias ∧
      (∀ i : Fin cfg.model.latentDim,
        after.stateValueTrace.weights.get i =
          updateStateTraceEntry cfg.gamma realTc realRho
            (s.stateValueTrace.weights.get i) (inp.prevLatent.get i) ∧
        after.stateValue.weights.get i =
          safeUpdateWeight64 cfg.planStepSize deltaV64 (s.stateValue.weights.get i)
            (after.stateValueTrace.weights.get i)) ∧
      (∀ a : Fin cfg.model.actionCount,
        (after.actionValueTraces.get a).bias =
          updateActionTraceEntry cfg.gamma realTc (s.actionValueTraces.get a).bias
            oneLatent (a.val == inp.action.val) ∧
        (after.actionValues.get a).bias =
          safeUpdateWeight64 cfg.planStepSize deltaQ64 (s.actionValues.get a).bias
            (after.actionValueTraces.get a).bias ∧
        ∀ i : Fin cfg.model.latentDim,
          (after.actionValueTraces.get a).weights.get i =
            updateActionTraceEntry cfg.gamma realTc ((s.actionValueTraces.get a).weights.get i)
              (inp.prevLatent.get i) (a.val == inp.action.val) ∧
          (after.actionValues.get a).weights.get i =
            safeUpdateWeight64 cfg.planStepSize deltaQ64 ((s.actionValues.get a).weights.get i)
              ((after.actionValueTraces.get a).weights.get i)) ∧
      (0 < numerical32 realRho.value →
        |numerical32 after.stateValueTrace.bias.value -
          max (-64) (min 64 (numerical32 cfg.gamma.value * numerical32 realTc.value *
            numerical32 s.stateValueTrace.bias.value +
            numerical32 realRho.value * numerical32 oneLatent.value))| ≤ 1 / 65536 ∧
        ∀ i : Fin cfg.model.latentDim,
          |numerical32 (after.stateValueTrace.weights.get i).value -
            max (-64) (min 64 (numerical32 cfg.gamma.value * numerical32 realTc.value *
              numerical32 (s.stateValueTrace.weights.get i).value +
              numerical32 realRho.value * numerical32 (inp.prevLatent.get i).value))| ≤
            1 / 65536))
theorem smdpOptionPlanner_certified : SmdpOptionPlannerCertified :=
  ⟨smdpGammaTauTarget_strict_contraction,
   fun p => let h := smdpOptionPrediction_finite_and_contractive p
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
       fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩⟩,
   smdpBellmanTargetRat_eq_expected_linearValue,
   fun m mode lam ss pi mu tp np pl nl a r =>
     ⟨fun hT i =>
        smdpOption_terminal_cuts_all_head_traces m mode lam ss pi mu tp hT np pl nl a r i,
      fun hZ i hNe =>
        let h := smdpOption_zeroTarget_nontaken_noWeightUpdate
          m mode lam ss pi mu tp hZ np pl nl a r i hNe
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩,
   fun m mode lam ss pi mu tp np pl nl a r =>
     smdpOption_taken_jacobian_traces_eq m mode lam ss pi mu tp np pl nl a r,
   fun d a hFits => let hE := smdpOptionModelEnvelope_certified d a hFits
     ⟨hE.2.1, hE.2.2.1, fun ws hL hB => (smdpOptionModel_refuses_nonfinite d a ws hL hB).2 hFits⟩,
   fun cfg hFits => let hE := smdpPlannerEnvelope_certified cfg hFits; ⟨hE.1, hE.2.1⟩,
   fun _ s optPol inp =>
     ⟨(smdpPlanner_plansEveryStep_exact s optPol inp).1,
       smdpLearnAndPlan_track_legal s optPol inp⟩,
   fun _ s optPol inp opt => smdpLearnAndPlan_option_get s optPol inp opt,
   fun _ s optPol z hOpt => smdpOptionBackup_uses_optionPolicy_expectedPredict s optPol z hOpt,
   coupledSmdpPlannerMasked_meets_oneStream, smdpStep_work_linear_in_params,
   gammaTauJacobian_approx_realDeriv, outcomeCoordJacobian_approx_realDeriv,
   fun _ s inp hZ => smdpRealUpdate_zeroTarget_preserves_stateValue_and_cuts_traces s inp hZ,
   realTraceCoeff_approx_lambda_mul_rho,
   fun _ s optPol inp => congrArg Prod.fst (smdpLearnAndPlan_eq_run s optPol inp),
   fun _ s optPol inp hM mu2 =>
     smdpLearnAndPlan_treeBackup_independent_of_behaviorProb s optPol inp hM mu2,
   fun _ s inp =>
     let h := smdpRealUpdate_step_eq s inp
     ⟨h.1, h.2.2.1, fun i => ⟨h.2.1 i, h.2.2.2.1 i⟩,
      fun a => let ha := h.2.2.2.2.1 a
        ⟨ha.1, ha.2.2.1, fun i => ⟨ha.2.1 i, ha.2.2.2 i⟩⟩,
      h.2.2.2.2.2⟩⟩

end AcornVerif.V2.SmdpOptionPlanner
