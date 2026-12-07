module

public import AcornPrimitives.CompactTrunk
public import AcornContractsVerif.CurrentDivision
public import AcornContractsVerif.CurrentRounding
public import AcornContractsVerif.ConversionWiden
public import AcornVerif.PortableActivationError

@[expose] public section

open Acorn
open Acorn.CompactTrunk
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentRounding AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

namespace AcornVerif.V2.CompactTrunk

private theorem ile {a b : Int} (h : decide (a ≤ b) = true := by rfl) : a ≤ b :=
  of_decide_eq_true h
private theorem qtr {a b c : ℚ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem qel {a b c : ℚ} : a = b → b ≤ c → a ≤ c := le_of_eq_of_le
private theorem qle {a b c : ℚ} : a ≤ b → b = c → a ≤ c := le_of_le_of_eq
private theorem qadd {a b c d : ℚ} : a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
private theorem rtr {a b c : ℝ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem rel {a b c : ℝ} : a = b → b ≤ c → a ≤ c := le_of_eq_of_le
private theorem rle {a b c : ℝ} : a ≤ b → b = c → a ≤ c := le_of_le_of_eq
private theorem radd {a b c d : ℝ} : a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
private theorem q0lt2 : (0 : ℚ) < 2 := two_pos
private theorem q2ne0 : (2 : ℚ) ≠ 0 := two_ne_zero
private theorem q1le2 : (1 : ℚ) ≤ 2 := one_le_two
private theorem qmul_r {a b c : ℚ} : a ≤ b → 0 ≤ c → a * c ≤ b * c := mul_le_mul_of_nonneg_right
private theorem qabs_of_nn {a : ℚ} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private theorem qabs_add (a b : ℚ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem r0le1 : (0 : ℝ) ≤ 1 := zero_le_one
private theorem r0le2 : (0 : ℝ) ≤ 2 := zero_le_two
private theorem r0lt1 : (0 : ℝ) < 1 := zero_lt_one
private theorem r0lt2 : (0 : ℝ) < 2 := two_pos
private theorem r2ne0 : (2 : ℝ) ≠ 0 := two_ne_zero
private theorem r1le2 : (1 : ℝ) ≤ 2 := one_le_two
private theorem radd_nn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a + b := add_nonneg
private theorem rmul_l {a b c : ℝ} : a ≤ b → 0 ≤ c → c * a ≤ c * b := mul_le_mul_of_nonneg_left
private theorem rmul_r {a b c : ℝ} : a ≤ b → 0 ≤ c → a * c ≤ b * c := mul_le_mul_of_nonneg_right
private theorem rmul {a b c d : ℝ} : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d := mul_le_mul
private theorem rmul_nn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := mul_nonneg
private theorem rabs_nn (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private theorem rabs_of_nn {a : ℝ} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private theorem rabs_of_pos {a : ℝ} (h : 0 < a) : |a| = a := abs_of_pos h
private theorem rabs_add (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem rabs_mul (a b : ℝ) : |a * b| = |a| * |b| := abs_mul a b
private theorem rabs_le_iff {a b : ℝ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le
private theorem rc_0 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
private theorem rc_1 : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
private theorem rc_add (a b : ℚ) : ((a + b : ℚ) : ℝ) = (a : ℝ) + (b : ℝ) := Rat.cast_add a b
private theorem rc_mul (a b : ℚ) : ((a * b : ℚ) : ℝ) = (a : ℝ) * (b : ℝ) := Rat.cast_mul a b
private theorem rc_abs (a : ℚ) : ((|a| : ℚ) : ℝ) = |(a : ℝ)| := Rat.cast_abs a
private theorem rc_nat (n : Nat) : ((n : ℚ) : ℝ) = (n : ℝ) := Rat.cast_natCast n
private theorem rc_pos {a : ℚ} : (0 : ℝ) < (a : ℝ) ↔ 0 < a := Rat.cast_pos
private theorem rc_nn {a : ℚ} : (0 : ℝ) ≤ (a : ℝ) ↔ 0 ≤ a := Rat.cast_nonneg
private theorem rc_le {a b : ℚ} : (a : ℝ) ≤ (b : ℝ) ↔ a ≤ b := Rat.cast_le
private theorem q2_pos (k : Int) : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos q0lt2 k
private theorem q2_nn (k : Int) : (0 : ℚ) ≤ (2 : ℚ) ^ k := (q2_pos k).le
private theorem r2_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos r0lt2 k
private theorem r2_nn (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k := (r2_pos k).le
private theorem q2_le {a b : Int} (h : decide (a ≤ b) = true := by rfl) :
    (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b := zpow_le_zpow_right₀ q1le2 (of_decide_eq_true h)
private theorem r2_le {a b : Int} (h : decide (a ≤ b) = true := by rfl) :
    (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := zpow_le_zpow_right₀ r1le2 (of_decide_eq_true h)
private theorem one_le_q2 {k : Int} (hk : decide (0 ≤ k) = true := by rfl) :
    (1 : ℚ) ≤ (2 : ℚ) ^ k := qel (zpow_zero (2 : ℚ)).symm (q2_le hk)
private theorem q2_mul (a b c : Int) (h : a + b = c := by rfl) :
    (2 : ℚ) ^ a * (2 : ℚ) ^ b = (2 : ℚ) ^ c :=
  (zpow_add₀ q2ne0 a b).symm.trans (h ▸ rfl)
private theorem q2_succ (k : Int) : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by
  rw [add_comm k 1, zpow_add₀ q2ne0, zpow_one]
private theorem r2_succ (k : Int) : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
  rw [add_comm k 1, zpow_add₀ r2ne0, zpow_one]
private theorem cast_zpow2 (k : Int) : (((2 : ℚ) ^ k : ℚ) : ℝ) = (2 : ℝ) ^ k :=
  (Rat.cast_zpow (2 : ℚ) k).trans (congrArg (· ^ k) (Rat.cast_ofNat (α := ℝ) 2))
private theorem cast_zpow_le {k : Int} {q : ℚ} (h : (2 : ℚ) ^ k ≤ q) :
    (2 : ℝ) ^ k ≤ (q : ℝ) := rel (cast_zpow2 k).symm (rc_le.mpr h)
private theorem cast_le_zpow {k : Int} {q : ℚ} (h : q ≤ (2 : ℚ) ^ k) :
    (q : ℝ) ≤ (2 : ℝ) ^ k := rle (rc_le.mpr h) (cast_zpow2 k)
private theorem q_b32_pow2_val (w : Nat) (e : Int)
    (hm : 2 ^ 23 + w % 2 ^ 23 = 2 ^ 23 := by rfl)
    (he : ((w / 2 ^ 23 : Nat) : Int) - 150 = e - 23 := by rfl) :
    ((2 ^ 23 + w % 2 ^ 23 : Nat) : ℚ) * (2 : ℚ) ^ (((w / 2 ^ 23 : Nat) : Int) - 150) =
      (2 : ℚ) ^ e := by
  rw [hm, he, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) 23, ← zpow_add₀ q2ne0]
  exact congrArg ((2 : ℚ) ^ ·) (by omega)
private theorem ct_q_consts :
    ((maxDim : ℚ) = (2 : ℚ) ^ (13 : Int)) ∧
    ((2 ^ 23 + (0x3f800000 : Nat) % 2 ^ 23 : Nat) *
      (2 : ℚ) ^ (((0x3f800000 / 2 ^ 23 : Nat) : Int) - 150) = 1) ∧
    ((2 ^ 23 + (0x2e800000 : Nat) % 2 ^ 23 : Nat) *
      (2 : ℚ) ^ (((0x2e800000 / 2 ^ 23 : Nat) : Int) - 150) = (2 : ℚ) ^ (-34 : Int)) ∧
    ((2 ^ 23 + (0x44800000 : Nat) % 2 ^ 23 : Nat) *
      (2 : ℚ) ^ (((0x44800000 / 2 ^ 23 : Nat) : Int) - 150) = (2 : ℚ) ^ (10 : Int)) ∧
    ((2 ^ 23 + (0x47800000 : Nat) % 2 ^ 23 : Nat) *
      (2 : ℚ) ^ (((0x47800000 / 2 ^ 23 : Nat) : Int) - 150) = (2 : ℚ) ^ (16 : Int)) ∧
    ((2 : ℚ) ^ (23 : Int) * (2 : ℚ) ^ (142 : Int) * (2 : ℚ) ^ (-149 : Int) =
      (2 : ℚ) ^ (16 : Int)) :=
  ⟨by change ((2 ^ 13 : Nat) : ℚ) = _; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; rfl,
   (q_b32_pow2_val 0x3f800000 0).trans (zpow_zero _),
   q_b32_pow2_val 0x2e800000 (-34),
   q_b32_pow2_val 0x44800000 10,
   q_b32_pow2_val 0x47800000 16,
   (congrArg (· * (2 : ℚ) ^ (-149 : Int)) (q2_mul 23 142 165)).trans (q2_mul 165 (-149) 16)⟩
private theorem ct_r_consts :
    ((1 : ℝ) / 2 ^ 150 = (2 : ℝ) ^ (-150 : Int)) ∧
    ((2 : ℝ) ^ (-150 : Int) ≤ (2 : ℝ) ^ (-126 : Int) / 2) ∧
    ((2 : ℝ) ≤ 16777216) ∧
    (((0 : Int) : ℝ) ≤ 1 / 2) ∧ ((1 / 2 : ℝ) < (0 : Int) + 1) ∧
    ((1 / 2 : ℝ) - (0 : Int) = 1 / 2) ∧
    ((1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : Int)) ∧
    ((2 : ℝ) ^ (-49 : Int) = 16 * (2 : ℝ) ^ (-53 : Int)) ∧
    ((16777216 : ℝ) = (2 : ℝ) ^ (24 : Int)) ∧
    ((1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int)) ∧
    ((1 / 4 : ℝ) < 1) ∧ ((0 : ℝ) ≤ 4) ∧ ((0 : ℝ) ≤ 16) ∧ ((0 : ℝ) ≤ 12) ∧
    ((1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : Int)) ∧
    ((2 : ℝ) ^ (-150 : Int) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-149 : Int)) ∧
    ((2 : ℝ) + 1 = 3) ∧ ((4 : ℝ) ≠ 0) ∧ ((16 : ℝ) * 3 = 12 * 4) ∧
    ((16 : ℝ) - (3 + 1) = 12) := by
  refine ⟨by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl, ?_, by norm_num⟩
  rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ r2ne0]; exact r2_le
private theorem cast_le_pow13_rat {d : Nat} (hd : d ≤ maxDim) : (d : ℚ) ≤ (2 : ℚ) ^ (13 : Int) :=
  qle (Nat.cast_le.mpr hd) ct_q_consts.1
private theorem zpow_le_binary32_thresh (k : Int) (hk : k ≤ 127) :
    (2 : ℝ) ^ k < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
  lt_of_le_of_lt (zpow_le_zpow_right₀ one_le_two hk)
    (lt_of_eq_of_lt (one_mul _).symm
      (mul_lt_mul_of_pos_right ct_r_consts.2.2.2.2.2.2.2.2.2.1 (r2_pos 127)))
private theorem binary64_pos_zpow (w : Binary64) (e : Nat)
    (he : decide (e ≠ 0) = true := by rfl)
    (hFin : Nat.ble (w.magnitude + 1) 0x7ff0000000000000 = true := by rfl)
    (hSign : (w.bits &&& 9223372036854775808 != 0) = false := by rfl)
    (hMag : w.magnitude = e * 2 ^ 52 := by rfl) :
    w.Finite ∧ numerical64 w = (2 : ℚ) ^ ((e : Int) - 1023) := by
  have hF : w.Finite := Nat.le_of_ble_eq_true hFin
  have hNe : e ≠ 0 := of_decide_eq_true he
  refine ⟨hF, ?_⟩
  rw [numerical64_fieldUnits w hF, model_word64_sign, hSign]
  simp only [Bool.false_eq_true, ↓reduceIte, signCoefficient, one_mul, hMag]
  have hFields := fieldUnits_fields 52 e 0 (Nat.two_pow_pos 52)
  rw [Nat.add_zero] at hFields
  rw [hFields, ite_eq_right hNe, Nat.add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) (e - 1),
    ← zpow_add₀ (two_ne_zero (α := ℚ)), ← zpow_add₀ (two_ne_zero (α := ℚ))]
  congr 1; omega
private theorem zero64_finite : zero64.Finite := Nat.le_of_ble_eq_true rfl
private theorem zero64_numerical : numerical64 zero64 = 0 := by
  rw [numerical64_fieldUnits zero64 zero64_finite,
    show zero64.magnitude = 0 from rfl, fieldUnits_zero, Nat.cast_zero, mul_zero, zero_mul]
private theorem zero32_finite : Binary32.zero.Finite := Nat.le_of_ble_eq_true rfl
private theorem zero32_numerical : numerical32 Binary32.zero = 0 := by
  rw [numerical32_fieldUnits Binary32.zero zero32_finite,
    show Binary32.zero.magnitude = 0 from rfl, fieldUnits_zero, Nat.cast_zero, mul_zero, zero_mul]
private theorem one64_finite_val : one64.Finite ∧ numerical64 one64 = 1 :=
  let h := binary64_pos_zpow one64 1023
  ⟨h.1, h.2.trans (zpow_zero (2 : ℚ))⟩
private theorem rmsScaleThreshold64_finite_val :
    rmsScaleThreshold64.Finite ∧ numerical64 rmsScaleThreshold64 = (2 : ℚ) ^ (120 : Int) :=
  binary64_pos_zpow rmsScaleThreshold64 1143
private theorem rmsDownScale64_finite_val :
    rmsDownScale64.Finite ∧ numerical64 rmsDownScale64 = (2 : ℚ) ^ (-160 : Int) :=
  binary64_pos_zpow rmsDownScale64 863
private theorem rmsUpScale64_finite_val :
    rmsUpScale64.Finite ∧ numerical64 rmsUpScale64 = (2 : ℚ) ^ (80 : Int) :=
  binary64_pos_zpow rmsUpScale64 1103
private theorem one32_finite_val : Binary32.one.Finite ∧ numerical32 Binary32.one = 1 :=
  let h := normal_pos_word32_numerical Binary32.one.bits
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  ⟨h.1, h.2.trans ct_q_consts.2.1⟩
private theorem rmsEpsLower_val : numerical32 rmsEpsRange.lower = (2 : ℚ) ^ (-34 : Int) :=
  (normal_pos_word32_numerical rmsEpsRange.lower.bits
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).2.trans ct_q_consts.2.2.1
private theorem kappaUpper_val : numerical32 kappaRange.upper = (2 : ℚ) ^ (10 : Int) :=
  (normal_pos_word32_numerical kappaRange.upper.bits
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).2.trans ct_q_consts.2.2.2.1
private theorem weightUpper_val :
    numerical32 weightDomain.range.upper = (2 : ℚ) ^ (16 : Int) :=
  (normal_pos_word32_numerical weightDomain.range.upper.bits
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).2.trans ct_q_consts.2.2.2.2.1
private theorem weightLower_val :
    numerical32 weightDomain.range.lower = -((2 : ℚ) ^ (16 : Int)) := by
  rw [numerical32_fieldUnits weightDomain.range.lower weightDomain.range.lowerFinite,
    model_word32_sign,
    show (weightDomain.range.lower.bits &&& 2147483648 != 0) = true from rfl,
    show weightDomain.range.lower.magnitude = 143 * 2 ^ 23 from rfl]
  simp only [↓reduceIte, signCoefficient]
  have hFields := fieldUnits_fields 23 143 0 (Nat.two_pow_pos 23)
  rw [Nat.add_zero] at hFields
  rw [hFields, ite_eq_right (Nat.succ_ne_zero 142), Nat.add_zero, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) 23, ← zpow_natCast (2 : ℚ) 142,
    neg_mul, one_mul, neg_mul, ← zpow_add₀ (two_ne_zero (α := ℚ)),
    ← zpow_add₀ (two_ne_zero (α := ℚ))]
  rfl
private theorem binary32_abs_lt_pow128 (x : Binary32) (hf : x.Finite) :
    |numerical32 x| < (2 : ℚ) ^ (128 : Int) := by
  rw [numerical32_abs_units x hf]
  have hMagLt : x.magnitude < 255 * 2 ^ 23 := hf
  let e := x.magnitude / 2 ^ 23; let f := x.magnitude % 2 ^ 23
  have hfLt : f < 2 ^ 23 := Nat.mod_lt _ (Nat.two_pow_pos 23)
  have hDecomp : x.magnitude = e * 2 ^ 23 + f := by
    have := Nat.div_add_mod x.magnitude (2 ^ 23); omega
  have hUnitsLt : fieldUnits 23 x.magnitude < 2 ^ 24 * 2 ^ 253 := by
    rw [hDecomp, fieldUnits_fields 23 e f hfLt]
    by_cases he0 : e = 0
    · rw [ite_eq_left he0]
      exact Nat.lt_of_lt_of_le hfLt (Nat.le_trans
        (Nat.pow_le_pow_right (Nat.le_of_lt Nat.one_lt_two) (Nat.le_succ 23))
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 253)))
    · rw [ite_eq_right he0]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 2 ^ 23 + f < 2 ^ 24)
        (Nat.two_pow_pos _)) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.le_of_lt Nat.one_lt_two) (by omega)))
  have hUnitsQ : (fieldUnits 23 x.magnitude : ℚ) < (2 : ℚ) ^ (277 : Int) := by
    have hNat : ((fieldUnits 23 x.magnitude : Nat) : ℚ) < ((2 ^ 24 * 2 ^ 253 : Nat) : ℚ) :=
      Nat.cast_lt.mpr hUnitsLt
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (two_ne_zero (α := ℚ))] at hNat
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right hUnitsQ (q2_pos (-149))) (q2_mul 277 (-149) 128)
private theorem binary32_nonzero_ge_pow_neg149 (x : Binary32) (hf : x.Finite)
    (hne : numerical32 x ≠ 0) : (2 : ℚ) ^ (-149 : Int) ≤ |numerical32 x| := by
  have hAbsNe : |numerical32 x| ≠ 0 := abs_ne_zero.mpr hne
  rw [numerical32_abs_units x hf] at hAbsNe ⊢
  have hNe0 : fieldUnits 23 x.magnitude ≠ 0 := fun h0 =>
    hAbsNe (by rw [h0, Nat.cast_zero, zero_mul])
  have hGe1 : (1 : ℚ) ≤ (fieldUnits 23 x.magnitude : ℚ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hNe0)
  exact qel (one_mul _).symm (mul_le_mul_of_nonneg_right hGe1 (q2_nn (-149)))
private theorem abs32_mag (x : Binary32) : (abs32 x).magnitude = x.magnitude := by
  unfold Binary32.magnitude abs32
  have hAnd : (x.bits &&& 0x7fffffff) &&& 0x7fffffff = x.bits &&& 0x7fffffff := by
    rw [UInt32.and_assoc]; rfl
  rw [hAnd]
private theorem abs32_finite (x : Binary32) (hf : x.Finite) : (abs32 x).Finite :=
  show (abs32 x).magnitude < 0x7f800000 from (abs32_mag x).symm ▸ hf
private theorem abs32_numerical (x : Binary32) (hf : x.Finite) :
    numerical32 (abs32 x) = |numerical32 x| := by
  rw [numerical32_fieldUnits (abs32 x) (abs32_finite x hf), numerical32_abs_units x hf,
    model_word32_sign, abs32_mag]
  have hBit0 : (abs32 x).bits &&& 2147483648 = 0 := by
    unfold abs32; rw [UInt32.and_assoc,
      show (0x7fffffff : UInt32) &&& (2147483648 : UInt32) = 0 from rfl, UInt32.and_zero]
  rw [hBit0]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, signCoefficient, one_mul]
private theorem binary64_fits_of_local (u : UnpackedFloat) (exact : ℚ) (limit : Int)
    (hHi : limit ≤ 900) (hNorm : ModelNormalized Format.binary64 u)
    (hExact : |exact| ≤ (2 : ℚ) ^ limit)
    (hErr : |unpackedValue u - exact| ≤ (2 : ℚ) ^ limit) :
    ModelFits Format.binary64 u :=
  model_fits_of_value_bound Format.binary64 u (model_normalized_finite _ _ hNorm) (limit + 1)
    (by simp only [Format.exponentBias]; omega)
    (qle (qel (congrArg _ (sub_add_cancel (unpackedValue u) exact).symm)
      (qtr (abs_add_le _ _) (qadd hErr hExact)))
      ((two_mul _).symm.trans (q2_succ limit).symm))
private theorem binary64_half_local_le {e : ℚ} {L : Int}
    (hL : e ≤ (2 : ℚ) ^ (max (L + 1 - Format.binary64.mantissaBits)
      Format.binary64.minExponent) / 2)
    (hLo : 0 ≤ L) : e ≤ (2 : ℚ) ^ L :=
  qtr hL (qtr (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ one_le_two
      (by change max (L + 1 - (52 + 1)) (-1074) ≤ L; omega)) zero_le_two)
    (half_le_self (q2_nn L)))
private theorem binary64_add_finite_of_bound (left right : Binary64)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (limit : Int)
    (hLo : 0 ≤ limit) (hHi : limit ≤ 900)
    (bound : |numerical64 left + numerical64 right| ≤ (2 : ℚ) ^ limit) :
    (left.add right).Finite :=
  let hLocal := model_add_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    (canonical64 left leftFinite).2.1 (canonical64 right rightFinite).2.1 limit bound
  let hFits := binary64_fits_of_local _ _ limit hHi hLocal.1 bound
    (binary64_half_local_le hLocal.2 hLo)
  let hDec := model_add64_decoded left right leftFinite rightFinite hLocal.1 hFits
  (model_decoded64_finite _).mp (hDec ▸ model_normalized_finite _ _ hLocal.1)
private theorem binary64_mul_finite_of_bound (left right : Binary64)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (limit : Int)
    (hLo : 0 ≤ limit) (hHi : limit ≤ 900)
    (bound : |numerical64 left * numerical64 right| ≤ (2 : ℚ) ^ limit) :
    (left.mul right).Finite :=
  let hLocal := model_mul_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    (canonical64 left leftFinite).2.1 (canonical64 right rightFinite).2.1 limit bound
  let hFits := binary64_fits_of_local _ _ limit hHi hLocal.1 bound
    (binary64_half_local_le hLocal.2 hLo)
  let hDec := model_mul64_decoded left right leftFinite rightFinite hLocal.1 hFits
  (model_decoded64_finite _).mp (hDec ▸ model_normalized_finite _ _ hLocal.1)
private theorem binary64_div_finite_of_bound (left right : Binary64)
    (leftFinite : left.Finite) (rightFinite : right.Finite)
    (nonzero : numerical64 right ≠ 0) (limit : Int) (hLo : 0 ≤ limit) (hHi : limit ≤ 900)
    (bound : |numerical64 left / numerical64 right| ≤ (2 : ℚ) ^ limit) :
    (left.div right).Finite :=
  let hLocal := model_div_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    (canonical64 left leftFinite).2.1 (canonical64 right rightFinite).2.1 nonzero limit bound
  let hPow := zpow_le_zpow_right₀ (one_le_two (α := ℚ))
    (by change max (limit + 1 - (52 + 1)) (-1074) ≤ limit - 1; omega)
  let hTwo : 2 * (2 : ℚ) ^ (limit - 1) = (2 : ℚ) ^ limit :=
    (q2_succ (limit - 1)).symm.trans (congrArg ((2 : ℚ) ^ ·) (Int.sub_add_cancel limit 1))
  let hFits := binary64_fits_of_local _ _ limit hHi hLocal.1 bound
    (qtr hLocal.2 (qle (mul_le_mul_of_nonneg_left hPow zero_le_two) hTwo))
  let hDec := model_div64_decoded left right leftFinite rightFinite hLocal.1 hFits
  (model_decoded64_finite _).mp (hDec ▸ model_normalized_finite _ _ hLocal.1)
private theorem roundNearestEven_binary64_self (x : Binary64) (hf : x.Finite) :
    roundNearestEven Format.binary64 (numerical64 x : ℝ) = (numerical64 x : ℝ) :=
  roundNearestEven_exact Format.binary64 (decoded64 x) (canonical64 x hf).2.1
private theorem roundNearestEven_binary32_self (x : Binary32) (hf : x.Finite) :
    roundNearestEven Format.binary32 (numerical32 x : ℝ) = (numerical32 x : ℝ) :=
  roundNearestEven_exact Format.binary32 (decoded32 x) (canonical32 x hf).2.1
private theorem roundNearestEven_zpow64 (k : Int) (hk : -1074 ≤ k) :
    roundNearestEven Format.binary64 ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundNearestEven_zpow Format.binary64 k hk
private theorem roundNearestEven_zpow32 (k : Int) (hk : -149 ≤ k) :
    roundNearestEven Format.binary32 ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundNearestEven_zpow Format.binary32 k hk
private theorem binary64_add_nonneg_mono (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hab : (a.add b).Finite) (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b) :
    0 ≤ numerical64 (a.add b) ∧
      numerical64 a ≤ numerical64 (a.add b) ∧
      numerical64 b ≤ numerical64 (a.add b) :=
  let hr := binary64_add_roundNearestEven a b ha hb hab
  let ha0r : (0 : ℝ) ≤ (numerical64 a : ℝ) := Rat.cast_nonneg.mpr ha0
  let hb0r : (0 : ℝ) ≤ (numerical64 b : ℝ) := Rat.cast_nonneg.mpr hb0
  ⟨(Rat.cast_nonneg (K := ℝ)).mp (rle (roundNearestEven_nonneg Format.binary64
      (add_nonneg ha0r hb0r)) hr.symm),
   (Rat.cast_le (K := ℝ)).mp (rel (roundNearestEven_binary64_self a ha).symm
      (rle (roundNearestEven_mono Format.binary64 (le_add_of_nonneg_right hb0r)) hr.symm)),
   (Rat.cast_le (K := ℝ)).mp (rel (roundNearestEven_binary64_self b hb).symm
      (rle (roundNearestEven_mono Format.binary64 (le_add_of_nonneg_left ha0r)) hr.symm))⟩
private theorem binary64_mul_nonneg (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hab : (a.mul b).Finite) (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b) :
    0 ≤ numerical64 (a.mul b) :=
  (Rat.cast_nonneg (K := ℝ)).mp (rle (roundNearestEven_nonneg Format.binary64
    (mul_nonneg (Rat.cast_nonneg.mpr ha0) (Rat.cast_nonneg.mpr hb0)))
    (binary64_mul_roundNearestEven a b ha hb hab).symm)
private theorem binary64_div_nonneg (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hbPos : 0 < numerical64 b) (hab : (a.div b).Finite) (ha0 : 0 ≤ numerical64 a) :
    0 ≤ numerical64 (a.div b) :=
  (Rat.cast_nonneg (K := ℝ)).mp (rle (roundNearestEven_nonneg Format.binary64
    (div_nonneg (Rat.cast_nonneg.mpr ha0) (Rat.cast_pos.mpr hbPos).le))
    (binary64_div_roundNearestEven a b ha hb (ne_of_gt hbPos) hab).symm)
private theorem round64_le_zpow {y : Binary64} {x : ℝ} (k : Int) (hk : -1074 ≤ k)
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x) (hle : x ≤ (2 : ℝ) ^ k) :
    numerical64 y ≤ (2 : ℚ) ^ k :=
  (Rat.cast_le (K := ℝ)).mp (rel hEq (rle (roundNearestEven_mono Format.binary64 hle)
    ((roundNearestEven_zpow64 k hk).trans (cast_zpow2 k).symm)))
private theorem round64_ge_zpow {y : Binary64} {x : ℝ} (k : Int) (hk : -1074 ≤ k)
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x) (hge : (2 : ℝ) ^ k ≤ x) :
    (2 : ℚ) ^ k ≤ numerical64 y :=
  (Rat.cast_le (K := ℝ)).mp (rel ((cast_zpow2 k).trans (roundNearestEven_zpow64 k hk).symm)
    (rle (roundNearestEven_mono Format.binary64 hge) hEq.symm))
private theorem binary64_mul_nonneg_le_zpow (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b) (k : Int)
    (hLo : 0 ≤ k) (hHi : k ≤ 900)
    (hle : numerical64 a * numerical64 b ≤ (2 : ℚ) ^ k) :
    (a.mul b).Finite ∧ 0 ≤ numerical64 (a.mul b) ∧
      numerical64 (a.mul b) ≤ (2 : ℚ) ^ k :=
  let hFin := binary64_mul_finite_of_bound a b ha hb k hLo hHi
    (qel (abs_of_nonneg (mul_nonneg ha0 hb0)) hle)
  ⟨hFin, binary64_mul_nonneg a b ha hb hFin ha0 hb0,
   round64_le_zpow k (by omega) (binary64_mul_roundNearestEven a b ha hb hFin)
     (rel (Rat.cast_mul _ _).symm (cast_le_zpow hle))⟩
private theorem round64_abs_le_zpow {y : Binary64} {x : ℝ} (k : Int) (hk : -1074 ≤ k)
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x) (hle : |x| ≤ (2 : ℝ) ^ k) :
    |numerical64 y| ≤ (2 : ℚ) ^ k :=
  let hEx := roundNearestEven_zpow64 k hk
  let hB := abs_le.mp hle
  abs_le.mpr
    ⟨(Rat.cast_le (K := ℝ)).mp (rel
        ((Rat.cast_neg _).trans ((congrArg Neg.neg ((cast_zpow2 k).trans hEx.symm)).trans
          (roundNearestEven_neg Format.binary64 ((2 : ℝ) ^ k)).symm))
        (rle (roundNearestEven_mono Format.binary64 hB.1) hEq.symm)),
     round64_le_zpow k hk hEq hB.2⟩
private theorem round32_abs_le_zpow {y : Binary32} {x : ℝ} (k : Int) (hk : -149 ≤ k)
    (hEq : (numerical32 y : ℝ) = roundNearestEven Format.binary32 x) (hle : |x| ≤ (2 : ℝ) ^ k) :
    |numerical32 y| ≤ (2 : ℚ) ^ k :=
  let hEx := roundNearestEven_zpow32 k hk
  let hB := abs_le.mp hle
  abs_le.mpr
    ⟨(Rat.cast_le (K := ℝ)).mp (rel
        ((Rat.cast_neg _).trans ((congrArg Neg.neg ((cast_zpow2 k).trans hEx.symm)).trans
          (roundNearestEven_neg Format.binary32 ((2 : ℝ) ^ k)).symm))
        (rle (roundNearestEven_mono Format.binary32 hB.1) hEq.symm)),
     (Rat.cast_le (K := ℝ)).mp (rel hEq
        (rle (roundNearestEven_mono Format.binary32 hB.2) (hEx.trans (cast_zpow2 k).symm)))⟩
private theorem binary64_add_signed_linear_step (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (k M : Nat) (E : Int) (hE : 1 ≤ E) (hM : M ≤ 51) (hTop : (M : Int) + E ≤ 900)
    (hk : k + 1 ≤ 2 ^ M) (hA : |numerical64 a| ≤ (k : ℚ) * (2 : ℚ) ^ E)
    (hB : |numerical64 b| ≤ (2 : ℚ) ^ (E - 1)) :
    (a.add b).Finite ∧ |numerical64 (a.add b)| ≤ ((k + 1 : Nat) : ℚ) * (2 : ℚ) ^ E := by
  have hKLe : ((k + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (M : Int) := by
    have hNat : ((k + 1 : Nat) : ℚ) ≤ ((2 ^ M : Nat) : ℚ) := Nat.cast_le.mpr hk
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at hNat
  have hSumQ : |numerical64 a + numerical64 b| ≤ (2 : ℚ) ^ ((M : Int) + E) := by
    have hBLeE : |numerical64 b| ≤ (2 : ℚ) ^ E :=
      qtr hB (zpow_le_zpow_right₀ q1le2 (Int.sub_le_self E zero_le_one))
    have h1 : |numerical64 a + numerical64 b| ≤ ((k + 1 : Nat) : ℚ) * (2 : ℚ) ^ E := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact qtr (qabs_add _ _) (qadd hA hBLeE)
    exact qtr h1 (qle (qmul_r hKLe (q2_nn E)) (q2_mul M E _ rfl))
  have hFin := binary64_add_finite_of_bound a b ha hb ((M : Int) + E) (by omega) hTop hSumQ
  refine ⟨hFin, ?_⟩
  have hr := binary64_add_roundNearestEven a b ha hb hFin
  have hLoc := roundAt64_local ((numerical64 a : ℝ) + (numerical64 b : ℝ)) ((M : Int) + E)
    (rel ((congrArg _ (rc_add _ _).symm).trans (rc_abs _).symm) (cast_le_zpow hSumQ)) (by omega)
  have hErrLe : (2 : ℝ) ^ ((M : Int) + E - 52) / 2 ≤ (2 : ℝ) ^ (E - 1) :=
    rtr (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ r1le2 (by omega)) r0le2)
      (half_le_self (r2_nn (E - 1)))
  have hAR : |(numerical64 a : ℝ)| ≤ (k : ℝ) * (2 : ℝ) ^ E := by
    have h := rc_le.mpr hA; rwa [rc_abs, rc_mul, rc_nat, cast_zpow2] at h
  have hBR : |(numerical64 b : ℝ)| ≤ (2 : ℝ) ^ (E - 1) := rel (rc_abs _).symm (cast_le_zpow hB)
  have hER : (2 : ℝ) ^ E = 2 * (2 : ℝ) ^ (E - 1) :=
    (congrArg ((2 : ℝ) ^ ·) (Int.sub_add_cancel E 1).symm).trans (r2_succ (E - 1))
  apply rc_le.mp
  rw [rc_abs, hr, rc_mul, rc_nat, cast_zpow2, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hSumR := rtr (rabs_add (numerical64 a : ℝ) (numerical64 b : ℝ)) (radd hAR hBR)
  have hComb := rtr (rel (congrArg _ (sub_add_cancel _ _).symm)
    (rabs_add (roundNearestEven Format.binary64 ((numerical64 a : ℝ) + (numerical64 b : ℝ)) -
      ((numerical64 a : ℝ) + (numerical64 b : ℝ))) ((numerical64 a : ℝ) + (numerical64 b : ℝ))))
    (radd (rtr hLoc hErrLe) hSumR)
  rwa [add_comm ((2 : ℝ) ^ (E - 1)), add_assoc, ← two_mul, ← hER] at hComb
private theorem binary64_add_linear_step (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b)
    (k M : Nat) (E : Int) (hE : 1 ≤ E) (hM : M ≤ 51) (hTop : (M : Int) + E ≤ 900)
    (hk : k + 1 ≤ 2 ^ M) (hA : numerical64 a ≤ (k : ℚ) * (2 : ℚ) ^ E)
    (hB : numerical64 b ≤ (2 : ℚ) ^ (E - 1)) :
    (a.add b).Finite ∧ 0 ≤ numerical64 (a.add b) ∧ numerical64 a ≤ numerical64 (a.add b) ∧
      numerical64 b ≤ numerical64 (a.add b) ∧
      numerical64 (a.add b) ≤ ((k + 1 : Nat) : ℚ) * (2 : ℚ) ^ E :=
  let hS := binary64_add_signed_linear_step a b ha hb k M E hE hM hTop hk
    (qel (abs_of_nonneg ha0) hA) (qel (abs_of_nonneg hb0) hB)
  let hM := binary64_add_nonneg_mono a b ha hb hS.1 ha0 hb0
  ⟨hS.1, hM.1, hM.2.1, hM.2.2, qel (abs_of_nonneg hM.1).symm hS.2⟩
private theorem narrow_zpow_bounds (y : Binary64) (hyFin : y.Finite)
    (lo hi : Int) (hlo : -149 ≤ lo) (hloHi : lo ≤ hi) (hhi : hi ≤ 127)
    (hGe : (2 : ℚ) ^ lo ≤ numerical64 y) (hLe : numerical64 y ≤ (2 : ℚ) ^ hi) :
    (Conversion.narrow y).Finite ∧ (2 : ℚ) ^ lo ≤ numerical32 (Conversion.narrow y) ∧
      numerical32 (Conversion.narrow y) ≤ (2 : ℚ) ^ hi :=
  let hyPos : (0 : ℚ) < numerical64 y := lt_of_lt_of_le (q2_pos lo) hGe
  let hNarrowFin : (Conversion.narrow y).Finite := narrow_finite_of_abs_lt y hyFin
    (lt_of_le_of_lt (rel (abs_of_pos (Rat.cast_pos.mpr hyPos)) (cast_le_zpow hLe))
      (zpow_le_binary32_thresh hi hhi))
  let hEq := narrow_roundNearestEven y hyFin hNarrowFin
  ⟨hNarrowFin,
   (Rat.cast_le (K := ℝ)).mp (rel ((cast_zpow2 lo).trans (roundNearestEven_zpow32 lo hlo).symm)
     (rle (roundNearestEven_mono Format.binary32 (cast_zpow_le hGe)) hEq.symm)),
   (Rat.cast_le (K := ℝ)).mp (rel hEq
     (rle (roundNearestEven_mono Format.binary32 (cast_le_zpow hLe))
       ((roundNearestEven_zpow32 hi (Int.le_trans hlo hloHi)).trans (cast_zpow2 hi).symm)))⟩
private theorem sqrt_zpow_bounds (v : Binary32) (hvFin : v.Finite)
    (a b a2 b2 : Int) (ha : -70 ≤ a) (hab : a ≤ b) (ha2 : a2 = 2 * a := by rfl)
    (hb2 : b2 = 2 * b := by rfl)
    (hGe : (2 : ℚ) ^ a2 ≤ numerical32 v) (hLe : numerical32 v ≤ (2 : ℚ) ^ b2) :
    (Portable.sqrt v).Finite ∧ (2 : ℚ) ^ a ≤ numerical32 (Portable.sqrt v) ∧
      numerical32 (Portable.sqrt v) ≤ (2 : ℚ) ^ b := by
  have hSqrt := sqrt_exact_rounded v hvFin (qtr (q2_nn a2) hGe)
  have hPow : ∀ c c2 : Int, c2 = 2 * c → ((2 : ℝ) ^ c) ^ 2 = (2 : ℝ) ^ c2 := fun c c2 hc => by
    rw [sq, ← zpow_add₀ (two_ne_zero (α := ℝ)), hc, two_mul]
  refine ⟨hSqrt.1, ?_, ?_⟩
  · have hLeR : (2 : ℝ) ^ a ≤ Real.sqrt (numerical32 v : ℝ) :=
      rel ((Real.sqrt_sq (r2_nn a)).symm.trans (congrArg Real.sqrt (hPow a a2 ha2)))
        (Real.sqrt_le_sqrt (cast_zpow_le hGe))
    exact (Rat.cast_le (K := ℝ)).mp
      (rel ((cast_zpow2 a).trans (roundNearestEven_zpow32 a (by omega)).symm)
        (rle (roundNearestEven_mono Format.binary32 hLeR) hSqrt.2.symm))
  · have hLeR : Real.sqrt (numerical32 v : ℝ) ≤ (2 : ℝ) ^ b :=
      rle (Real.sqrt_le_sqrt (cast_le_zpow hLe))
        ((congrArg Real.sqrt (hPow b b2 hb2).symm).trans (Real.sqrt_sq (r2_nn b)))
    exact (Rat.cast_le (K := ℝ)).mp
      (rel hSqrt.2 (rle (roundNearestEven_mono Format.binary32 hLeR)
        ((roundNearestEven_zpow32 b (by omega)).trans (cast_zpow2 b).symm)))
private theorem roundNearestEven32_le_two_mul (x : ℝ) (hx : 0 ≤ x) :
    roundNearestEven Format.binary32 x ≤ 2 * x := by
  by_cases hBig : (2 : ℝ) ^ (-126 : Int) ≤ x
  · have hRel := rabs_le_iff.mp (rle (roundAt32_relative x)
      (congrArg (fun t => t / 16777216 + 1 / 2 ^ 150) (rabs_of_nn hx)))
    have hSmall : (1 : ℝ) / 2 ^ 150 ≤ x / 2 :=
      rel ct_r_consts.1 (rtr ct_r_consts.2.1 (div_le_div_of_nonneg_right hBig r0le2))
    have hSmall2 : x / 16777216 ≤ x / 2 :=
      div_le_div_of_nonneg_left hx r0lt2 ct_r_consts.2.2.1
    exact rle (sub_le_iff_le_add.mp (rtr hRel.2 (rle (radd hSmall2 hSmall) (add_halves x))))
      (two_mul x).symm
  · by_cases hTiny : x ≤ (2 : ℝ) ^ (-150 : Int)
    · have hHalfZero : roundNearestEven Format.binary32 ((2 : ℝ) ^ (-150 : Int)) = 0 := by
        have hCexp : cexp Format.binary32 ((2 : ℝ) ^ (-150 : Int)) = -149 := by
          unfold cexp; rw [ite_eq_right (ne_of_gt (r2_pos (-150))), binade_zpow]; rfl
        unfold roundNearestEven; rw [hCexp]
        have hMul : (2 : ℝ) ^ (-150 : Int) * (2 : ℝ) ^ (-(-149 : Int)) = 1 / 2 :=
          (zpow_add₀ r2ne0 (-150) (-(-149 : Int))).symm.trans
            (ct_r_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
        have hFl : ⌊(1 / 2 : ℝ)⌋ = 0 :=
          Int.floor_eq_iff.mpr ⟨ct_r_consts.2.2.2.1, ct_r_consts.2.2.2.2.1⟩
        have hTie : nearestEvenInt (1 / 2 : ℝ) = 0 := by
          unfold nearestEvenInt
          rw [hFl, ct_r_consts.2.2.2.2.2.1, ite_eq_right (lt_irrefl _),
            ite_eq_right (lt_irrefl _)]; rfl
        rw [hMul, hTie, Int.cast_zero, zero_mul]
      exact rtr (rle (roundNearestEven_mono Format.binary32 hTiny) hHalfZero) (rmul_nn r0le2 hx)
    · have hGt : (2 : ℝ) ^ (-150 : Int) < x := lt_of_not_ge hTiny
      have hxPos : 0 < x := lt_trans (r2_pos (-150)) hGt
      have hBinLt : binade x < -126 :=
        (zpow_lt_zpow_iff_right₀ one_lt_two).mp
          (lt_of_le_of_lt (rle (binade_spec x (ne_of_gt hxPos)).1 (rabs_of_pos hxPos))
            (lt_of_not_ge hBig))
      have hCexp : cexp Format.binary32 x = -149 := by
        unfold cexp; rw [ite_eq_right (ne_of_gt hxPos)]
        exact max_eq_right (by change binade x + 1 - (23 + 1) ≤ -149; omega)
      have hUlp : ulp Format.binary32 x / 2 = (2 : ℝ) ^ (-150 : Int) := by
        rw [ulp, hCexp, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ r2ne0]; rfl
      have hErr := (rabs_le_iff.mp (rle (roundNearestEven_half_ulp Format.binary32 x) hUlp)).2
      exact rle (sub_le_iff_le_add.mp (rtr hErr (le_of_lt hGt))) (two_mul x).symm
private theorem dim64_finite_val (d : Nat) (hdBound : d ≤ maxDim) :
    (Binary64.ofUInt64 d.toUInt64).Finite ∧
      numerical64 (Binary64.ofUInt64 d.toUInt64) = (d : ℚ) := by
  have hdLt64 : d < 2 ^ 64 := by unfold maxDim at hdBound; omega
  have hdEq : d.toUInt64.toNat = d := Nat.mod_eq_of_lt hdLt64
  have hdLt53 : d.toUInt64.toNat < 2 ^ 53 := by rw [hdEq]; unfold maxDim at hdBound; omega
  have hFin : (Binary64.ofUInt64 d.toUInt64).Finite := by
    unfold Binary64.Finite Binary64.magnitude; rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound d.toUInt64 hdLt53)
  exact ⟨hFin, (numerical64_ofUInt64 d.toUInt64 hdLt53).trans (congrArg Nat.cast hdEq)⟩
private theorem widen_sq_props (xi : Binary32) (hf : xi.Finite) :
    let sq := (Conversion.widen xi).mul (Conversion.widen xi)
    sq.Finite ∧ 0 ≤ numerical64 sq ∧ numerical64 sq ≤ (2 : ℚ) ^ (256 : Int) :=
  let hWFin := Conversion.widen_finite xi hf
  let hWVal := numerical_widen_exact xi hf
  let hXAbs := (binary32_abs_lt_pow128 xi hf).le
  let hSqExact : |numerical64 (Conversion.widen xi) * numerical64 (Conversion.widen xi)| ≤
      (2 : ℚ) ^ (256 : Int) :=
    qel ((abs_mul _ _).trans (congrArg (fun q => |q| * |q|) hWVal))
      (qle (mul_le_mul hXAbs hXAbs (abs_nonneg _) (q2_nn 128)) (q2_mul 128 128 256))
  let hSqFin := binary64_mul_finite_of_bound _ _ hWFin hWFin 256 ile ile hSqExact
  let hSqEq := binary64_mul_roundNearestEven _ _ hWFin hWFin hSqFin
  ⟨hSqFin,
   (Rat.cast_nonneg (K := ℝ)).mp
     (rle (roundNearestEven_nonneg Format.binary64 (mul_self_nonneg _)) hSqEq.symm),
   round64_le_zpow 256 ile hSqEq
     (rel (Rat.cast_mul _ _).symm (cast_le_zpow (abs_le.mp hSqExact).2))⟩
private theorem rmsSumSq64_fold_aux {d : Nat} (x : Vector Binary32 d)
    (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) :
    ∀ (indices : List (Fin d)) (acc : Binary64),
      acc.Finite → 0 ≤ numerical64 acc → indices.length ≤ maxDim →
      numerical64 acc ≤ ((maxDim - indices.length : Nat) : ℚ) * (2 : ℚ) ^ (257 : Int) →
      let res := indices.foldl (fun a i => rmsSumSq64Step a (x[i]'i.isLt)) acc
      res.Finite ∧ 0 ≤ numerical64 res ∧ numerical64 acc ≤ numerical64 res ∧
        numerical64 res ≤ (maxDim : ℚ) * (2 : ℚ) ^ (257 : Int) ∧
        ∀ i ∈ indices,
          numerical64 ((Conversion.widen (x[i]'i.isLt)).mul (Conversion.widen (x[i]'i.isLt))) ≤
            numerical64 res
  | [], acc, hF, h0, _, hHi =>
    ⟨hF, h0, le_rfl, qle hHi (congrArg (fun n : Nat => (n : ℚ) * (2 : ℚ) ^ (257 : Int))
      (Nat.sub_zero maxDim)), fun _ hM => False.elim (List.not_mem_nil hM)⟩
  | idx :: rest, acc, hAccFin, hAcc0, hLen, hAccHi =>
    let hSq := widen_sq_props (x[idx]'idx.isLt) (hFin idx)
    let hStep := binary64_add_linear_step acc _ hAccFin hSq.1 hAcc0 hSq.2.1
      (maxDim - (rest.length + 1)) 13 257 ile (Nat.le_of_ble_eq_true rfl) ile
      (by simp only [List.length_cons] at hLen; unfold maxDim at hLen ⊢; omega)
      hAccHi hSq.2.2
    let hRest := rmsSumSq64_fold_aux x hFin rest (rmsSumSq64Step acc (x[idx]'idx.isLt))
      hStep.1 hStep.2.1 (Nat.le_of_succ_le hLen)
      (qle hStep.2.2.2.2 (congrArg (fun n : Nat => (n : ℚ) * (2 : ℚ) ^ (257 : Int))
        (by simp only [List.length_cons] at hLen; omega)))
    ⟨hRest.1, hRest.2.1, qtr hStep.2.2.1 hRest.2.2.1, hRest.2.2.2.1, fun j hj =>
      (List.mem_cons.mp hj).elim (fun h => by subst h; exact qtr hStep.2.2.2.1 hRest.2.2.1)
        (hRest.2.2.2.2 j)⟩

theorem rmsSumSq64_finite_nonneg_and_dom {d : Nat} (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) :
    (rmsSumSq64 x).Finite ∧
      0 ≤ numerical64 (rmsSumSq64 x) ∧
      numerical64 (rmsSumSq64 x) ≤ (maxDim : ℚ) * (2 : ℚ) ^ (257 : Int) ∧
      ∀ i : Fin d,
        numerical64 ((Conversion.widen (x[i]'i.isLt)).mul (Conversion.widen (x[i]'i.isLt))) ≤
          numerical64 (rmsSumSq64 x) :=
  let hAux := rmsSumSq64_fold_aux x hFin (List.finRange d) zero64 zero64_finite
    (le_of_eq zero64_numerical.symm) (le_of_eq_of_le (List.length_finRange (n := d)) hdBound)
    (qel zero64_numerical (mul_nonneg (Nat.cast_nonneg _) (q2_nn 257)))
  ⟨hAux.1, hAux.2.1, hAux.2.2.2.1, fun i => hAux.2.2.2.2 i (List.mem_finRange i)⟩

private theorem rmsMeanSq64_props {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) :
    let meanSq := (rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)
    meanSq.Finite ∧ 0 ≤ numerical64 meanSq ∧
      numerical64 meanSq ≤ (2 : ℚ) ^ (270 : Int) :=
  let hSum := rmsSumSq64_finite_nonneg_and_dom hdBound x hFin
  let hDim := dim64_finite_val d hdBound
  let hdGe1 : (1 : ℚ) ≤ (d : ℚ) := Nat.one_le_cast.mpr hdPos
  let hdPosQ : (0 : ℚ) < numerical64 (Binary64.ofUInt64 d.toUInt64) :=
    lt_of_lt_of_eq (lt_of_lt_of_le zero_lt_one hdGe1) hDim.2.symm
  let hMax : (maxDim : ℚ) * (2 : ℚ) ^ (257 : Int) = (2 : ℚ) ^ (270 : Int) :=
    (congrArg (· * (2 : ℚ) ^ (257 : Int)) ct_q_consts.1).trans (q2_mul 13 257 270)
  let hDivBound : |numerical64 (rmsSumSq64 x) / numerical64 (Binary64.ofUInt64 d.toUInt64)| ≤
      (2 : ℚ) ^ (270 : Int) :=
    qel ((abs_of_nonneg (div_nonneg hSum.2.1 hdPosQ.le)).trans
      (congrArg (numerical64 (rmsSumSq64 x) / ·) hDim.2))
      (qtr (div_le_self hSum.2.1 hdGe1) (qle hSum.2.2.1 hMax))
  let hMeanFin := binary64_div_finite_of_bound _ _ hSum.1 hDim.1 (ne_of_gt hdPosQ) 270
    ile ile hDivBound
  ⟨hMeanFin, binary64_div_nonneg _ _ hSum.1 hDim.1 hdPosQ hMeanFin hSum.2.1,
   round64_le_zpow 270 ile (binary64_div_roundNearestEven _ _ hSum.1 hDim.1 (ne_of_gt hdPosQ)
     hMeanFin) (rel (Rat.cast_div _ _).symm (cast_le_zpow (abs_le.mp hDivBound).2))⟩

theorem rmsMeanSqPlusEps64_finite_and_pos {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) (eps : RmsEps32) :
    let rad := rmsMeanSqPlusEps64 x hdPos eps
    rad.Finite ∧ numerical32 eps.value ≤ numerical64 rad ∧
      (2 : ℚ) ^ (-34 : Int) ≤ numerical64 rad ∧
      0 < numerical64 rad ∧ numerical64 rad ≤ (2 : ℚ) ^ (272 : Int) ∧
      numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) ≤ numerical64 rad :=
  let hMean := rmsMeanSq64_props hdPos hdBound x hFin
  let meanSq := (rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)
  let hEpsFin := eps.legal.1
  let hEpsLo : (2 : ℚ) ^ (-34 : Int) ≤ numerical32 eps.value :=
    qel rmsEpsLower_val.symm
      ((numerical32_order rmsEpsRange.lower eps.value rmsEpsRange.lowerFinite hEpsFin).mpr
        eps.legal.2.1)
  let hEpsHi : numerical32 eps.value ≤ 1 :=
    qle ((numerical32_order eps.value rmsEpsRange.upper hEpsFin rmsEpsRange.upperFinite).mpr
      eps.legal.2.2) one32_finite_val.2
  let hEpsPos : (0 : ℚ) < numerical32 eps.value := lt_of_lt_of_le (q2_pos (-34)) hEpsLo
  let hEpsWFin := Conversion.widen_finite eps.value hEpsFin
  let hEpsWVal := numerical_widen_exact eps.value hEpsFin
  let hAddBound : |numerical64 meanSq + numerical64 (Conversion.widen eps.value)| ≤
      (2 : ℚ) ^ (271 : Int) :=
    qel ((congrArg (fun q => |numerical64 meanSq + q|) hEpsWVal).trans
      (abs_of_nonneg (add_nonneg hMean.2.1 hEpsPos.le)))
      (qle (qadd hMean.2.2 (qtr hEpsHi one_le_q2)) ((two_mul _).symm.trans (q2_succ 270).symm))
  let hRadFin := binary64_add_finite_of_bound meanSq _ hMean.1 hEpsWFin 271 ile ile hAddBound
  let hRadMono := binary64_add_nonneg_mono meanSq _ hMean.1 hEpsWFin hRadFin hMean.2.1
    (qle hEpsPos.le hEpsWVal.symm)
  let hRadHi : numerical64 (meanSq.add (Conversion.widen eps.value)) ≤ (2 : ℚ) ^ (272 : Int) :=
    round64_le_zpow 272 ile (binary64_add_roundNearestEven meanSq _ hMean.1 hEpsWFin hRadFin)
      (rel (Rat.cast_add _ _).symm (rtr (cast_le_zpow (abs_le.mp hAddBound).2) r2_le))
  let hEpsLe : numerical32 eps.value ≤ numerical64 (meanSq.add (Conversion.widen eps.value)) :=
    qel hEpsWVal.symm hRadMono.2.2
  ⟨hRadFin, hEpsLe, qtr hEpsLo hEpsLe, lt_of_lt_of_le (q2_pos (-34)) (qtr hEpsLo hEpsLe),
   hRadHi, hRadMono.2.1⟩
private theorem rad_less_thresh_lt (rad : Binary64) (hFin : rad.Finite)
    (hT : rad.less rmsScaleThreshold64 = true) : numerical64 rad < (2 : ℚ) ^ (120 : Int) :=
  lt_of_lt_of_eq (of_decide_eq_true
    ((numerical64_less rad rmsScaleThreshold64 hFin rmsScaleThreshold64_finite_val.1).symm.trans
      hT)) rmsScaleThreshold64_finite_val.2
private theorem rad_less_thresh_ge (rad : Binary64) (hFin : rad.Finite)
    (hF : rad.less rmsScaleThreshold64 = false) : (2 : ℚ) ^ (120 : Int) ≤ numerical64 rad :=
  qel rmsScaleThreshold64_finite_val.2.symm (le_of_not_gt (of_decide_eq_false
    ((numerical64_less rad rmsScaleThreshold64 hFin rmsScaleThreshold64_finite_val.1).symm.trans
      hF)))
private theorem rmsDenomOfRad64_large_bounds (rad : Binary64) (hRadFin : rad.Finite)
    (hGe120 : (2 : ℚ) ^ (120 : Int) ≤ numerical64 rad)
    (hHi : numerical64 rad ≤ (2 : ℚ) ^ (272 : Int))
    (hNotSmall : rad.less rmsScaleThreshold64 = false) :
    (rmsDenomOfRad64 rad).Finite ∧
      (2 : ℚ) ^ (60 : Int) ≤ numerical64 (rmsDenomOfRad64 rad) ∧
      numerical64 (rmsDenomOfRad64 rad) ≤ (2 : ℚ) ^ (136 : Int) := by
  have hDownNN : 0 ≤ numerical64 rmsDownScale64 :=
    qle (q2_nn (-160)) rmsDownScale64_finite_val.2.symm
  have hScaleLo : (2 : ℚ) ^ (-40 : Int) ≤ numerical64 rad * numerical64 rmsDownScale64 :=
    qle (qel (q2_mul 120 (-160) (-40)).symm (mul_le_mul_of_nonneg_right hGe120 (q2_nn (-160))))
      (congrArg (numerical64 rad * ·) rmsDownScale64_finite_val.2.symm)
  have hScaleHi : numerical64 rad * numerical64 rmsDownScale64 ≤ (2 : ℚ) ^ (112 : Int) :=
    qel (congrArg (numerical64 rad * ·) rmsDownScale64_finite_val.2)
      (qle (mul_le_mul_of_nonneg_right hHi (q2_nn (-160))) (q2_mul 272 (-160) 112))
  have hScaled := binary64_mul_nonneg_le_zpow rad rmsDownScale64 hRadFin
    rmsDownScale64_finite_val.1 (qtr (q2_nn 120) hGe120) hDownNN 112 ile ile hScaleHi
  have hN := narrow_zpow_bounds (rad.mul rmsDownScale64) hScaled.1 (-40) 112 ile ile ile
    (round64_ge_zpow (-40) ile
      (binary64_mul_roundNearestEven rad rmsDownScale64 hRadFin rmsDownScale64_finite_val.1
        hScaled.1)
      (rle (cast_zpow_le hScaleLo) (Rat.cast_mul _ _))) hScaled.2.2
  have hS := sqrt_zpow_bounds (Conversion.narrow (rad.mul rmsDownScale64)) hN.1 (-20) 56 (-40) 112
    ile ile rfl rfl hN.2.1 hN.2.2
  let s32 := Portable.sqrt (Conversion.narrow (rad.mul rmsDownScale64))
  have hWFin := Conversion.widen_finite s32 hS.1; have hWVal := numerical_widen_exact s32 hS.1
  have hUpLo : (2 : ℚ) ^ (60 : Int) ≤ numerical64 (Conversion.widen s32) *
      numerical64 rmsUpScale64 :=
    qle (qel (q2_mul (-20) 80 60).symm (mul_le_mul_of_nonneg_right hS.2.1 (q2_nn 80)))
      (congrArg₂ (· * ·) hWVal.symm rmsUpScale64_finite_val.2.symm)
  have hUpHi : numerical64 (Conversion.widen s32) * numerical64 rmsUpScale64 ≤
      (2 : ℚ) ^ (136 : Int) :=
    qel (congrArg₂ (· * ·) hWVal rmsUpScale64_finite_val.2)
      (qle (mul_le_mul_of_nonneg_right hS.2.2 (q2_nn 80)) (q2_mul 56 80 136))
  have hUp := binary64_mul_nonneg_le_zpow _ _ hWFin rmsUpScale64_finite_val.1
    (qle (qtr (q2_nn (-20)) hS.2.1) hWVal.symm) (qle (q2_nn 80) rmsUpScale64_finite_val.2.symm)
    136 ile ile hUpHi
  unfold rmsDenomOfRad64; rw [hNotSmall]; dsimp only
  exact ⟨hUp.1, round64_ge_zpow 60 ile
    (binary64_mul_roundNearestEven _ _ hWFin rmsUpScale64_finite_val.1 hUp.1)
    (rle (cast_zpow_le hUpLo) (Rat.cast_mul _ _)), hUp.2.2⟩

theorem rmsDenom64_finite_and_pos {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) (eps : RmsEps32) :
    let denom := rmsDenom64 x hdPos eps
    denom.Finite ∧ (2 : ℚ) ^ (-17 : Int) ≤ numerical64 denom ∧
      0 < numerical64 denom ∧ numerical64 denom ≤ (2 : ℚ) ^ (137 : Int) := by
  have hRad := rmsMeanSqPlusEps64_finite_and_pos hdPos hdBound x hFin eps
  let rad := rmsMeanSqPlusEps64 x hdPos eps
  change (rmsDenomOfRad64 rad).Finite ∧
    (2 : ℚ) ^ (-17 : Int) ≤ numerical64 (rmsDenomOfRad64 rad) ∧
    0 < numerical64 (rmsDenomOfRad64 rad) ∧
    numerical64 (rmsDenomOfRad64 rad) ≤ (2 : ℚ) ^ (137 : Int)
  by_cases hSmall : rad.less rmsScaleThreshold64 = true
  · have hN := narrow_zpow_bounds rad hRad.1 (-34) 120 ile ile ile
      hRad.2.2.1 (le_of_lt (rad_less_thresh_lt rad hRad.1 hSmall))
    have hS := sqrt_zpow_bounds (Conversion.narrow rad) hN.1 (-17) 60 (-34) 120
      ile ile rfl rfl hN.2.1 hN.2.2
    unfold rmsDenomOfRad64; rw [hSmall]; dsimp only
    have hW := numerical_widen_exact _ hS.1
    exact ⟨Conversion.widen_finite _ hS.1, qle hS.2.1 hW.symm,
      lt_of_lt_of_le (q2_pos (-17)) (qle hS.2.1 hW.symm),
      qel hW (qtr hS.2.2 q2_le)⟩
  · have hL := rmsDenomOfRad64_large_bounds rad hRad.1
      (rad_less_thresh_ge rad hRad.1 (Bool.eq_false_iff.mpr hSmall))
      hRad.2.2.2.2.1 (Bool.eq_false_iff.mpr hSmall)
    exact ⟨hL.1, qtr q2_le hL.2.1, lt_of_lt_of_le (q2_pos 60) hL.2.1, qtr hL.2.2 q2_le⟩

private theorem rmsNorm_output_finite_bound {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) (eps : RmsEps32)
    (i : Fin d) :
    ((rmsNorm x hdPos eps)[i]'i.isLt).Finite ∧
      |numerical32 ((rmsNorm x hdPos eps)[i]'i.isLt)| ≤ (2 : ℚ) ^ (90 : Int) := by
  have hDenom := rmsDenom64_finite_and_pos hdPos hdBound x hFin eps
  have hRad := rmsMeanSqPlusEps64_finite_and_pos hdPos hdBound x hFin eps
  have hMean := rmsMeanSq64_props hdPos hdBound x hFin
  have hSum := rmsSumSq64_finite_nonneg_and_dom hdBound x hFin
  let denom := rmsDenom64 x hdPos eps; let rad := rmsMeanSqPlusEps64 x hdPos eps
  let xi := x[i]'i.isLt
  have hWFin := Conversion.widen_finite xi (hFin i)
  have hWVal := numerical_widen_exact xi (hFin i)
  have hXAbs := binary32_abs_lt_pow128 xi (hFin i)
  have hRatioBound : |numerical64 (Conversion.widen xi) / numerical64 denom| ≤
      (2 : ℚ) ^ (90 : Int) := by
    rw [hWVal, abs_div, abs_of_pos hDenom.2.2.1, div_le_iff₀ hDenom.2.2.1]
    by_cases hSmall : rad.less rmsScaleThreshold64 = true
    · have hLt120 := rad_less_thresh_lt rad hRad.1 hSmall
      have hXLt70 : |numerical32 xi| < (2 : ℚ) ^ (70 : Int) := by
        by_contra hGe
        have hGe70 : (2 : ℚ) ^ (70 : Int) ≤ |numerical32 xi| := le_of_not_gt hGe
        have hSq := widen_sq_props xi (hFin i)
        have hSqGe140 : (2 : ℚ) ^ (140 : Int) ≤
            numerical64 ((Conversion.widen xi).mul (Conversion.widen xi)) :=
          round64_ge_zpow 140 ile (binary64_mul_roundNearestEven _ _ hWFin hWFin hSq.1)
            (rle (cast_zpow_le (qle (qel (q2_mul 70 70 140).symm
              (mul_le_mul hGe70 hGe70 (q2_nn 70) (abs_nonneg _)))
              (((abs_mul _ _).symm.trans (abs_of_nonneg (mul_self_nonneg _))).trans
                (congrArg (fun q => q * q) hWVal.symm)))) (Rat.cast_mul _ _))
        have hDim := dim64_finite_val d hdBound
        have hdPosQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hdPos
        have hDivGe127 : (2 : ℚ) ^ (127 : Int) ≤
            numerical64 (rmsSumSq64 x) / numerical64 (Binary64.ofUInt64 d.toUInt64) :=
          qle ((le_div_iff₀ hdPosQ).mpr (qtr (mul_le_mul_of_nonneg_left
            (cast_le_pow13_rat hdBound) (q2_nn 127))
            (qel (q2_mul 127 13 140) (qtr hSqGe140 (hSum.2.2.2 i)))))
            (congrArg (numerical64 (rmsSumSq64 x) / ·) hDim.2.symm)
        have hMeanGe127 := round64_ge_zpow 127 ile
          (binary64_div_roundNearestEven _ _ hSum.1 hDim.1
            (ne_of_gt (lt_of_lt_of_eq hdPosQ hDim.2.symm)) hMean.1)
          (rle (cast_zpow_le hDivGe127) (Rat.cast_div _ _))
        exact not_lt_of_ge (qtr hMeanGe127 hRad.2.2.2.2.2)
          (lt_trans hLt120 ((zpow_lt_zpow_iff_right₀ one_lt_two).mpr (of_decide_eq_true rfl)))
      exact qtr hXLt70.le (qtr (qle q2_le (q2_mul 90 (-17) 73).symm)
        (mul_le_mul_of_nonneg_left hDenom.2.1 (q2_nn 90)))
    · have hNotSmall := Bool.eq_false_iff.mpr hSmall
      have hL := rmsDenomOfRad64_large_bounds rad hRad.1
        (rad_less_thresh_ge rad hRad.1 hNotSmall) hRad.2.2.2.2.1 hNotSmall
      exact qtr hXAbs.le (qtr (qle q2_le (q2_mul 90 60 150).symm)
        (mul_le_mul_of_nonneg_left hL.2.1 (q2_nn 90)))
  have hDivFin := binary64_div_finite_of_bound _ _ hWFin hDenom.1 (ne_of_gt hDenom.2.2.1) 90
    ile ile hRatioBound
  have hDivAbsQ := round64_abs_le_zpow 90 ile
    (binary64_div_roundNearestEven _ _ hWFin hDenom.1 (ne_of_gt hDenom.2.2.1) hDivFin)
    (rel ((congrArg _ (Rat.cast_div (α := ℝ) _ _).symm).trans (Rat.cast_abs _).symm)
      (cast_le_zpow hRatioBound))
  have hDivAbs : |(numerical64 ((Conversion.widen xi).div denom) : ℝ)| ≤ (2 : ℝ) ^ (90 : Int) :=
    rel (Rat.cast_abs _).symm (cast_le_zpow hDivAbsQ)
  have hNarrowFin := narrow_finite_of_abs_lt _ hDivFin
    (lt_of_le_of_lt hDivAbs (zpow_le_binary32_thresh 90 ile))
  have hNarrowAbs := round32_abs_le_zpow 90 ile
    (narrow_roundNearestEven _ hDivFin hNarrowFin) hDivAbs
  dsimp only [rmsNorm]; rw [Fin.getElem_fin, Vector.getElem_ofFn]; exact ⟨hNarrowFin, hNarrowAbs⟩

theorem rmsNorm_output_finite {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite)
    (eps : RmsEps32) (i : Fin d) :
    ((rmsNorm x hdPos eps)[i]'i.isLt).Finite :=
  (rmsNorm_output_finite_bound hdPos hdBound x hFin eps i).1

noncomputable def rmsDenomReal {d : Nat} (x : Fin d → ℝ) (_ : 0 < d) (eps : ℝ) : ℝ :=
  Real.sqrt ((((List.finRange d).map (fun i => (x i) ^ 2)).sum) / (d : ℝ) + eps)
noncomputable def rmsNormReal {d : Nat} (x : Fin d → ℝ) (hd : 0 < d) (eps : ℝ) (i : Fin d) :
    ℝ := x i / rmsDenomReal x hd eps
private theorem list_sum_nonneg_and_mem {α : Type} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∀ l : List α, 0 ≤ (l.map f).sum ∧ ∀ a ∈ l, f a ≤ (l.map f).sum
  | [] => ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | a :: rest =>
    let ih := list_sum_nonneg_and_mem f hf rest
    ⟨add_nonneg (hf a) ih.1, fun b hb => (List.mem_cons.mp hb).elim
      (fun h => h ▸ le_add_of_nonneg_right ih.1)
      (fun h => le_add_of_nonneg_of_le (hf a) (ih.2 b h))⟩

theorem rmsNormReal_denom_pos {d : Nat} (x : Fin d → ℝ) (hd : 0 < d) (eps : ℝ)
    (heps : 0 < eps) : 0 < rmsDenomReal x hd eps :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (div_nonneg
    (list_sum_nonneg_and_mem (fun i => (x i) ^ 2) (fun i => sq_nonneg (x i)) (List.finRange d)).1
    (Nat.cast_pos.mpr hd).le) heps)

theorem rmsNormReal_abs_le_sqrt_d {d : Nat} (x : Fin d → ℝ) (hd : 0 < d) (eps : ℝ)
    (heps : 0 < eps) (i : Fin d) : |rmsNormReal x hd eps i| ≤ Real.sqrt (d : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDenPos := rmsNormReal_denom_pos x hd eps heps
  have hList := list_sum_nonneg_and_mem (fun j => (x j) ^ 2) (fun j => sq_nonneg (x j))
    (List.finRange d)
  have hDenSq : (x i) ^ 2 / (d : ℝ) ≤ (rmsDenomReal x hd eps) ^ 2 := by
    unfold rmsDenomReal
    rw [Real.sq_sqrt (add_nonneg (div_nonneg hList.1 hdPos.le) heps.le)]
    exact le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (hList.2 i (List.mem_finRange i)) hdPos.le) heps.le
  have hSq : |x i| ^ 2 ≤ (Real.sqrt (d : ℝ) * rmsDenomReal x hd eps) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hdPos.le, mul_comm (d : ℝ)]
    exact (div_le_iff₀ hdPos).mp hDenSq
  unfold rmsNormReal; rw [abs_div, abs_of_pos hDenPos, div_le_iff₀ hDenPos]
  exact (sq_le_sq₀ (abs_nonneg (x i)) (mul_nonneg (Real.sqrt_nonneg _) hDenPos.le)).mp hSq

noncomputable def obgdEffectiveStepReal (alpha kappa delta traceL1 : ℝ) : ℝ :=
  alpha / max 1 (kappa * |delta| * (traceL1 + 1))

theorem obgdEffectiveStepReal_bounds (alpha kappa delta traceL1 : ℝ) (hAlpha : 0 ≤ alpha) :
    0 ≤ obgdEffectiveStepReal alpha kappa delta traceL1 ∧
      obgdEffectiveStepReal alpha kappa delta traceL1 ≤ alpha :=
  let h1 : 1 ≤ max 1 (kappa * |delta| * (traceL1 + 1)) := le_max_left _ _
  ⟨div_nonneg hAlpha (rtr zero_le_one h1), div_le_self hAlpha h1⟩

theorem obgdEffectiveStepReal_overshoot_plus_one (alpha kappa delta traceL1 : ℝ)
    (hAlpha : 0 ≤ alpha) :
    obgdEffectiveStepReal alpha kappa delta traceL1 * (kappa * |delta| * (traceL1 + 1)) ≤
      alpha := by
  unfold obgdEffectiveStepReal
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))]
  exact mul_le_mul_of_nonneg_left (le_max_right 1 _) hAlpha

theorem obgdEffectiveStepReal_overshoot (alpha kappa delta traceL1 : ℝ)
    (hAlpha : 0 ≤ alpha) (hKappa : 0 ≤ kappa) :
    obgdEffectiveStepReal alpha kappa delta traceL1 * (kappa * |delta| * traceL1) ≤ alpha :=
  rtr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hKappa (abs_nonneg delta)))
    (obgdEffectiveStepReal_bounds alpha kappa delta traceL1 hAlpha).1)
    (obgdEffectiveStepReal_overshoot_plus_one alpha kappa delta traceL1 hAlpha)

theorem obgdEffectiveStepReal_l1_update_bound (alpha kappa delta traceL1 : ℝ)
    (hAlpha : 0 ≤ alpha) (hKappaPos : 0 < kappa) :
    obgdEffectiveStepReal alpha kappa delta traceL1 * |delta| * traceL1 ≤ alpha / kappa := by
  rw [le_div_iff₀ hKappaPos, mul_assoc (obgdEffectiveStepReal alpha kappa delta traceL1),
    mul_assoc (obgdEffectiveStepReal alpha kappa delta traceL1),
    mul_comm (|delta| * traceL1) kappa, ← mul_assoc kappa]
  exact obgdEffectiveStepReal_overshoot alpha kappa delta traceL1 hAlpha hKappaPos.le

private theorem weight32_abs_le_pow16 (w : Weight32) :
    |numerical32 w.value| ≤ (2 : ℚ) ^ (16 : Int) :=
  abs_le.mpr
    ⟨qel weightLower_val.symm ((numerical32_order weightDomain.range.lower w.value
        weightDomain.range.lowerFinite w.legal.1).mpr w.legal.2.1),
     qle ((numerical32_order w.value weightDomain.range.upper w.legal.1
        weightDomain.range.upperFinite).mpr w.legal.2.2) weightUpper_val⟩
private theorem vectorL1_fold_aux {n : Nat} (values : Vector Weight32 n) :
    ∀ (indices : List (Fin n)) (acc : Binary64) (budget : Nat),
      acc.Finite → 0 ≤ numerical64 acc →
      numerical64 acc ≤ (budget : ℚ) * (2 : ℚ) ^ (17 : Int) →
      budget + indices.length ≤ 2 ^ 30 →
      let res := indices.foldl (fun a i => l1Sum64Step a (values[i]'i.isLt)) acc
      res.Finite ∧ 0 ≤ numerical64 res ∧
        numerical64 res ≤ ((budget + indices.length : Nat) : ℚ) * (2 : ℚ) ^ (17 : Int)
  | [], acc, budget, hF, h0, hHi, _ => ⟨hF, h0, hHi⟩
  | idx :: rest, acc, budget, hAccFin, hAcc0, hAccHi, hBnd =>
    let v := values[idx]'idx.isLt
    let hVFin := abs32_finite v.value v.legal.1
    let hWVal : numerical64 (Conversion.widen (abs32 v.value)) = |numerical32 v.value| :=
      (numerical_widen_exact _ hVFin).trans (abs32_numerical _ v.legal.1)
    let hStep := binary64_add_linear_step acc (Conversion.widen (abs32 v.value))
      hAccFin (Conversion.widen_finite _ hVFin) hAcc0 (qle (abs_nonneg _) hWVal.symm)
      budget 30 17 ile (Nat.le_of_ble_eq_true rfl) ile
      (by simp only [List.length_cons] at hBnd; omega)
      hAccHi (qel hWVal (weight32_abs_le_pow16 v))
    let hRest := vectorL1_fold_aux values rest (l1Sum64Step acc v) (budget + 1)
      hStep.1 hStep.2.1 hStep.2.2.2.2 (by simp only [List.length_cons] at hBnd; omega)
    ⟨hRest.1, hRest.2.1, qle hRest.2.2 (congrArg (fun k : Nat => (k : ℚ) * (2 : ℚ) ^ (17 : Int))
      (by simp only [List.length_cons]; omega))⟩
private theorem matrixL1_fold_aux {rows cols : Nat} (mat : Vector (Vector Weight32 cols) rows) :
    ∀ (indices : List (Fin rows)) (acc : Binary64) (budget : Nat),
      acc.Finite → 0 ≤ numerical64 acc →
      numerical64 acc ≤ (budget : ℚ) * (2 : ℚ) ^ (17 : Int) →
      budget + indices.length * cols ≤ 2 ^ 30 →
      let res := indices.foldl (fun a r => vectorL1 a (mat[r]'r.isLt)) acc
      res.Finite ∧ 0 ≤ numerical64 res ∧
        numerical64 res ≤
          ((budget + indices.length * cols : Nat) : ℚ) * (2 : ℚ) ^ (17 : Int)
  | [], acc, budget, hF, h0, hHi, _ =>
    ⟨hF, h0, qle hHi (congrArg (fun k : Nat => (k : ℚ) * (2 : ℚ) ^ (17 : Int))
      ((Nat.add_zero budget).symm.trans (congrArg (budget + ·) (Nat.zero_mul cols).symm)))⟩
  | r :: rest, acc, budget, hAccFin, hAcc0, hAccHi, hBnd =>
    let hRow := vectorL1_fold_aux (mat[r]'r.isLt) (List.finRange cols) acc budget hAccFin hAcc0
      hAccHi
      (by rw [List.length_finRange]; simp only [List.length_cons, Nat.succ_mul] at hBnd; omega)
    let hRest := matrixL1_fold_aux mat rest (vectorL1 acc (mat[r]'r.isLt)) (budget + cols)
      hRow.1 hRow.2.1
      (qle hRow.2.2 (congrArg (fun k : Nat => ((budget + k : Nat) : ℚ) * (2 : ℚ) ^ (17 : Int))
        (List.length_finRange (n := cols))))
      (by simp only [List.length_cons, Nat.succ_mul] at hBnd; omega)
    ⟨hRest.1, hRest.2.1, qle hRest.2.2 (congrArg (fun k : Nat => (k : ℚ) * (2 : ℚ) ^ (17 : Int))
      (by simp only [List.length_cons, Nat.succ_mul]; omega))⟩

theorem tracesL1_finite_and_nonneg {shape : Shape}
    (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim)
    (eBias : Vector Weight32 shape.hiddenDim)
    (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim)
    (eOutBias : Vector Weight32 shape.outputDim) :
    (tracesL1 eIn eBias eOut eOutBias).Finite ∧ 0 ≤ numerical64 (tracesL1 eIn eBias eOut eOutBias) ∧
      numerical64 (tracesL1 eIn eBias eOut eOutBias) ≤ (2 : ℚ) ^ (164 : Int) := by
  have hi := shape.inputBound; have hh := shape.hiddenBound; have ho := shape.outputBound
  unfold maxDim at hi hh ho
  have h1 := Nat.mul_le_mul hh hi; have h2 := Nat.mul_le_mul ho hh
  have hP : shape.paramCount ≤ 2 ^ 30 := by unfold Shape.paramCount; omega
  have hA := matrixL1_fold_aux eIn (List.finRange shape.hiddenDim) zero64 0 zero64_finite
    (le_of_eq zero64_numerical.symm)
    (qel zero64_numerical (le_of_eq (zero_mul _).symm))
    (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange, Nat.zero_add] at hA
  have hB := vectorL1_fold_aux eBias (List.finRange shape.hiddenDim) _
    (shape.hiddenDim * shape.inputDim) hA.1 hA.2.1 hA.2.2
    (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange] at hB
  have hC := matrixL1_fold_aux eOut (List.finRange shape.outputDim) _
    (shape.hiddenDim * shape.inputDim + shape.hiddenDim) hB.1 hB.2.1 hB.2.2
    (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange] at hC
  have hD := vectorL1_fold_aux eOutBias (List.finRange shape.outputDim) _
    (shape.hiddenDim * shape.inputDim + shape.hiddenDim + shape.outputDim * shape.hiddenDim)
    hC.1 hC.2.1 hC.2.2 (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange] at hD
  have hP30 : (shape.paramCount : ℚ) ≤ (2 : ℚ) ^ (30 : Int) := by
    have hQ : (shape.paramCount : ℚ) ≤ ((2 ^ 30 : Nat) : ℚ) := Nat.cast_le.mpr hP
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at hQ
  exact ⟨hD.1, hD.2.1, qtr hD.2.2 (qtr (qle (mul_le_mul_of_nonneg_right hP30 (q2_nn 17))
    (q2_mul 30 17 47)) q2_le)⟩
theorem stateTraceL1_finite_and_nonneg {shape : Shape} (state : TrunkState shape) :
    (stateTraceL1 state).Finite ∧ 0 ≤ numerical64 (stateTraceL1 state) ∧
      numerical64 (stateTraceL1 state) ≤ (2 : ℚ) ^ (164 : Int) :=
  tracesL1_finite_and_nonneg state.eIn state.eBias state.eOut state.eOutBias
private theorem unitRate32_bounds (r : UnitRate32) :
    0 ≤ numerical32 r.value ∧ numerical32 r.value ≤ 1 :=
  ⟨qel zero32_numerical.symm
     ((numerical32_order unitRange.lower r.value unitRange.lowerFinite r.legal.1).mpr r.legal.2.1),
   qle ((numerical32_order r.value unitRange.upper r.legal.1 unitRange.upperFinite).mpr
     r.legal.2.2) one32_finite_val.2⟩
private theorem obgdKappa32_bounds (k : ObGDKappa32) :
    1 ≤ numerical32 k.value ∧ numerical32 k.value ≤ (2 : ℚ) ^ (10 : Int) :=
  ⟨qel one32_finite_val.2.symm
     ((numerical32_order kappaRange.lower k.value kappaRange.lowerFinite k.legal.1).mpr
       k.legal.2.1),
   qle ((numerical32_order k.value kappaRange.upper k.legal.1 kappaRange.upperFinite).mpr
     k.legal.2.2) kappaUpper_val⟩
private theorem round64_rel_lo {y : Binary64} {x : ℝ}
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x)
    (hx : (2 : ℝ) ^ (-1022 : Int) ≤ x) :
    (1 - (2 : ℝ) ^ (-53 : Int)) * x ≤ (numerical64 y : ℝ) :=
  let hx0 : 0 ≤ x := rtr (r2_nn (-1022)) hx
  let hErr := abs_le.mp (rle (roundAt64_rel x (rle hx (abs_of_nonneg hx0).symm))
    (congrArg ((2 : ℝ) ^ (-53 : Int) * ·) (abs_of_nonneg hx0)))
  rel ((sub_mul 1 _ x).trans (congrArg (· - _) (one_mul x)))
    (rle (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hErr.1)) hEq.symm)
private theorem round64_rel_hi {y : Binary64} {x : ℝ}
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x)
    (hx : (2 : ℝ) ^ (-1022 : Int) ≤ x) :
    (numerical64 y : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * x :=
  let hx0 : 0 ≤ x := rtr (r2_nn (-1022)) hx
  let hErr := abs_le.mp (rle (roundAt64_rel x (rle hx (abs_of_nonneg hx0).symm))
    (congrArg ((2 : ℝ) ^ (-53 : Int) * ·) (abs_of_nonneg hx0)))
  rel hEq (rle (sub_le_iff_le_add.mp hErr.2)
    ((add_comm _ x).trans
      ((congrArg (fun t => t + (2 : ℝ) ^ (-53 : Int) * x) (one_mul x).symm).trans
        (add_mul 1 _ x).symm)))
private theorem real_cube_mul3 (c a b d : ℝ) :
    c ^ 3 * (a * b * d) = (c * a) * ((c * b) * (c * d)) := by
  rw [pow_succ, pow_two, mul_mul_mul_comm (c * c) c (a * b) d, mul_mul_mul_comm c c a b, mul_assoc]
private theorem obgd_factor_bound :
    (1 + (2 : ℝ) ^ (-53 : Int)) / (1 - (2 : ℝ) ^ (-53 : Int)) ^ 3 ≤ 1 + (2 : ℝ) ^ (-49 : Int) := by
  obtain ⟨_, _, _, _, _, _, h14, h49, _, _, h14lt, h40, h160, h120, _, _, h21, h4ne, h163, h16s⟩ :=
    ct_r_consts
  let e : ℝ := (2 : ℝ) ^ (-53 : Int)
  have he0 : 0 ≤ e := r2_nn (-53)
  have heQ : e ≤ 1 / 4 := rle r2_le h14.symm
  have hcPos : 0 < 1 - e := sub_pos.mpr (lt_of_le_of_lt heQ h14lt)
  rw [div_le_iff₀ (pow_pos hcPos 3), h49]
  have hSq : 1 - 2 * e ≤ (1 - e) * (1 - e) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_sub_eq_add_sub, add_sub_right_comm, sub_sub,
      ← two_mul]
    exact le_add_of_nonneg_right (mul_self_nonneg e)
  have hCube : 1 - 3 * e ≤ (1 - e) ^ 3 := by
    rw [pow_succ, pow_two]
    have h1 := rmul_r hSq hcPos.le
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_sub_eq_add_sub, add_sub_right_comm, sub_sub,
      add_comm e (2 * e), ← add_one_mul, h21] at h1
    exact rtr (le_add_of_nonneg_right (rmul_nn (rmul_nn r0le2 he0) he0)) h1
  have h4e : 4 * e ≤ 1 := by
    have hm := rmul_l heQ h40; rwa [mul_one_div_cancel h4ne] at hm
  have hLow : 1 + e ≤ (1 + 16 * e) * (1 - 3 * e) := by
    have hD : 0 ≤ 12 * e * (1 - 4 * e) := rmul_nn (rmul_nn h120 he0) (sub_nonneg.mpr h4e)
    have hEq : (1 + 16 * e) * (1 - 3 * e) - (1 + e) = 12 * e * (1 - 4 * e) := by
      rw [add_mul, one_mul, mul_sub, mul_one, mul_sub, mul_one, mul_assoc 16, mul_left_comm e 3 e,
        ← mul_assoc 16 3, mul_assoc 12, mul_left_comm e 4 e, ← mul_assoc 12 4, h163,
        sub_add_eq_add_sub, add_sub_assoc 1, add_sub_add_left_eq_sub, sub_sub, sub_sub,
        add_comm (12 * 4 * (e * e)), ← sub_sub, ← add_one_mul, ← sub_mul, h16s]
    exact sub_nonneg.mp (rle hD hEq.symm)
  exact rtr hLow (rmul_l hCube (radd_nn r0le1 (rmul_nn h160 he0)))

private theorem obgdEffectiveStep64_core (alpha : UnitRate32) (kappa : ObGDKappa32)
    (delta : Binary32) (traceL1 : Binary64)
    (hDeltaFin : delta.Finite) (hTraceFin : traceL1.Finite)
    (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    let step64 := obgdEffectiveStep64 alpha.value kappa.value delta traceL1
    step64.Finite ∧
      0 ≤ numerical64 step64 ∧
      numerical64 step64 ≤ numerical32 alpha.value ∧
      ((numerical64 step64 : ℚ) : ℝ) *
        ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
          ((numerical64 traceL1 : ℝ) + 1)) ≤
        (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) := by
  have hAlphaFin := alpha.legal.1; have hKappaFin := kappa.legal.1
  have hAlphaB := unitRate32_bounds alpha; have hKappaB := obgdKappa32_bounds kappa
  have hAlphaNotNeg : alpha.value.less .zero = false := by
    rw [numerical32_less alpha.value .zero hAlphaFin zero32_finite, zero32_numerical]
    exact decide_eq_false (not_lt.mpr hAlphaB.1)
  have hKappaNotLt1 : kappa.value.less .one = false := by
    rw [numerical32_less kappa.value .one hKappaFin one32_finite_val.1, one32_finite_val.2]
    exact decide_eq_false (not_lt.mpr hKappaB.1)
  have hTraceNotNeg : traceL1.less zero64 = false := by
    rw [numerical64_less traceL1 zero64 hTraceFin zero64_finite, zero64_numerical]
    exact decide_eq_false (not_lt.mpr hTrace0)
  have hUnfold : obgdEffectiveStep64 alpha.value kappa.value delta traceL1 =
      let absDelta := Conversion.widen (abs32 delta)
      let zPlusOne := traceL1.add one64
      let scaled := (Conversion.widen kappa.value).mul (absDelta.mul zPlusOne)
      let denom := if one64.less scaled then scaled else one64
      (Conversion.widen alpha.value).div denom := by
    dsimp only [obgdEffectiveStep64]
    rw [decide_eq_true hAlphaFin, decide_eq_true hKappaFin, decide_eq_true hDeltaFin,
      decide_eq_true hTraceFin, hAlphaNotNeg, hKappaNotLt1, hTraceNotNeg]; rfl
  rw [hUnfold]; dsimp only
  let absDelta := Conversion.widen (abs32 delta)
  let zPlusOne := traceL1.add one64
  let prod1 := absDelta.mul zPlusOne
  let scaled := (Conversion.widen kappa.value).mul prod1
  let denom := if one64.less scaled then scaled else one64
  let res := (Conversion.widen alpha.value).div denom
  have hAbsDFin := Conversion.widen_finite _ (abs32_finite delta hDeltaFin)
  have hAbsDVal : numerical64 absDelta = |numerical32 delta| :=
    (numerical_widen_exact _ (abs32_finite delta hDeltaFin)).trans (abs32_numerical delta hDeltaFin)
  have hAbsD0 : 0 ≤ numerical64 absDelta := qle (abs_nonneg _) hAbsDVal.symm
  have hZ1Bound : |numerical64 traceL1 + numerical64 one64| ≤ (2 : ℚ) ^ (165 : Int) :=
    qel ((congrArg (fun q => |numerical64 traceL1 + q|) one64_finite_val.2).trans
      (abs_of_nonneg (add_nonneg hTrace0 zero_le_one)))
      (qle (qadd hTraceHi one_le_q2) ((two_mul _).symm.trans (q2_succ 164).symm))
  have hZ1Fin := binary64_add_finite_of_bound traceL1 one64 hTraceFin one64_finite_val.1 165
    ile ile hZ1Bound
  have hZ1Mono := binary64_add_nonneg_mono traceL1 one64 hTraceFin one64_finite_val.1 hZ1Fin
    hTrace0 (qle zero_le_one one64_finite_val.2.symm)
  have hZ1Ge1 : 1 ≤ numerical64 zPlusOne := qel one64_finite_val.2.symm hZ1Mono.2.2
  have hZ1Hi := round64_le_zpow 165 ile
    (binary64_add_roundNearestEven traceL1 one64 hTraceFin one64_finite_val.1 hZ1Fin)
    (rel (Rat.cast_add _ _).symm (cast_le_zpow (abs_le.mp hZ1Bound).2))
  have hZ1Nonneg : 0 ≤ numerical64 zPlusOne := qtr zero_le_one hZ1Ge1
  have hP1 := binary64_mul_nonneg_le_zpow absDelta zPlusOne hAbsDFin hZ1Fin hAbsD0 hZ1Nonneg
    293 ile ile (qle (mul_le_mul (qel hAbsDVal (binary32_abs_lt_pow128 delta hDeltaFin).le)
      hZ1Hi hZ1Nonneg (q2_nn 128)) (q2_mul 128 165 293))
  have hKWFin := Conversion.widen_finite kappa.value hKappaFin
  have hKWVal := numerical_widen_exact kappa.value hKappaFin
  have hSc := binary64_mul_nonneg_le_zpow _ prod1 hKWFin hP1.1
    (qle (qtr zero_le_one hKappaB.1) hKWVal.symm) hP1.2.1 303 ile ile
    (qle (mul_le_mul (qel hKWVal hKappaB.2) hP1.2.2 hP1.2.1 (q2_nn 10)) (q2_mul 10 293 303))
  have hDenInfo : denom.Finite ∧ 1 ≤ numerical64 denom ∧
      numerical64 scaled ≤ numerical64 denom ∧
      numerical64 denom ≤ (2 : ℚ) ^ (303 : Int) := by
    have hLess := numerical64_less one64 scaled one64_finite_val.1 hSc.1
    by_cases hGt : one64.less scaled = true
    · have hEq : denom = scaled := ite_eq_left hGt
      rw [hEq]
      exact ⟨hSc.1, le_of_lt (lt_of_eq_of_lt one64_finite_val.2.symm
        (of_decide_eq_true (hLess.symm.trans hGt))), le_rfl, hSc.2.2⟩
    · have hF := Bool.eq_false_iff.mpr hGt
      have hEq : denom = one64 := ite_eq_right hGt
      rw [hEq]
      exact ⟨one64_finite_val.1, le_of_eq one64_finite_val.2.symm,
        qle (not_lt.mp (of_decide_eq_false (hLess.symm.trans hF))) rfl,
        qel one64_finite_val.2 one_le_q2⟩
  have hDenPos : 0 < numerical64 denom := lt_of_lt_of_le zero_lt_one hDenInfo.2.1
  have hAWFin := Conversion.widen_finite alpha.value hAlphaFin
  have hAWVal := numerical_widen_exact alpha.value hAlphaFin
  have hDivBound : |numerical64 (Conversion.widen alpha.value) / numerical64 denom| ≤
      (2 : ℚ) ^ (0 : Int) :=
    qel ((congrArg (fun q => |q / numerical64 denom|) hAWVal).trans
      (abs_of_nonneg (div_nonneg hAlphaB.1 hDenPos.le)))
      (qle (qtr (div_le_self hAlphaB.1 hDenInfo.2.1) hAlphaB.2) (zpow_zero (2 : ℚ)).symm)
  have hResFin := binary64_div_finite_of_bound _ _ hAWFin hDenInfo.1 (ne_of_gt hDenPos) 0
    ile ile hDivBound
  have hRes0 := binary64_div_nonneg _ _ hAWFin hDenInfo.1 hDenPos hResFin
    (qle hAlphaB.1 hAWVal.symm)
  have hResLeAlpha : numerical64 res ≤ numerical32 alpha.value :=
    (Rat.cast_le (K := ℝ)).mp (rel (binary64_div_roundNearestEven _ _ hAWFin hDenInfo.1
      (ne_of_gt hDenPos) hResFin) (rle (roundNearestEven_mono Format.binary64
        (div_le_self (Rat.cast_nonneg.mpr (qle hAlphaB.1 hAWVal.symm))
          (rel (Rat.cast_one (α := ℝ)).symm ((Rat.cast_le (K := ℝ)).mpr hDenInfo.2.1))))
      ((roundNearestEven_binary64_self _ hAWFin).trans (congrArg Rat.cast hAWVal))))
  refine ⟨hResFin, hRes0, hResLeAlpha, ?_⟩
  by_cases hZero : numerical32 alpha.value = 0 ∨ numerical32 delta = 0
  · rcases hZero with hA0 | hD0
    · rw [le_antisymm (qle hResLeAlpha hA0) hRes0, hA0, rc_0, zero_mul, mul_zero]
    · rw [hD0, rc_0, abs_zero, mul_zero, zero_mul, mul_zero]
      exact rmul_nn (radd_nn r0le1 (r2_nn (-49))) (rc_nn.mpr hAlphaB.1)
  · have hAPos : (2 : ℚ) ^ (-149 : Int) ≤ numerical32 alpha.value :=
      qle (binary32_nonzero_ge_pow_neg149 alpha.value hAlphaFin (fun h => hZero (Or.inl h)))
        (qabs_of_nn hAlphaB.1)
    have hDPos := binary32_nonzero_ge_pow_neg149 delta hDeltaFin (fun h => hZero (Or.inr h))
    have hT0R : (0 : ℝ) ≤ (numerical64 traceL1 : ℝ) := rc_nn.mpr hTrace0
    have hZ1Ge1R : (1 : ℝ) ≤ (numerical64 zPlusOne : ℝ) := rel rc_1.symm (rc_le.mpr hZ1Ge1)
    have hKGe1R : (1 : ℝ) ≤ (numerical32 kappa.value : ℝ) := rel rc_1.symm (rc_le.mpr hKappaB.1)
    have hDPosR : (2 : ℝ) ^ (-149 : Int) ≤ |(numerical32 delta : ℝ)| :=
      rle (cast_zpow_le hDPos) (rc_abs _)
    let c : ℝ := 1 - (2 : ℝ) ^ (-53 : Int)
    have hHalfLeC : (1 / 2 : ℝ) ≤ c :=
      le_sub_iff_add_le.mpr (rle
        (radd le_rfl (rle r2_le ct_r_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)) (add_halves 1))
    have hcPos : 0 < c := lt_of_lt_of_le (div_pos r0lt1 r0lt2) hHalfLeC
    have hZ1Err : c * ((numerical64 traceL1 : ℝ) + 1) ≤ (numerical64 zPlusOne : ℝ) := by
      have hr := binary64_add_roundNearestEven traceL1 one64 hTraceFin one64_finite_val.1 hZ1Fin
      rw [one64_finite_val.2, rc_1] at hr
      exact round64_rel_lo hr (rtr (rle r2_le (zpow_zero (2 : ℝ))) (le_add_of_nonneg_left hT0R))
    have hP1LoExact : (2 : ℝ) ^ (-149 : Int) ≤
        |(numerical32 delta : ℝ)| * (numerical64 zPlusOne : ℝ) :=
      rel (mul_one _).symm (rmul hDPosR hZ1Ge1R r0le1 (rabs_nn _))
    have hP1Err : c * (|(numerical32 delta : ℝ)| * (numerical64 zPlusOne : ℝ)) ≤
        (numerical64 prod1 : ℝ) := by
      have hr := binary64_mul_roundNearestEven absDelta zPlusOne hAbsDFin hZ1Fin hP1.1
      rw [hAbsDVal, rc_abs] at hr
      exact round64_rel_lo hr (rtr r2_le hP1LoExact)
    have hP1Lo : (2 : ℝ) ^ (-150 : Int) ≤ (numerical64 prod1 : ℝ) :=
      rel ct_r_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (rtr (rmul hHalfLeC hP1LoExact (r2_nn (-149)) hcPos.le) hP1Err)
    have hScErr : c * ((numerical32 kappa.value : ℝ) * (numerical64 prod1 : ℝ)) ≤
        (numerical64 scaled : ℝ) := by
      have hr := binary64_mul_roundNearestEven _ _ hKWFin hP1.1 hSc.1; rw [hKWVal] at hr
      exact round64_rel_lo hr (rtr r2_le (rel (one_mul _).symm
        (rmul hKGe1R hP1Lo (r2_nn (-150)) (rtr r0le1 hKGe1R))))
    have hDPosR : (0 : ℝ) < (numerical64 denom : ℝ) := rc_pos.mpr hDenPos
    have hResErr : (numerical64 res : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) *
        ((numerical32 alpha.value : ℝ) / (numerical64 denom : ℝ)) := by
      have hr := binary64_div_roundNearestEven _ _ hAWFin hDenInfo.1 (ne_of_gt hDenPos) hResFin
      rw [hAWVal] at hr
      have hQGe : (2 : ℝ) ^ (-452 : Int) ≤
          (numerical32 alpha.value : ℝ) / (numerical64 denom : ℝ) :=
        (le_div_iff₀ hDPosR).mpr (rtr (rle (rmul_l (cast_le_zpow hDenInfo.2.2.2) (r2_nn (-452)))
          (zpow_add₀ r2ne0 (-452) 303).symm) (cast_zpow_le hAPos))
      exact round64_rel_hi hr (rtr r2_le hQGe)
    let target : ℝ := (numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
      ((numerical64 traceL1 : ℝ) + 1)
    have hK0 : (0 : ℝ) ≤ (numerical32 kappa.value : ℝ) := rtr r0le1 hKGe1R
    have hDenGeTarget : c ^ 3 * target ≤ (numerical64 denom : ℝ) := by
      have h1 : (c * |(numerical32 delta : ℝ)|) * (c * ((numerical64 traceL1 : ℝ) + 1)) ≤
          (numerical64 prod1 : ℝ) :=
        rtr (rmul_l hZ1Err (rmul_nn hcPos.le (rabs_nn _))) (rel (mul_assoc _ _ _) hP1Err)
      exact rel (real_cube_mul3 c _ _ _)
        (rtr (rmul_l h1 (rmul_nn hcPos.le hK0))
          (rel (mul_assoc _ _ _) (rtr hScErr (rc_le.mpr hDenInfo.2.2.1))))
    have hRatio : target / (numerical64 denom : ℝ) ≤ 1 / c ^ 3 := by
      rw [div_le_div_iff₀ hDPosR (pow_pos hcPos 3), one_mul, mul_comm]; exact hDenGeTarget
    have hA0R : (0 : ℝ) ≤ (numerical32 alpha.value : ℝ) := rc_nn.mpr hAlphaB.1
    have hEq1 : (1 + (2 : ℝ) ^ (-53 : Int)) *
        ((numerical32 alpha.value : ℝ) / (numerical64 denom : ℝ)) * target =
        (1 + (2 : ℝ) ^ (-53 : Int)) * (target / (numerical64 denom : ℝ)) *
          (numerical32 alpha.value : ℝ) := by
      rw [mul_assoc, div_mul_eq_mul_div, mul_comm (numerical32 alpha.value : ℝ) target,
        ← div_mul_eq_mul_div, ← mul_assoc]
    exact rtr (rmul_r hResErr (rmul_nn (rmul_nn hK0 (rabs_nn _)) (radd_nn hT0R r0le1)))
      (rel hEq1 (rtr (rmul_r (rmul_l hRatio (radd_nn r0le1 (r2_nn (-53)))) hA0R)
        (rel (congrArg (· * (numerical32 alpha.value : ℝ)) (mul_one_div _ _))
          (rmul_r obgd_factor_bound hA0R))))

section ObGD
variable (alpha : UnitRate32) (kappa : ObGDKappa32) (delta : Binary32) (traceL1 : Binary64)

theorem obgdEffectiveStep64_finite_and_bounds
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    let step64 := obgdEffectiveStep64 alpha.value kappa.value delta traceL1
    step64.Finite ∧ 0 ≤ numerical64 step64 ∧
      numerical64 step64 ≤ numerical32 alpha.value := by
  by_cases hDF : delta.Finite
  · have h := obgdEffectiveStep64_core alpha kappa delta traceL1 hDF hTraceFin hTrace0 hTraceHi
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have hZ : obgdEffectiveStep64 alpha.value kappa.value delta traceL1 = zero64 := by
      dsimp only [obgdEffectiveStep64]; rw [decide_eq_false hDF]
      simp only [Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
    rw [hZ]
    exact ⟨zero64_finite, le_of_eq zero64_numerical.symm,
      qel zero64_numerical (unitRate32_bounds alpha).1⟩

theorem obgdEffectiveStep_finite_and_bounds
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    let step32 := obgdEffectiveStep alpha kappa delta traceL1
    step32.Finite ∧ 0 ≤ numerical32 step32 ∧
      numerical32 step32 ≤ numerical32 alpha.value :=
  let h64 := obgdEffectiveStep64_finite_and_bounds alpha kappa delta traceL1 hTraceFin hTrace0
    hTraceHi
  let step64 := obgdEffectiveStep64 alpha.value kappa.value delta traceL1
  let hNarrowFin : (Conversion.narrow step64).Finite := narrow_finite_of_abs_lt step64 h64.1
    (lt_of_le_of_lt (rel (abs_of_nonneg (Rat.cast_nonneg.mpr h64.2.1))
      (rle ((Rat.cast_le (K := ℝ)).mpr (qtr h64.2.2 (unitRate32_bounds alpha).2))
        ((Rat.cast_one (α := ℝ)).trans (zpow_zero (2 : ℝ)).symm)))
      (zpow_le_binary32_thresh 0 ile))
  let hEq := narrow_roundNearestEven step64 h64.1 hNarrowFin
  ⟨hNarrowFin,
   (Rat.cast_nonneg (K := ℝ)).mp (rle (roundNearestEven_nonneg Format.binary32
     (Rat.cast_nonneg.mpr h64.2.1)) hEq.symm),
   (Rat.cast_le (K := ℝ)).mp (rel hEq (rle (roundNearestEven_mono Format.binary32
     ((Rat.cast_le (K := ℝ)).mpr h64.2.2))
     (roundNearestEven_binary32_self alpha.value alpha.legal.1)))⟩

theorem obgdEffectiveStep64_overshoot_plus_one
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite) :
    ((numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        ((numerical64 traceL1 : ℝ) + 1)) ≤
      (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) :=
  (obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin hTrace0 hTraceHi).2.2.2

theorem obgdEffectiveStep64_overshoot
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite) :
    ((numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) :=
  let h := obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin hTrace0 hTraceHi
  let hK0 : (0 : ℝ) ≤ (numerical32 kappa.value : ℝ) :=
    Rat.cast_nonneg.mpr (qtr zero_le_one (obgdKappa32_bounds kappa).1)
  rtr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg hK0 (abs_nonneg _))) (Rat.cast_nonneg.mpr h.2.1)) h.2.2.2
private theorem obgd_scale_overshoot
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int))
    (factor : ℝ) (hDeltaFin : delta.Finite) (hF0 : 0 ≤ factor)
    (hLe : (numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℝ) ≤
      factor * (numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℝ)) :
    ((numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      factor * (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) :=
  let hK0 : (0 : ℝ) ≤ (numerical32 kappa.value : ℝ) :=
    Rat.cast_nonneg.mpr (qtr zero_le_one (obgdKappa32_bounds kappa).1)
  let hp0 : 0 ≤ (numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
      (numerical64 traceL1 : ℝ) :=
    mul_nonneg (mul_nonneg hK0 (abs_nonneg _)) (Rat.cast_nonneg.mpr hTrace0)
  rtr (rle (mul_le_mul_of_nonneg_right hLe hp0) (mul_assoc _ _ _))
    (rle (mul_le_mul_of_nonneg_left
      (obgdEffectiveStep64_overshoot alpha kappa delta traceL1 hTraceFin hTrace0 hTraceHi hDeltaFin)
      hF0) (mul_assoc factor (1 + (2 : ℝ) ^ (-49 : Int)) _).symm)

theorem obgdEffectiveStep_overshoot_unconditional
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite) :
    ((numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      2 * (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) :=
  let h64 := obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin hTrace0 hTraceHi
  let h32 := obgdEffectiveStep_finite_and_bounds alpha kappa delta traceL1
    hTraceFin hTrace0 hTraceHi
  obgd_scale_overshoot alpha kappa delta traceL1 hTraceFin hTrace0 hTraceHi 2 hDeltaFin zero_le_two
    (rel (narrow_roundNearestEven _ h64.1 h32.1)
      (roundNearestEven32_le_two_mul _ (Rat.cast_nonneg.mpr h64.2.1)))

theorem obgdEffectiveStep_overshoot_normal
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite)
    (hNormal : (2 : ℝ) ^ (-126 : Int) ≤
      (numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℝ)) :
    ((numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      (1 + (2 : ℝ) ^ (-22 : Int)) * (numerical32 alpha.value : ℝ) := by
  have h64 := obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin
    hTrace0 hTraceHi
  have h32 := obgdEffectiveStep_finite_and_bounds alpha kappa delta traceL1 hTraceFin
    hTrace0 hTraceHi
  let s64 : ℝ := (numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℝ)
  have hRel := (rabs_le_iff.mp (rle (roundAt32_relative s64)
    (congrArg (fun t => t / 16777216 + 1 / 2 ^ 150) (rabs_of_nn (rc_nn.mpr h64.2.1))))).2
  have h24 := ct_r_consts.2.2.2.2.2.2.2.2.1
  have hSub : (1 : ℝ) / 2 ^ 150 ≤ s64 / 16777216 := by
    rw [ct_r_consts.1, h24, le_div_iff₀ (r2_pos 24), ← zpow_add₀ r2ne0]; exact hNormal
  have hLe : (numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℝ) ≤
      (1 + (2 : ℝ) ^ (-23 : Int)) * s64 := by
    rw [obgdEffectiveStep, narrow_roundNearestEven _ h64.1 h32.1]
    have hPow23 : (2 : ℝ) ^ (-23 : Int) * s64 = s64 / 16777216 + s64 / 16777216 := by
      rw [← two_mul, h24, div_eq_mul_inv, ← zpow_neg, mul_comm s64, ← mul_assoc,
        ← zpow_one_add₀ r2ne0]; rfl
    rw [add_mul, one_mul, hPow23]
    exact sub_le_iff_le_add'.mp (rtr hRel (radd le_rfl hSub))
  have hScaled := obgd_scale_overshoot alpha kappa delta traceL1 hTraceFin hTrace0 hTraceHi
    (1 + (2 : ℝ) ^ (-23 : Int)) hDeltaFin (radd_nn r0le1 (r2_nn (-23))) hLe
  have hFactor : (1 + (2 : ℝ) ^ (-23 : Int)) * (1 + (2 : ℝ) ^ (-49 : Int)) ≤
      1 + (2 : ℝ) ^ (-22 : Int) := by
    have h22 : (2 : ℝ) ^ (-22 : Int) = (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-23 : Int) := by
      rw [← two_mul, ← zpow_one_add₀ r2ne0]; rfl
    have h23 : (2 : ℝ) ^ (-23 : Int) = (2 : ℝ) ^ (-24 : Int) + (2 : ℝ) ^ (-24 : Int) := by
      rw [← two_mul, ← zpow_one_add₀ r2ne0]; rfl
    have hSmall : (2 : ℝ) ^ (-49 : Int) + (2 : ℝ) ^ (-23 : Int) * (2 : ℝ) ^ (-49 : Int) ≤
        (2 : ℝ) ^ (-23 : Int) := by
      rw [← zpow_add₀ r2ne0, h23]; exact radd r2_le r2_le
    rw [add_mul, one_mul, mul_add, mul_one, h22, add_assoc, add_left_comm ((2 : ℝ) ^ (-49 : Int))]
    exact radd le_rfl (radd le_rfl hSmall)
  exact rtr hScaled (rmul_r hFactor (rc_nn.mpr (unitRate32_bounds alpha).1))

theorem obgdSignedScale64_finite
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    (obgdSignedScale64 alpha kappa delta traceL1).Finite := by
  unfold obgdSignedScale64
  by_cases hDF : delta.Finite
  · rw [decide_eq_true hDF]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCore := obgdEffectiveStep64_core alpha kappa delta traceL1 hDF hTraceFin hTrace0 hTraceHi
    apply binary64_mul_finite_of_bound _ _ hCore.1 (Conversion.widen_finite delta hDF) 1 ile ile
    apply rc_le.mp
    rw [rc_abs, rc_mul, numerical_widen_exact delta hDF, rabs_mul,
      rabs_of_nn (rc_nn.mpr hCore.2.1), cast_zpow2, zpow_one]
    have h1 : |(numerical32 delta : ℝ)| ≤ (numerical32 kappa.value : ℝ) *
        |(numerical32 delta : ℝ)| * ((numerical64 traceL1 : ℝ) + 1) := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (rabs_nn _) (one_le_mul_of_one_le_of_one_le
        (rel rc_1.symm (rc_le.mpr (obgdKappa32_bounds kappa).1))
        (le_add_of_nonneg_left (rc_nn.mpr hTrace0)))
    have hTwo : (1 + (2 : ℝ) ^ (-49 : Int)) * 1 ≤ (2 : ℝ) :=
      rel (mul_one _) (rle (radd le_rfl (rle r2_le (zpow_zero (2 : ℝ)))) one_add_one_eq_two)
    exact rtr (rtr (rmul_l h1 (rc_nn.mpr hCore.2.1)) hCore.2.2.2)
      (rtr (rmul_l (rle (rc_le.mpr (unitRate32_bounds alpha).2) rc_1)
        (radd_nn r0le1 (r2_nn (-49)))) hTwo)
  · rw [decide_eq_false hDF]; exact zero64_finite
end ObGD

private theorem vget_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f)[i]'i.isLt = f i := (Fin.getElem_fin ..).trans (Vector.getElem_ofFn i.isLt)
private theorem vget_set_self {α : Type} {n : Nat} (v : Vector α n) (a : α) (i : Fin n) :
    (v.set i.val a i.isLt)[i]'i.isLt = a :=
  (Fin.getElem_fin ..).trans (Vector.getElem_set_self i.isLt)
private theorem vget_set_ne {α : Type} {n : Nat} (v : Vector α n) (a : α) (i j : Fin n)
    (h : i.val ≠ j.val) : (v.set i.val a i.isLt)[j]'j.isLt = v[j]'j.isLt :=
  (Fin.getElem_fin ..).trans (Vector.getElem_set_ne i.isLt j.isLt h)
private theorem vget_replicate {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a)[i]'i.isLt = a :=
  (Fin.getElem_fin ..).trans (Vector.getElem_replicate i.isLt)

theorem replaceUnit_outgoing_zero {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) (k : Fin shape.outputDim) :
    (((replaceUnit state unit scale).wOut[k]'k.isLt)[unit]'unit.isLt).value = .zero := by
  dsimp only [replaceUnit]; rw [vget_ofFn, vget_set_self]; rfl

theorem replaceUnit_traces_cleared {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) :
    (∀ j : Fin shape.inputDim,
      (((replaceUnit state unit scale).eIn[unit]'unit.isLt)[j]'j.isLt).value = .zero) ∧
      ((replaceUnit state unit scale).eBias[unit]'unit.isLt).value = .zero ∧
      (∀ k : Fin shape.outputDim,
        (((replaceUnit state unit scale).eOut[k]'k.isLt)[unit]'unit.isLt).value = .zero) ∧
      ((replaceUnit state unit scale).utility[unit]'unit.isLt).value = .zero ∧
      (replaceUnit state unit scale).age[unit]'unit.isLt = 0 := by
  dsimp only [replaceUnit]
  exact ⟨fun j => by rw [vget_set_self, vget_replicate]; rfl,
    by rw [vget_set_self]; rfl,
    fun k => by rw [vget_ofFn, vget_set_self]; rfl,
    by rw [vget_set_self]; rfl,
    vget_set_self _ _ unit⟩

theorem replaceUnit_rng_deterministic {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) :
    (replaceUnit state unit scale).rng = Rng.advance shape.inputDim state.rng :=
  drawWeights_rng scale shape.inputDim state.rng

theorem replaceUnit_rng_nonzero {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) (hNz : state.rng ≠ .zero) :
    (replaceUnit state unit scale).rng ≠ .zero := by
  rw [replaceUnit_rng_deterministic]
  exact Rng.advance_nonzero shape.inputDim state.rng hNz

private theorem dot64Step_eq_of_zero (acc : Binary64) (w : Weight32) (x : Binary32)
    (hz : w.value.magnitudeEq 0 = true) : dot64Step acc w x = acc :=
  ite_eq_left hz
private theorem foldl_step_congr {α β γ : Type} {d : Nat}
    (f : γ → α → β → γ) (w1 w2 : Vector α d) (x1 x2 : Vector β d)
    (hStep : ∀ (a : γ) (i : Fin d), f a (w1[i]'i.isLt) (x1[i]'i.isLt) =
      f a (w2[i]'i.isLt) (x2[i]'i.isLt)) :
    ∀ (indices : List (Fin d)) (acc : γ),
      indices.foldl (fun a i => f a (w1[i]'i.isLt) (x1[i]'i.isLt)) acc =
        indices.foldl (fun a i => f a (w2[i]'i.isLt) (x2[i]'i.isLt)) acc
  | [], _ => rfl
  | idx :: rest, acc => by
    rw [List.foldl_cons, List.foldl_cons, hStep acc idx]
    exact foldl_step_congr f w1 w2 x1 x2 hStep rest _
private theorem vget_ofFn_nat {α : Type} {n : Nat} (f : Fin n → α) (k : Nat) (hk : k < n) :
    (Vector.ofFn f)[k]'hk = f ⟨k, hk⟩ := Vector.getElem_ofFn hk
private theorem forward_eq_of_matches {shape : Shape} (config : Config)
    (s1 s2 : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (hbO : s1.bOut = s2.bOut)
    (hOut : ∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
      ((s1.wOut[k]'k.isLt)[i]'i.isLt = (s2.wOut[k]'k.isLt)[i]'i.isLt ∧
          s1.wIn[i]'i.isLt = s2.wIn[i]'i.isLt ∧
          s1.bHidden[i]'i.isLt = s2.bHidden[i]'i.isLt) ∨
        (((s1.wOut[k]'k.isLt)[i]'i.isLt).value.magnitudeEq 0 = true ∧
          ((s2.wOut[k]'k.isLt)[i]'i.isLt).value.magnitudeEq 0 = true)) :
    forward config s1 x = forward config s2 x := by
  unfold forward forwardWithCache; dsimp only; apply Vector.ext; intro k hk
  rw [vget_ofFn_nat, vget_ofFn_nat, hbO]; congr 2; unfold dot64
  apply foldl_step_congr; intro acc i
  rcases hOut ⟨k, hk⟩ i with ⟨hwO, hwI, hbH⟩ | ⟨hz1, hz2⟩
  · rw [hwO, vget_ofFn, vget_ofFn, hwI, hbH]
  · rw [dot64Step_eq_of_zero acc _ _ hz1, dot64Step_eq_of_zero acc _ _ hz2]

private theorem zero32_magEq0 : Binary32.zero.magnitudeEq 0 = true := rfl

theorem replaceUnit_output_eq_zeroOutgoing {shape : Shape} (config : Config)
    (state : TrunkState shape) (unit : Fin shape.hiddenDim)
    (x : Vector Binary32 shape.inputDim) :
    forward config (replaceUnit state unit config.initScale) x =
      forward config (zeroOutgoing state unit) x := by
  apply forward_eq_of_matches config (replaceUnit state unit config.initScale)
    (zeroOutgoing state unit) x rfl
  intro k i
  by_cases hi : i = unit
  · subst hi; right
    refine ⟨by rw [replaceUnit_outgoing_zero]; exact zero32_magEq0, ?_⟩
    dsimp only [zeroOutgoing]; rw [vget_ofFn, vget_set_self]; exact zero32_magEq0
  · left
    have hNe : unit.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    dsimp only [replaceUnit, zeroOutgoing]
    exact ⟨rfl, vget_set_ne _ _ unit i hNe, vget_set_ne _ _ unit i hNe⟩

theorem replaceUnit_output_invariant_of_zero_outgoing {shape : Shape} (config : Config)
    (state : TrunkState shape) (unit : Fin shape.hiddenDim)
    (x : Vector Binary32 shape.inputDim)
    (hZeroOut : ∀ k : Fin shape.outputDim,
      ((state.wOut[k]'k.isLt)[unit]'unit.isLt).value.magnitudeEq 0 = true) :
    forward config (replaceUnit state unit config.initScale) x = forward config state x := by
  rw [replaceUnit_output_eq_zeroOutgoing]
  apply forward_eq_of_matches config (zeroOutgoing state unit) state x rfl
  intro k i
  by_cases hi : i = unit
  · subst hi; right
    refine ⟨?_, hZeroOut k⟩
    dsimp only [zeroOutgoing]; rw [vget_ofFn, vget_set_self]; exact zero32_magEq0
  · left
    dsimp only [zeroOutgoing]
    exact ⟨by rw [vget_ofFn, vget_set_ne _ _ unit i (fun h => hi (Fin.ext h.symm))], rfl, rfl⟩

theorem cbpStep_output_invariant_of_none {shape : Shape} (config : Config)
    (state : TrunkState shape) (hidden : Vector Binary32 shape.hiddenDim)
    (x : Vector Binary32 shape.inputDim) (hNone : (cbpStep config state hidden).2 = none) :
    forward config (cbpStep config state hidden).1 x = forward config state x :=
  let ⟨hwIn, hbH, hwOut, hbO⟩ := cbpStep_weights_unchanged_of_none config state hidden hNone
  forward_eq_of_matches config _ state x hbO fun k i =>
    Or.inl ⟨congrArg (fun m => (m[k]'k.isLt)[i]'i.isLt) hwOut,
      congrArg (fun v => v[i]'i.isLt) hwIn, congrArg (fun v => v[i]'i.isLt) hbH⟩

theorem cbpStep_output_invariant_of_selected_zero_outgoing {shape : Shape} (config : Config)
    (state : TrunkState shape) (hidden : Vector Binary32 shape.hiddenDim)
    (unit : Fin shape.hiddenDim) (x : Vector Binary32 shape.inputDim)
    (hSome : (cbpStep config state hidden).2 = some unit)
    (hZeroOut : ∀ k : Fin shape.outputDim,
      ((state.wOut[k]'k.isLt)[unit]'unit.isLt).value.magnitudeEq 0 = true) :
    forward config (cbpStep config state hidden).1 x = forward config state x :=
  let ⟨hwIn, hbH, hwOut, hbO⟩ :=
    cbpStep_weights_eq_replaceUnit_of_some config state hidden unit hSome
  (forward_eq_of_matches config _ (replaceUnit state unit config.initScale) x hbO fun k i =>
    Or.inl ⟨congrArg (fun m => (m[k]'k.isLt)[i]'i.isLt) hwOut,
      congrArg (fun v => v[i]'i.isLt) hwIn, congrArg (fun v => v[i]'i.isLt) hbH⟩).trans
    (replaceUnit_output_invariant_of_zero_outgoing config state unit x hZeroOut)

private theorem betterMature_step_spec {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n)
    (init : Option (Fin n)) (idx : Fin n)
    (hInit : ∀ r, init = some r → threshold ≤ age[r]'r.isLt) :
    let next := betterMatureCandidate threshold utility age init idx
    (∀ r, next = some r → threshold ≤ age[r]'r.isLt) ∧
      (∀ r0, init = some r0 →
        ∃ r1, next = some r1 ∧ (utility[r1]'r1.isLt).value.key ≤ (utility[r0]'r0.isLt).value.key) ∧
      (threshold ≤ age[idx]'idx.isLt →
        ∃ r1, next = some r1 ∧
          (utility[r1]'r1.isLt).value.key ≤ (utility[idx]'idx.isLt).value.key) ∧
      (next = none ↔ init = none ∧ ¬ threshold ≤ age[idx]'idx.isLt) := by
  unfold betterMatureCandidate
  by_cases hMat : threshold ≤ age[idx]'idx.isLt
  · rw [ite_eq_left hMat]
    cases init with
    | none =>
      dsimp only
      exact ⟨fun _ hr => Option.some.inj hr ▸ hMat, fun _ h => (nomatch h),
        fun _ => ⟨idx, rfl, Int.le_refl _⟩,
        ⟨fun h => (nomatch h), fun h => False.elim (h.2 hMat)⟩⟩
    | some prev =>
      dsimp only
      have hKey := Binary32.less_finite (utility[idx]'idx.isLt).value
        (utility[prev]'prev.isLt).value
        (utility[idx]'idx.isLt).legal.1 (utility[prev]'prev.isLt).legal.1
      by_cases hLess : (utility[idx]'idx.isLt).value.less (utility[prev]'prev.isLt).value = true
      · rw [ite_eq_left hLess]
        exact ⟨fun _ hr => Option.some.inj hr ▸ hMat,
          fun _ h0 => ⟨idx, rfl, Option.some.inj h0 ▸
            Int.le_of_lt (of_decide_eq_true (hKey.symm.trans hLess))⟩,
          fun _ => ⟨idx, rfl, Int.le_refl _⟩,
          ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩⟩
      · rw [ite_eq_right hLess]
        exact ⟨fun _ hr => Option.some.inj hr ▸ hInit prev rfl,
          fun _ h0 => ⟨prev, rfl, Option.some.inj h0 ▸ Int.le_refl _⟩,
          fun _ => ⟨prev, rfl, le_of_not_gt (of_decide_eq_false
            (hKey.symm.trans (Bool.eq_false_iff.mpr hLess)))⟩,
          ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩⟩
  · rw [ite_eq_right hMat]
    exact ⟨hInit, fun r0 h0 => ⟨r0, h0, Int.le_refl _⟩, fun h => False.elim (hMat h),
      ⟨fun h => ⟨h, hMat⟩, fun h => h.1⟩⟩
private theorem selectMature_fold_spec {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) :
    ∀ (indices : List (Fin n)) (init : Option (Fin n)),
      (∀ r, init = some r → threshold ≤ age[r]'r.isLt) →
      let res := indices.foldl (betterMatureCandidate threshold utility age) init
      (∀ r, res = some r → threshold ≤ age[r]'r.isLt ∧
          (∀ r0, init = some r0 →
            (utility[r]'r.isLt).value.key ≤ (utility[r0]'r0.isLt).value.key) ∧
          (∀ j ∈ indices, threshold ≤ age[j]'j.isLt →
            (utility[r]'r.isLt).value.key ≤ (utility[j]'j.isLt).value.key)) ∧
      (res = none ↔ init = none ∧ ∀ j ∈ indices, ¬ threshold ≤ age[j]'j.isLt)
  | [], _, hInit =>
    ⟨fun r hr => ⟨hInit r hr,
      fun _ h0 => Option.some.inj (hr.symm.trans h0) ▸ Int.le_refl _,
      fun _ hMem => False.elim (List.not_mem_nil hMem)⟩,
     ⟨fun h => ⟨h, fun _ hM => False.elim (List.not_mem_nil hM)⟩, fun h => h.1⟩⟩
  | idx :: rest, init, hInit =>
    let hStep := betterMature_step_spec threshold utility age init idx hInit
    let hRest := selectMature_fold_spec threshold utility age rest
      (betterMatureCandidate threshold utility age init idx) hStep.1
    ⟨fun r hr =>
      let ⟨hMat, hLeNext, hLeRest⟩ := hRest.1 r hr
      ⟨hMat,
       fun r0 h0 => let ⟨r1, hEq1, hKey1⟩ := hStep.2.1 r0 h0; Int.le_trans (hLeNext r1 hEq1) hKey1,
       fun j hj hMatJ => (List.mem_cons.mp hj).elim
         (fun h => let ⟨r1, hEq1, hKey1⟩ := hStep.2.2.1 (h ▸ hMatJ)
           h ▸ Int.le_trans (hLeNext r1 hEq1) hKey1)
         (fun hjRest => hLeRest j hjRest hMatJ)⟩,
     (hRest.2.trans (and_congr_left' hStep.2.2.2)).trans
       ⟨fun ⟨⟨hN, hNI⟩, hR⟩ => ⟨hN, fun j hj => (List.mem_cons.mp hj).elim (· ▸ hNI) (hR j)⟩,
        fun ⟨hN, hAll⟩ => ⟨⟨hN, hAll idx List.mem_cons_self⟩,
          fun j hj => hAll j (List.mem_cons_of_mem _ hj)⟩⟩⟩

theorem selectLowestUtilityMature_spec {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) (unit : Fin n)
    (hSel : selectLowestUtilityMature threshold utility age = some unit) :
    threshold ≤ age[unit]'unit.isLt ∧
      ∀ j : Fin n, threshold ≤ age[j]'j.isLt →
        (utility[unit]'unit.isLt).value.key ≤ (utility[j]'j.isLt).value.key :=
  let h := (selectMature_fold_spec threshold utility age (List.finRange n) none
    (fun _ h => nomatch h)).1 unit hSel
  ⟨h.1, fun j hj => h.2.2 j (List.mem_finRange j) hj⟩

theorem selectLowestUtilityMature_none_iff {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) :
    selectLowestUtilityMature threshold utility age = none ↔
      ∀ j : Fin n, ¬ threshold ≤ age[j]'j.isLt :=
  (selectMature_fold_spec threshold utility age (List.finRange n) none
    (fun _ h => nomatch h)).2.trans
    ⟨fun h j => h.2 j (List.mem_finRange j), fun h => ⟨rfl, fun j _ => h j⟩⟩

theorem trunkStateFormat_roundtrip (shape : Shape) (state : TrunkState shape)
    (suffix : List UInt8) :
    (trunkStateFormat shape).decode ((trunkStateFormat shape).encode state ++ suffix) =
      some (state, suffix) :=
  (trunkStateFormat_boundedExact shape).exact.lawful state suffix
theorem trunkStateFormat_canonical (shape : Shape) (bytes : List UInt8)
    (state : TrunkState shape) (rest : List UInt8)
    (decoded : (trunkStateFormat shape).decode bytes = some (state, rest)) :
    bytes = (trunkStateFormat shape).encode state ++ rest :=
  (trunkStateFormat_boundedExact shape).exact.canonical bytes state rest decoded
theorem trunkStateFormat_bounded_bytes (shape : Shape) (state : TrunkState shape) :
    ((trunkStateFormat shape).encode state).length ≤
      8 * shape.paramCount + 12 * shape.hiddenDim + 36 :=
  le_of_le_of_eq ((trunkStateFormat_boundedExact shape).encodedBounded state)
    (trunkStateFormat_maxBytes_eq shape)
theorem trunkEnvelope_roundtrip (shape : Shape) (state : TrunkState shape) :
    Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape) (trunkStateFormat shape)
      (Checkpoint.encodeEnvelope (trunkEnvelopeSpec shape) (trunkStateFormat shape) state) =
      .ok state :=
  Checkpoint.decodeEnvelopeExact_roundtrip (trunkEnvelopeSpec shape)
    (trunkStateFormat_boundedExact shape) (Nat.le_of_eq (trunkStateFormat_maxBytes_eq shape)) state
theorem trunkEnvelope_canonical (shape : Shape) (bytes : List UInt8) (state : TrunkState shape)
    (decoded : Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape)
      (trunkStateFormat shape) bytes = .ok state) :
    bytes = Checkpoint.encodeEnvelope (trunkEnvelopeSpec shape) (trunkStateFormat shape) state :=
  Checkpoint.decodeEnvelopeExact_canonical (trunkEnvelopeSpec shape)
    (trunkStateFormat_boundedExact shape)
    (Nat.le_of_eq (trunkStateFormat_maxBytes_eq shape)) bytes state decoded
theorem step_work_linear {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) :
    (stepCosted config state x outputGrad tdError).val = step config state x outputGrad tdError ∧
      (stepCosted config state x outputGrad tdError).Within (fun _ => 1)
        (42 * shape.paramCount + 36) :=
  ⟨(step_eq_stepCosted_val config state x outputGrad tdError).symm,
    (stepCosted_within config state x outputGrad tdError (fun _ => 1)).mono
      (stepWorkBound_linear shape)⟩
private theorem xoshiroRawFormat_encode_zero :
    xoshiroRawFormat.encode Rng.Xoshiro256.zero = List.replicate 32 0 := rfl
private theorem admitNonZeroXoshiro_zero : admitNonZeroXoshiro Rng.Xoshiro256.zero = none := rfl
theorem xoshiroFormat_refuses_allZero (suffix : List UInt8) :
    xoshiroFormat.decode (List.replicate 32 0 ++ suffix) = none ∧
      Checkpoint.decodeEnvelopePayloadExact xoshiroFormat (List.replicate 32 0) =
        .error .invalidPayload := by
  have hDec : ∀ s, xoshiroFormat.decode (List.replicate 32 0 ++ s) = none := fun s => by
    rw [← xoshiroRawFormat_encode_zero]
    dsimp only [xoshiroFormat, Checkpoint.Format.filterMap]
    rw [xoshiroRawFormat_boundedExact.exact.lawful Rng.Xoshiro256.zero s]
    simp only [bind, Option.bind, admitNonZeroXoshiro_zero]
  refine ⟨hDec suffix, ?_⟩
  dsimp only [Checkpoint.decodeEnvelopePayloadExact]
  have hNil := hDec []; rw [List.append_nil] at hNil; rw [hNil]
theorem trunkEnvelope_refuses_zeroRng {shape : Shape} (state : TrunkState shape) :
    let payload := (trunkStateBodyFormat shape).encode (trunkStateBody state) ++
      List.replicate 32 0
    let bytes := Checkpoint.envelopeHeaderFormat.encode
      ⟨(trunkEnvelopeSpec shape).version, (trunkEnvelopeSpec shape).schemaTag,
        payload.length.toUInt32⟩ ++ payload
    Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape) (trunkStateFormat shape) bytes =
      .error .invalidPayload := by
  dsimp only
  let bodyEnc := (trunkStateBodyFormat shape).encode (trunkStateBody state)
  let payload := bodyEnc ++ List.replicate 32 0
  have hXLen : (xoshiroFormat.encode ⟨state.rng, state.rngNonzero⟩).length = 32 := by
    dsimp only [xoshiroFormat, xoshiroRawFormat, Checkpoint.Format.filterMap,
      Checkpoint.Format.map, Checkpoint.Format.pair, Checkpoint.Codec.format]
    rw [List.length_append, List.length_append, List.length_append,
      Checkpoint.Codec.u64Codec_length, Checkpoint.Codec.u64Codec_length,
      Checkpoint.Codec.u64Codec_length, Checkpoint.Codec.u64Codec_length]
  have hPayLe : payload.length ≤ (trunkEnvelopeSpec shape).maxPayloadBytes := by
    have hPayEq : payload.length = ((trunkStateFormat shape).encode state).length := by
      change (bodyEnc ++ List.replicate 32 0).length =
        (bodyEnc ++ xoshiroFormat.encode ⟨state.rng, state.rngNonzero⟩).length
      rw [List.length_append, List.length_append, List.length_replicate, hXLen]
    rw [hPayEq]; exact trunkStateFormat_bounded_bytes shape state
  let env : Checkpoint.Envelope (trunkEnvelopeSpec shape) := ⟨payload, hPayLe⟩
  have hBytes : Checkpoint.decodeEnvelopeBytes (trunkEnvelopeSpec shape)
      ((Checkpoint.envelopeFormat (trunkEnvelopeSpec shape)).encode env) = .ok (env, []) :=
    (Checkpoint.decodeEnvelopeBytes_ok_iff (trunkEnvelopeSpec shape) _ env []).mpr (by
      rw [← List.append_nil ((Checkpoint.envelopeFormat (trunkEnvelopeSpec shape)).encode env)]
      exact (Checkpoint.envelopeFormat_exact (trunkEnvelopeSpec shape)).lawful env [])
  have hBodyDec : (trunkStateBodyFormat shape).decode payload =
      some (trunkStateBody state, List.replicate 32 0) :=
    (trunkStateBodyFormat_boundedExact shape).exact.lawful (trunkStateBody state)
      (List.replicate 32 0)
  have hZeroDec : xoshiroFormat.decode (List.replicate 32 0) = none := by
    rw [← List.append_nil (List.replicate 32 (0 : UInt8))]
    exact (xoshiroFormat_refuses_allZero []).1
  have hStateDec : (trunkStateFormat shape).decode payload = none := by
    unfold trunkStateFormat Checkpoint.Format.map Checkpoint.Format.filterMap Checkpoint.Format.pair
    simp only [hBodyDec, hZeroDec, bind, Option.bind]
  change Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape) (trunkStateFormat shape)
    ((Checkpoint.envelopeFormat (trunkEnvelopeSpec shape)).encode env) = .error .invalidPayload
  dsimp only [Checkpoint.decodeEnvelopeExact, Checkpoint.decodeEnvelopePayloadExact]
  rw [hBytes]; dsimp only [bind, Except.bind, List.isEmpty, env]; rw [hStateDec, ite_eq_left rfl]
private theorem dot64_fold_finite_bound {d : Nat}
    (weights : Vector Weight32 d) (x : Vector Binary32 d) (B : Int) (hB0 : 0 ≤ B) (hBHi : B ≤ 100)
    (hX : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ |numerical32 (x[j]'j.isLt)| ≤ (2 : ℚ) ^ B) :
    ∀ (indices : List (Fin d)) (acc : Binary64) (budget : Nat),
      acc.Finite → |numerical64 acc| ≤ (budget : ℚ) * (2 : ℚ) ^ (B + 17) →
      budget + indices.length ≤ maxDim →
      let res := indices.foldl (fun a i => dot64Step a (weights[i]'i.isLt) (x[i]'i.isLt)) acc
      res.Finite ∧
        |numerical64 res| ≤ ((budget + indices.length : Nat) : ℚ) * (2 : ℚ) ^ (B + 17)
  | [], acc, budget, hF, hA, _ => ⟨hF, hA⟩
  | idx :: rest, acc, budget, hAccFin, hAccHi, hBnd => by
    let w := weights[idx]'idx.isLt; let xi := x[idx]'idx.isLt
    have hBndS : budget + 1 ≤ 2 ^ 13 := by
      simp only [List.length_cons] at hBnd; unfold maxDim at hBnd; omega
    have hNext : (dot64Step acc w xi).Finite ∧
        |numerical64 (dot64Step acc w xi)| ≤
          ((budget + 1 : Nat) : ℚ) * (2 : ℚ) ^ (B + 17) := by
      unfold dot64Step
      by_cases hZ : w.value.magnitudeEq 0 = true
      · rw [ite_eq_left hZ]
        exact ⟨hAccFin, qtr hAccHi (by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          exact le_add_of_nonneg_right (q2_nn (B + 17)))⟩
      · rw [ite_eq_right hZ]
        have hWF := Conversion.widen_finite _ w.legal.1
        have hXF := Conversion.widen_finite _ (hX idx).1
        have hProd : |numerical64 (Conversion.widen w.value) *
            numerical64 (Conversion.widen xi)| ≤ (2 : ℚ) ^ (B + 16) := by
          rw [numerical_widen_exact _ w.legal.1, numerical_widen_exact _ (hX idx).1, abs_mul]
          exact qle (mul_le_mul (weight32_abs_le_pow16 w) (hX idx).2 (abs_nonneg _) (q2_nn 16))
            (q2_mul 16 B (B + 16) (Int.add_comm 16 B))
        have hMulFin := binary64_mul_finite_of_bound _ _ hWF hXF (B + 16) (by omega)
          (by omega) hProd
        have hMulAbs := round64_abs_le_zpow (B + 16) (by omega)
          (binary64_mul_roundNearestEven _ _ hWF hXF hMulFin)
          (rel ((congrArg _ (Rat.cast_mul (α := ℝ) _ _).symm).trans (Rat.cast_abs _).symm)
            (cast_le_zpow hProd))
        exact binary64_add_signed_linear_step acc _ hAccFin hMulFin budget 13 (B + 17)
          (by omega) (Nat.le_of_ble_eq_true rfl) (by omega) hBndS hAccHi
          (qle hMulAbs (congrArg ((2 : ℚ) ^ ·) (by omega)))
    have hRest := dot64_fold_finite_bound weights x B hB0 hBHi hX rest (dot64Step acc w xi)
      (budget + 1) hNext.1 hNext.2 (by simp only [List.length_cons] at hBnd; omega)
    exact ⟨hRest.1, qle hRest.2 (congrArg (fun k : Nat => (k : ℚ) * (2 : ℚ) ^ (B + 17))
      (by simp only [List.length_cons]; omega))⟩
private theorem dot64_finite_bound {d : Nat} (hdBound : d ≤ maxDim)
    (weights : Vector Weight32 d) (x : Vector Binary32 d) (B : Int) (hB0 : 0 ≤ B) (hBHi : B ≤ 100)
    (hX : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ |numerical32 (x[j]'j.isLt)| ≤ (2 : ℚ) ^ B) :
    (dot64 weights x).Finite ∧ |numerical64 (dot64 weights x)| ≤ (2 : ℚ) ^ (B + 30) :=
  let hF := dot64_fold_finite_bound weights x B hB0 hBHi hX (List.finRange d) zero64 0
    zero64_finite (qel ((congrArg _ zero64_numerical).trans abs_zero)
      (le_of_eq ((congrArg (· * _) Nat.cast_zero).trans (zero_mul _)).symm))
    (by rw [List.length_finRange, Nat.zero_add]; exact hdBound)
  ⟨hF.1, qtr (qle hF.2 (congrArg (fun k : Nat => (k : ℚ) * (2 : ℚ) ^ (B + 17))
      ((Nat.zero_add _).trans (List.length_finRange (n := d)))))
    (qle (mul_le_mul_of_nonneg_right (cast_le_pow13_rat hdBound) (q2_nn (B + 17)))
      (q2_mul 13 (B + 17) (B + 30) (by omega)))⟩
private theorem affine_narrow_finite (acc : Binary64) (bias : Weight32) (L : Int)
    (hLo : 16 ≤ L) (hHi : L ≤ 125) (hAccFin : acc.Finite)
    (hAccAbs : |numerical64 acc| ≤ (2 : ℚ) ^ L) :
    let res := Conversion.narrow (acc.add (Conversion.widen bias.value))
    res.Finite ∧ |numerical32 res| ≤ (2 : ℚ) ^ (L + 1) :=
  let hBF := Conversion.widen_finite bias.value bias.legal.1
  let hSumB : |numerical64 acc + numerical64 (Conversion.widen bias.value)| ≤ (2 : ℚ) ^ (L + 1) :=
    qel (congrArg (fun q => |numerical64 acc + q|) (numerical_widen_exact bias.value bias.legal.1))
      (qle (qtr (abs_add_le _ _) (qadd hAccAbs
        (qtr (weight32_abs_le_pow16 bias) (zpow_le_zpow_right₀ one_le_two hLo))))
        ((two_mul _).symm.trans (q2_succ L).symm))
  let hAddFin := binary64_add_finite_of_bound acc _ hAccFin hBF (L + 1) (by omega) (by omega) hSumB
  let hAddAbsR : |(numerical64 (acc.add (Conversion.widen bias.value)) : ℝ)| ≤ (2 : ℝ) ^ (L + 1) :=
    rel (Rat.cast_abs _).symm (cast_le_zpow (round64_abs_le_zpow (L + 1) (by omega)
      (binary64_add_roundNearestEven acc _ hAccFin hBF hAddFin)
      (rel ((congrArg _ (Rat.cast_add (α := ℝ) _ _).symm).trans (Rat.cast_abs _).symm)
        (cast_le_zpow hSumB))))
  let hNarrowFin := narrow_finite_of_abs_lt _ hAddFin
    (lt_of_le_of_lt hAddAbsR (zpow_le_binary32_thresh (L + 1) (by omega)))
  ⟨hNarrowFin, round32_abs_le_zpow (L + 1) (by omega)
    (narrow_roundNearestEven _ hAddFin hNarrowFin) hAddAbsR⟩
private theorem activation_apply_finite_bound (act : Activation) (pre : Binary32)
    (hPre : pre.Finite) :
    (act.apply pre).Finite ∧ |numerical32 (act.apply pre)| ≤ (2 : ℚ) ^ (0 : Int) :=
  match act with
  | .tanh =>
    ⟨tanh_finite pre hPre, qle (abs_le.mpr (tanh_bounds pre hPre)) (zpow_zero (2 : ℚ)).symm⟩
  | .sigmoid =>
    let hB := sigmoid_bounds pre hPre
    ⟨sigmoid_finite pre hPre,
     qle (abs_le.mpr ⟨qtr (neg_nonpos.mpr zero_le_one) hB.1, hB.2⟩) (zpow_zero (2 : ℚ)).symm⟩
theorem compactTrunk_forwardWithCache_finite {shape : Shape} (config : Config)
    (state : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (hFin : ∀ j : Fin shape.inputDim, (x[j]'j.isLt).Finite) :
    let cache := forwardWithCache config state x
    (∀ j : Fin shape.inputDim, (cache.xNorm[j]'j.isLt).Finite) ∧
    (∀ i : Fin shape.hiddenDim,
      (cache.hidden[i]'i.isLt).Finite ∧ |numerical32 (cache.hidden[i]'i.isLt)| ≤ 1) ∧
    (∀ k : Fin shape.outputDim,
      (cache.output[k]'k.isLt).Finite ∧
        |numerical32 (cache.output[k]'k.isLt)| ≤ (2 : ℚ) ^ (31 : Int)) := by
  have hXNorm : ∀ j : Fin shape.inputDim,
      ((rmsNorm x shape.inputPos config.rmsEps)[j]'j.isLt).Finite ∧
      |numerical32 ((rmsNorm x shape.inputPos config.rmsEps)[j]'j.isLt)| ≤ (2 : ℚ) ^ (90 : Int) :=
    fun j => rmsNorm_output_finite_bound shape.inputPos shape.inputBound x hFin config.rmsEps j
  have hHid : ∀ i : Fin shape.hiddenDim,
      ((forwardWithCache config state x).hidden[i]'i.isLt).Finite ∧
        |numerical32 ((forwardWithCache config state x).hidden[i]'i.isLt)| ≤
          (2 : ℚ) ^ (0 : Int) := fun i => by
    have hDot := dot64_finite_bound shape.inputBound (state.wIn[i]'i.isLt)
      (rmsNorm x shape.inputPos config.rmsEps) 90 ile ile hXNorm
    have hPre := (affine_narrow_finite _ (state.bHidden[i]'i.isLt) 120 ile ile hDot.1 hDot.2).1
    have hAct := activation_apply_finite_bound config.activation _ hPre
    dsimp only [forwardWithCache]; rw [vget_ofFn]; exact hAct
  refine ⟨fun j => (hXNorm j).1,
    fun i => ⟨(hHid i).1, qle (hHid i).2 (zpow_zero (2 : ℚ))⟩, fun k => ?_⟩
  have hDot := dot64_finite_bound shape.hiddenBound (state.wOut[k]'k.isLt)
    (forwardWithCache config state x).hidden 0 ile ile hHid
  have hOut := affine_narrow_finite _ (state.bOut[k]'k.isLt) 30 ile ile hDot.1 hDot.2
  dsimp only [forwardWithCache] at hOut ⊢; rw [vget_ofFn]; exact hOut
theorem compactTrunk_forward_finite {shape : Shape} (config : Config)
    (state : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (hFin : ∀ j : Fin shape.inputDim, (x[j]'j.isLt).Finite) (k : Fin shape.outputDim) :
    ((forward config state x)[k]'k.isLt).Finite :=
  ((compactTrunk_forwardWithCache_finite config state x hFin).2.2 k).1
def TrunkStateAllFinite {shape : Shape} (state : TrunkState shape) : Prop :=
  (∀ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim),
    ((state.wIn[i]'i.isLt)[j]'j.isLt).value.Finite) ∧
  (∀ i : Fin shape.hiddenDim, (state.bHidden[i]'i.isLt).value.Finite) ∧
  (∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
    ((state.wOut[k]'k.isLt)[i]'i.isLt).value.Finite) ∧
  (∀ k : Fin shape.outputDim, (state.bOut[k]'k.isLt).value.Finite) ∧
  (∀ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim),
    ((state.eIn[i]'i.isLt)[j]'j.isLt).value.Finite) ∧
  (∀ i : Fin shape.hiddenDim, (state.eBias[i]'i.isLt).value.Finite) ∧
  (∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
    ((state.eOut[k]'k.isLt)[i]'i.isLt).value.Finite) ∧
  (∀ k : Fin shape.outputDim, (state.eOutBias[k]'k.isLt).value.Finite) ∧
  (∀ i : Fin shape.hiddenDim, (state.utility[i]'i.isLt).value.Finite) ∧
  state.replacementAcc.value.Finite ∧ state.rng ≠ .zero
theorem trunkState_allFinite {shape : Shape} (state : TrunkState shape) :
    TrunkStateAllFinite state :=
  ⟨fun i j => ((state.wIn[i]'i.isLt)[j]'j.isLt).legal.1,
   fun i => (state.bHidden[i]'i.isLt).legal.1,
   fun k i => ((state.wOut[k]'k.isLt)[i]'i.isLt).legal.1,
   fun k => (state.bOut[k]'k.isLt).legal.1,
   fun i j => ((state.eIn[i]'i.isLt)[j]'j.isLt).legal.1,
   fun i => (state.eBias[i]'i.isLt).legal.1,
   fun k i => ((state.eOut[k]'k.isLt)[i]'i.isLt).legal.1,
   fun k => (state.eOutBias[k]'k.isLt).legal.1,
   fun i => (state.utility[i]'i.isLt).legal.1,
   state.replacementAcc.legal.1, state.rngNonzero⟩
theorem compactTrunk_step_finite {shape : Shape} (config : Config)
    (state : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (outputGrad : Vector Binary32 shape.outputDim) (tdError : Binary32)
    (hFin : ∀ j : Fin shape.inputDim, (x[j]'j.isLt).Finite) :
    let res := step config state x outputGrad tdError
    (∀ k : Fin shape.outputDim, (res.1.output[k]'k.isLt).Finite) ∧
    (∀ i : Fin shape.hiddenDim, (res.1.hidden[i]'i.isLt).Finite) ∧
    res.1.alphaEff.Finite ∧
    TrunkStateAllFinite res.2 := by
  dsimp only
  have hFwd := compactTrunk_forwardWithCache_finite config state x hFin
  obtain ⟨hOut, hHid, eIn1, eBias1, eOut1, eOutBias1, hAlphaEq⟩ :=
    step_output_eq config state x outputGrad tdError
  have hTr := tracesL1_finite_and_nonneg eIn1 eBias1 eOut1 eOutBias1
  refine ⟨fun k => by rw [hOut]; exact (hFwd.2.2 k).1,
    fun i => by rw [hHid]; exact (hFwd.2.1 i).1, ?_, trunkState_allFinite _⟩
  rw [hAlphaEq]
  exact (obgdEffectiveStep_finite_and_bounds config.stepSize config.obgdKappa tdError _
    hTr.1 hTr.2.1 hTr.2.2).1

end AcornVerif.V2.CompactTrunk
