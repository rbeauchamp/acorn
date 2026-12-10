module

public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.DiagonalRtu
public import AcornVerif.PortableExpError

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Dyn

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError AcornVerif.PortableExpError
open AcornVerif.V2.DiagonalRtu
open AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format)
open Float.Model.UnpackedFloat

private theorem qtr {a b c : ℚ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem qadd {a b c d : ℚ} : a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
private theorem qmul_l {a b c : ℚ} : a ≤ b → 0 ≤ c → c * a ≤ c * b := mul_le_mul_of_nonneg_left
private theorem qmul_r {a b c : ℚ} : a ≤ b → 0 ≤ c → a * c ≤ b * c := mul_le_mul_of_nonneg_right
private theorem rtr {a b c : ℝ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem rel {a b c : ℝ} : a = b → b ≤ c → a ≤ c := le_of_eq_of_le
private theorem rle {a b c : ℝ} : a ≤ b → b = c → a ≤ c := le_of_le_of_eq
private theorem radd {a b c d : ℝ} : a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
private theorem rsub_r {a b : ℝ} (h : a ≤ b) (c : ℝ) : a - c ≤ b - c := sub_le_sub_right h c
private theorem rsub_l {a b : ℝ} (h : a ≤ b) (c : ℝ) : c - b ≤ c - a := sub_le_sub_left h c
private theorem rmul_l {a b c : ℝ} : a ≤ b → 0 ≤ c → c * a ≤ c * b := mul_le_mul_of_nonneg_left
private theorem rmul_r {a b c : ℝ} : a ≤ b → 0 ≤ c → a * c ≤ b * c := mul_le_mul_of_nonneg_right
private theorem rdiv_r {a b c : ℝ} : a ≤ b → 0 ≤ c → a / c ≤ b / c := div_le_div_of_nonneg_right
private theorem rpow_l {a b : ℝ} : 0 ≤ a → a ≤ b → ∀ n : Nat, a ^ n ≤ b ^ n := pow_le_pow_left₀
private theorem rdiv_nn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a / b := div_nonneg
private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := (Rat.cast_le (K := ℝ)).mpr h
private theorem q_nn_to_r {a : ℚ} (h : 0 ≤ a) : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr h
private theorem q_pos_to_r {a : ℚ} (h : 0 < a) : (0 : ℝ) < (a : ℝ) := Rat.cast_pos.mpr h
private theorem rc_1 : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
private theorem rc_add (a b : ℚ) : ((a + b : ℚ) : ℝ) = (a : ℝ) + (b : ℝ) := Rat.cast_add a b
private theorem rc_sub (a b : ℚ) : ((a - b : ℚ) : ℝ) = (a : ℝ) - (b : ℝ) := Rat.cast_sub a b
private theorem rc_mul (a b : ℚ) : ((a * b : ℚ) : ℝ) = (a : ℝ) * (b : ℝ) := Rat.cast_mul a b
private theorem rc_div (a b : ℚ) : ((a / b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := Rat.cast_div a b
private theorem rc_pow (a : ℚ) (n : Nat) : ((a ^ n : ℚ) : ℝ) = (a : ℝ) ^ n := Rat.cast_pow a n
private theorem nc_le {a b : Nat} : a ≤ b → (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr
private theorem nc_lt {a b : Nat} : a < b → (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr
private theorem nc_pos {a : Nat} : 0 < a → (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr
private theorem nc_nn (a : Nat) : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
private theorem nc_add (a b : Nat) : ((a + b : Nat) : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
private theorem nc_mul (a b : Nat) : ((a * b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := Nat.cast_mul a b
private theorem nc_pow (a n : Nat) : ((a ^ n : Nat) : ℝ) = (a : ℝ) ^ n := Nat.cast_pow a n

private theorem dynK1 :
    ((((0 : ℚ) ≤ 2 ∧ (0 : ℚ) ≤ 6) ∧ ((0 : ℚ) ≤ 24 ∧ (0 : ℚ) < 1000)) ∧
     (((0 : ℚ) ≤ 2707 / 1000 ∧ (0 : ℚ) ≤ 12840 / 10000) ∧
      ((0 : ℚ) ≤ 12841 / 10000 ∧ (12840 / 10000 : ℚ) ^ 4 ≤ 27182818283 / 10000000000))) ∧
    ((((27182818286 / 10000000000 : ℚ) ≤ (12841 / 10000) ^ 4 ∧
       (2707 / 1000 : ℚ) ≤ 27182818283 / 10000000000) ∧
      ((27182818286 / 10000000000 : ℚ) ≤ 2730 / 1000 ∧
       (1 / 137438953472 : ℚ) ≤ 1 / 1000000000)) ∧
     (((0 : ℚ) ≤ 16 ∧ (0 : ℚ) ≤ 32) ∧
      ((0 : ℚ) ≤ 8 ∧ (1 / 1000000000 : ℚ) ≤ 1 / 1000000))) := by decide +kernel

private theorem dynK2 :
    (((((134 / 1000 : ℚ) * (746 / 100) ≤ 1 ∧ 1 ≤ (137 / 1000 : ℚ) * (732 / 100)) ∧
       ((732 / 100 : ℚ) ≤ (2707 / 1000) ^ 2 ∧ (2730 / 1000 : ℚ) ^ 2 ≤ 746 / 100)) ∧
      (((0 : ℚ) < 134 / 1000 ∧ (0 : ℚ) < 137 / 1000) ∧ ((-104 : ℚ) ≤ -5 ∧ (0 : ℚ) ≤ 89))) ∧
     ((((0 : ℚ) ≤ 1 / 1000000000 ∧ (1 / 1000000000 : ℚ) ≤ 1 / 100000000) ∧
       ((0 : ℚ) ≤ 1339 / 10000 ∧ (1371 / 10000 : ℚ) ≤ 14 / 100)) ∧
      (((1371 / 10000 : ℚ) ≤ 32768 ∧ (1371 / 10000 : ℚ) ≤ 1) ∧
       ((1334 / 10000 : ℚ) ≤ 1339 / 10000 - (14 / 100) ^ 3 / 6 ∧
        (9902 / 10000 : ℚ) ≤ 1 - (14 / 100) ^ 2 / 2)))) ∧
    (((((0 : ℚ) ≤ 1334 / 10000 ∧ (1 : ℚ) - (1334 / 10000) ^ 2 ≤ (992 / 1000) ^ 2) ∧
       ((0 : ℚ) ≤ 992 / 1000 ∧ (990 / 1000 : ℚ) + 1 / 100000000 ≤ 9902 / 10000)) ∧
      (((992 / 1000 : ℚ) ≤ 993 / 1000 - 1 / 100000000 ∧
        (133 / 1000 : ℚ) + 1 / 100000000 ≤ 1334 / 10000) ∧
       ((1371 / 10000 : ℚ) ≤ 138 / 1000 - 1 / 100000000 ∧ (0 : ℚ) ≤ 990 / 1000))) ∧
     ((((0 : ℚ) ≤ 993 / 1000 ∧ (1 : ℚ) * (993 / 1000) ≤ 65536) ∧
       ((0 : ℚ) ≤ 133 / 1000 ∧ (0 : ℚ) ≤ 138 / 1000 ∧ (1 : ℚ) * (138 / 1000) ≤ 65536)) ∧
      (((2 : ℚ) * 5 ≤ 65536 ∧ (2 : ℚ) ^ (-41 : Int) * (137 / 1000) ≤ 1 / 1000000000) ∧
       ((1339 / 10000 : ℚ) + 1 / 1000000000 ≤ 134 / 1000 ∧
        (137 / 1000 : ℚ) ≤ 1371 / 10000 - 1 / 1000000000 ∧
        (1 / 2 + (2 : ℚ) ^ (-14 : Int)) * (2 : ℚ) ^ (-23 : Int) ≤ 1 / 1000000)))) := by
  decide +kernel

private theorem r_0_le_2 : (0 : ℝ) ≤ 2 :=
  rle (q_nn_to_r dynK1.1.1.1.1) (Rat.cast_ofNat (α := ℝ) 2)

private theorem r_0_le_6 : (0 : ℝ) ≤ 6 :=
  rle (q_nn_to_r dynK1.1.1.1.2) (Rat.cast_ofNat (α := ℝ) 6)

private theorem r_0_le_8 : (0 : ℝ) ≤ 8 :=
  rle (q_nn_to_r dynK1.2.2.2.1) (Rat.cast_ofNat (α := ℝ) 8)

private theorem r_0_le_16 : (0 : ℝ) ≤ 16 :=
  rle (q_nn_to_r dynK1.2.2.1.1) (Rat.cast_ofNat (α := ℝ) 16)

private theorem r_0_le_24 : (0 : ℝ) ≤ 24 :=
  rle (q_nn_to_r dynK1.1.1.2.1) (Rat.cast_ofNat (α := ℝ) 24)

private theorem r_0_le_32 : (0 : ℝ) ≤ 32 :=
  rle (q_nn_to_r dynK1.2.2.1.2) (Rat.cast_ofNat (α := ℝ) 32)

private theorem r_0_lt_1000 : (0 : ℝ) < 1000 := by
  simpa only [Rat.cast_ofNat] using q_pos_to_r dynK1.1.1.2.2

private theorem r_0_le_1000 : (0 : ℝ) ≤ 1000 := le_of_lt r_0_lt_1000

private theorem r_24e12_pos : (0 : ℝ) < ((24 * 1000 ^ 4 : Nat) : ℝ) := nc_pos (by decide)

private theorem r_zpow_cast (n : Int) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n :=
  (Rat.cast_zpow (2 : ℚ) n).trans (congrArg (· ^ n) (Rat.cast_ofNat (α := ℝ) 2))

private theorem r_cast_mul_zpow_le {k : Int} {a b : ℚ} (h : (2 : ℚ) ^ k * a ≤ b) :
    (2 : ℝ) ^ k * (a : ℝ) ≤ (b : ℝ) := by
  have hR := q_le_to_r h; rwa [rc_mul, r_zpow_cast] at hR

private theorem r_mul_div_nat {n m : Nat} (hn : (n : ℝ) ≠ 0) (x : ℝ) :
    (n : ℝ) * (x / ((n * m : Nat) : ℝ)) = x / (m : ℝ) := by
  rw [nc_mul, mul_div_assoc', mul_div_mul_left _ _ hn]

private theorem r_mul_div_self_nat {n : Nat} (hn : (n : ℝ) ≠ 0) (x : ℝ) :
    (n : ℝ) * (x / (n : ℝ)) = x := mul_div_cancel₀ _ hn

private theorem r_exp_pow_step {a b : ℚ} {x y : ℝ} (k : Nat)
    (ha : 0 ≤ a) (h : (a : ℝ) ≤ Real.exp x) (hab : b ≤ a ^ k) (hxy : (k : ℝ) * x = y) :
    (b : ℝ) ≤ Real.exp y :=
  rtr (q_le_to_r hab) (rle (rel (rc_pow a k) (rpow_l (q_nn_to_r ha) h k))
    ((Real.exp_nat_mul x k).symm.trans (congrArg Real.exp hxy)))

private theorem nonneg_of_hasDerivAt_nonneg (f : ℝ → ℝ) {f' : ℝ → ℝ} {a : ℝ}
    (h0 : 0 ≤ f 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hnn : ∀ x, 0 < x → 0 ≤ f' x) (ha : 0 ≤ a) : 0 ≤ f a :=
  rtr h0 (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x).deriv]; exact hnn x (by rwa [interior_Ici] at hx))
    (le_refl (0 : ℝ)) ha ha)

private theorem hasDerivAt_sq_div2 (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
  have h := (hasDerivAt_pow 2 x).div_const 2
  rwa [Nat.cast_ofNat, pow_one, mul_div_cancel_left₀ x two_ne_zero] at h

private theorem hasDerivAt_cu_div6 (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
  have h3' : ((3 : Nat) : ℝ) * x ^ (3 - 1) / 6 = x ^ 2 / 2 := by
    have h6 : (6 : ℝ) = 3 * 2 := by
      change ((6 : Nat) : ℝ) = ((3 : Nat) : ℝ) * ((2 : Nat) : ℝ); rw [← nc_mul]
    rw [Nat.cast_ofNat, h6, mul_div_mul_left _ _ three_ne_zero]
  have h := (hasDerivAt_pow 3 x).div_const 6; rwa [h3'] at h

private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl

private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl

private theorem negate64_magnitude (x : Binary64) : x.negate.magnitude = x.magnitude := by
  unfold Binary64.negate Binary64.magnitude
  rw [UInt64.toNat_and, UInt64.toNat_xor]
  change ((x.bits.toNat ^^^ 2 ^ 63) &&& (2 ^ 63 - 1)) = (x.bits.toNat &&& (2 ^ 63 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]

theorem binary64_negate_finite (x : Binary64) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7ff0000000000000; rw [negate64_magnitude]; exact hx

private theorem nat_lt_2_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ j =>
      exact absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))))

theorem binary64_negate_numerical (x : Binary64) (hx : x.Finite) :
    numerical64 x.negate = -numerical64 x := by
  have hsb : unpackSign (spec := Format.binary64) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary64) x.bits.toBitVec ^^^ 1#1 := by
    have hDivLt : x.bits.toNat / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul (x.bits.toNat_lt)
    apply BitVec.eq_of_toNat_eq
    change ((x.bits.toNat ^^^ 2 ^ 63) >>> 63) % 2 = ((x.bits.toNat >>> 63) % 2) ^^^ 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow,
      Nat.div_self (Nat.two_pow_pos 63)]
    rcases nat_lt_2_cases hDivLt with h | h <;> (rw [h]; rfl)
  have hMagU : Conversion.magnitudeUnits64 x.negate = Conversion.magnitudeUnits64 x := by
    unfold Conversion.magnitudeUnits64; rw [negate64_magnitude]
  rw [numerical64_units x.negate (binary64_negate_finite x hx), numerical64_units x hx, hMagU, hsb]
  cases unpackSign (spec := Format.binary64) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    rcases nat_lt_2_cases s.isLt with h0 | h1
    · have hX : (0#1 ^^^ 1#1 : BitVec 1) = 1#1 := rfl
      rw [show BitVec.ofFin s = 0#1 from BitVec.eq_of_toNat_eq h0, hX, signOfBitVec0, signOfBitVec1]
      change (-1 : ℚ) * _ * _ = -((1 : ℚ) * _ * _)
      rw [neg_one_mul, one_mul, neg_mul]
    · have hX : (1#1 ^^^ 1#1 : BitVec 1) = 0#1 := rfl
      rw [show BitVec.ofFin s = 1#1 from BitVec.eq_of_toNat_eq h1, hX, signOfBitVec0, signOfBitVec1]
      change (1 : ℚ) * _ * _ = -((-1 : ℚ) * _ * _)
      rw [neg_one_mul, one_mul, neg_mul, neg_neg]

theorem q_abs_ge_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  exact qtr (sub_le_sub_right hy e) (sub_le_comm.mp (qtr h1 hSub))

theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  qtr (sub_le_iff_le_add'.mp (qtr (abs_sub_abs_le_abs_sub x y) hSub)) (qadd hy le_rfl)

theorem r_abs_ge_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  exact rtr (rsub_r hy e) (sub_le_comm.mp (rtr h1 hSub))

theorem r_abs_le_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  rtr (sub_le_iff_le_add'.mp (rtr (abs_sub_abs_le_abs_sub x y) hSub)) (radd hy le_rfl)

private theorem exp_one_d9_q :
    ((27182818283 / 10000000000 : ℚ) : ℝ) ≤ Real.exp 1 ∧
    Real.exp 1 ≤ ((27182818286 / 10000000000 : ℚ) : ℝ) :=
  ⟨rtr (by norm_num) (le_of_lt Real.exp_one_gt_d9),
    rtr (le_of_lt Real.exp_one_lt_d9) (by norm_num)⟩

private theorem exp_one_tight :
    ((2707 / 1000 : ℚ) : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ ((2730 / 1000 : ℚ) : ℝ) :=
  ⟨rtr (q_le_to_r dynK1.2.1.1.2) exp_one_d9_q.1,
    rtr exp_one_d9_q.2 (q_le_to_r dynK1.2.1.2.1)⟩

private theorem exp_neg_nat_tight (k : Nat) (lo hi pLo pHi : ℚ)
    (hPLo : pLo ≤ (2707 / 1000 : ℚ) ^ k) (hPHi : (2730 / 1000 : ℚ) ^ k ≤ pHi)
    (hLoPos : 0 < lo) (hHiPos : 0 < hi)
    (hLoChk : lo * pHi ≤ 1) (hHiChk : 1 ≤ hi * pLo) :
    (lo : ℝ) ≤ Real.exp (-(k : ℝ)) ∧ Real.exp (-(k : ℝ)) ≤ (hi : ℝ) := by
  have h1 := exp_one_tight
  have hPowLo : (pLo : ℝ) ≤ Real.exp (k : ℝ) :=
    r_exp_pow_step k dynK1.1.2.1.1 h1.1 hPLo (mul_one (k : ℝ))
  have hPowHi : Real.exp (k : ℝ) ≤ (pHi : ℝ) := by
    have hP := rpow_l (le_of_lt (Real.exp_pos 1)) h1.2 k
    rw [← Real.exp_nat_mul, mul_one, ← rc_pow] at hP
    exact rtr hP (q_le_to_r hPHi)
  constructor
  · rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    have hC := q_le_to_r hLoChk; rw [rc_mul, rc_1] at hC
    exact rtr (rmul_l hPowHi (le_of_lt (q_pos_to_r hLoPos))) hC
  · rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hC := q_le_to_r hHiChk; rw [rc_mul, rc_1] at hC
    exact rtr hC (rmul_l hPowLo (le_of_lt (q_pos_to_r hHiPos)))

private theorem exp_quarter_tight :
    ((12840 / 10000 : ℚ) : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
    Real.exp (1 / 4 : ℝ) ≤ ((12841 / 10000 : ℚ) : ℝ) := by
  have hPowEq : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ four_ne_zero]
  have h1Lo : ((12840 / 10000 : ℚ) : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := by
    rw [hPowEq, ← rc_pow]; exact rtr (q_le_to_r dynK1.1.2.2.2) exp_one_d9_q.1
  have h1Hi : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ ((12841 / 10000 : ℚ) : ℝ) ^ 4 := by
    rw [hPowEq, ← rc_pow]; exact rtr exp_one_d9_q.2 (q_le_to_r dynK1.2.1.1.1)
  exact ⟨le_of_pow_le_pow_left₀ (by decide) (le_of_lt (Real.exp_pos _)) h1Lo,
    le_of_pow_le_pow_left₀ (by decide) (q_nn_to_r dynK1.1.2.2.1) h1Hi⟩

private theorem exp_quarter_pos_tight (k : Nat) (eLo eHi : ℚ)
    (hLo : eLo ≤ (12840 / 10000 : ℚ) ^ k) (hHi : (12841 / 10000 : ℚ) ^ k ≤ eHi) :
    (eLo : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ∧
    Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (eHi : ℝ) := by
  have hq := exp_quarter_tight
  have hEq : Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) = (Real.exp (1 / 4 : ℝ)) ^ k := by
    rw [← Real.exp_nat_mul, rc_div, Rat.cast_natCast, Rat.cast_ofNat, mul_one_div]
  rw [hEq]
  constructor
  · have hP := rpow_l (q_nn_to_r dynK1.1.2.1.2) hq.1 k
    rw [← rc_pow] at hP; exact rtr (q_le_to_r hLo) hP
  · have hP := rpow_l (le_of_lt (Real.exp_pos _)) hq.2 k
    rw [← rc_pow] at hP; exact rtr hP (q_le_to_r hHi)

private theorem exp_quarter_neg_tight (k : Nat) (eLo eHi : ℚ)
    (hLoPos : 0 < eLo) (hHiPos : 0 < eHi)
    (hLo : eLo * (12841 / 10000 : ℚ) ^ k ≤ 1)
    (hHi : 1 ≤ eHi * (12840 / 10000 : ℚ) ^ k) :
    (eLo : ℝ) ≤ Real.exp ((-((k : ℚ) / 4) : ℚ) : ℝ) ∧
    Real.exp ((-((k : ℚ) / 4) : ℚ) : ℝ) ≤ (eHi : ℝ) := by
  have hPos := exp_quarter_pos_tight k ((12840 / 10000 : ℚ) ^ k) ((12841 / 10000 : ℚ) ^ k)
    le_rfl le_rfl
  rw [Rat.cast_neg, Real.exp_neg, inv_eq_one_div]
  constructor
  · rw [le_div_iff₀ (Real.exp_pos _)]
    have hC := q_le_to_r hLo; rw [rc_mul, rc_1] at hC
    exact rtr (rmul_l hPos.2 (le_of_lt (q_pos_to_r hLoPos))) hC
  · rw [div_le_iff₀ (Real.exp_pos _)]
    have hC := q_le_to_r hHi; rw [rc_mul, rc_1] at hC
    exact rtr hC (rmul_l hPos.1 (le_of_lt (q_pos_to_r hHiPos)))

private theorem exp_neg_taylor2_ge {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 :=
  sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg (fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x))
    (by rw [neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_div, sub_zero, add_zero, sub_self])
    (fun x => (((hasDerivAt_id' x).const_sub 1).add (hasDerivAt_sq_div2 x)).sub
      (hasDerivAt_id' x).neg.exp)
    (fun x _ => by
      have h1 := sub_nonneg.mpr (Real.add_one_le_exp (-x))
      rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_neg_eq_add,
        ← mul_neg_one (Real.exp _), add_comm x (-1)] at h1
      exact h1)
    hy)

theorem exp_neg_taylor3_le {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) :=
  sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg
    (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
    (by rw [neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_pow three_ne_zero, zero_div,
      zero_div, sub_zero, add_zero, sub_zero, sub_self])
    (fun x => (hasDerivAt_id' x).neg.exp.sub
      ((((hasDerivAt_id' x).const_sub 1).add (hasDerivAt_sq_div2 x)).sub (hasDerivAt_cu_div6 x)))
    (fun x hx => by
      have h1 := sub_nonneg.mpr (exp_neg_taylor2_ge (le_of_lt hx))
      have hEq : Real.exp (-x) * -1 - (-1 + x - x ^ 2 / 2) =
          1 - x + x ^ 2 / 2 - Real.exp (-x) := by
        rw [mul_neg_one, sub_eq_add_neg, neg_sub, sub_eq_add_neg (x ^ 2 / 2), neg_add, neg_neg,
          add_comm (x ^ 2 / 2), ← sub_eq_add_neg (1 : ℝ), add_comm (-Real.exp (-x)),
          ← sub_eq_add_neg]
      change 0 ≤ Real.exp (-x) * -1 - (-1 + x - x ^ 2 / 2)
      rwa [hEq])
    hy)

private theorem exp_neg2_tight :
    ((134 / 1000 : ℚ) : ℝ) ≤ Real.exp (-2 : ℝ) ∧ Real.exp (-2 : ℝ) ≤ ((137 / 1000 : ℚ) : ℝ) := by
  have h := exp_neg_nat_tight 2 (134 / 1000) (137 / 1000) (732 / 100) (746 / 100)
    dynK2.1.1.1.2.1 dynK2.1.1.1.2.2 dynK2.1.1.2.1.1 dynK2.1.1.2.1.2
    dynK2.1.1.1.1.1 dynK2.1.1.1.1.2
  rw [Nat.cast_ofNat] at h; exact h

private theorem sin_cos_small_bounds {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    1 - t ^ 2 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 ∧
      t - t ^ 3 / 6 ≤ Real.sin t ∧ Real.sin t ≤ t := by
  have hCosGe : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu =>
    sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg (fun x => Real.cos x - (1 - x ^ 2 / 2))
      (by rw [Real.cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self])
      (fun x => (Real.hasDerivAt_cos x).sub ((hasDerivAt_sq_div2 x).const_sub 1))
      (fun x hx => by
        rw [sub_neg_eq_add, neg_add_eq_sub]; exact sub_nonneg.mpr (Real.sin_le (le_of_lt hx)))
      hu)
  have hSinGe : t - t ^ 3 / 6 ≤ Real.sin t :=
    sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg (fun x => Real.sin x - (x - x ^ 3 / 6))
      (by rw [Real.sin_zero, zero_pow three_ne_zero, zero_div, sub_self, sub_self])
      (fun x => (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub (hasDerivAt_cu_div6 x)))
      (fun x hx => sub_nonneg.mpr (hCosGe x (le_of_lt hx)))
      ht0)
  exact ⟨hCosGe t ht0, Real.cos_le_one t, hSinGe, Real.sin_le ht0⟩

private theorem q_le_of_r_abs {x lo e : ℚ} {y : ℝ}
    (hErr : |(x : ℝ) - y| ≤ (e : ℝ)) (hLo : ((lo + e : ℚ) : ℝ) ≤ y) : lo ≤ x := by
  rw [rc_add] at hLo
  have h1 : y - (e : ℝ) ≤ (x : ℝ) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hErr).1
  exact (Rat.cast_le (K := ℝ)).mp (rtr (le_sub_iff_add_le.mpr hLo) h1)

private theorem q_ge_of_r_abs {x hi e : ℚ} {y : ℝ}
    (hErr : |(x : ℝ) - y| ≤ (e : ℝ)) (hHi : y ≤ ((hi - e : ℚ) : ℝ)) : x ≤ hi := by
  rw [rc_sub] at hHi
  exact (Rat.cast_le (K := ℝ)).mp
    (rtr (sub_le_iff_le_add'.mp (abs_le.mp hErr).2) (le_sub_iff_add_le.mp hHi))

private theorem exp_neg_le_inv_of_le {x c : ℝ} (hc : 0 < c) (h : c ≤ Real.exp x) :
    Real.exp (-x) ≤ 1 / c := by
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le hc h

private theorem b64_mul_pos_interval (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (lo hi : ℚ) {aLo aHi bLo bHi : ℚ}
    (ha0 : 0 ≤ aLo) (hb0 : 0 ≤ bLo)
    (haLo : aLo ≤ numerical64 a) (haHi : numerical64 a ≤ aHi)
    (hbLo : bLo ≤ numerical64 b) (hbHi : numerical64 b ≤ bHi)
    (hProd : aHi * bHi ≤ 65536)
    (hLo : lo + 1 / 1000000000 ≤ aLo * bLo)
    (hHi : aHi * bHi + 1 / 1000000000 ≤ hi) :
    (a.mul b).Finite ∧ lo ≤ numerical64 (a.mul b) ∧ numerical64 (a.mul b) ≤ hi := by
  have haNN : 0 ≤ numerical64 a := qtr ha0 haLo
  have hbNN : 0 ≤ numerical64 b := qtr hb0 hbLo
  have hMHi : numerical64 a * numerical64 b ≤ aHi * bHi :=
    mul_le_mul haHi hbHi hbNN (qtr haNN haHi)
  have hMLo : aLo * bLo ≤ numerical64 a * numerical64 b := mul_le_mul haLo hbLo hb0 haNN
  have hM := binary64_mul_finite_error a b ha hb
    (by rw [abs_of_nonneg (mul_nonneg haNN hbNN)]; exact qtr hMHi hProd)
  have hB := abs_le.mp (qtr hM.2 dynK1.2.1.2.2)
  have h1 : numerical64 a * numerical64 b - 1 / 1000000000 ≤ numerical64 (a.mul b) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hB.1
  exact ⟨hM.1, qtr (le_sub_iff_add_le.mpr (qtr hLo hMLo)) h1,
    qtr (sub_le_iff_le_add'.mp hB.2) (qtr (qadd hMHi le_rfl) hHi)⟩

private theorem exp_taylor4_ge (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change (((x ^ 0 / ((Nat.factorial 0 : Nat) : ℝ) + x ^ 1 / ((Nat.factorial 1 : Nat) : ℝ)) +
    x ^ 2 / ((Nat.factorial 2 : Nat) : ℝ)) + x ^ 3 / ((Nat.factorial 3 : Nat) : ℝ)) +
    x ^ 4 / ((Nat.factorial 4 : Nat) : ℝ) ≤ Real.exp x at h
  have hf2 : ((Nat.factorial 2 : Nat) : ℝ) = 2 := by
    change ((2 : Nat) : ℝ) = 2; exact Nat.cast_ofNat
  have hf3 : ((Nat.factorial 3 : Nat) : ℝ) = 6 := by
    change ((6 : Nat) : ℝ) = 6; exact Nat.cast_ofNat
  have hf4 : ((Nat.factorial 4 : Nat) : ℝ) = 24 := by
    change ((24 : Nat) : ℝ) = 24; exact Nat.cast_ofNat
  rw [show ((Nat.factorial 0 : Nat) : ℝ) = 1 from Nat.cast_one,
    show ((Nat.factorial 1 : Nat) : ℝ) = 1 from Nat.cast_one,
    hf2, hf3, hf4, pow_zero, pow_one, div_one, div_one] at h
  exact h

private theorem r_cast_taylor3_div (x d : ℚ) :
    ((1 - x / d + (x / d) ^ 2 / 2 - (x / d) ^ 3 / 6 : ℚ) : ℝ) =
      1 - (x : ℝ) / (d : ℝ) + ((x : ℝ) / (d : ℝ)) ^ 2 / 2 - ((x : ℝ) / (d : ℝ)) ^ 3 / 6 := by
  rw [rc_sub, rc_add, rc_sub, rc_1, rc_div, rc_div, rc_div, rc_pow, rc_pow, rc_div,
    Rat.cast_ofNat, Rat.cast_ofNat]

private theorem r_cast_taylor4_div (x d : ℚ) :
    ((1 + x / d + (x / d) ^ 2 / 2 + (x / d) ^ 3 / 6 + (x / d) ^ 4 / 24 : ℚ) : ℝ) =
      1 + (x : ℝ) / (d : ℝ) + ((x : ℝ) / (d : ℝ)) ^ 2 / 2 +
        ((x : ℝ) / (d : ℝ)) ^ 3 / 6 + ((x : ℝ) / (d : ℝ)) ^ 4 / 24 := by
  rw [rc_add, rc_add, rc_add, rc_add, rc_1, rc_div, rc_div, rc_div, rc_div, rc_pow, rc_pow,
    rc_pow, rc_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat]

private theorem exp_neg_lower_pow16 {x : ℝ} {xHi q1 q4 : ℚ}
    (hxLe : x ≤ (xHi : ℝ)) (hxHiNN : 0 ≤ xHi) (hq1NN : 0 ≤ q1) (hq4NN : 0 ≤ q4)
    (hq1 : q1 ≤ 1 - (xHi / 16) + (xHi / 16) ^ 2 / 2 - (xHi / 16) ^ 3 / 6)
    (hq4 : q4 ≤ q1 ^ 4) :
    ((q4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-x) := by
  have hStep : (q1 : ℝ) ≤ Real.exp (-((xHi : ℝ) / 16)) :=
    rtr (rle (q_le_to_r hq1) (by rw [r_cast_taylor3_div xHi 16, Rat.cast_ofNat]))
      (exp_neg_taylor3_le (rdiv_nn (q_nn_to_r hxHiNN) r_0_le_16))
  have hP4 : (q4 : ℝ) ≤ Real.exp (-((xHi : ℝ) / 4)) :=
    r_exp_pow_step 4 hq1NN hStep hq4 (by
      rw [mul_neg]; exact congrArg Neg.neg (r_mul_div_nat (n := 4) (m := 4)
        (by rw [Nat.cast_ofNat]; exact four_ne_zero) (xHi : ℝ)))
  have hP16 : ((q4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-(xHi : ℝ)) :=
    r_exp_pow_step 4 hq4NN hP4 le_rfl (by
      rw [mul_neg]; exact congrArg Neg.neg (r_mul_div_self_nat (n := 4)
        (by rw [Nat.cast_ofNat]; exact four_ne_zero) (xHi : ℝ)))
  exact rtr hP16 (Real.exp_le_exp.mpr (neg_le_neg hxLe))

private theorem exp_neg_upper_pow16 {x : ℝ} {xLo p1 p4 : ℚ}
    (hxGe : (xLo : ℝ) ≤ x) (hxLoNN : 0 ≤ xLo) (hp1Pos : 0 < p1) (hp4Pos : 0 < p4)
    (hp1 : p1 ≤ 1 + (xLo / 16) + (xLo / 16) ^ 2 / 2 + (xLo / 16) ^ 3 / 6 + (xLo / 16) ^ 4 / 24)
    (hp4 : p4 ≤ p1 ^ 4) :
    Real.exp (-x) ≤ 1 / ((p4 ^ 4 : ℚ) : ℝ) := by
  have hStep : (p1 : ℝ) ≤ Real.exp ((xLo : ℝ) / 16) :=
    rtr (rle (q_le_to_r hp1) (by rw [r_cast_taylor4_div xLo 16, Rat.cast_ofNat]))
      (exp_taylor4_ge _ (rdiv_nn (q_nn_to_r hxLoNN) r_0_le_16))
  have hP4 : (p4 : ℝ) ≤ Real.exp ((xLo : ℝ) / 4) :=
    r_exp_pow_step 4 (le_of_lt hp1Pos) hStep hp4
      (r_mul_div_nat (n := 4) (m := 4) (by rw [Nat.cast_ofNat]; exact four_ne_zero) (xLo : ℝ))
  have hP16 : ((p4 ^ 4 : ℚ) : ℝ) ≤ Real.exp x :=
    rtr (r_exp_pow_step 4 (le_of_lt hp4Pos) hP4 le_rfl
      (r_mul_div_self_nat (n := 4) (by rw [Nat.cast_ofNat]; exact four_ne_zero) (xLo : ℝ)))
      (Real.exp_le_exp.mpr hxGe)
  exact exp_neg_le_inv_of_le (q_pos_to_r (pow_pos hp4Pos 4)) hP16

private theorem exp_neg_lower_pow32 {x : ℝ} {xHi q1 q4 q16 : ℚ}
    (hxLe : x ≤ (xHi : ℝ)) (hxHiNN : 0 ≤ xHi)
    (hq1NN : 0 ≤ q1) (hq4NN : 0 ≤ q4) (hq16NN : 0 ≤ q16)
    (hq1 : q1 ≤ 1 - (xHi / 32) + (xHi / 32) ^ 2 / 2 - (xHi / 32) ^ 3 / 6)
    (hq4 : q4 ≤ q1 ^ 4) (hq16 : q16 ≤ q4 ^ 4) :
    ((q16 ^ 2 : ℚ) : ℝ) ≤ Real.exp (-x) := by
  have hHalf : ((q4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-(x / 2)) :=
    exp_neg_lower_pow16 (xHi := xHi / 2)
      (by rw [rc_div, Rat.cast_ofNat]; exact rdiv_r hxLe r_0_le_2)
      (div_nonneg hxHiNN dynK1.1.1.1.1) hq1NN hq4NN
      (by
        have hEq : xHi / 2 / 16 = xHi / 32 := by
          rw [div_div, show (2 : ℚ) * 16 = 32 from by
            change ((2 : Nat) : ℚ) * ((16 : Nat) : ℚ) = ((32 : Nat) : ℚ); rw [← Nat.cast_mul]]
        rwa [hEq]) hq4
  exact r_exp_pow_step 2 hq16NN (rtr (q_le_to_r hq16) hHalf) le_rfl (by
    rw [mul_neg]; exact congrArg Neg.neg
      (r_mul_div_self_nat (n := 2) (by rw [Nat.cast_ofNat]; exact two_ne_zero) x))

private theorem exp_neg_upper_pow32 {x : ℝ} {xLo p1 p4 p16 : ℚ}
    (hxGe : (xLo : ℝ) ≤ x) (hxLoNN : 0 ≤ xLo)
    (hp1Pos : 0 < p1) (hp4Pos : 0 < p4) (hp16Pos : 0 < p16)
    (hp1 : p1 ≤ 1 + (xLo / 32) + (xLo / 32) ^ 2 / 2 + (xLo / 32) ^ 3 / 6 + (xLo / 32) ^ 4 / 24)
    (hp4 : p4 ≤ p1 ^ 4) (hp16 : p16 ≤ p4 ^ 4) :
    Real.exp (-x) ≤ 1 / ((p16 ^ 2 : ℚ) : ℝ) := by
  have hStep : (p1 : ℝ) ≤ Real.exp ((xLo : ℝ) / 32) :=
    rtr (rle (q_le_to_r hp1) (by rw [r_cast_taylor4_div xLo 32, Rat.cast_ofNat]))
      (exp_taylor4_ge _ (rdiv_nn (q_nn_to_r hxLoNN) r_0_le_32))
  have hP4 : (p4 : ℝ) ≤ Real.exp ((xLo : ℝ) / 8) :=
    r_exp_pow_step 4 (le_of_lt hp1Pos) hStep hp4
      (r_mul_div_nat (n := 4) (m := 8) (by rw [Nat.cast_ofNat]; exact four_ne_zero) (xLo : ℝ))
  have hP16 : (p16 : ℝ) ≤ Real.exp ((xLo : ℝ) / 2) :=
    r_exp_pow_step 4 (le_of_lt hp4Pos) hP4 hp16
      (r_mul_div_nat (n := 4) (m := 2) (by rw [Nat.cast_ofNat]; exact four_ne_zero) (xLo : ℝ))
  have hP32 : ((p16 ^ 2 : ℚ) : ℝ) ≤ Real.exp x :=
    rtr (r_exp_pow_step 2 (le_of_lt hp16Pos) hP16 le_rfl
      (r_mul_div_self_nat (n := 2) (by rw [Nat.cast_ofNat]; exact two_ne_zero) (xLo : ℝ)))
      (Real.exp_le_exp.mpr hxGe)
  exact exp_neg_le_inv_of_le (q_pos_to_r (pow_pos hp16Pos 2)) hP32

structure UnitDynCert where
  expLo : ℚ
  expHi : ℚ
  nuLo : ℚ
  nuHi : ℚ
  rq1 : ℚ
  rq4 : ℚ
  rLo : ℚ
  rp1 : ℚ
  rp4 : ℚ
  rHi : ℚ
  gLo : ℚ
  gHi : ℚ
  phiLo : ℚ
  phiHi : ℚ
  eq1 : ℚ
  eq4 : ℚ
  eq16 : ℚ
  sHi : ℚ
  ep1 : ℚ
  ep4 : ℚ
  ep16 : ℚ
  sLo : ℚ
  sqLoMid : ℚ
  sqHiMid : ℚ
  gamLo : ℚ
  gamHi : ℚ

def v2UnitDynCert : Fin 8 → UnitDynCert
  | ⟨0, _⟩ => ⟨89623 / 20000, 224163 / 50000, 44811 / 10000, 44833 / 10000,
      37769 / 50000, 16279 / 50000, 7 / 625, 827 / 625, 6131 / 2000, 57 / 5000,
      11 / 1000, 57 / 5000, 7 / 5000, 1 / 625,
      37769 / 50000, 16279 / 50000, 1123 / 100000, 9999 / 10000,
      827 / 625, 6131 / 2000, 4415453 / 50000, 4999 / 5000,
      99989 / 100000, 19999 / 20000, 4999 / 5000, 1⟩
  | ⟨1, _⟩ => ⟨135903 / 50000, 67973 / 25000, 1359 / 500, 2719 / 1000,
      5273 / 6250, 10133 / 20000, 329 / 5000, 23703 / 20000, 49321 / 25000, 661 / 10000,
      651 / 10000, 657 / 10000, 87 / 10000, 23 / 2500,
      5273 / 6250, 10133 / 20000, 6589 / 100000, 9957 / 10000,
      23703 / 20000, 49321 / 25000, 757421 / 50000, 2489 / 2500,
      99779 / 100000, 19957 / 20000, 9977 / 10000, 9979 / 10000⟩
  | ⟨2, _⟩ => ⟨32973 / 20000, 41223 / 25000, 8243 / 5000, 1649 / 1000,
      45103 / 50000, 16553 / 25000, 1921 / 10000, 110853 / 100000, 37751 / 25000, 481 / 2500,
      1901 / 10000, 1911 / 10000, 51 / 2000, 133 / 5000,
      45103 / 50000, 16553 / 25000, 19219 / 100000, 9631 / 10000,
      110853 / 100000, 37751 / 25000, 25997 / 5000, 963 / 1000,
      24533 / 25000, 49069 / 50000, 9813 / 10000, 4907 / 5000⟩
  | ⟨3, _⟩ => ⟨321 / 250, 12841 / 10000, 12839 / 10000, 6421 / 5000,
      92287 / 100000, 72537 / 100000, 173 / 625, 21671 / 20000, 68923 / 50000, 277 / 1000,
      137 / 500, 2751 / 10000, 23 / 625, 383 / 10000,
      92287 / 100000, 72537 / 100000, 6921 / 25000, 4617 / 5000,
      21671 / 20000, 68923 / 50000, 361057 / 100000, 577 / 625,
      96083 / 100000, 48047 / 50000, 1201 / 1250, 961 / 1000⟩
  | ⟨4, _⟩ => ⟨30323 / 50000, 3791 / 6250, 379 / 625, 3033 / 5000,
      96279 / 100000, 42963 / 50000, 5451 / 10000, 51931 / 50000, 58183 / 50000, 2727 / 5000,
      1349 / 2500, 677 / 1250, 181 / 2500, 753 / 10000,
      96279 / 100000, 42963 / 50000, 3407 / 6250, 7029 / 10000,
      51931 / 50000, 58183 / 50000, 183359 / 100000, 281 / 400,
      16763 / 20000, 524 / 625, 8381 / 10000, 1677 / 2000⟩
  | ⟨5, _⟩ => ⟨36779 / 100000, 36791 / 100000, 3677 / 10000, 46 / 125,
      48863 / 50000, 91209 / 100000, 173 / 250, 25581 / 25000, 877 / 800, 277 / 400,
      137 / 200, 6877 / 10000, 23 / 250, 239 / 2500,
      48863 / 50000, 91209 / 100000, 69207 / 100000, 5211 / 10000,
      25581 / 25000, 877 / 800, 144423 / 100000, 1041 / 2000,
      14429 / 20000, 18047 / 25000, 3607 / 5000, 7219 / 10000⟩
  | ⟨6, _⟩ => ⟨4461 / 20000, 5579 / 25000, 223 / 1000, 279 / 1250,
      49307 / 50000, 9457 / 10000, 3999 / 5000, 101403 / 100000, 105731 / 100000, 4001 / 5000,
      3959 / 5000, 3973 / 5000, 1063 / 10000, 221 / 2000,
      49307 / 50000, 9457 / 10000, 15997 / 20000, 3603 / 10000,
      101403 / 100000, 105731 / 100000, 124971 / 100000, 3597 / 10000,
      29987 / 50000, 2401 / 4000, 5997 / 10000, 6003 / 10000⟩
  | ⟨7, _⟩ => ⟨8203 / 100000, 8211 / 100000, 41 / 500, 411 / 5000,
      99487 / 100000, 97963 / 100000, 9209 / 10000, 100513 / 100000, 102067 / 100000, 1843 / 2000,
      2279 / 2500, 9151 / 10000, 153 / 1250, 159 / 1250,
      99487 / 100000, 97963 / 100000, 92097 / 100000, 1519 / 10000,
      100513 / 100000, 102067 / 100000, 108527 / 100000, 1509 / 10000,
      7769 / 20000, 1559 / 4000, 971 / 2500, 1949 / 5000⟩

private abbrev dynSpec1 (c : UnitDynCert) : Prop :=
  (((0 ≤ c.nuLo ∧ c.nuHi ≤ 5) ∧
    (c.nuLo + 1 / 1000000 ≤ c.expLo ∧ c.expHi ≤ c.nuHi - 1 / 1000000)) ∧
   (((2 : ℚ) ^ (-41 : Int) * c.expHi ≤ 1 / 1000000 ∧ 0 ≤ c.rq1) ∧ (0 ≤ c.rq4 ∧ 0 ≤ c.rLo))) ∧
  (((c.rHi ≤ 1 ∧ c.rq1 ≤ 1 - c.nuHi / 16 + (c.nuHi / 16) ^ 2 / 2 - (c.nuHi / 16) ^ 3 / 6) ∧
    (c.rq4 ≤ c.rq1 ^ 4 ∧ c.rLo + 1 / 100000000 ≤ c.rq4 ^ 4)) ∧
   (((0 < c.rp1 ∧ 0 < c.rp4) ∧ c.rp1 ≤ 1 + c.nuLo / 16 + (c.nuLo / 16) ^ 2 / 2 +
     (c.nuLo / 16) ^ 3 / 6 + (c.nuLo / 16) ^ 4 / 24) ∧
    (c.rp4 ≤ c.rp1 ^ 4 ∧ 1 ≤ (c.rHi - 1 / 100000000) * c.rp4 ^ 4)))

private abbrev dynSpec2 (c : UnitDynCert) : Prop :=
  let twoNuLo := 2 * c.nuLo - 1 / 1000000
  let twoNuHi := 2 * c.nuHi + 1 / 1000000
  (((c.gLo + 1 / 1000000000 ≤ c.rLo * (990 / 1000) ∧
     c.rHi * (993 / 1000) + 1 / 1000000000 ≤ c.gHi) ∧
    (c.phiLo + 1 / 1000000000 ≤ c.rLo * (133 / 1000) ∧
     c.rHi * (138 / 1000) + 1 / 1000000000 ≤ c.phiHi)) ∧
   ((0 ≤ twoNuLo ∧ 0 ≤ c.eq1) ∧ (0 ≤ c.eq4 ∧ 0 ≤ c.eq16))) ∧
  (((c.eq1 ≤ 1 - twoNuHi / 32 + (twoNuHi / 32) ^ 2 / 2 - (twoNuHi / 32) ^ 3 / 6 ∧
     c.eq4 ≤ c.eq1 ^ 4) ∧
    (c.eq16 ≤ c.eq4 ^ 4 ∧ 1 - c.eq16 ^ 2 + 1 / 100000000 ≤ c.sHi)) ∧
   ((0 < c.ep1 ∧ 0 < c.ep4) ∧ 0 < c.ep16))

private abbrev dynSpec3 (c : UnitDynCert) : Prop :=
  let twoNuLo := 2 * c.nuLo - 1 / 1000000
  (((c.ep1 ≤ 1 + twoNuLo / 32 + (twoNuLo / 32) ^ 2 / 2 +
       (twoNuLo / 32) ^ 3 / 6 + (twoNuLo / 32) ^ 4 / 24 ∧ c.ep4 ≤ c.ep1 ^ 4) ∧
    (c.ep16 ≤ c.ep4 ^ 4 ∧ 1 ≤ (1 - c.sLo - 1 / 100000000) * c.ep16 ^ 2)) ∧
   (((2 : ℚ) ^ (-10 : Int) ≤ c.sLo ∧ c.sHi ≤ 1) ∧ (0 ≤ c.sqLoMid ∧ c.sqLoMid ^ 2 ≤ c.sLo))) ∧
  (((0 ≤ c.sqHiMid ∧ c.sHi ≤ c.sqHiMid ^ 2) ∧ (2 : ℚ) ^ (-33 : Int) * c.sqHiMid ≤ 1 / 1000000000) ∧
   (c.gamLo + 1 / 1000000000 ≤ c.sqLoMid ∧ c.sqHiMid + 1 / 1000000000 ≤ c.gamHi))

private theorem v2DynSpec1_ok : ∀ u : Fin 8, dynSpec1 (v2UnitDynCert u) := by decide +kernel
private theorem v2DynSpec2_ok : ∀ u : Fin 8, dynSpec2 (v2UnitDynCert u) := by decide +kernel
private theorem v2DynSpec3_ok : ∀ u : Fin 8, dynSpec3 (v2UnitDynCert u) := by decide +kernel

private theorem rtu_dyn_tail_cert (c : UnitDynCert)
    (h1 : dynSpec1 c) (h2 : dynSpec2 c) (h3 : dynSpec3 c)
    (nu theta : Binary64) (hNuF : nu.Finite) (hThF : theta.Finite)
    (hNuLo : c.nuLo ≤ numerical64 nu) (hNuHi : numerical64 nu ≤ c.nuHi)
    (hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta) (hThHi : numerical64 theta ≤ 1371 / 10000) :
    let r := PortableTrig.expWide64 nu.negate
    let sc := PortableTrig.sincosWide theta
    let s := PortableTrig.expm1NegWide (PortableTrig.two64.mul nu)
    (r.mul sc.1).Finite ∧ c.gLo ≤ numerical64 (r.mul sc.1) ∧ numerical64 (r.mul sc.1) ≤ c.gHi ∧
    (r.mul sc.2).Finite ∧ c.phiLo ≤ numerical64 (r.mul sc.2) ∧ numerical64 (r.mul sc.2) ≤ c.phiHi ∧
    (PortableTrig.sqrtWide s).Finite ∧
    c.gamLo ≤ numerical64 (PortableTrig.sqrtWide s) ∧
    numerical64 (PortableTrig.sqrtWide s) ≤ c.gamHi := by
  have hNegNuF := binary64_negate_finite nu hNuF
  have hNegNuV := binary64_negate_numerical nu hNuF
  have hNuNN : 0 ≤ numerical64 nu := qtr h1.1.1.1.1 hNuLo
  have hR := expWide64_rel_error nu.negate hNegNuF
    (by rw [hNegNuV]; exact qtr dynK2.1.1.2.2.1 (neg_le_neg (qtr hNuHi h1.1.1.1.2)))
    (by rw [hNegNuV]; exact qtr (neg_le_neg hNuNN) dynK2.1.1.2.2.2)
  let r := PortableTrig.expWide64 nu.negate
  have hExpNegNuLo : ((c.rq4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-(numerical64 nu : ℝ)) :=
    exp_neg_lower_pow16 (q_le_to_r hNuHi) (qtr h1.1.1.1.1 (qtr hNuLo hNuHi))
      h1.1.2.1.2 h1.1.2.2.1 h1.2.1.1.2 h1.2.1.2.1
  have hExpNegNuHiInv : Real.exp (-(numerical64 nu : ℝ)) ≤ 1 / ((c.rp4 ^ 4 : ℚ) : ℝ) :=
    exp_neg_upper_pow16 (q_le_to_r hNuLo) h1.1.1.1.1 h1.2.2.1.1.1 h1.2.2.1.1.2
      h1.2.2.1.2 h1.2.2.2.1
  have hExpNegNuHi : Real.exp (-(numerical64 nu : ℝ)) ≤ ((c.rHi - 1 / 100000000 : ℚ) : ℝ) := by
    have hInv : 1 / ((c.rp4 ^ 4 : ℚ) : ℝ) ≤ ((c.rHi - 1 / 100000000 : ℚ) : ℝ) := by
      rw [div_le_iff₀ (q_pos_to_r (pow_pos h1.2.2.1.1.2 4))]
      have hC := q_le_to_r h1.2.2.2.2; rwa [rc_mul, rc_1] at hC
    exact rtr hExpNegNuHiInv hInv
  have h1e9Eq : (1 / 1000000000 : ℝ) = ((1 / 1000000000 : ℚ) : ℝ) := by
    rw [rc_div, rc_1, Rat.cast_ofNat]
  have hRErr : |(numerical64 r : ℝ) - Real.exp (-(numerical64 nu : ℝ))| ≤
      ((1 / 100000000 : ℚ) : ℝ) := by
    have h := hR.2.2; rw [hNegNuV, Rat.cast_neg, h1e9Eq] at h
    exact rtr h (rtr (rmul_l (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (q_nn_to_r hNuNN)))
      (q_nn_to_r dynK2.1.2.1.1.1)) (rel (mul_one _) (q_le_to_r dynK2.1.2.1.1.2)))
  have hRLo : c.rLo ≤ numerical64 r :=
    q_le_of_r_abs hRErr (rtr (q_le_to_r h1.2.1.2.2) hExpNegNuLo)
  have hRHi : numerical64 r ≤ c.rHi := q_ge_of_r_abs hRErr hExpNegNuHi
  have hThLoR : ((1339 / 10000 : ℚ) : ℝ) ≤ (numerical64 theta : ℝ) := q_le_to_r hThLo
  have hThHiR : (numerical64 theta : ℝ) ≤ ((1371 / 10000 : ℚ) : ℝ) := q_le_to_r hThHi
  have hThNN : (0 : ℝ) ≤ (numerical64 theta : ℝ) := rtr (q_nn_to_r dynK2.1.2.1.2.1) hThLoR
  have hThLe14 : (numerical64 theta : ℝ) ≤ ((14 / 100 : ℚ) : ℝ) :=
    rtr hThHiR (q_le_to_r dynK2.1.2.1.2.2)
  have hSC := sincosWide_error_and_unit_circle theta hThF
    (rel (abs_of_nonneg hThNN)
      (rtr hThHiR (rle (q_le_to_r dynK2.1.2.2.1.1) (Rat.cast_ofNat (α := ℝ) 32768))))
  have hTrig := sin_cos_small_bounds hThNN (rtr hThHiR (rle (q_le_to_r dynK2.1.2.2.1.2) rc_1))
  let sc := PortableTrig.sincosWide theta
  have hSinLoR : ((1334 / 10000 : ℚ) : ℝ) ≤ Real.sin (numerical64 theta : ℝ) := by
    have h1 := sub_le_sub hThLoR (rdiv_r (rpow_l hThNN hThLe14 3) r_0_le_6)
    have hQ : ((1334 / 10000 : ℚ) : ℝ) ≤
        ((1339 / 10000 : ℚ) : ℝ) - ((14 / 100 : ℚ) : ℝ) ^ 3 / 6 :=
      rle (q_le_to_r dynK2.1.2.2.2.1) (by rw [rc_sub]; congr 1; rw [rc_div, rc_pow, Rat.cast_ofNat])
    exact rtr hQ (rtr h1 hTrig.2.2.1)
  have hCosLoR : ((9902 / 10000 : ℚ) : ℝ) ≤ Real.cos (numerical64 theta : ℝ) := by
    have h1 := rsub_l (rdiv_r (rpow_l hThNN hThLe14 2) r_0_le_2) (1 : ℝ)
    have hQ : ((9902 / 10000 : ℚ) : ℝ) ≤ 1 - ((14 / 100 : ℚ) : ℝ) ^ 2 / 2 :=
      rle (q_le_to_r dynK2.1.2.2.2.2) (by rw [rc_sub, rc_1, rc_div, rc_pow, Rat.cast_ofNat])
    exact rtr hQ (rtr h1 hTrig.1)
  have hCosHiR : Real.cos (numerical64 theta : ℝ) ≤ ((992 / 1000 : ℚ) : ℝ) := by
    have hCosSq : Real.cos (numerical64 theta : ℝ) ^ 2 ≤ ((992 / 1000 : ℚ) : ℝ) ^ 2 := by
      rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq (numerical64 theta : ℝ))]
      have hQ := q_le_to_r dynK2.2.1.1.1.2; rw [rc_sub, rc_1, rc_pow, rc_pow] at hQ
      exact rtr (rsub_l (rpow_l (q_nn_to_r dynK2.2.1.1.1.1) hSinLoR 2) 1) hQ
    exact le_of_sq_le_sq hCosSq (q_nn_to_r dynK2.2.1.1.2.1)
  have hSCEps : (1 / 1000000000 : ℝ) ≤ ((1 / 100000000 : ℚ) : ℝ) :=
    h1e9Eq.symm ▸ q_le_to_r dynK2.1.2.1.1.2
  have hCosLo : (990 / 1000 : ℚ) ≤ numerical64 sc.1 :=
    q_le_of_r_abs (rtr hSC.2.2.1 hSCEps) (rtr (q_le_to_r dynK2.2.1.1.2.2) hCosLoR)
  have hCosHi : numerical64 sc.1 ≤ 993 / 1000 :=
    q_ge_of_r_abs (rtr hSC.2.2.1 hSCEps) (rtr hCosHiR (q_le_to_r dynK2.2.1.2.1.1))
  have hSinLo : (133 / 1000 : ℚ) ≤ numerical64 sc.2 :=
    q_le_of_r_abs (rtr hSC.2.2.2.1 hSCEps) (rtr (q_le_to_r dynK2.2.1.2.1.2) hSinLoR)
  have hSinHi : numerical64 sc.2 ≤ 138 / 1000 :=
    q_ge_of_r_abs (rtr hSC.2.2.2.1 hSCEps)
      (rtr hTrig.2.2.2 (rtr hThHiR (q_le_to_r dynK2.2.1.2.2.1)))
  have hGM := b64_mul_pos_interval r sc.1 hR.1 hSC.1 c.gLo c.gHi
    h1.1.2.2.2 dynK2.2.1.2.2.2 hRLo hRHi hCosLo hCosHi
    (qtr (qmul_r h1.2.1.1.1 dynK2.2.2.1.1.1) dynK2.2.2.1.1.2) h2.1.1.1.1 h2.1.1.1.2
  have hPM := b64_mul_pos_interval r sc.2 hR.1 hSC.2.1 c.phiLo c.phiHi
    h1.1.2.2.2 dynK2.2.2.1.2.1 hRLo hRHi hSinLo hSinHi
    (qtr (qmul_r h1.2.1.1.1 dynK2.2.2.1.2.2.1) dynK2.2.2.1.2.2.2) h2.1.1.2.1 h2.1.1.2.2
  have h2Nu := b64_mul_pos_interval PortableTrig.two64 nu b64_two_fin hNuF
    (2 * c.nuLo - 1 / 1000000) (2 * c.nuHi + 1 / 1000000)
    dynK1.1.1.1.1 h1.1.1.1.1 (le_of_eq b64_two_num.symm) (le_of_eq b64_two_num) hNuLo hNuHi
    (qtr (qmul_l h1.1.1.1.2 dynK1.1.1.1.1) dynK2.2.2.2.1.1)
    (by rw [sub_add_eq_add_sub, sub_le_iff_le_add]; exact qadd le_rfl dynK1.2.2.2.2)
    (qadd le_rfl dynK1.2.2.2.2)
  let twoNu := PortableTrig.two64.mul nu
  have hS := expm1NegWide_error twoNu h2Nu.1 (qtr h2.1.2.1.1 h2Nu.2.1)
  let s := PortableTrig.expm1NegWide twoNu
  have hSErr : |(numerical64 s : ℝ) - (1 - Real.exp (-(numerical64 twoNu : ℝ)))| ≤
      ((1 / 100000000 : ℚ) : ℝ) :=
    (show (1 / 100000000 : ℝ) = ((1 / 100000000 : ℚ) : ℝ) by
      rw [rc_div, rc_1, Rat.cast_ofNat]) ▸ hS.2.2.2
  have hExp2Lo : ((c.eq16 ^ 2 : ℚ) : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ)) :=
    exp_neg_lower_pow32 (q_le_to_r h2Nu.2.2) (qtr h2.1.2.1.1 (qtr h2Nu.2.1 h2Nu.2.2))
      h2.1.2.1.2 h2.1.2.2.1 h2.1.2.2.2 h2.2.1.1.1 h2.2.1.1.2 h2.2.1.2.1
  have hExp2HiInv : Real.exp (-(numerical64 twoNu : ℝ)) ≤ 1 / ((c.ep16 ^ 2 : ℚ) : ℝ) :=
    exp_neg_upper_pow32 (q_le_to_r h2Nu.2.1) h2.1.2.1.1 h2.2.2.1.1 h2.2.2.1.2 h2.2.2.2
      h3.1.1.1.1 h3.1.1.1.2 h3.1.1.2.1
  have hSLoR : (c.sLo : ℝ) ≤ (numerical64 s : ℝ) := by
    have hExpHi : Real.exp (-(numerical64 twoNu : ℝ)) ≤
        ((1 - c.sLo - 1 / 100000000 : ℚ) : ℝ) := by
      have hInv : 1 / ((c.ep16 ^ 2 : ℚ) : ℝ) ≤ ((1 - c.sLo - 1 / 100000000 : ℚ) : ℝ) := by
        rw [div_le_iff₀ (q_pos_to_r (pow_pos h2.2.2.2 2))]
        have hC := q_le_to_r h3.1.1.2.2; rwa [rc_mul, rc_1] at hC
      exact rtr hExp2HiInv hInv
    have hSub := rsub_r (rsub_l hExpHi (1 : ℝ)) ((1 / 100000000 : ℚ) : ℝ)
    have hLow : 1 - Real.exp (-(numerical64 twoNu : ℝ)) - ((1 / 100000000 : ℚ) : ℝ) ≤
        (numerical64 s : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hSErr).1
    have hEq : (c.sLo : ℝ) =
        1 - ((1 - c.sLo - 1 / 100000000 : ℚ) : ℝ) - ((1 / 100000000 : ℚ) : ℝ) := by
      rw [rc_sub, rc_sub, rc_1, sub_sub_eq_add_sub, sub_right_comm, add_sub_cancel_right,
        sub_sub_cancel]
    exact hEq ▸ rtr hSub hLow
  have hSHiR : (numerical64 s : ℝ) ≤ (c.sHi : ℝ) := by
    have hQ := q_le_to_r h2.2.1.2.2; rw [rc_add, rc_sub, rc_1] at hQ
    exact rtr (sub_le_iff_le_add'.mp (abs_le.mp hSErr).2)
      (rtr (radd (rsub_l hExp2Lo (1 : ℝ)) le_rfl) hQ)
  have hG := sqrtWide_normal_error s hS.1
    (rtr (zpow_le_zpow_right₀ one_le_two (by decide))
      (rtr (rel (r_zpow_cast (-10)).symm (q_le_to_r h3.1.2.1.1)) hSLoR))
    (rtr hSHiR (rtr (rle (q_le_to_r h3.1.2.1.2) rc_1)
      (rel (zpow_zero (2 : ℝ)).symm (zpow_le_zpow_right₀ one_le_two (by decide)))))
  have hSqrtLo : (c.sqLoMid : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) :=
    rel (Real.sqrt_sq (q_nn_to_r h3.1.2.2.1)).symm
      (Real.sqrt_le_sqrt (rel (rc_pow _ 2).symm (rtr (q_le_to_r h3.1.2.2.2) hSLoR)))
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ (c.sqHiMid : ℝ) :=
    rle (Real.sqrt_le_sqrt (rtr hSHiR (rle (q_le_to_r h3.2.1.1.2) (rc_pow _ 2))))
      (Real.sqrt_sq (q_nn_to_r h3.2.1.1.1))
  have hGEps : |(numerical64 (PortableTrig.sqrtWide s) : ℝ) -
      Real.sqrt (numerical64 s : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) :=
    rtr hG.2.2 (rtr (rmul_l hSqrtHi (zpow_nonneg r_0_le_2 _)) (r_cast_mul_zpow_le h3.2.1.2))
  exact ⟨hGM.1, hGM.2.1, hGM.2.2, hPM.1, hPM.2.1, hPM.2.2, hG.1,
    q_le_of_r_abs hGEps (rtr (q_le_to_r h3.2.2.1) hSqrtLo),
    q_ge_of_r_abs hGEps (rtr hSqrtHi (q_le_to_r (le_sub_iff_add_le.mpr h3.2.2.2)))⟩

private theorem v2InitialRtuDyn_cert_aux (u : Fin 8)
    (hSat : Portable.expSaturation (v2InitialNuLog u.val).value = none)
    (hExpB : ((v2UnitDynCert u).expLo : ℝ) ≤
        Real.exp (numerical32 (v2InitialNuLog u.val).value : ℝ) ∧
      Real.exp (numerical32 (v2InitialNuLog u.val).value : ℝ) ≤ ((v2UnitDynCert u).expHi : ℝ))
    (h1 : dynSpec1 (v2UnitDynCert u)) (h2 : dynSpec2 (v2UnitDynCert u))
    (h3 : dynSpec3 (v2UnitDynCert u)) :
    let dyn := UnitDynamics.compute (v2InitialNuLog u.val) ThetaLogParam.default
    let c := v2UnitDynCert u
    dyn.g.Finite ∧ c.gLo ≤ numerical64 dyn.g ∧ numerical64 dyn.g ≤ c.gHi ∧
    dyn.phi.Finite ∧ c.phiLo ≤ numerical64 dyn.phi ∧ numerical64 dyn.phi ≤ c.phiHi ∧
    dyn.gamma.Finite ∧ c.gamLo ≤ numerical64 dyn.gamma ∧ numerical64 dyn.gamma ≤ c.gamHi := by
  have hExpNu := exp_admitted_wide_rel_error (v2InitialNuLog u.val).value hSat
  have hExpTh := exp_admitted_wide_rel_error ThetaLogParam.default.value rfl
  dsimp only at hExpNu hExpTh
  rw [← Portable.expWide_eq_spec (v2InitialNuLog u.val).value] at hExpNu
  rw [← Portable.expWide_eq_spec ThetaLogParam.default.value] at hExpTh
  let nu := Portable.expWide (v2InitialNuLog u.val).value
  let theta := Portable.expWide ThetaLogParam.default.value
  have hThVal : numerical32 ThetaLogParam.default.value = -2 := by decide +kernel
  have hE2 := exp_neg2_tight
  have hNuErr : |(numerical64 nu : ℝ) - Real.exp (numerical32 (v2InitialNuLog u.val).value : ℝ)| ≤
      ((1 / 1000000 : ℚ) : ℝ) :=
    rtr hExpNu.2.2 (rtr (rmul_l hExpB.2 (zpow_nonneg r_0_le_2 _)) (r_cast_mul_zpow_le h1.1.2.1.1))
  have hThErr : |(numerical64 theta : ℝ) - Real.exp (-2 : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) := by
    have h := hExpTh.2.2; rw [hThVal, Rat.cast_neg, Rat.cast_ofNat] at h
    exact rtr h (rtr (rmul_l hE2.2 (zpow_nonneg r_0_le_2 _)) (r_cast_mul_zpow_le dynK2.2.2.2.1.2))
  dsimp only; unfold UnitDynamics.compute; dsimp only
  exact rtu_dyn_tail_cert (v2UnitDynCert u) h1 h2 h3 nu theta hExpNu.1 hExpTh.1
    (q_le_of_r_abs hNuErr (rtr (q_le_to_r h1.1.1.2.1) hExpB.1))
    (q_ge_of_r_abs hNuErr (rtr hExpB.2 (q_le_to_r h1.1.1.2.2)))
    (q_le_of_r_abs hThErr (rtr (q_le_to_r dynK2.2.2.2.2.1) hE2.1))
    (q_ge_of_r_abs hThErr (rtr hE2.2 (q_le_to_r dynK2.2.2.2.2.2.1)))

private def v2NuQuarter : Fin 8 → Bool × Nat
  | ⟨0, _⟩ => (true, 6) | ⟨1, _⟩ => (true, 4) | ⟨2, _⟩ => (true, 2) | ⟨3, _⟩ => (true, 1)
  | ⟨4, _⟩ => (false, 2) | ⟨5, _⟩ => (false, 4) | ⟨6, _⟩ => (false, 6) | ⟨7, _⟩ => (false, 10)

private theorem v2NuInit_ok : ∀ u : Fin 8,
    Portable.expSaturation (v2InitialNuLog u.val).value = none ∧
    numerical32 (v2InitialNuLog u.val).value =
      let q := v2NuQuarter u
      if q.1 then (q.2 : ℚ) / 4 else -((q.2 : ℚ) / 4) := by decide +kernel

private theorem v2NuExpQ_ok : ∀ u : Fin 8,
    let c := v2UnitDynCert u
    let q := v2NuQuarter u
    if q.1 then c.expLo ≤ (12840 / 10000 : ℚ) ^ q.2 ∧ (12841 / 10000 : ℚ) ^ q.2 ≤ c.expHi
    else (0 < c.expLo ∧ 0 < c.expHi) ∧
      (c.expLo * (12841 / 10000 : ℚ) ^ q.2 ≤ 1 ∧ 1 ≤ c.expHi * (12840 / 10000 : ℚ) ^ q.2) := by
  decide +kernel

theorem v2InitialRtuDyn_tight_bounds (u : Fin 8) :
    let dyn := UnitDynamics.compute (v2InitialNuLog u.val) ThetaLogParam.default
    let c := v2UnitDynCert u
    dyn.g.Finite ∧ c.gLo ≤ numerical64 dyn.g ∧ numerical64 dyn.g ≤ c.gHi ∧
    dyn.phi.Finite ∧ c.phiLo ≤ numerical64 dyn.phi ∧ numerical64 dyn.phi ≤ c.phiHi ∧
    dyn.gamma.Finite ∧ c.gamLo ≤ numerical64 dyn.gamma ∧ numerical64 dyn.gamma ≤ c.gamHi := by
  have hInit := v2NuInit_ok u
  have hQ := v2NuExpQ_ok u
  refine v2InitialRtuDyn_cert_aux u hInit.1 ?_ (v2DynSpec1_ok u) (v2DynSpec2_ok u) (v2DynSpec3_ok u)
  rw [hInit.2]
  cases hPos : (v2NuQuarter u).1 with
  | true =>
    simp only [hPos, ↓reduceIte] at hQ ⊢
    exact exp_quarter_pos_tight (v2NuQuarter u).2 _ _ hQ.1 hQ.2
  | false =>
    simp only [hPos, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    exact exp_quarter_neg_tight (v2NuQuarter u).2 _ _ hQ.1.1 hQ.1.2 hQ.2.1 hQ.2.2

theorem hasDerivAt_realTanh (x : ℝ) : HasDerivAt realTanh (1 - (realTanh x) ^ 2) x := by
  rw [show realTanh = fun y => (1 - Real.exp (-(2 * y))) / (1 + Real.exp (-(2 * y))) from
    funext realTanh_eq_neg_exp]
  have hArg : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := by
    have h1 := ((hasDerivAt_id' x).const_mul (2 : ℝ)).neg; rw [mul_one] at h1; exact h1
  have hE := hArg.exp
  have hPos : 1 + Real.exp (-(2 * x)) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  have hDiv := (hE.const_sub 1).div (hE.const_add 1) hPos
  have hEq : (-(Real.exp (-(2 * x)) * -2) * (1 + Real.exp (-(2 * x))) -
      (1 - Real.exp (-(2 * x))) * (Real.exp (-(2 * x)) * -2)) /
      (1 + Real.exp (-(2 * x))) ^ 2 =
      1 - ((1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x)))) ^ 2 := by
    rw [div_pow, one_sub_div (pow_ne_zero 2 hPos)]
    congr 1
    let e := Real.exp (-(2 * x))
    change -(e * -2) * (1 + e) - (1 - e) * (e * -2) = (1 + e) ^ 2 - (1 - e) ^ 2
    rw [sq_sub_sq, mul_neg, neg_neg, mul_neg, sub_neg_eq_add, mul_comm (1 - e), ← mul_add,
      show (1 + e) + (1 - e) = 2 from by
        rw [← add_sub_assoc, add_right_comm 1 e 1, one_add_one_eq_two, add_sub_cancel_right],
      show (1 + e) - (1 - e) = e * 2 from by rw [add_sub_sub_cancel, ← two_mul, mul_comm],
      mul_comm]
  exact hEq ▸ hDiv

theorem realTanh_mono {a b : ℝ} (hab : a ≤ b) : realTanh a ≤ realTanh b :=
  realTanh_strictMono.monotone hab

theorem realTanh_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ realTanh u :=
  realTanh_nonneg_of_nonneg hu

private theorem realTanh_zero : realTanh 0 = 0 := by
  rw [realTanh_eq_neg_exp, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_div]

theorem realTanh_le_self {u : ℝ} (hu : 0 ≤ u) : realTanh u ≤ u :=
  sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg (fun x => x - realTanh x)
    (by rw [realTanh_zero, sub_zero])
    (fun x => (hasDerivAt_id' x).sub (hasDerivAt_realTanh x))
    (fun x _ => by rw [sub_sub_cancel]; exact sq_nonneg _)
    hu)

theorem realTanh_one_lipschitz_zero (x : ℝ) : |realTanh x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (realTanh_nonneg hx), abs_of_nonneg hx]; exact realTanh_le_self hx
  · have hxLt : x < 0 := lt_of_not_ge hx
    have hNeg : 0 ≤ -x := le_of_lt (neg_pos.mpr hxLt)
    have h1 := realTanh_le_self hNeg; rw [realTanh_odd] at h1
    have hTNeg : realTanh x ≤ 0 := by
      have h := realTanh_nonneg hNeg; rw [realTanh_odd] at h; exact neg_nonneg.mp h
    rw [abs_of_nonpos hTNeg, abs_of_neg hxLt]; exact h1

theorem realTanh_ge_sub_cube {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ realTanh u :=
  sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg (fun x => realTanh x - (x - x ^ 3 / 3))
    (by rw [realTanh_zero, zero_pow three_ne_zero, zero_div, sub_self, sub_self])
    (fun x =>
      have h3' : ((3 : Nat) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by
        rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ three_ne_zero]
      (hasDerivAt_realTanh x).sub
        ((hasDerivAt_id' x).sub (h3' ▸ ((hasDerivAt_pow 3 x).div_const 3))))
    (fun x _ => by
      rw [sub_sub_sub_cancel_left]
      exact sub_nonneg.mpr (sq_le_sq.mpr (realTanh_one_lipschitz_zero x)))
    hu)

theorem realTanh_ge_of_exp_ge {u e : ℝ} (hE : e ≤ Real.exp (2 * u)) (he : 1 ≤ e) :
    (e - 1) / (e + 1) ≤ realTanh u := by
  rw [realTanh_eq_neg_exp]
  have hePos : (0 : ℝ) < e := lt_of_lt_of_le zero_lt_one he
  have hInv : Real.exp (-(2 * u)) ≤ 1 / e := exp_neg_le_inv_of_le hePos hE
  rw [div_le_div_iff₀ (add_pos hePos zero_lt_one) (add_pos zero_lt_one (Real.exp_pos _))]
  have hMul : Real.exp (-(2 * u)) * e ≤ 1 := (le_div_iff₀ hePos).mp hInv
  have hDiff : (1 - Real.exp (-(2 * u))) * (e + 1) - (e - 1) * (1 + Real.exp (-(2 * u))) =
      2 * (1 - Real.exp (-(2 * u)) * e) := by
    rw [sub_mul, one_mul, mul_add, mul_one, sub_mul, one_mul, mul_add, mul_one,
      mul_comm e (Real.exp (-(2 * u))), two_mul (1 - Real.exp (-(2 * u)) * e)]
    abel
  exact sub_nonneg.mp (hDiff ▸ mul_nonneg r_0_le_2 (sub_nonneg.mpr hMul))

theorem realTanh_le_of_exp_neg_ge {u e : ℝ} (hE : e ≤ Real.exp (-(2 * u))) (he : 0 ≤ e) :
    realTanh u ≤ (1 - e) / (1 + e) := by
  rw [realTanh_eq_neg_exp]
  rw [div_le_div_iff₀ (add_pos zero_lt_one (Real.exp_pos _))
    (add_pos_of_pos_of_nonneg zero_lt_one he)]
  have hDiff : (1 - e) * (1 + Real.exp (-(2 * u))) - (1 - Real.exp (-(2 * u))) * (1 + e) =
      2 * (Real.exp (-(2 * u)) - e) := by
    rw [sub_mul, one_mul, mul_add, mul_one, sub_mul, one_mul, mul_add, mul_one,
      mul_comm (Real.exp (-(2 * u))) e, two_mul (Real.exp (-(2 * u)) - e)]
    abel
  exact sub_nonneg.mp (hDiff ▸ mul_nonneg r_0_le_2 (sub_nonneg.mpr hE))

private theorem r_tanh_rat_cmp {p2 lo : ℝ} (hCheck : 1 + lo ≤ p2 * (1 - lo)) :
    lo * (p2 + 1) ≤ p2 - 1 := by
  have hDiff : (p2 - 1) - lo * (p2 + 1) = p2 * (1 - lo) - (1 + lo) := by
    rw [mul_add, mul_sub, mul_one, mul_one, mul_comm lo p2, sub_sub, sub_sub,
      add_left_comm (1 : ℝ)]
  exact sub_nonneg.mp (hDiff ▸ sub_nonneg.mpr hCheck)

theorem realTanh_val_ge_cert {u p1 lo : ℚ} (hu : 0 ≤ u) (hp1Ge1 : 1 ≤ p1)
    (hp1 : p1 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)
    (hCheck : 1 + lo ≤ p1 ^ 2 * (1 - lo)) :
    (lo : ℝ) ≤ realTanh (u : ℝ) := by
  have hExp1 : (p1 : ℝ) ≤ Real.exp (u : ℝ) :=
    rtr (rle (q_le_to_r hp1) (by
      rw [rc_add, rc_add, rc_add, rc_add, rc_1, rc_div, rc_div, rc_div, rc_pow, rc_pow, rc_pow,
        Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat])) (exp_taylor4_ge (u : ℝ) (q_nn_to_r hu))
  have hp1R : (1 : ℝ) ≤ (p1 : ℝ) := rtr (le_of_eq rc_1.symm) (q_le_to_r hp1Ge1)
  have hExp : ((p1 ^ 2 : ℚ) : ℝ) ≤ Real.exp (2 * (u : ℝ)) :=
    r_exp_pow_step 2 (qtr zero_le_one hp1Ge1) hExp1 le_rfl (by rw [Nat.cast_ofNat])
  have hGe1 : (1 : ℝ) ≤ ((p1 ^ 2 : ℚ) : ℝ) :=
    rel (one_pow 2).symm (rle (rpow_l zero_le_one hp1R 2) (rc_pow p1 2).symm)
  have hCmp : (lo : ℝ) ≤ (((p1 ^ 2 : ℚ) : ℝ) - 1) / (((p1 ^ 2 : ℚ) : ℝ) + 1) := by
    rw [le_div_iff₀ (add_pos (lt_of_lt_of_le zero_lt_one hGe1) zero_lt_one)]
    have hC := q_le_to_r hCheck; rw [rc_add, rc_1, rc_mul, rc_sub, rc_1] at hC
    exact r_tanh_rat_cmp hC
  exact rtr hCmp (realTanh_ge_of_exp_ge hExp hGe1)

theorem realTanh_val_le_cert {u q1 q4 q8 hi : ℚ} (hu : 0 ≤ u)
    (hq1NN : 0 ≤ q1) (hq4NN : 0 ≤ q4) (hq8NN : 0 ≤ q8)
    (hq1 : q1 ≤ 1 - u / 8 + (u / 8) ^ 2 / 2 - (u / 8) ^ 3 / 6)
    (hq4 : q4 ≤ q1 ^ 4) (hq8 : q8 ≤ q4 ^ 2)
    (hCheck : 1 - q8 ^ 2 ≤ hi * (1 + q8 ^ 2)) :
    realTanh (u : ℝ) ≤ (hi : ℝ) := by
  have hStep : (q1 : ℝ) ≤ Real.exp (-((u : ℝ) / 8)) :=
    rtr (rle (q_le_to_r hq1) (by rw [r_cast_taylor3_div u 8, Rat.cast_ofNat]))
      (exp_neg_taylor3_le (rdiv_nn (q_nn_to_r hu) r_0_le_8))
  have hP4 : (q4 : ℝ) ≤ Real.exp (-((u : ℝ) / 2)) :=
    r_exp_pow_step 4 hq1NN hStep hq4 (by
      rw [mul_neg]; exact congrArg Neg.neg
        (r_mul_div_nat (n := 4) (m := 2) (by rw [Nat.cast_ofNat]; exact four_ne_zero) (u : ℝ)))
  have hP8 : (q8 : ℝ) ≤ Real.exp (-(u : ℝ)) :=
    r_exp_pow_step 2 hq4NN hP4 hq8 (by
      rw [mul_neg]; exact congrArg Neg.neg
        (r_mul_div_self_nat (n := 2) (by rw [Nat.cast_ofNat]; exact two_ne_zero) (u : ℝ)))
  have hP16 : ((q8 ^ 2 : ℚ) : ℝ) ≤ Real.exp (-(2 * (u : ℝ))) :=
    r_exp_pow_step 2 hq8NN hP8 le_rfl (by rw [Nat.cast_ofNat, mul_neg])
  have hCmp : (1 - ((q8 ^ 2 : ℚ) : ℝ)) / (1 + ((q8 ^ 2 : ℚ) : ℝ)) ≤ (hi : ℝ) := by
    rw [div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (q_nn_to_r (sq_nonneg q8)))]
    have hC := q_le_to_r hCheck; rw [rc_sub, rc_1, rc_mul, rc_add, rc_1] at hC; exact hC
  exact rtr (realTanh_le_of_exp_neg_ge hP16 (q_nn_to_r (sq_nonneg q8))) hCmp

theorem realTanh_mul_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    realTanh (c * x) ≤ c * realTanh x :=
  sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg (fun t => c * realTanh t - realTanh (c * t))
    (by rw [mul_zero, realTanh_zero, mul_zero, sub_zero])
    (fun t =>
      have hLin : HasDerivAt (fun s => c * s) c t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
      ((hasDerivAt_realTanh t).const_mul c).sub ((hasDerivAt_realTanh (c * t)).comp t hLin))
    (fun t ht => by
      rw [mul_comm (1 - (realTanh (c * t)) ^ 2) c, ← mul_sub, sub_sub_sub_cancel_left]
      have hLe : t ≤ c * t := rel (one_mul t).symm (rmul_r hc (le_of_lt ht))
      exact mul_nonneg (rtr zero_le_one hc)
        (sub_nonneg.mpr (rpow_l (realTanh_nonneg (le_of_lt ht)) (realTanh_mono hLe) 2)))
    hx)

private theorem exp_sinh_mul_ge {c u : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) :
    c * (Real.exp u - Real.exp (-u)) ≤ Real.exp (c * u) - Real.exp (-(c * u)) :=
  sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg
    (fun t => (Real.exp (c * t) - Real.exp (-(c * t))) - c * (Real.exp t - Real.exp (-t)))
    (by rw [mul_zero, neg_zero, Real.exp_zero, sub_self, mul_zero, sub_self])
    (fun t =>
      have hLin : HasDerivAt (fun s => c * s) c t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
      (hLin.exp.sub hLin.neg.exp).sub
        ((Real.hasDerivAt_exp t |>.sub (hasDerivAt_id' t).neg.exp).const_mul c))
    (fun t ht => by
      have hProd1 : Real.exp (c * t) * Real.exp (-((c + 1) * t)) = Real.exp (-t) := by
        rw [← Real.exp_add, add_mul, one_mul, neg_add, add_neg_cancel_left]
      have hProd2 : Real.exp t * Real.exp (-((c + 1) * t)) = Real.exp (-(c * t)) := by
        rw [← Real.exp_add, add_mul, one_mul, neg_add, add_comm (-(c * t)), add_neg_cancel_left]
      have hFact : (Real.exp (c * t) * c - Real.exp (-(c * t)) * -c) -
          c * (Real.exp t - Real.exp (-t) * -1) =
          c * ((Real.exp (c * t) - Real.exp t) * (1 - Real.exp (-((c + 1) * t)))) := by
        rw [mul_comm (Real.exp (c * t)) c, mul_neg (Real.exp (-(c * t))) c, sub_neg_eq_add,
          mul_comm (Real.exp (-(c * t))) c, mul_neg_one, sub_neg_eq_add, ← mul_add, ← mul_sub]
        congr 1
        rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, hProd1, hProd2, sub_sub_eq_add_sub,
          sub_add_eq_add_sub, sub_sub, add_comm (Real.exp (-t))]
      change 0 ≤ (Real.exp (c * t) * c - Real.exp (-(c * t)) * -c) -
          c * (Real.exp t - Real.exp (-t) * -1)
      rw [hFact]
      have hLe : t ≤ c * t := rel (one_mul t).symm (rmul_r hc (le_of_lt ht))
      exact mul_nonneg (rtr zero_le_one hc) (mul_nonneg
        (sub_nonneg.mpr (Real.exp_le_exp.mpr hLe))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (add_nonneg (rtr zero_le_one hc) zero_le_one) (le_of_lt ht)))))))
    hu)

private theorem realTanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < realTanh x := by
  rw [← realTanh_zero]; exact realTanh_strictMono hx

private theorem realTanh_deriv_ratio_nonneg {c t : ℝ} (hc : 1 ≤ c) (ht : 0 < t) :
    0 ≤ (1 - (realTanh t) ^ 2) * realTanh (c * t) -
      realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c) := by
  have hS := exp_sinh_mul_ge hc (le_of_lt (mul_pos zero_lt_two ht))
  rw [mul_left_comm c 2 t] at hS
  have hIdent : ∀ y : ℝ,
      realTanh y * (Real.exp (2 * y) + 2 + Real.exp (-(2 * y))) =
        Real.exp (2 * y) - Real.exp (-(2 * y)) ∧
      (1 - (realTanh y) ^ 2) * (Real.exp (2 * y) + 2 + Real.exp (-(2 * y))) = 4 := fun y => by
    set e := Real.exp (2 * y); set i := Real.exp (-(2 * y))
    have hE : i * e = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hE' : e * i = 1 := by rw [mul_comm, hE]
    have hPos : 1 + i ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
    have hFac : e + 2 + i = e * (1 + i) ^ 2 := by
      rw [add_sq, one_pow, mul_one, mul_add, mul_add, mul_one, mul_left_comm e 2 i, hE', mul_one,
        sq, ← mul_assoc, hE', one_mul]
    rw [realTanh_eq_neg_exp, hFac]
    constructor
    · rw [sq, mul_left_comm e (1 + i), ← mul_assoc, div_mul_cancel₀ _ hPos,
        mul_left_comm (1 - i) e (1 + i), mul_comm (1 - i) (1 + i), ← sq_sub_sq, one_pow,
        mul_sub, mul_one, sq, ← mul_assoc, hE', one_mul]
    · rw [div_pow, one_sub_div (pow_ne_zero 2 hPos), mul_comm e, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hPos), sq_sub_sq,
        show (1 + i) + (1 - i) = 2 from by
          rw [← add_sub_assoc, add_right_comm 1 i 1, one_add_one_eq_two, add_sub_cancel_right],
        show (1 + i) - (1 - i) = 2 * i from by rw [add_sub_sub_cancel, ← two_mul],
        ← mul_assoc, mul_assoc (2 * 2) i e, hE, mul_one]
      change ((2 : Nat) : ℝ) * ((2 : Nat) : ℝ) = ((4 : Nat) : ℝ); rw [← nc_mul]
  obtain ⟨hT1, hS1⟩ := hIdent t
  obtain ⟨hTc, hSc⟩ := hIdent (c * t)
  set D1 := Real.exp (2 * t) + 2 + Real.exp (-(2 * t))
  set Dc := Real.exp (2 * (c * t)) + 2 + Real.exp (-(2 * (c * t)))
  have hScaled : 0 ≤ ((1 - (realTanh t) ^ 2) * realTanh (c * t) -
        realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c)) * (D1 * Dc) := by
    have hEq : ((1 - (realTanh t) ^ 2) * realTanh (c * t) -
          realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c)) * (D1 * Dc) =
        ((1 - (realTanh t) ^ 2) * D1) * (realTanh (c * t) * Dc) -
        c * ((1 - (realTanh (c * t)) ^ 2) * Dc) * (realTanh t * D1) := by
      rw [sub_mul, mul_mul_mul_comm (1 - (realTanh t) ^ 2) (realTanh (c * t)) D1 Dc]
      congr 1
      rw [mul_mul_mul_comm (realTanh t) ((1 - (realTanh (c * t)) ^ 2) * c) D1 Dc,
        mul_comm (realTanh t * D1), mul_right_comm _ c Dc, mul_comm _ c]
    rw [hEq, hS1, hTc, hSc, hT1, mul_comm c 4, mul_assoc 4 c, ← mul_sub]
    exact mul_nonneg (nc_nn 4) (sub_nonneg.mpr hS)
  exact nonneg_of_mul_nonneg_left hScaled (mul_pos
    (add_pos (add_pos (Real.exp_pos _) zero_lt_two) (Real.exp_pos _))
    (add_pos (add_pos (Real.exp_pos _) zero_lt_two) (Real.exp_pos _)))

theorem realTanh_ratio_antitone {c x b : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) (hxb : x ≤ b) :
    realTanh (c * b) * realTanh x ≤ realTanh (c * x) * realTanh b := by
  rcases eq_or_lt_of_le hx with rfl | hxPos
  · rw [mul_zero, realTanh_zero, mul_zero, zero_mul]
  · have hbPos : 0 < b := lt_of_lt_of_le hxPos hxb
    have hcPos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hDeriv : ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s => realTanh s / realTanh (c * s))
          (((1 - (realTanh t) ^ 2) * realTanh (c * t) -
            realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c)) /
            (realTanh (c * t)) ^ 2) t := fun t ht =>
      (hasDerivAt_realTanh t).div ((hasDerivAt_realTanh (c * t)).comp t
        (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul c))
        (ne_of_gt (realTanh_pos_of_pos (mul_pos hcPos ht)))
    have hLe := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDeriv t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht; rw [(hDeriv t ht).deriv]
        exact rdiv_nn (realTanh_deriv_ratio_nonneg hc ht) (sq_nonneg _))
      hxPos hbPos hxb
    dsimp only at hLe
    rw [div_le_div_iff₀ (realTanh_pos_of_pos (mul_pos hcPos hxPos))
      (realTanh_pos_of_pos (mul_pos hcPos hbPos)),
      mul_comm (realTanh x), mul_comm (realTanh b)] at hLe
    exact hLe

theorem realTanh_val_ge {u lo : ℝ} (hu : 0 ≤ u)
    (hCheck : (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) ^ 2 * (1 - lo) ≥ 1 + lo)
    (_hLoLt : lo < 1) : lo ≤ realTanh u := by
  let p : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  have hpGe1 : (1 : ℝ) ≤ p :=
    rtr (le_add_of_nonneg_right hu)
      (rtr (le_add_of_nonneg_right (rdiv_nn (sq_nonneg u) r_0_le_2))
        (rtr (le_add_of_nonneg_right (rdiv_nn (pow_nonneg hu 3) r_0_le_6))
          (le_add_of_nonneg_right (rdiv_nn (pow_nonneg hu 4) r_0_le_24))))
  have hExp : p ^ 2 ≤ Real.exp (2 * u) :=
    rle (rpow_l (rtr zero_le_one hpGe1) (exp_taylor4_ge u hu) 2)
      ((Real.exp_nat_mul u 2).symm.trans (by rw [Nat.cast_ofNat]))
  have hGe1 : (1 : ℝ) ≤ p ^ 2 := rel (one_pow 2).symm (rpow_l zero_le_one hpGe1 2)
  have hCmp : lo ≤ (p ^ 2 - 1) / (p ^ 2 + 1) := by
    rw [le_div_iff₀ (add_pos (lt_of_lt_of_le zero_lt_one hGe1) zero_lt_one)]
    exact r_tanh_rat_cmp hCheck
  exact rtr hCmp (realTanh_ge_of_exp_ge hExp hGe1)

private def tanhMilliOk (nu nlo : Nat) : Bool :=
  let P : Nat := 24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
    4 * nu ^ 3 * 1000 + nu ^ 4
  decide (nlo < 1000 ∧ (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤ P ^ 2 * (1000 - nlo))

private theorem r_nat_div_sub (a b : Nat) (h : b ≤ a) :
    ((a - b : Nat) : ℝ) / 1000 = (a : ℝ) / 1000 - (b : ℝ) / 1000 := by
  rw [Nat.cast_sub h, sub_div]

private theorem r_milli_term_eq (nu k c m d : Nat) (hd : (d : ℝ) ≠ 0)
    (hEq : 24 * 1000 ^ 4 = c * m * (1000 ^ k * d)) :
    ((nu : ℝ) / 1000) ^ k / (d : ℝ) =
      ((c * nu ^ k * m : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
  rw [div_pow, div_div, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero k (ne_of_gt r_0_lt_1000)) hd) (ne_of_gt r_24e12_pos)]
  change (nu : ℝ) ^ k * ((24 * 1000 ^ 4 : Nat) : ℝ) =
    ((c * nu ^ k * m : Nat) : ℝ) * (((1000 : Nat) : ℝ) ^ k * (d : ℝ))
  rw [← nc_pow nu, ← nc_pow 1000, ← nc_mul, ← nc_mul, ← nc_mul]
  exact congrArg Nat.cast (by
    rw [Nat.mul_right_comm c (nu ^ k) m, Nat.mul_comm (c * m) (nu ^ k),
      Nat.mul_assoc (nu ^ k) (c * m), hEq])

private theorem r_milli_poly_eq (nu : Nat) :
    1 + (nu : ℝ) / 1000 + ((nu : ℝ) / 1000) ^ 2 / 2 + ((nu : ℝ) / 1000) ^ 3 / 6 +
      ((nu : ℝ) / 1000) ^ 4 / 24 =
      ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
        4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
  rw [nc_add, nc_add, nc_add, nc_add, add_div, add_div, add_div, add_div,
    ← div_self (ne_of_gt r_24e12_pos)]
  have h1 : (nu : ℝ) / 1000 = ((24 * nu * 1000 ^ 3 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    have h := r_milli_term_eq nu 1 24 ((1000 : Nat) ^ (3 : Nat)) 1
      (by rw [Nat.cast_one]; exact one_ne_zero) rfl
    rwa [pow_one, Nat.cast_one, div_one, Nat.pow_one] at h
  have h2 : ((nu : ℝ) / 1000) ^ 2 / 2 =
      ((12 * nu ^ 2 * 1000 ^ 2 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) :=
    r_milli_term_eq nu 2 12 ((1000 : Nat) ^ (2 : Nat)) 2
      (by rw [Nat.cast_ofNat]; exact two_ne_zero) rfl
  have h3 : ((nu : ℝ) / 1000) ^ 3 / 6 =
      ((4 * nu ^ 3 * 1000 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) :=
    r_milli_term_eq nu 3 4 1000 6 (ne_of_gt (nc_pos (by decide))) rfl
  have h4 : ((nu : ℝ) / 1000) ^ 4 / 24 =
      ((nu ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    have h := r_milli_term_eq nu 4 1 1 24 (ne_of_gt (nc_pos (by decide))) rfl
    rwa [Nat.one_mul, Nat.mul_one] at h
  rw [h4, h3, h2, h1]

private theorem realTanh_milli_ge (nu nlo : Nat) (hOk : tanhMilliOk nu nlo = true) :
    (nlo : ℝ) / 1000 ≤ realTanh ((nu : ℝ) / 1000) := by
  have hDec : nlo < 1000 ∧
      (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤
        (24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
          4 * nu ^ 3 * 1000 + nu ^ 4) ^ 2 * (1000 - nlo) := of_decide_eq_true hOk
  set D : ℝ := ((24 * 1000 ^ 4 : Nat) : ℝ)
  set P : ℝ := ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
    4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ)
  have hIneqR : ((1000 : ℝ) + (nlo : ℝ)) * D ^ 2 ≤ P ^ 2 * ((1000 : ℝ) - (nlo : ℝ)) := by
    have h := nc_le hDec.2
    rwa [nc_mul, nc_mul, nc_pow, nc_pow, nc_add, Nat.cast_sub (le_of_lt hDec.1),
      Nat.cast_ofNat] at h
  refine realTanh_val_ge (rdiv_nn (nc_nn nu) r_0_le_1000) ?_
    ((div_lt_one r_0_lt_1000).mpr (nc_lt hDec.1))
  rw [r_milli_poly_eq]
  have hDPos : (0 : ℝ) < D ^ 2 := pow_pos r_24e12_pos 2
  rw [show 1 - (nlo : ℝ) / 1000 = ((1000 : ℝ) - (nlo : ℝ)) / 1000 by
      rw [sub_div, div_self (ne_of_gt r_0_lt_1000)],
    show 1 + (nlo : ℝ) / 1000 = ((1000 : ℝ) + (nlo : ℝ)) / 1000 by
      rw [add_div, div_self (ne_of_gt r_0_lt_1000)],
    div_pow, div_mul_div_comm,
    show ((1000 : ℝ) + (nlo : ℝ)) / 1000 =
      (((1000 : ℝ) + (nlo : ℝ)) * D ^ 2) / (D ^ 2 * 1000) by
      rw [mul_comm (D ^ 2) (1000 : ℝ), mul_div_mul_right _ _ (ne_of_gt hDPos)]]
  exact rdiv_r hIneqR (le_of_lt (mul_pos hDPos r_0_lt_1000))

private def tanhPieceOkGen (aM bM rM e2M e4M na nb m1 v1 m2 v2 : Nat) : Bool :=
  decide (e2M ≤ na ∧ e4M ≤ (rM * na) / 1000 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
    aM * 10 ^ 7 + bM * 10 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1)) &&
  tanhMilliOk (na - e2M) m1 && tanhMilliOk (m1 - 3) v1 &&
  tanhMilliOk ((rM * na) / 1000 - e4M) m2 && tanhMilliOk (m2 - 3) v2

private def tanhChainOk (aM bM rM e2M e4M : Nat) :
    Nat → Nat → List (Nat × Nat × Nat × Nat × Nat) → Bool
  | _, _, [] => false
  | na, nbEnd, [(nb, m1, v1, m2, v2)] =>
      decide (nbEnd ≤ nb) && tanhPieceOkGen aM bM rM e2M e4M na nb m1 v1 m2 v2
  | na, nbEnd, (nb, m1, v1, m2, v2) :: rest =>
      tanhPieceOkGen aM bM rM e2M e4M na nb m1 v1 m2 v2 &&
      tanhChainOk aM bM rM e2M e4M nb nbEnd rest

private theorem r_sub_1e5_eq (v : Nat) :
    (v : ℝ) / 1000 - 1 / 100000 = (100 * (v : ℝ) - 1) / (10 : ℝ) ^ 5 := by
  have h105 : (10 : ℝ) ^ 5 = 100000 := by
    change ((10 : Nat) : ℝ) ^ 5 = ((100000 : Nat) : ℝ); rw [← nc_pow]; rfl
  have h100 : (100000 : ℝ) = 100 * 1000 := by
    change ((100000 : Nat) : ℝ) = ((100 : Nat) : ℝ) * ((1000 : Nat) : ℝ); rw [← nc_mul]
  have h100Pos : (0 : ℝ) < 100 := by
    simpa only [Nat.cast_ofNat] using nc_pos (by decide : 0 < 100)
  rw [h105, sub_div, h100, mul_div_mul_left _ _ (ne_of_gt h100Pos)]

private theorem r_quad_1e10_eq_gen (aM bM nb : Nat) :
    (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * ((nb : ℝ) / 1000) ^ 2 =
      ((aM : ℝ) * (10 : ℝ) ^ 7 + (bM : ℝ) * 10 * (nb : ℝ) ^ 2) / (10 : ℝ) ^ 10 := by
  have h10 : (10 : ℝ) ≠ 0 := ne_of_gt (nc_pos (by decide : 0 < 10))
  have hA : (10 : ℝ) ^ 10 = 1000 * (10 : ℝ) ^ 7 := by
    change ((10 : Nat) : ℝ) ^ 10 = ((1000 : Nat) : ℝ) * ((10 : Nat) : ℝ) ^ 7
    rw [← nc_pow, ← nc_pow, ← nc_mul]; rfl
  have hB : (10 : ℝ) ^ 10 = (1000 * (1000 : ℝ) ^ 2) * 10 := by
    change ((10 : Nat) : ℝ) ^ 10 =
      (((1000 : Nat) : ℝ) * ((1000 : Nat) : ℝ) ^ 2) * ((10 : Nat) : ℝ)
    rw [← nc_pow, ← nc_pow, ← nc_mul, ← nc_mul]; rfl
  rw [add_div, div_pow, div_mul_div_comm]
  congr 1
  · rw [hA, mul_div_mul_right _ _ (pow_ne_zero 7 h10)]
  · rw [hB, mul_right_comm (bM : ℝ) 10 ((nb : ℝ) ^ 2), mul_div_mul_right _ _ h10]

private theorem r_nat_mul_div_le (rM na : Nat) :
    (((rM * na) / 1000 : Nat) : ℝ) / 1000 ≤ ((rM : ℝ) / 1000) * ((na : ℝ) / 1000) := by
  have hR : ((((rM * na) / 1000 : Nat) : ℝ) * 1000) ≤ (rM : ℝ) * (na : ℝ) := by
    have h := nc_le (Nat.div_mul_le_self (rM * na) 1000)
    rwa [nc_mul, nc_mul, Nat.cast_ofNat] at h
  rw [div_mul_div_comm]
  have hDiv := rdiv_r hR (mul_nonneg r_0_le_1000 r_0_le_1000)
  rwa [mul_div_mul_right _ _ (ne_of_gt r_0_lt_1000)] at hDiv

private theorem r_1e5_le_1e3 : (1 / 100000 : ℝ) ≤ 1 / 1000 := by
  have hPos : (0 : ℝ) < 100000 := by
    simpa only [Nat.cast_ofNat] using nc_pos (by decide : 0 < 100000)
  rw [div_le_div_iff₀ hPos r_0_lt_1000, one_mul, one_mul]
  exact rle (rel (Nat.cast_ofNat (R := ℝ) (n := 1000)).symm (nc_le (by decide : 1000 ≤ 100000)))
    (Nat.cast_ofNat (R := ℝ) (n := 100000))

private theorem tanh_piece_step_gen {t : ℝ} (aM bM rM e2M e4M na nb m1 v1 m2 v2 : Nat)
    (hOk : tanhPieceOkGen aM bM rM e2M e4M na nb m1 v1 m2 v2 = true)
    (hat : (na : ℝ) / 1000 ≤ t) (htb : t ≤ (nb : ℝ) / 1000) :
    (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * t ^ 2 ≤
      (realTanh (realTanh (t - (e2M : ℝ) / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) - 3 / 1000) - 1 / 100000) := by
  unfold tanhPieceOkGen at hOk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨hBas, hT1⟩, hT2⟩, hT3⟩, hT4⟩ := hOk
  have hD : e2M ≤ na ∧ e4M ≤ (rM * na) / 1000 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      aM * 10 ^ 7 + bM * 10 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1) := of_decide_eq_true hBas
  have ha1 : (m1 : ℝ) / 1000 ≤ realTanh (t - (e2M : ℝ) / 1000) :=
    rtr (rle (realTanh_milli_ge (na - e2M) m1 hT1) (by rw [r_nat_div_sub _ _ hD.1]))
      (realTanh_mono (rsub_r hat _))
  have hv1 : (v1 : ℝ) / 1000 ≤ realTanh (realTanh (t - (e2M : ℝ) / 1000) - 3 / 1000) :=
    rtr (rle (realTanh_milli_ge (m1 - 3) v1 hT2)
      (by rw [r_nat_div_sub _ _ hD.2.2.1, Nat.cast_ofNat]))
      (realTanh_mono (rsub_r ha1 _))
  have ha2 : (m2 : ℝ) / 1000 ≤ realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) :=
    rtr (rle (realTanh_milli_ge ((rM * na) / 1000 - e4M) m2 hT3)
      (by rw [r_nat_div_sub _ _ hD.2.1]))
      (realTanh_mono (rsub_r
        (rtr (r_nat_mul_div_le rM na) (rmul_l hat (rdiv_nn (nc_nn rM) r_0_le_1000))) _))
  have hv2 : (v2 : ℝ) / 1000 ≤
      realTanh (realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) - 3 / 1000) :=
    rtr (rle (realTanh_milli_ge (m2 - 3) v2 hT4)
      (by rw [r_nat_div_sub _ _ hD.2.2.2.1, Nat.cast_ofNat])) (realTanh_mono (rsub_r ha2 _))
  have hp1 : 0 ≤ (v1 : ℝ) / 1000 - 1 / 100000 :=
    sub_nonneg.mpr (rtr r_1e5_le_1e3
      (rdiv_r (rel Nat.cast_one.symm (nc_le hD.2.2.2.2.1)) r_0_le_1000))
  have hp2 : 0 ≤ (v2 : ℝ) / 1000 - 1 / 100000 :=
    sub_nonneg.mpr (rtr r_1e5_le_1e3
      (rdiv_r (rel Nat.cast_one.symm (nc_le hD.2.2.2.2.2.1)) r_0_le_1000))
  have hProd := mul_le_mul (rsub_r hv1 (1 / 100000)) (rsub_r hv2 (1 / 100000)) hp2
    (rtr hp1 (rsub_r hv1 _))
  have hSq : t ^ 2 ≤ ((nb : ℝ) / 1000) ^ 2 :=
    rpow_l (rtr (rdiv_nn (nc_nn na) r_0_le_1000) hat) htb 2
  have hChkR := nc_le hD.2.2.2.2.2.2
  have h100v1 : 1 ≤ 100 * v1 := Nat.le_trans (by decide) (Nat.mul_le_mul_left 100 hD.2.2.2.2.1)
  have h100v2 : 1 ≤ 100 * v2 := Nat.le_trans (by decide) (Nat.mul_le_mul_left 100 hD.2.2.2.2.2.1)
  rw [nc_add, nc_mul, nc_mul, nc_mul, nc_mul, nc_pow, nc_pow, Nat.cast_sub h100v1,
    Nat.cast_sub h100v2, nc_mul, nc_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hChkR
  have hNum : (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * ((nb : ℝ) / 1000) ^ 2 ≤
      ((v1 : ℝ) / 1000 - 1 / 100000) * ((v2 : ℝ) / 1000 - 1 / 100000) := by
    rw [r_quad_1e10_eq_gen, r_sub_1e5_eq, r_sub_1e5_eq, div_mul_div_comm, ← pow_add]
    exact rdiv_r hChkR (pow_nonneg (nc_nn 10) 10)
  exact rtr (radd le_rfl (rmul_l hSq (rdiv_nn (nc_nn bM) r_0_le_1000))) (rtr hNum hProd)

private theorem tanh_chain_step {t : ℝ} (aM bM rM e2M e4M : Nat)
    (segs : List (Nat × Nat × Nat × Nat × Nat)) :
    ∀ (na nbEnd : Nat),
      tanhChainOk aM bM rM e2M e4M na nbEnd segs = true →
      (na : ℝ) / 1000 ≤ t → t ≤ (nbEnd : ℝ) / 1000 →
      (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * t ^ 2 ≤
        (realTanh (realTanh (t - (e2M : ℝ) / 1000) - 3 / 1000) - 1 / 100000) *
        (realTanh (realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) - 3 / 1000) -
          1 / 100000) := by
  induction segs with
  | nil => intro _ _ hOk _ _; cases hOk
  | cons seg rest ih =>
    rcases seg with ⟨nb, m1, v1, m2, v2⟩
    intro na nbEnd hOk hat htb
    cases rest with
    | nil =>
      unfold tanhChainOk at hOk; rw [Bool.and_eq_true] at hOk
      exact tanh_piece_step_gen aM bM rM e2M e4M na nb m1 v1 m2 v2 hOk.2 hat
        (rtr htb (rdiv_r (nc_le (of_decide_eq_true hOk.1)) r_0_le_1000))
    | cons seg2 rest2 =>
      unfold tanhChainOk at hOk; rw [Bool.and_eq_true] at hOk
      by_cases hLe : t ≤ (nb : ℝ) / 1000
      · exact tanh_piece_step_gen aM bM rM e2M e4M na nb m1 v1 m2 v2 hOk.1 hat hLe
      · exact ih nb nbEnd hOk.2 (le_of_not_ge hLe) htb

structure TanhUnitChain where
  na0 : Nat
  nbEnd : Nat
  rM : Nat
  aM : Nat
  m1First : Nat
  v1First : Nat
  m2First : Nat
  v2First : Nat
  segs : List (Nat × Nat × Nat × Nat × Nat)

def v2TanhUnitChain : Fin 8 → TanhUnitChain
  | ⟨0, _⟩ => ⟨588, 2385, 476, 60, 500, 459, 227, 220,
      [(739, 500, 459, 227, 220), (1107, 604, 537, 294, 283),
       (1678, 787, 654, 445, 415), (2143, 923, 724, 635, 559),
       (2336, 966, 744, 748, 631), (2385, 976, 748, 785, 653)]⟩
  | ⟨1, _⟩ => ⟨587, 2380, 491, 67, 499, 458, 236, 228,
      [(706, 499, 458, 236, 228), (1023, 583, 522, 290, 279),
       (1571, 753, 634, 425, 398), (2082, 907, 717, 618, 547),
       (2314, 962, 742, 749, 632), (2380, 975, 748, 794, 658)]⟩
  | ⟨2, _⟩ => ⟨578, 2344, 527, 80, 492, 453, 251, 243,
      [(633, 492, 453, 251, 243), (816, 533, 485, 278, 268),
       (1248, 650, 569, 365, 346), (1842, 834, 680, 543, 492),
       (2230, 943, 733, 726, 618), (2344, 971, 746, 808, 666)]⟩
  | ⟨3, _⟩ => ⟨567, 2300, 553, 85, 484, 446, 259, 250,
      [(594, 484, 446, 259, 250), (697, 504, 462, 273, 263),
       (1007, 577, 518, 325, 311), (1584, 746, 630, 469, 434),
       (2118, 909, 718, 678, 587), (2300, 965, 743, 806, 664)]⟩
  | ⟨4, _⟩ => ⟨500, 2026, 649, 85, 431, 403, 270, 260,
      [(513, 431, 403, 270, 260), (577, 442, 412, 277, 267),
       (831, 492, 453, 315, 302), (1452, 659, 575, 455, 423),
       (2026, 885, 706, 712, 609)]⟩
  | ⟨5, _⟩ => ⟨434, 1759, 724, 75, 376, 356, 260, 251,
      [(437, 376, 356, 260, 251), (459, 379, 359, 262, 253),
       (575, 397, 374, 277, 267), (1010, 490, 451, 353, 336),
       (1759, 748, 631, 593, 529)]⟩
  | ⟨6, _⟩ => ⟨364, 1474, 800, 59, 314, 301, 239, 231,
      [(374, 314, 301, 239, 231), (440, 323, 309, 246, 238),
       (756, 381, 360, 295, 283), (1474, 615, 545, 505, 463)]⟩
  | ⟨7, _⟩ => ⟨238, 967, 907, 26, 197, 191, 166, 161,
      [(251, 197, 191, 166, 161), (348, 209, 203, 178, 173),
       (787, 300, 288, 261, 252), (967, 633, 557, 581, 520)]⟩

private theorem v2TanhChain_ok : ∀ u : Fin 8,
    tanhChainOk (v2TanhUnitChain u).aM 75 (v2TanhUnitChain u).rM 38 47
      (v2TanhUnitChain u).na0 (v2TanhUnitChain u).nbEnd (v2TanhUnitChain u).segs = true := by
  decide +kernel

theorem piecewise_tanh_prod_lower_v2 (u : Fin 8) {t : ℝ}
    (htLo : ((v2TanhUnitChain u).na0 : ℝ) / 1000 ≤ t)
    (htHi : t ≤ ((v2TanhUnitChain u).nbEnd : ℝ) / 1000) :
    ((v2TanhUnitChain u).aM : ℝ) / 1000 + (75 / 1000 : ℝ) * t ^ 2 ≤
      (realTanh (realTanh (t - 38 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh ((((v2TanhUnitChain u).rM : ℝ) / 1000) * t - 47 / 1000) - 3 / 1000) -
        1 / 100000) := by
  have h := tanh_chain_step (v2TanhUnitChain u).aM 75 (v2TanhUnitChain u).rM 38 47
    (v2TanhUnitChain u).segs (v2TanhUnitChain u).na0 (v2TanhUnitChain u).nbEnd
    (v2TanhChain_ok u) htLo htHi
  simpa only [Nat.cast_ofNat] using h

private theorem v2TanhFirst_ok : ∀ u : Fin 8,
    let ch := v2TanhUnitChain u
    decide (38 ≤ ch.na0 ∧ 47 ≤ (ch.rM * ch.na0) / 1000 ∧ 3 ≤ ch.m1First ∧ 3 ≤ ch.m2First) &&
    tanhMilliOk (ch.na0 - 38) ch.m1First && tanhMilliOk (ch.m1First - 3) ch.v1First &&
    tanhMilliOk ((ch.rM * ch.na0) / 1000 - 47) ch.m2First &&
    tanhMilliOk (ch.m2First - 3) ch.v2First = true := by decide +kernel

theorem v2TanhUnit_first_bounds (u : Fin 8) :
    let ch := v2TanhUnitChain u
    (ch.m1First : ℝ) / 1000 ≤ realTanh ((ch.na0 : ℝ) / 1000 - 38 / 1000) ∧
    (ch.v1First : ℝ) / 1000 ≤ realTanh ((ch.m1First : ℝ) / 1000 - 3 / 1000) ∧
    (ch.m2First : ℝ) / 1000 ≤ realTanh (((ch.rM : ℝ) / 1000) * ((ch.na0 : ℝ) / 1000) - 47 / 1000) ∧
    (ch.v2First : ℝ) / 1000 ≤ realTanh ((ch.m2First : ℝ) / 1000 - 3 / 1000) := by
  have hOk := v2TanhFirst_ok u
  dsimp only at hOk ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨hBas, hT1⟩, hT2⟩, hT3⟩, hT4⟩ := hOk
  have hD := of_decide_eq_true hBas
  exact ⟨rle (realTanh_milli_ge _ _ hT1) (by rw [r_nat_div_sub _ _ hD.1, Nat.cast_ofNat]),
    rle (realTanh_milli_ge _ _ hT2) (by rw [r_nat_div_sub _ _ hD.2.2.1, Nat.cast_ofNat]),
    rtr (rle (realTanh_milli_ge _ _ hT3) (by rw [r_nat_div_sub _ _ hD.2.1, Nat.cast_ofNat]))
      (realTanh_mono (rsub_r (r_nat_mul_div_le _ _) _)),
    rle (realTanh_milli_ge _ _ hT4) (by rw [r_nat_div_sub _ _ hD.2.2.2, Nat.cast_ofNat])⟩

theorem portableTanh_err_1e6 {x : Binary32} (hx : x.Finite) :
    (Portable.tanh x).Finite ∧
      |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤ 1 / 1000000 := by
  have hT := tanh_error x hx
  have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have h := realTanh_bounds (numerical32 x : ℝ)
    have hz := ulp_zpow Format.binary32 0; rw [zpow_zero] at hz
    exact rtr (ulp_mono Format.binary32 (abs_nonneg _)
      (abs_le.mpr ⟨le_of_lt h.1, le_of_lt h.2⟩)) (le_of_eq hz)
  have hFin : (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000 := by
    have h := q_le_to_r dynK2.2.2.2.2.2.2
    rw [rc_mul, rc_add, rc_div, rc_div, rc_1, Rat.cast_ofNat, Rat.cast_ofNat,
      r_zpow_cast, r_zpow_cast] at h; exact h
  exact ⟨hT.1, rtr hT.2.2.2.1 (rtr (rmul_l hUlp
    (add_nonneg (rdiv_nn zero_le_one r_0_le_2) (zpow_nonneg r_0_le_2 _))) hFin)⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Dyn
