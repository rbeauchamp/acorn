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

private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem q_nn_to_r {a : ℚ} (h : 0 ≤ a) : (0 : ℝ) ≤ (a : ℝ) :=
  Rat.cast_nonneg.mpr h

private theorem q_pos_to_r {a : ℚ} (h : 0 < a) : (0 : ℝ) < (a : ℝ) :=
  Rat.cast_pos.mpr h

private theorem r_0_le_2 : (0 : ℝ) ≤ 2 := by
  have h := q_nn_to_r (a := 2) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_0_le_6 : (0 : ℝ) ≤ 6 := by
  have h := q_nn_to_r (a := 6) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_0_le_24 : (0 : ℝ) ≤ 24 := by
  have h := q_nn_to_r (a := 24) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_0_lt_1000 : (0 : ℝ) < 1000 := by
  have h := q_pos_to_r (a := 1000) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_zpow_cast (n : Int) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n :=
  (Rat.cast_zpow (2 : ℚ) n).trans (congrArg (· ^ n) (Rat.cast_ofNat (α := ℝ) 2))

private theorem r_cast_le_add_one {a b : ℚ} (h : b ≤ a + 1) : (b : ℝ) ≤ (a : ℝ) + 1 := by
  have hR := q_le_to_r h; rwa [Rat.cast_add, Rat.cast_one] at hR

private theorem r_cast_one_div_le {a b : ℚ} (h : 1 / a ≤ b) : (1 : ℝ) / (a : ℝ) ≤ (b : ℝ) := by
  have hR := q_le_to_r h; rwa [Rat.cast_div, Rat.cast_one] at hR

private theorem r_cast_mul_zpow_le {k : Int} {a b : ℚ} (h : (2 : ℚ) ^ k * a ≤ b) :
    (2 : ℝ) ^ k * (a : ℝ) ≤ (b : ℝ) := by
  have hR := q_le_to_r h; rwa [Rat.cast_mul, r_zpow_cast] at hR

private theorem r_nat_div_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd),
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr h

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
  exact le_trans (sub_le_sub_right hy e) (sub_le_comm.mp (le_trans h1 hSub))

theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) hSub))
    (add_le_add hy le_rfl)

theorem r_abs_ge_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  exact le_trans (sub_le_sub_right hy e) (sub_le_comm.mp (le_trans h1 hSub))

theorem r_abs_le_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) hSub))
    (add_le_add hy le_rfl)

private theorem exp_one_tight :
    ((2707 / 1000 : ℚ) : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ ((2730 / 1000 : ℚ) : ℝ) :=
  ⟨le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9),
    le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)⟩

private theorem exp_neg_nat_tight (k : Nat) (lo hi pLo pHi : ℚ)
    (hPLo : pLo ≤ (2707 / 1000 : ℚ) ^ k) (hPHi : (2730 / 1000 : ℚ) ^ k ≤ pHi)
    (hLoPos : 0 < lo) (hHiPos : 0 < hi)
    (hLoChk : lo * pHi ≤ 1) (hHiChk : 1 ≤ hi * pLo) :
    (lo : ℝ) ≤ Real.exp (-(k : ℝ)) ∧ Real.exp (-(k : ℝ)) ≤ (hi : ℝ) := by
  have h1 := exp_one_tight
  have hPowLo : (pLo : ℝ) ≤ Real.exp (k : ℝ) := by
    have hP := pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) h1.1 k
    rw [← Real.exp_nat_mul, mul_one, ← Rat.cast_pow] at hP
    exact le_trans (q_le_to_r hPLo) hP
  have hPowHi : Real.exp (k : ℝ) ≤ (pHi : ℝ) := by
    have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1.2 k
    rw [← Real.exp_nat_mul, mul_one, ← Rat.cast_pow] at hP
    exact le_trans hP (q_le_to_r hPHi)
  constructor
  · rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    have hM := mul_le_mul_of_nonneg_left hPowHi (le_of_lt (q_pos_to_r hLoPos))
    have hC := q_le_to_r hLoChk; rw [Rat.cast_mul, Rat.cast_one] at hC
    exact le_trans hM hC
  · rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hM := mul_le_mul_of_nonneg_left hPowLo (le_of_lt (q_pos_to_r hHiPos))
    have hC := q_le_to_r hHiChk; rw [Rat.cast_mul, Rat.cast_one] at hC
    exact le_trans hC hM

private theorem exp_neg2_tight :
    ((134 / 1000 : ℚ) : ℝ) ≤ Real.exp (-2 : ℝ) ∧ Real.exp (-2 : ℝ) ≤ ((137 / 1000 : ℚ) : ℝ) := by
  have h := exp_neg_nat_tight 2 (134 / 1000) (137 / 1000) (732 / 100) (746 / 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_ofNat] at h; exact h

private theorem exp_neg3_tight :
    ((49 / 1000 : ℚ) : ℝ) ≤ Real.exp (-3 : ℝ) ∧ Real.exp (-3 : ℝ) ≤ ((51 / 1000 : ℚ) : ℝ) := by
  have h := exp_neg_nat_tight 3 (49 / 1000) (51 / 1000) (198 / 10) (204 / 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_ofNat] at h; exact h

private theorem sin_cos_small_bounds {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    1 - t ^ 2 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 ∧
      t - t ^ 3 / 6 ≤ Real.sin t ∧ Real.sin t ≤ t := by
  have hSinLe : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu => Real.sin_le hu
  have hCosGe : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu => by
    have hMono : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub
          (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · exact (Real.differentiable_cos.sub (differentiable_const _ |>.sub
          ((differentiable_pow 2).div_const 2))).differentiableOn
      · intro x hx
        have h2' : ((2 : Nat) : ℝ) * x ^ (2 - 1) / 2 = x := by
          rw [Nat.cast_ofNat, pow_one, mul_div_cancel_left₀ x two_ne_zero]
        have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
          have h := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
          rw [h2'] at h; exact h
        have hD : HasDerivAt (fun y => Real.cos y - (1 - y ^ 2 / 2)) (-Real.sin x - -x) x :=
          (Real.hasDerivAt_cos x).sub h2
        rw [hD.deriv, sub_neg_eq_add, neg_add_eq_sub]
        rw [interior_Ici] at hx
        exact sub_nonneg.mpr (hSinLe x (le_of_lt hx))
    have h0 := hMono (le_refl (0 : ℝ)) hu hu
    dsimp only at h0
    rw [Real.cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at h0
    exact sub_nonneg.mp h0
  have hSinGe : t - t ^ 3 / 6 ≤ Real.sin t := by
    have hMono : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sin.sub
          (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
      · exact (Real.differentiable_sin.sub (differentiable_id.sub
          ((differentiable_pow 3).div_const 6))).differentiableOn
      · intro x hx
        have h3' : ((3 : Nat) : ℝ) * x ^ (3 - 1) / 6 = x ^ 2 / 2 := by
          have h6 : (6 : ℝ) = 3 * 2 := by
            change ((6 : Nat) : ℝ) = ((3 : Nat) : ℝ) * ((2 : Nat) : ℝ); rw [← Nat.cast_mul]
          rw [Nat.cast_ofNat, h6, mul_div_mul_left _ _ three_ne_zero]
        have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
          have h := (hasDerivAt_pow 3 x).div_const 6
          rw [h3'] at h; exact h
        have hD : HasDerivAt (fun y => Real.sin y - (y - y ^ 3 / 6))
            (Real.cos x - (1 - x ^ 2 / 2)) x :=
          (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub h2)
        rw [hD.deriv]
        rw [interior_Ici] at hx
        exact sub_nonneg.mpr (hCosGe x (le_of_lt hx))
    have h0 := hMono (le_refl (0 : ℝ)) ht0 ht0
    dsimp only at h0
    rw [Real.sin_zero, zero_pow three_ne_zero, zero_div, sub_self, sub_self] at h0
    exact sub_nonneg.mp h0
  exact ⟨hCosGe t ht0, Real.cos_le_one t, hSinGe, hSinLe t ht0⟩

private theorem q_le_of_r_abs {x lo e : ℚ} {y : ℝ}
    (hErr : |(x : ℝ) - y| ≤ (e : ℝ)) (hLo : ((lo + e : ℚ) : ℝ) ≤ y) : lo ≤ x := by
  rw [Rat.cast_add] at hLo
  have h1 : y - (e : ℝ) ≤ (x : ℝ) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hErr).1
  exact (Rat.cast_le (K := ℝ)).mp (le_trans (le_sub_iff_add_le.mpr hLo) h1)

private theorem q_ge_of_r_abs {x hi e : ℚ} {y : ℝ}
    (hErr : |(x : ℝ) - y| ≤ (e : ℝ)) (hHi : y ≤ ((hi - e : ℚ) : ℝ)) : x ≤ hi := by
  rw [Rat.cast_sub] at hHi
  exact (Rat.cast_le (K := ℝ)).mp
    (le_trans (sub_le_iff_le_add'.mp (abs_le.mp hErr).2) (le_sub_iff_add_le.mp hHi))

private theorem exp_neg_le_inv_of_le {x c : ℝ} (hc : 0 < c) (h : c ≤ Real.exp x) :
    Real.exp (-x) ≤ 1 / c := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hc h

private theorem b64_mul_pos_interval (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (lo hi : ℚ) {aLo aHi bLo bHi : ℚ}
    (ha0 : 0 ≤ aLo) (hb0 : 0 ≤ bLo)
    (haLo : aLo ≤ numerical64 a) (haHi : numerical64 a ≤ aHi)
    (hbLo : bLo ≤ numerical64 b) (hbHi : numerical64 b ≤ bHi)
    (hProd : aHi * bHi ≤ 65536)
    (hLo : lo + 1 / 1000000000 ≤ aLo * bLo)
    (hHi : aHi * bHi + 1 / 1000000000 ≤ hi) :
    (a.mul b).Finite ∧ lo ≤ numerical64 (a.mul b) ∧ numerical64 (a.mul b) ≤ hi := by
  have haNN : 0 ≤ numerical64 a := le_trans ha0 haLo
  have hbNN : 0 ≤ numerical64 b := le_trans hb0 hbLo
  have hMHi : numerical64 a * numerical64 b ≤ aHi * bHi :=
    mul_le_mul haHi hbHi hbNN (le_trans haNN haHi)
  have hMLo : aLo * bLo ≤ numerical64 a * numerical64 b :=
    mul_le_mul haLo hbLo hb0 haNN
  have hM := binary64_mul_finite_error a b ha hb
    (by rw [abs_of_nonneg (mul_nonneg haNN hbNN)]; exact le_trans hMHi hProd)
  have hE : |numerical64 (a.mul b) - numerical64 a * numerical64 b| ≤ 1 / 1000000000 :=
    le_trans hM.2 (by decide +kernel)
  have hB := abs_le.mp hE
  have h1 : numerical64 a * numerical64 b - 1 / 1000000000 ≤ numerical64 (a.mul b) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hB.1
  exact ⟨hM.1, le_trans (le_sub_iff_add_le.mpr (le_trans hLo hMLo)) h1,
    le_trans (sub_le_iff_le_add'.mp hB.2) (le_trans (add_le_add hMHi le_rfl) hHi)⟩

private theorem rtu_dyn_tail_bounds (nu theta : Binary64)
    (hNuF : nu.Finite) (hThF : theta.Finite)
    (hNuLo : (489 / 10000 : ℚ) ≤ numerical64 nu) (hNuHi : numerical64 nu ≤ 511 / 10000)
    (hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta) (hThHi : numerical64 theta ≤ 1371 / 10000) :
    let r := PortableTrig.expWide64 nu.negate
    let sc := PortableTrig.sincosWide theta
    let s := PortableTrig.expm1NegWide (PortableTrig.two64.mul nu)
    (r.mul sc.1).Finite ∧ (938 / 1000 : ℚ) ≤ numerical64 (r.mul sc.1) ∧
    numerical64 (r.mul sc.1) ≤ 950 / 1000 ∧
    (r.mul sc.2).Finite ∧ (124 / 1000 : ℚ) ≤ numerical64 (r.mul sc.2) ∧
    numerical64 (r.mul sc.2) ≤ 134 / 1000 ∧
    (PortableTrig.sqrtWide s).Finite ∧
    (300 / 1000 : ℚ) ≤ numerical64 (PortableTrig.sqrtWide s) ∧
    numerical64 (PortableTrig.sqrtWide s) ≤ 320 / 1000 := by
  have hNegNuF : nu.negate.Finite := binary64_negate_finite nu hNuF
  have hNegNuV : numerical64 nu.negate = -numerical64 nu := binary64_negate_numerical nu hNuF
  have hR := expWide64_rel_error nu.negate hNegNuF
    (by rw [hNegNuV]; exact le_trans (by decide +kernel) (neg_le_neg hNuHi))
    (by rw [hNegNuV]; exact le_trans (neg_le_neg hNuLo) (by decide +kernel))
  let r := PortableTrig.expWide64 nu.negate
  have hNuLoR : ((489 / 10000 : ℚ) : ℝ) ≤ (numerical64 nu : ℝ) := q_le_to_r hNuLo
  have hNuHiR : (numerical64 nu : ℝ) ≤ ((511 / 10000 : ℚ) : ℝ) := q_le_to_r hNuHi
  have hExpNegNuLo : ((9489 / 10000 : ℚ) : ℝ) ≤ Real.exp (-(numerical64 nu : ℝ)) := by
    have hQ : ((9489 / 10000 : ℚ) : ℝ) ≤ -((511 / 10000 : ℚ) : ℝ) + 1 := by
      have h := r_cast_le_add_one (a := -(511 / 10000)) (b := 9489 / 10000) (by decide +kernel)
      rwa [Rat.cast_neg] at h
    exact le_trans hQ
      (le_trans (add_le_add (neg_le_neg hNuHiR) (le_refl (1 : ℝ))) (Real.add_one_le_exp _))
  have hExpNegNuHi : Real.exp (-(numerical64 nu : ℝ)) ≤ ((9535 / 10000 : ℚ) : ℝ) :=
    le_trans (exp_neg_le_inv_of_le (x := (numerical64 nu : ℝ))
      (q_pos_to_r (by decide +kernel : (0 : ℚ) < 10489 / 10000))
      (le_trans (r_cast_le_add_one (by decide +kernel))
        (le_trans (add_le_add hNuLoR (le_refl (1 : ℝ))) (Real.add_one_le_exp _))))
      (r_cast_one_div_le (by decide +kernel))
  have h1e9Eq : (1 / 1000000000 : ℝ) = ((1 / 1000000000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hRErr : |(numerical64 r : ℝ) - Real.exp (-(numerical64 nu : ℝ))| ≤
      ((1 / 100000000 : ℚ) : ℝ) := by
    have h := hR.2.2; rw [hNegNuV, Rat.cast_neg, h1e9Eq] at h
    have hC : ((1 / 1000000000 : ℚ) : ℝ) * ((9535 / 10000 : ℚ) : ℝ) ≤
        ((1 / 100000000 : ℚ) : ℝ) := by
      rw [← Rat.cast_mul]; exact q_le_to_r (by decide +kernel)
    exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hExpNegNuHi
      (q_nn_to_r (by decide +kernel))) hC)
  have hRLo : (948 / 1000 : ℚ) ≤ numerical64 r :=
    q_le_of_r_abs hRErr (le_trans (q_le_to_r (by decide +kernel)) hExpNegNuLo)
  have hRHi : numerical64 r ≤ 954 / 1000 :=
    q_ge_of_r_abs hRErr (le_trans hExpNegNuHi (q_le_to_r (by decide +kernel)))
  have hThLoR : ((1339 / 10000 : ℚ) : ℝ) ≤ (numerical64 theta : ℝ) := q_le_to_r hThLo
  have hThHiR : (numerical64 theta : ℝ) ≤ ((1371 / 10000 : ℚ) : ℝ) := q_le_to_r hThHi
  have hThNN : (0 : ℝ) ≤ (numerical64 theta : ℝ) :=
    le_trans (q_nn_to_r (by decide +kernel)) hThLoR
  have hThLe14 : (numerical64 theta : ℝ) ≤ ((14 / 100 : ℚ) : ℝ) :=
    le_trans hThHiR (q_le_to_r (by decide +kernel))
  have hSC := sincosWide_error_and_unit_circle theta hThF (by
    rw [abs_of_nonneg hThNN]
    have hQ := q_le_to_r (by decide +kernel : (1371 / 10000 : ℚ) ≤ 32768)
    rw [Rat.cast_ofNat] at hQ; exact le_trans hThHiR hQ)
  have hTrig := sin_cos_small_bounds hThNN (by
    have hQ := q_le_to_r (by decide +kernel : (1371 / 10000 : ℚ) ≤ 1)
    rw [Rat.cast_one] at hQ; exact le_trans hThHiR hQ)
  let sc := PortableTrig.sincosWide theta
  have hThSq : (numerical64 theta : ℝ) ^ 2 ≤ ((14 / 100 : ℚ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hThNN hThLe14 2
  have hThCu : (numerical64 theta : ℝ) ^ 3 ≤ ((14 / 100 : ℚ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ hThNN hThLe14 3
  have hSinLoR : ((1334 / 10000 : ℚ) : ℝ) ≤ Real.sin (numerical64 theta : ℝ) := by
    have h1 := sub_le_sub hThLoR (div_le_div_of_nonneg_right hThCu r_0_le_6)
    have hQ : ((1334 / 10000 : ℚ) : ℝ) ≤
        ((1339 / 10000 : ℚ) : ℝ) - ((14 / 100 : ℚ) : ℝ) ^ 3 / 6 := by
      rw [← Rat.cast_pow, ← Rat.cast_ofNat (n := 6), ← Rat.cast_div, ← Rat.cast_sub]
      exact q_le_to_r (by decide +kernel)
    exact le_trans hQ (le_trans h1 hTrig.2.2.1)
  have hCosLoR : ((9902 / 10000 : ℚ) : ℝ) ≤ Real.cos (numerical64 theta : ℝ) := by
    have h1 := sub_le_sub_left (div_le_div_of_nonneg_right hThSq r_0_le_2) (1 : ℝ)
    have hQ : ((9902 / 10000 : ℚ) : ℝ) ≤ 1 - ((14 / 100 : ℚ) : ℝ) ^ 2 / 2 := by
      rw [← Rat.cast_one, ← Rat.cast_pow, ← Rat.cast_ofNat (n := 2), ← Rat.cast_div, ← Rat.cast_sub]
      exact q_le_to_r (by decide +kernel)
    exact le_trans hQ (le_trans h1 hTrig.1)
  have hCosHiR : Real.cos (numerical64 theta : ℝ) ≤ ((992 / 1000 : ℚ) : ℝ) := by
    have hSinSq : ((1334 / 10000 : ℚ) : ℝ) ^ 2 ≤ Real.sin (numerical64 theta : ℝ) ^ 2 :=
      pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) hSinLoR 2
    have hCosSq : Real.cos (numerical64 theta : ℝ) ^ 2 ≤ ((992 / 1000 : ℚ) : ℝ) ^ 2 := by
      rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq (numerical64 theta : ℝ))]
      have hQ : 1 - ((1334 / 10000 : ℚ) : ℝ) ^ 2 ≤ ((992 / 1000 : ℚ) : ℝ) ^ 2 := by
        have h := q_le_to_r (by decide +kernel :
          (1 : ℚ) - (1334 / 10000) ^ 2 ≤ (992 / 1000) ^ 2)
        rwa [Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_pow] at h
      exact le_trans (sub_le_sub_left hSinSq 1) hQ
    exact le_of_sq_le_sq hCosSq (q_nn_to_r (by decide +kernel))
  have hSCEps : (1 / 1000000000 : ℝ) ≤ ((1 / 100000000 : ℚ) : ℝ) :=
    h1e9Eq.symm ▸ q_le_to_r (by decide +kernel)
  have hCosLo : (990 / 1000 : ℚ) ≤ numerical64 sc.1 :=
    q_le_of_r_abs (le_trans hSC.2.2.1 hSCEps) (le_trans (q_le_to_r (by decide +kernel)) hCosLoR)
  have hCosHi : numerical64 sc.1 ≤ 993 / 1000 :=
    q_ge_of_r_abs (le_trans hSC.2.2.1 hSCEps) (le_trans hCosHiR (q_le_to_r (by decide +kernel)))
  have hSinLo : (133 / 1000 : ℚ) ≤ numerical64 sc.2 :=
    q_le_of_r_abs (le_trans hSC.2.2.2.1 hSCEps) (le_trans (q_le_to_r (by decide +kernel)) hSinLoR)
  have hSinHi : numerical64 sc.2 ≤ 138 / 1000 :=
    q_ge_of_r_abs (le_trans hSC.2.2.2.1 hSCEps)
      (le_trans hTrig.2.2.2 (le_trans hThHiR (q_le_to_r (by decide +kernel))))
  have hGM := b64_mul_pos_interval r sc.1 hR.1 hSC.1 (938 / 1000) (950 / 1000)
    (by decide +kernel) (by decide +kernel) hRLo hRHi hCosLo hCosHi
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hPM := b64_mul_pos_interval r sc.2 hR.1 hSC.2.1 (124 / 1000) (134 / 1000)
    (by decide +kernel) (by decide +kernel) hRLo hRHi hSinLo hSinHi
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2Nu := b64_mul_pos_interval PortableTrig.two64 nu b64_two_fin hNuF (97 / 1000) (103 / 1000)
    (by decide +kernel) (by decide +kernel) (le_of_eq b64_two_num.symm) (le_of_eq b64_two_num)
    hNuLo hNuHi (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let twoNu := PortableTrig.two64.mul nu
  have hS := expm1NegWide_error twoNu h2Nu.1 (le_trans (by decide +kernel) h2Nu.2.1)
  let s := PortableTrig.expm1NegWide twoNu
  have h2NuLoR : ((97 / 1000 : ℚ) : ℝ) ≤ (numerical64 twoNu : ℝ) := q_le_to_r h2Nu.2.1
  have h2NuHiR : (numerical64 twoNu : ℝ) ≤ ((103 / 1000 : ℚ) : ℝ) := q_le_to_r h2Nu.2.2
  have hSErr : |(numerical64 s : ℝ) - (1 - Real.exp (-(numerical64 twoNu : ℝ)))| ≤
      ((1 / 100000000 : ℚ) : ℝ) := by
    have hQ : (1 / 100000000 : ℝ) = ((1 / 100000000 : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact hQ ▸ hS.2.2.2
  have hSLoR : ((903 / 10000 : ℚ) : ℝ) ≤ (numerical64 s : ℝ) := by
    have hHalfP : ((2097 / 2000 : ℚ) : ℝ) ≤ Real.exp ((numerical64 twoNu : ℝ) / 2) := by
      have h1 := add_le_add (div_le_div_of_nonneg_right h2NuLoR r_0_le_2) (le_refl (1 : ℝ))
      have hQ : ((2097 / 2000 : ℚ) : ℝ) ≤ ((97 / 1000 : ℚ) : ℝ) / 2 + 1 := by
        rw [← Rat.cast_ofNat (n := 2), ← Rat.cast_div, ← Rat.cast_one, ← Rat.cast_add]
        exact q_le_to_r (by decide +kernel)
      exact le_trans hQ (le_trans h1 (Real.add_one_le_exp _))
    have hP : ((10993 / 10000 : ℚ) : ℝ) ≤ Real.exp (numerical64 twoNu : ℝ) := by
      have hSq := pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) hHalfP 2
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, ← Rat.cast_pow] at hSq
      exact le_trans (q_le_to_r (by decide +kernel)) hSq
    have hExpHi : Real.exp (-(numerical64 twoNu : ℝ)) ≤ ((10000 / 10993 : ℚ) : ℝ) :=
      le_trans (exp_neg_le_inv_of_le (q_pos_to_r (by decide +kernel)) hP)
        (r_cast_one_div_le (by decide +kernel))
    have h1 : 1 - Real.exp (-(numerical64 twoNu : ℝ)) - ((1 / 100000000 : ℚ) : ℝ) ≤
        (numerical64 s : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hSErr).1
    have hSub := sub_le_sub_right (sub_le_sub_left hExpHi (1 : ℝ)) ((1 / 100000000 : ℚ) : ℝ)
    have hQ : ((903 / 10000 : ℚ) : ℝ) ≤
        1 - ((10000 / 10993 : ℚ) : ℝ) - ((1 / 100000000 : ℚ) : ℝ) := by
      have h := q_le_to_r (by decide +kernel :
        (903 / 10000 : ℚ) ≤ 1 - 10000 / 10993 - 1 / 100000000)
      rwa [Rat.cast_sub, Rat.cast_sub, Rat.cast_one] at h
    exact le_trans hQ (le_trans hSub h1)
  have hSHiR : (numerical64 s : ℝ) ≤ ((102 / 1000 : ℚ) : ℝ) := by
    have hHalf : ((9485 / 10000 : ℚ) : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ) / 2) := by
      have h1 := add_le_add (div_le_div_of_nonneg_right (neg_le_neg h2NuHiR) r_0_le_2)
        (le_refl (1 : ℝ))
      have hQ : ((9485 / 10000 : ℚ) : ℝ) ≤ -((103 / 1000 : ℚ) : ℝ) / 2 + 1 := by
        rw [← Rat.cast_neg, ← Rat.cast_ofNat (n := 2), ← Rat.cast_div,
          ← Rat.cast_one, ← Rat.cast_add]
        exact q_le_to_r (by decide +kernel)
      exact le_trans hQ (le_trans h1 (Real.add_one_le_exp _))
    have hTight : ((899 / 1000 : ℚ) : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ)) := by
      have hSq := pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) hHalf 2
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, ← Rat.cast_pow] at hSq
      exact le_trans (q_le_to_r (by decide +kernel)) hSq
    have hAdd := add_le_add (sub_le_sub_left hTight (1 : ℝ)) (le_refl ((1 / 100000000 : ℚ) : ℝ))
    have hQ : 1 - ((899 / 1000 : ℚ) : ℝ) + ((1 / 100000000 : ℚ) : ℝ) ≤ ((102 / 1000 : ℚ) : ℝ) := by
      have h := q_le_to_r (by decide +kernel : (1 : ℚ) - 899 / 1000 + 1 / 100000000 ≤ 102 / 1000)
      rwa [Rat.cast_add, Rat.cast_sub, Rat.cast_one] at h
    exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp hSErr).2) (le_trans hAdd hQ)
  have hG := sqrtWide_normal_error s hS.1
    (by have hQ := q_le_to_r (by decide +kernel : (2 : ℚ) ^ (-10 : Int) ≤ 903 / 10000)
        rw [r_zpow_cast] at hQ
        exact le_trans (zpow_le_zpow_right₀ one_le_two (by decide)) (le_trans hQ hSLoR))
    (by have hQ := q_le_to_r (by decide +kernel : (102 / 1000 : ℚ) ≤ (2 : ℚ) ^ (0 : Int))
        rw [r_zpow_cast] at hQ
        exact le_trans hSHiR (le_trans hQ (zpow_le_zpow_right₀ one_le_two (by decide))))
  have hSqrtLo : ((3004 / 10000 : ℚ) : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have hSq : ((3004 / 10000 : ℚ) : ℝ) ^ 2 ≤ (numerical64 s : ℝ) := by
      rw [← Rat.cast_pow]; exact le_trans (q_le_to_r (by decide +kernel)) hSLoR
    have h := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (q_nn_to_r (by decide +kernel))] at h
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ ((3195 / 10000 : ℚ) : ℝ) := by
    have hSq : (numerical64 s : ℝ) ≤ ((3195 / 10000 : ℚ) : ℝ) ^ 2 := by
      rw [← Rat.cast_pow]; exact le_trans hSHiR (q_le_to_r (by decide +kernel))
    have h := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (q_nn_to_r (by decide +kernel))] at h
  have hGEps : |(numerical64 (PortableTrig.sqrtWide s) : ℝ) -
      Real.sqrt (numerical64 s : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) :=
    le_trans hG.2.2
      (le_trans (mul_le_mul_of_nonneg_left hSqrtHi (zpow_nonneg r_0_le_2 _))
        (r_cast_mul_zpow_le (by decide +kernel)))
  have hGamLo : (300 / 1000 : ℚ) ≤ numerical64 (PortableTrig.sqrtWide s) :=
    q_le_of_r_abs hGEps (le_trans (q_le_to_r (by decide +kernel)) hSqrtLo)
  have hGamHi : numerical64 (PortableTrig.sqrtWide s) ≤ 320 / 1000 :=
    q_ge_of_r_abs hGEps (le_trans hSqrtHi (q_le_to_r (by decide +kernel)))
  exact ⟨hGM.1, hGM.2.1, hGM.2.2, hPM.1, hPM.2.1, hPM.2.2, hG.1, hGamLo, hGamHi⟩

theorem defaultRtuDyn_tight_bounds :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
    dyn.g.Finite ∧ (938 / 1000 : ℚ) ≤ numerical64 dyn.g ∧
    numerical64 dyn.g ≤ 950 / 1000 ∧
    dyn.phi.Finite ∧ (124 / 1000 : ℚ) ≤ numerical64 dyn.phi ∧
    numerical64 dyn.phi ≤ 134 / 1000 ∧
    dyn.gamma.Finite ∧ (300 / 1000 : ℚ) ≤ numerical64 dyn.gamma ∧
    numerical64 dyn.gamma ≤ 320 / 1000 := by
  have hSatNu : Portable.expSaturation NuLogParam.default.value = none := rfl
  have hSatTh : Portable.expSaturation ThetaLogParam.default.value = none := rfl
  have hExpNu := exp_admitted_wide_rel_error NuLogParam.default.value hSatNu
  have hExpTh := exp_admitted_wide_rel_error ThetaLogParam.default.value hSatTh
  have hNuEq := Portable.expWide_eq_spec NuLogParam.default.value
  have hThEq := Portable.expWide_eq_spec ThetaLogParam.default.value
  dsimp only at hExpNu hExpTh
  rw [← hNuEq] at hExpNu; rw [← hThEq] at hExpTh
  let nu := Portable.expWide NuLogParam.default.value
  let theta := Portable.expWide ThetaLogParam.default.value
  have hNuVal : numerical32 NuLogParam.default.value = -3 := by decide +kernel
  have hThVal : numerical32 ThetaLogParam.default.value = -2 := by decide +kernel
  have hE3 := exp_neg3_tight
  have hE2 := exp_neg2_tight
  have hNuErr : |(numerical64 nu : ℝ) - Real.exp (-3 : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) := by
    have h := hExpNu.2.2; rw [hNuVal, Rat.cast_neg, Rat.cast_ofNat] at h
    exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hE3.2 (zpow_nonneg r_0_le_2 _))
      (r_cast_mul_zpow_le (by decide +kernel)))
  have hThErr : |(numerical64 theta : ℝ) - Real.exp (-2 : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) := by
    have h := hExpTh.2.2; rw [hThVal, Rat.cast_neg, Rat.cast_ofNat] at h
    exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hE2.2 (zpow_nonneg r_0_le_2 _))
      (r_cast_mul_zpow_le (by decide +kernel)))
  have hNuLo : (489 / 10000 : ℚ) ≤ numerical64 nu :=
    q_le_of_r_abs hNuErr (le_trans (q_le_to_r (by decide +kernel)) hE3.1)
  have hNuHi : numerical64 nu ≤ 511 / 10000 :=
    q_ge_of_r_abs hNuErr (le_trans hE3.2 (q_le_to_r (by decide +kernel)))
  have hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta :=
    q_le_of_r_abs hThErr (le_trans (q_le_to_r (by decide +kernel)) hE2.1)
  have hThHi : numerical64 theta ≤ 1371 / 10000 :=
    q_ge_of_r_abs hThErr (le_trans hE2.2 (q_le_to_r (by decide +kernel)))
  dsimp only
  unfold UnitDynamics.compute
  dsimp only
  exact rtu_dyn_tail_bounds nu theta hExpNu.1 hExpTh.1 hNuLo hNuHi hThLo hThHi

theorem hasDerivAt_realTanh (x : ℝ) : HasDerivAt realTanh (1 - (realTanh x) ^ 2) x := by
  have hFn : realTanh = fun y => (1 - Real.exp (-(2 * y))) / (1 + Real.exp (-(2 * y))) :=
    funext realTanh_eq_neg_exp
  rw [hFn]
  have hArg : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := by
    have h1 := ((hasDerivAt_id' x).const_mul (2 : ℝ)).neg
    rw [mul_one] at h1; exact h1
  have hE : HasDerivAt (fun y : ℝ => Real.exp (-(2 * y))) (Real.exp (-(2 * x)) * -2) x :=
    hArg.exp
  have hNum : HasDerivAt (fun y : ℝ => 1 - Real.exp (-(2 * y)))
      (-(Real.exp (-(2 * x)) * -2)) x := hE.const_sub 1
  have hDen : HasDerivAt (fun y : ℝ => 1 + Real.exp (-(2 * y)))
      (Real.exp (-(2 * x)) * -2) x := hE.const_add 1
  have hPos : 1 + Real.exp (-(2 * x)) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  have hDiv := hNum.div hDen hPos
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
      show (1 + e) - (1 - e) = e * 2 from by rw [mul_two]; abel, mul_comm]
  exact hEq ▸ hDiv

theorem realTanh_mono {a b : ℝ} (hab : a ≤ b) : realTanh a ≤ realTanh b :=
  realTanh_strictMono.monotone hab

theorem realTanh_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ realTanh u :=
  realTanh_nonneg_of_nonneg hu

private theorem realTanh_zero : realTanh 0 = 0 := by
  rw [realTanh_eq_neg_exp, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_div]

theorem realTanh_le_self {u : ℝ} (hu : 0 ≤ u) : realTanh u ≤ u := by
  have hMono : MonotoneOn (fun x => x - realTanh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_realTanh x).continuousAt)).continuousOn
    · exact fun x _ => ((hasDerivAt_id' x).sub (hasDerivAt_realTanh x)).differentiableAt
        |>.differentiableWithinAt
    · intro x _
      have hD : HasDerivAt (fun y => y - realTanh y) (1 - (1 - (realTanh x) ^ 2)) x :=
        (hasDerivAt_id' x).sub (hasDerivAt_realTanh x)
      rw [hD.deriv, sub_sub_cancel]; exact sq_nonneg _
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  dsimp only at h0
  rw [realTanh_zero, sub_zero] at h0
  exact sub_nonneg.mp h0

theorem realTanh_one_lipschitz_zero (x : ℝ) : |realTanh x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (realTanh_nonneg hx), abs_of_nonneg hx]
    exact realTanh_le_self hx
  · have hxLt : x < 0 := lt_of_not_ge hx
    have hNeg : 0 ≤ -x := le_of_lt (neg_pos.mpr hxLt)
    have h1 := realTanh_le_self hNeg
    rw [realTanh_odd] at h1
    have hTNeg : realTanh x ≤ 0 := by
      have h := realTanh_nonneg hNeg; rw [realTanh_odd] at h; exact neg_nonneg.mp h
    rw [abs_of_nonpos hTNeg, abs_of_neg hxLt]
    exact h1

theorem realTanh_ge_sub_cube {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ realTanh u := by
  have hMono : MonotoneOn (fun x => realTanh x - (x - x ^ 3 / 3)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_realTanh x).continuousAt).sub
        (continuous_id.sub ((continuous_pow 3).div_const 3))).continuousOn
    · exact fun x _ => ((hasDerivAt_realTanh x).sub ((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 3))).differentiableAt.differentiableWithinAt
    · intro x _
      have h3' : ((3 : Nat) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by
        rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ three_ne_zero]
      have hD : HasDerivAt (fun y => realTanh y - (y - y ^ 3 / 3))
          (1 - (realTanh x) ^ 2 - (1 - x ^ 2)) x :=
        (hasDerivAt_realTanh x).sub
          ((hasDerivAt_id' x).sub (h3' ▸ ((hasDerivAt_pow 3 x).div_const 3)))
      rw [hD.deriv, sub_sub_sub_cancel_left]
      exact sub_nonneg.mpr (sq_le_sq.mpr (realTanh_one_lipschitz_zero x))
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  dsimp only at h0
  rw [realTanh_zero, zero_pow three_ne_zero, zero_div, sub_self, sub_self] at h0
  exact sub_nonneg.mp h0

theorem realTanh_ge_of_exp_ge {u e : ℝ} (hE : e ≤ Real.exp (2 * u)) (he : 1 ≤ e) :
    (e - 1) / (e + 1) ≤ realTanh u := by
  rw [realTanh_eq_neg_exp]
  have hePos : (0 : ℝ) < e := lt_of_lt_of_le zero_lt_one he
  have hInv : Real.exp (-(2 * u)) ≤ 1 / e := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le hePos hE
  have hDen1 : (0 : ℝ) < e + 1 := add_pos hePos zero_lt_one
  have hDen2 : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := add_pos zero_lt_one (Real.exp_pos _)
  rw [div_le_div_iff₀ hDen1 hDen2]
  have hMul : Real.exp (-(2 * u)) * e ≤ 1 := (le_div_iff₀ hePos).mp hInv
  have hDiff : (1 - Real.exp (-(2 * u))) * (e + 1) - (e - 1) * (1 + Real.exp (-(2 * u))) =
      2 * (1 - Real.exp (-(2 * u)) * e) := by
    rw [sub_mul, one_mul, mul_add, mul_one, sub_mul, one_mul, mul_add, mul_one,
      mul_comm e (Real.exp (-(2 * u))), two_mul (1 - Real.exp (-(2 * u)) * e)]
    abel
  exact sub_nonneg.mp (hDiff ▸ mul_nonneg r_0_le_2 (sub_nonneg.mpr hMul))

private theorem exp_taylor4_ge (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change (((x ^ 0 / ((Nat.factorial 0 : Nat) : ℝ) + x ^ 1 / ((Nat.factorial 1 : Nat) : ℝ)) +
    x ^ 2 / ((Nat.factorial 2 : Nat) : ℝ)) + x ^ 3 / ((Nat.factorial 3 : Nat) : ℝ)) +
    x ^ 4 / ((Nat.factorial 4 : Nat) : ℝ) ≤ Real.exp x at h
  have hf0 : ((Nat.factorial 0 : Nat) : ℝ) = 1 := Nat.cast_one
  have hf1 : ((Nat.factorial 1 : Nat) : ℝ) = 1 := Nat.cast_one
  have hf2 : ((Nat.factorial 2 : Nat) : ℝ) = 2 := by
    change ((2 : Nat) : ℝ) = 2; exact Nat.cast_ofNat
  have hf3 : ((Nat.factorial 3 : Nat) : ℝ) = 6 := by
    change ((6 : Nat) : ℝ) = 6; exact Nat.cast_ofNat
  have hf4 : ((Nat.factorial 4 : Nat) : ℝ) = 24 := by
    change ((24 : Nat) : ℝ) = 24; exact Nat.cast_ofNat
  rw [hf0, hf1, hf2, hf3, hf4, pow_zero, pow_one, div_one, div_one] at h
  exact h

theorem realTanh_val_ge {u lo : ℝ} (hu : 0 ≤ u)
    (hCheck : (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) ^ 2 * (1 - lo) ≥ 1 + lo)
    (_hLoLt : lo < 1) : lo ≤ realTanh u := by
  let p : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  have hpGe1 : (1 : ℝ) ≤ p :=
    le_trans (le_add_of_nonneg_right hu)
      (le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg u) r_0_le_2))
        (le_trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg hu 3) r_0_le_6))
          (le_add_of_nonneg_right (div_nonneg (pow_nonneg hu 4) r_0_le_24))))
  have hExp1 : p ≤ Real.exp u := exp_taylor4_ge u hu
  have hExp : p ^ 2 ≤ Real.exp (2 * u) := by
    have h1 := pow_le_pow_left₀ (le_trans zero_le_one hpGe1) hExp1 2
    rw [← Real.exp_nat_mul, Nat.cast_ofNat] at h1; exact h1
  have hGe1 : (1 : ℝ) ≤ p ^ 2 := by
    have h1 := pow_le_pow_left₀ zero_le_one hpGe1 2
    rwa [one_pow] at h1
  have h := realTanh_ge_of_exp_ge hExp hGe1
  have hDen : (0 : ℝ) < p ^ 2 + 1 := add_pos (lt_of_lt_of_le zero_lt_one hGe1) zero_lt_one
  have hCmp : lo ≤ (p ^ 2 - 1) / (p ^ 2 + 1) := by
    rw [le_div_iff₀ hDen]
    have hDiff : (p ^ 2 - 1) - lo * (p ^ 2 + 1) = p ^ 2 * (1 - lo) - (1 + lo) := by
      rw [mul_add, mul_sub, mul_one, mul_one, mul_comm lo (p ^ 2)]; abel
    exact sub_nonneg.mp (hDiff ▸ sub_nonneg.mpr hCheck)
  exact le_trans hCmp h

private def tanhMilliOk (nu nlo : Nat) : Bool :=
  let P : Nat := 24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
    4 * nu ^ 3 * 1000 + nu ^ 4
  decide (nlo < 1000 ∧ (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤ P ^ 2 * (1000 - nlo))

private theorem r_nat_div_sub (a b : Nat) (h : b ≤ a) :
    ((a - b : Nat) : ℝ) / 1000 = (a : ℝ) / 1000 - (b : ℝ) / 1000 := by
  rw [Nat.cast_sub h, sub_div]

private theorem r_milli_term_eq (nu k c m d : Nat) (hd : 0 < d)
    (hEq : 24 * 1000 ^ 4 = c * m * (1000 ^ k * d)) :
    ((nu : ℝ) / 1000) ^ k / (d : ℝ) =
      ((c * nu ^ k * m : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
  rw [div_pow, div_div, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero k (ne_of_gt r_0_lt_1000)) (ne_of_gt (Nat.cast_pos.mpr hd)))
    (ne_of_gt (Nat.cast_pos.mpr (by decide)))]
  change (nu : ℝ) ^ k * ((24 * 1000 ^ 4 : Nat) : ℝ) =
    ((c * nu ^ k * m : Nat) : ℝ) * (((1000 : Nat) : ℝ) ^ k * (d : ℝ))
  rw [← Nat.cast_pow nu, ← Nat.cast_pow 1000, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact congrArg Nat.cast (by
    rw [Nat.mul_right_comm c (nu ^ k) m, Nat.mul_comm (c * m) (nu ^ k),
      Nat.mul_assoc (nu ^ k) (c * m), hEq])

private theorem r_milli_poly_eq (nu : Nat) :
    1 + (nu : ℝ) / 1000 + ((nu : ℝ) / 1000) ^ 2 / 2 + ((nu : ℝ) / 1000) ^ 3 / 6 +
      ((nu : ℝ) / 1000) ^ 4 / 24 =
      ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
        4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
  have hD : ((24 * 1000 ^ 4 : Nat) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by decide))
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div, add_div]
  have h0 : (1 : ℝ) = ((24 * 1000 ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) :=
    (div_self hD).symm
  have h1 : (nu : ℝ) / 1000 = ((24 * nu * 1000 ^ 3 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    have h := r_milli_term_eq nu 1 24 ((1000 : Nat) ^ (3 : Nat)) 1 (by decide) rfl
    rw [pow_one ((nu : ℝ) / 1000), Nat.cast_one, div_one, Nat.pow_one] at h; exact h
  have h2 : ((nu : ℝ) / 1000) ^ 2 / 2 =
      ((12 * nu ^ 2 * 1000 ^ 2 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    change ((nu : ℝ) / 1000) ^ 2 / ((2 : Nat) : ℝ) = _
    exact r_milli_term_eq nu 2 12 ((1000 : Nat) ^ (2 : Nat)) 2 (by decide) rfl
  have h3 : ((nu : ℝ) / 1000) ^ 3 / 6 =
      ((4 * nu ^ 3 * 1000 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    change ((nu : ℝ) / 1000) ^ 3 / ((6 : Nat) : ℝ) = _
    exact r_milli_term_eq nu 3 4 1000 6 (by decide) rfl
  have h4 : ((nu : ℝ) / 1000) ^ 4 / 24 =
      ((nu ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    have h := r_milli_term_eq nu 4 1 1 24 (by decide) rfl
    rw [Nat.one_mul, Nat.mul_one] at h
    exact h
  rw [h4, h3, h2, h1, h0]

private theorem realTanh_milli_ge (nu nlo : Nat) (hOk : tanhMilliOk nu nlo = true) :
    (nlo : ℝ) / 1000 ≤ realTanh ((nu : ℝ) / 1000) := by
  have hDec : nlo < 1000 ∧
      (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤
        (24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
          4 * nu ^ 3 * 1000 + nu ^ 4) ^ 2 * (1000 - nlo) :=
    of_decide_eq_true hOk
  have hU : (0 : ℝ) ≤ (nu : ℝ) / 1000 := div_nonneg (Nat.cast_nonneg nu) (le_of_lt r_0_lt_1000)
  have hLoLt : (nlo : ℝ) / 1000 < 1 :=
    (div_lt_one r_0_lt_1000).mpr ((Nat.cast_lt (α := ℝ)).mpr hDec.1)
  have hIneqR : ((1000 + nlo : Nat) : ℝ) * ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 ≤
      ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
        4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ) ^ 2 * ((1000 - nlo : Nat) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hDec.2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h
    exact h
  rw [Nat.cast_add, Nat.cast_sub (le_of_lt hDec.1), Nat.cast_ofNat] at hIneqR
  refine realTanh_val_ge hU ?_ hLoLt
  rw [r_milli_poly_eq]
  have hDPos : (0 : ℝ) < ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 :=
    pow_pos ((Nat.cast_pos (α := ℝ)).mpr (by decide)) 2
  have hD : (0 : ℝ) < ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 * 1000 := mul_pos hDPos r_0_lt_1000
  have hSub : 1 - (nlo : ℝ) / 1000 = ((1000 : ℝ) - (nlo : ℝ)) / 1000 := by
    rw [sub_div, div_self (ne_of_gt r_0_lt_1000)]
  have hAdd : 1 + (nlo : ℝ) / 1000 = ((1000 : ℝ) + (nlo : ℝ)) / 1000 := by
    rw [add_div, div_self (ne_of_gt r_0_lt_1000)]
  rw [hSub, hAdd, div_pow, div_mul_div_comm]
  have hScale : ((1000 : ℝ) + (nlo : ℝ)) / 1000 =
      (((1000 : ℝ) + (nlo : ℝ)) * ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2) /
      (((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 * 1000) := by
    rw [mul_comm (((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2) (1000 : ℝ),
      mul_div_mul_right _ _ (ne_of_gt hDPos)]
  rw [hScale]
  exact div_le_div_of_nonneg_right hIneqR (le_of_lt hD)

private def tanhPieceOk (ka nb m1 v1 m2 v2 : Nat) : Bool :=
  decide (46 ≤ ka ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
    45 * 10 ^ 7 + 950 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1)) &&
  tanhMilliOk (10 * ka - 34) m1 &&
  tanhMilliOk (m1 - 3) v1 &&
  tanhMilliOk (6 * ka - 62) m2 &&
  tanhMilliOk (m2 - 3) v2

private theorem r_10_pow10_ne : ((10 : ℝ) ^ 10) ≠ 0 :=
  pow_ne_zero 10 (ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < 10)))

private theorem r_sub_1e5_eq (v : Nat) :
    (v : ℝ) / 1000 - 1 / 100000 = (100 * (v : ℝ) - 1) / (10 : ℝ) ^ 5 := by
  have h105 : (10 : ℝ) ^ 5 = 100000 := by
    change ((10 : Nat) : ℝ) ^ 5 = ((100000 : Nat) : ℝ); rw [← Nat.cast_pow]; rfl
  have h100 : (100000 : ℝ) = 100 * 1000 := by
    change ((100000 : Nat) : ℝ) = ((100 : Nat) : ℝ) * ((1000 : Nat) : ℝ); rw [← Nat.cast_mul]
  rw [h105, sub_div, h100,
    mul_div_mul_left _ _ (ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < 100)))]

private theorem r_quad_1e10_eq (nb : Nat) :
    (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * ((nb : ℝ) / 1000) ^ 2 =
      (45 * (10 : ℝ) ^ 7 + 950 * (nb : ℝ) ^ 2) / (10 : ℝ) ^ 10 := by
  have h10_10 : (10 : ℝ) ^ 10 ≠ 0 := r_10_pow10_ne
  have hA : (45 / 1000 : ℝ) = (45 * (10 : ℝ) ^ 7) / (10 : ℝ) ^ 10 := by
    rw [div_eq_div_iff (ne_of_gt r_0_lt_1000) h10_10, ← Nat.cast_ofNat (n := 45),
      ← Nat.cast_ofNat (n := 1000), ← Nat.cast_ofNat (n := 10), ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
    rfl
  have hB : (95 / 1000 : ℝ) * ((nb : ℝ) / 1000) ^ 2 = (950 * (nb : ℝ) ^ 2) / (10 : ℝ) ^ 10 := by
    rw [div_pow, div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (ne_of_gt r_0_lt_1000) (pow_ne_zero 2 (ne_of_gt r_0_lt_1000))) h10_10,
      ← Nat.cast_ofNat (n := 95), ← Nat.cast_ofNat (n := 950), ← Nat.cast_ofNat (n := 1000),
      ← Nat.cast_ofNat (n := 10), ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg Nat.cast (by
      rw [Nat.mul_right_comm 95 (nb ^ 2), Nat.mul_right_comm 950 (nb ^ 2)]; rfl)
  rw [add_div, ← hA, ← hB]

private theorem tanh_piece_step {t : ℝ} (ka nb m1 v1 m2 v2 : Nat)
    (hOk : tanhPieceOk ka nb m1 v1 m2 v2 = true)
    (hat : (10 * ka : ℝ) / 1000 ≤ t) (htb : t ≤ (nb : ℝ) / 1000) :
    (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * t ^ 2 ≤
      (realTanh (realTanh (t - 34 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) - 1 / 100000) := by
  unfold tanhPieceOk at hOk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨hBas, hT1⟩, hT2⟩, hT3⟩, hT4⟩ := hOk
  have hD : 46 ≤ ka ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      45 * 10 ^ 7 + 950 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1) :=
    of_decide_eq_true hBas
  have ha1 : (m1 : ℝ) / 1000 ≤ realTanh (t - 34 / 1000) := by
    have hGe := realTanh_milli_ge (10 * ka - 34) m1 hT1
    have h34 : 34 ≤ 10 * ka := Nat.le_trans (by decide) (Nat.mul_le_mul_left 10 hD.1)
    rw [r_nat_div_sub _ _ h34, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right hat _))
  have hv1 : (v1 : ℝ) / 1000 ≤ realTanh (realTanh (t - 34 / 1000) - 3 / 1000) := by
    have hGe := realTanh_milli_ge (m1 - 3) v1 hT2
    rw [r_nat_div_sub _ _ hD.2.1, Nat.cast_ofNat] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right ha1 _))
  have ha2 : (m2 : ℝ) / 1000 ≤ realTanh (60 / 100 * t - 62 / 1000) := by
    have hGe := realTanh_milli_ge (6 * ka - 62) m2 hT3
    have h62 : 62 ≤ 6 * ka := Nat.le_trans (by decide) (Nat.mul_le_mul_left 6 hD.1)
    have h60 : ((6 * ka : Nat) : ℝ) / 1000 = 60 / 100 * ((10 * (ka : ℝ)) / 1000) := by
      have hC : (60 / 100 : ℝ) * 10 = 6 := by
        rw [div_mul_eq_mul_div, ← Nat.cast_ofNat (n := 60), ← Nat.cast_ofNat (n := 10),
          ← Nat.cast_ofNat (n := 100), ← Nat.cast_mul,
          div_eq_iff (ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < 100))),
          ← Nat.cast_ofNat (n := 6), ← Nat.cast_mul]
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc', ← mul_assoc, hC]
    rw [r_nat_div_sub _ _ h62, h60, Nat.cast_ofNat] at hGe
    have h60NN : (0 : ℝ) ≤ 60 / 100 :=
      div_nonneg (Nat.cast_nonneg 60) (Nat.cast_nonneg 100)
    exact le_trans hGe (realTanh_mono (sub_le_sub_right (mul_le_mul_of_nonneg_left hat h60NN) _))
  have hv2 : (v2 : ℝ) / 1000 ≤ realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) := by
    have hGe := realTanh_milli_ge (m2 - 3) v2 hT4
    rw [r_nat_div_sub _ _ hD.2.2.1, Nat.cast_ofNat] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right ha2 _))
  have h1e5Le : (1 / 100000 : ℝ) ≤ 1 / 1000 := by
    rw [← Nat.cast_one, ← Nat.cast_ofNat (n := 100000), ← Nat.cast_ofNat (n := 1000)]
    exact r_nat_div_le (by decide) (by decide) (by decide)
  have hp1 : 0 ≤ (v1 : ℝ) / 1000 - 1 / 100000 := by
    have h1 : (1 : ℝ) ≤ (v1 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hD.2.2.2.1; rwa [Nat.cast_one] at this
    exact sub_nonneg.mpr (le_trans h1e5Le (div_le_div_of_nonneg_right h1 (le_of_lt r_0_lt_1000)))
  have hp2 : 0 ≤ (v2 : ℝ) / 1000 - 1 / 100000 := by
    have h1 : (1 : ℝ) ≤ (v2 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hD.2.2.2.2.1; rwa [Nat.cast_one] at this
    exact sub_nonneg.mpr (le_trans h1e5Le (div_le_div_of_nonneg_right h1 (le_of_lt r_0_lt_1000)))
  have hProd := mul_le_mul (sub_le_sub_right hv1 (1 / 100000))
    (sub_le_sub_right hv2 (1 / 100000)) hp2 (le_trans hp1 (sub_le_sub_right hv1 _))
  have htNN : 0 ≤ t :=
    le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg 10) (Nat.cast_nonneg ka))
      (le_of_lt r_0_lt_1000)) hat
  have hSq : t ^ 2 ≤ ((nb : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ htNN htb 2
  have hChkR : ((45 * 10 ^ 7 + 950 * nb ^ 2 : Nat) : ℝ) ≤
      (((100 * v1 - 1) * (100 * v2 - 1) : Nat) : ℝ) := (Nat.cast_le (α := ℝ)).mpr hD.2.2.2.2.2
  have h100v1 : 1 ≤ 100 * v1 := Nat.le_trans (by decide) (Nat.mul_le_mul_left 100 hD.2.2.2.1)
  have h100v2 : 1 ≤ 100 * v2 := Nat.le_trans (by decide) (Nat.mul_le_mul_left 100 hD.2.2.2.2.1)
  rw [Nat.cast_mul, Nat.cast_sub h100v1, Nat.cast_sub h100v2, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hChkR
  have hNum : (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * ((nb : ℝ) / 1000) ^ 2 ≤
      ((v1 : ℝ) / 1000 - 1 / 100000) * ((v2 : ℝ) / 1000 - 1 / 100000) := by
    rw [r_quad_1e10_eq, r_sub_1e5_eq, r_sub_1e5_eq, div_mul_div_comm, ← pow_add]
    exact div_le_div_of_nonneg_right hChkR (pow_nonneg (Nat.cast_nonneg 10) 10)
  have h95NN : (0 : ℝ) ≤ 95 / 1000 := div_nonneg (Nat.cast_nonneg 95) (Nat.cast_nonneg 1000)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq h95NN))
    (le_trans hNum hProd)

private theorem r_ten_mul_div (ka n : Nat) (h : 10 * ka = n) :
    (10 * (ka : ℝ)) / 1000 = ((n : Nat) : ℝ) / 1000 := by
  rw [← h, Nat.cast_mul, Nat.cast_ofNat]

theorem piecewise_tanh_prod_lower {t : ℝ} (htLo : 46 / 100 ≤ t) (htHi : t ≤ 215 / 100) :
    (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * t ^ 2 ≤
      (realTanh (realTanh (t - 34 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) - 1 / 100000) := by
  have hLoEq : (10 * (46 : Nat) : ℝ) / 1000 ≤ 46 / 100 := by
    rw [r_ten_mul_div 46 460 rfl]
    change ((460 : Nat) : ℝ) / ((1000 : Nat) : ℝ) ≤ ((46 : Nat) : ℝ) / ((100 : Nat) : ℝ)
    exact r_nat_div_le (by decide) (by decide) (by decide)
  have hHiEq : (215 / 100 : ℝ) ≤ (2150 : Nat) / 1000 := by
    change ((215 : Nat) : ℝ) / ((100 : Nat) : ℝ) ≤ ((2150 : Nat) : ℝ) / ((1000 : Nat) : ℝ)
    exact r_nat_div_le (by decide) (by decide) (by decide)
  by_cases h1 : t ≤ (560 : Nat) / 1000
  · exact tanh_piece_step 46 560 401 378 210 204 rfl (le_trans hLoEq htLo) h1
  · by_cases h2 : t ≤ (780 : Nat) / 1000
    · exact tanh_piece_step 56 780 482 445 267 258 rfl
        ((r_ten_mul_div 56 560 rfl).symm ▸ le_of_not_ge h1) h2
    · by_cases h3 : t ≤ (1120 : Nat) / 1000
      · exact tanh_piece_step 78 1120 632 557 385 364 rfl
          ((r_ten_mul_div 78 780 rfl).symm ▸ le_of_not_ge h2) h3
      · by_cases h4 : t ≤ (1560 : Nat) / 1000
        · exact tanh_piece_step 112 1560 793 657 543 492 rfl
            ((r_ten_mul_div 112 1120 rfl).symm ▸ le_of_not_ge h3) h4
        · by_cases h5 : t ≤ (1980 : Nat) / 1000
          · exact tanh_piece_step 156 1980 906 716 702 603 rfl
              ((r_ten_mul_div 156 1560 rfl).symm ▸ le_of_not_ge h4) h5
          · exact tanh_piece_step 198 2150 955 739 807 665 rfl
              ((r_ten_mul_div 198 1980 rfl).symm ▸ le_of_not_ge h5) (le_trans htHi hHiEq)

theorem portableTanh_err_1e6 {x : Binary32} (hx : x.Finite) :
    (Portable.tanh x).Finite ∧
      |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤ 1 / 1000000 := by
  have hT := tanh_error x hx
  have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have hB : |realTanh (numerical32 x : ℝ)| ≤ 1 := by
      have h := realTanh_bounds (numerical32 x : ℝ)
      exact abs_le.mpr ⟨le_of_lt h.1, le_of_lt h.2⟩
    have hz := ulp_zpow Format.binary32 0; rw [zpow_zero] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hB) (le_of_eq hz)
  have hCoeffNN : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-14 : Int) :=
    add_nonneg (div_nonneg zero_le_one r_0_le_2) (zpow_nonneg r_0_le_2 _)
  have hFin : (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000 := by
    have h := q_le_to_r (a := (1 / 2 + (2 : ℚ) ^ (-14 : Int)) * (2 : ℚ) ^ (-23 : Int))
      (b := 1 / 1000000) (by decide +kernel)
    rw [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_ofNat, r_zpow_cast, r_zpow_cast] at h; exact h
  exact ⟨hT.1, le_trans hT.2.2.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp hCoeffNN) hFin)⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Dyn
