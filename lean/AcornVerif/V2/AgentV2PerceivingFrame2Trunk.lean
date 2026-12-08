module

public import AcornVerif.V2.AgentV2PerceivingFrame2Rtu

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Trunk

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError AcornVerif.PortableExpError
open AcornVerif.V2.DiagonalRtu
open AcornVerif.V2.AgentV2SensitivityFloat
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn AcornVerif.V2.AgentV2PerceivingFrame2Rtu
open Float.Model (Format)

private theorem q_eps100 : (1 / 137438953472 : ℚ) ≤ 1 / 100000000000 := by decide +kernel

private theorem q_sub_add_sub_r {a b c d : ℚ} :
    a - (b + c) = (a - (b + d)) + (d - c) := by
  rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_add_sub_cancel]

private theorem q_add_err_split {a b c d e : ℚ} :
    a - (b + c) = (d - b) + ((a - (d + e)) + (e - c)) := by
  rw [← q_sub_add_sub_r (a := a) (b := d) (c := c) (d := e), add_comm (d - b),
    sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_right_comm a d c, sub_add_sub_cancel,
    sub_right_comm]

theorem list_sum_le_sum {α : Type} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h hd List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem hd hx))

theorem list_sum_const {α : Type} (l : List α) (c : ℚ) :
    (l.map fun _ => c).sum = (l.length : ℚ) * c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    rw [add_mul, one_mul, add_comm]

theorem list_sum_add {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact add_add_add_comm _ _ _ _

theorem list_sum_mul_left {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem rmsSumSq64_fold_err {d : Nat} (x : Vector Binary32 d)
    (hx : ∀ j : Fin d, (x.get j).Finite ∧ |numerical32 (x.get j)| ≤ 2) :
    ∀ (xs : List (Fin d)) (acc : Binary64) (accExact : ℚ),
      acc.Finite → 0 ≤ accExact →
      accExact ≤ ((16 - xs.length : Nat) : ℚ) * 4 →
      |numerical64 acc - accExact| ≤ ((16 - xs.length : Nat) : ℚ) * (1 / 50000000000) →
      xs.length ≤ 16 →
      (xs.foldl (fun a j => rmsSumSq64Step a (x.get j)) acc).Finite ∧
      |numerical64 (xs.foldl (fun a j => rmsSumSq64Step a (x.get j)) acc) -
          (accExact + (xs.map fun j => numerical32 (x.get j) ^ 2).sum)| ≤
        (16 : ℚ) * (1 / 50000000000) := by
  intro xs
  induction xs with
  | nil =>
    intro acc accExact hF _ _ hE _
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero,
      List.length_nil, Nat.sub_zero] at hE ⊢
    exact ⟨hF, hE⟩
  | cons j tl ih =>
    intro acc accExact hF hNN hAB hE hLen
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons] at hAB hE hLen ⊢
    let xj := x.get j
    let wxj := Conversion.widen xj
    have hxj := hx j
    have hWN := numerical_widen_exact xj hxj.1
    have hWF := Conversion.widen_finite xj hxj.1
    have hSqLe : numerical32 xj ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hxj.2 2
      rw [sq_abs] at h; exact h.trans (by decide +kernel)
    have hMul := binary64_mul_finite_error wxj wxj hWF hWF
      (by
        rw [hWN, ← sq (numerical32 xj), abs_of_nonneg (sq_nonneg _)]
        exact hSqLe.trans (by decide +kernel))
    have hMulE : |numerical64 (wxj.mul wxj) - numerical32 xj ^ 2| ≤ 1 / 100000000000 := by
      have h0 := hMul.2; rw [hWN, ← sq (numerical32 xj)] at h0
      exact h0.trans q_eps100
    have hRemLe : ((16 - (tl.length + 1) : Nat) : ℚ) ≤ 16 := by
      have h := (Nat.cast_le (α := ℚ)).mpr (Nat.sub_le 16 (tl.length + 1))
      rwa [Nat.cast_ofNat] at h
    have hAccLe : |numerical64 acc| ≤ 65 := by
      have hAB' : |accExact| ≤ 64 := by
        rw [abs_of_nonneg hNN]
        exact hAB.trans ((mul_le_mul_of_nonneg_right hRemLe (Nat.cast_nonneg 4)).trans
          (by decide +kernel))
      exact (q_abs_le_of_sub hE hAB').trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hRemLe (by decide +kernel))).trans
          (by decide +kernel))
    have hMulB : |numerical64 (wxj.mul wxj)| ≤ 5 :=
      (q_abs_le_of_sub hMulE
        (show |numerical32 xj ^ 2| ≤ 4 by
          rw [abs_of_nonneg (sq_nonneg _)]; exact hSqLe)).trans (by decide +kernel)
    have hAdd := binary64_add_finite_error acc (wxj.mul wxj) hF hMul.1
      ((abs_add_le _ _).trans ((add_le_add hAccLe hMulB).trans (by decide +kernel)))
    have hAddE := hAdd.2.trans q_eps100
    have hCast : ((16 - tl.length : Nat) : ℚ) = ((16 - (tl.length + 1) : Nat) : ℚ) + 1 := by
      have h : 16 - tl.length = (16 - (tl.length + 1)) + 1 := by omega
      rw [h, Nat.cast_add, Nat.cast_one]
    have hNextAB : accExact + numerical32 xj ^ 2 ≤ ((16 - tl.length : Nat) : ℚ) * 4 := by
      rw [hCast, add_mul, one_mul]; exact add_le_add hAB hSqLe
    have hStepE : |numerical64 (rmsSumSq64Step acc xj) - (accExact + numerical32 xj ^ 2)| ≤
        ((16 - tl.length : Nat) : ℚ) * (1 / 50000000000) := by
      unfold rmsSumSq64Step
      rw [hCast, add_mul, one_mul,
        q_add_err_split (d := numerical64 acc) (e := numerical64 (wxj.mul wxj))]
      exact (abs_add_le _ _).trans (add_le_add hE
        ((abs_add_le _ _).trans ((add_le_add hAddE hMulE).trans (by decide +kernel))))
    have hRes := ih (rmsSumSq64Step acc xj) (accExact + numerical32 xj ^ 2)
      hAdd.1 (add_nonneg hNN (sq_nonneg _)) hNextAB hStepE (Nat.le_of_succ_le hLen)
    rw [add_assoc] at hRes
    exact hRes

theorem rmsSumSq64_exact_err {d : Nat} (hd : d ≤ 16) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 2) :
    (rmsSumSq64 x).Finite ∧
      |numerical64 (rmsSumSq64 x) -
          ((List.finRange d).map fun j => numerical32 x[j] ^ 2).sum| ≤
        1 / 1000000000 := by
  have hRes := rmsSumSq64_fold_err x hx (List.finRange d) CompactTrunk.zero64 0
    compactZero64_fin le_rfl
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg 4))
    (by
      rw [compactZero64_num, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by decide +kernel))
    (by rw [List.length_finRange]; exact hd)
  rw [zero_add] at hRes
  exact ⟨hRes.1, hRes.2.trans (by decide +kernel)⟩

private theorem sqrt_diff_le_of_lower {a b c e : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : c ≤ Real.sqrt a) (hb : c ≤ Real.sqrt b) (hc : 0 < c)
    (hDiff : |a - b| ≤ e) : |Real.sqrt a - Real.sqrt b| ≤ e / (2 * c) := by
  have hSumGe : 2 * c ≤ Real.sqrt a + Real.sqrt b := by rw [two_mul]; exact add_le_add ha hb
  have h2cPos : (0 : ℝ) < 2 * c := mul_pos zero_lt_two hc
  have hSumPos : 0 < Real.sqrt a + Real.sqrt b := lt_of_lt_of_le h2cPos hSumGe
  have hMul : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have hAbs : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) ≤ e := by
    rw [← abs_of_pos hSumPos, ← abs_mul, hMul]; exact hDiff
  have hStep := mul_le_mul_of_nonneg_left hSumGe (abs_nonneg (Real.sqrt a - Real.sqrt b))
  rw [le_div_iff₀ h2cPos]
  exact le_trans hStep hAbs

private theorem b64_16_fin : (Binary64.ofUInt64 (16 : Nat).toUInt64).Finite := by decide +kernel
private theorem b64_16_num : numerical64 (Binary64.ofUInt64 (16 : Nat).toUInt64) = 16 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-48 : Int) = 16
  decide +kernel
private theorem rmsEps_bound :
    |numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value - 1 / 100000| ≤
      1 / 10000000000 := by
  have hN : numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value =
      (1 : ℚ) * 10995116 * (2 : ℚ) ^ (-40 : Int) := by
    change numerical32 ⟨0x3727c5ac⟩ = _
    have h := normal_pos_word32_numerical 0x3727c5ac (by decide) (by decide)
    rw [h.2]; decide +kernel
  rw [hN]; decide +kernel
private theorem rmsThreshold_fin : rmsScaleThreshold64.Finite := by decide +kernel
private theorem rmsThreshold_val : numerical64 rmsScaleThreshold64 = (2 : ℚ) ^ (120 : Int) := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (68 : Int) = (2 : ℚ) ^ (120 : Int)
  rw [one_mul, show (4503599627370496 : ℚ) = (2 : ℚ) ^ (52 : Int) by decide +kernel,
    ← zpow_add₀ two_ne_zero]
  rfl

theorem rmsDenom_exact_err (x : Vector Binary32 16)
    (hx : ∀ j : Fin 16, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 2)
    (hSumLo : (1 / 25 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 x[j] ^ 2).sum) :
    let sumSq := ((List.finRange 16).map fun j => numerical32 x[j] ^ 2).sum
    let denom := rmsDenom64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    denom.Finite ∧
      |((numerical64 denom : ℝ)) - Real.sqrt ((sumSq / 16 + 1 / 100000 : ℚ) : ℝ)| ≤
          1 / 50000 ∧
      (1 / 20 : ℚ) ≤ numerical64 denom ∧ numerical64 denom ≤ 21 / 10 := by
  let sumSq : ℚ := ((List.finRange 16).map fun j => numerical32 (x.get j) ^ 2).sum
  let targetQ : ℚ := sumSq / 16 + 1 / 100000
  let targetR : ℝ := (targetQ : ℝ)
  let div16 := (rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)
  let epsVal := Acorn.CompactTrunk.Config.default.rmsEps.value
  have q_pos16 : (0 : ℚ) < 16 := by decide +kernel
  have q_nn16 : (0 : ℚ) ≤ 16 := q_pos16.le
  have hx' : ∀ j : Fin 16, (x.get j).Finite ∧ |numerical32 (x.get j)| ≤ 2 := hx
  have hSumLo' : (1 / 25 : ℚ) ≤ sumSq := hSumLo
  have hS := rmsSumSq64_exact_err (le_refl 16) x hx
  have hS2 : |numerical64 (rmsSumSq64 x) - sumSq| ≤ 1 / 1000000000 := hS.2
  have hSumHi : sumSq ≤ 64 := by
    have hUp := list_sum_le_sum (List.finRange 16)
      (fun j => numerical32 (x.get j) ^ 2) (fun _ => (4 : ℚ))
      (fun j _ => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hx' j).2 2
        rw [sq_abs] at h; exact h.trans (by decide +kernel))
    rw [list_sum_const, List.length_finRange] at hUp
    exact hUp.trans (by decide +kernel)
  have hDiv := binary64_div_finite_error (rmsSumSq64 x) (Binary64.ofUInt64 (16 : Nat).toUInt64)
    hS.1 b64_16_fin (by rw [b64_16_num]; decide +kernel) (by
      rw [b64_16_num]
      have hA := q_abs_le_of_sub hS2
        (show |sumSq| ≤ 64 by
          rw [abs_of_nonneg ((by decide +kernel : (0 : ℚ) ≤ 1 / 25).trans hSumLo')]; exact hSumHi)
      rw [abs_div, abs_of_pos q_pos16]
      exact (div_le_div_of_nonneg_right hA q_nn16).trans (by decide +kernel))
  have hDivE : |numerical64 div16 - numerical64 (rmsSumSq64 x) / 16| ≤ 1 / 10000000000 := by
    have h0 := hDiv.2; rw [b64_16_num] at h0; exact h0.trans (by decide +kernel)
  have hDivSumE : |numerical64 div16 - sumSq / 16| ≤ 2 / 10000000000 := by
    have hId : numerical64 div16 - sumSq / 16 =
        (numerical64 div16 - numerical64 (rmsSumSq64 x) / 16) +
          (numerical64 (rmsSumSq64 x) - sumSq) / 16 := by
      rw [sub_div, sub_add_sub_cancel]
    rw [hId]
    have h2 : |(numerical64 (rmsSumSq64 x) - sumSq) / 16| ≤ 1 / 16000000000 := by
      rw [abs_div, abs_of_pos q_pos16]
      exact (div_le_div_of_nonneg_right hS2 q_nn16).trans (by decide +kernel)
    exact (abs_add_le _ _).trans ((add_le_add hDivE h2).trans (by decide +kernel))
  have hSumPreE : |numerical64 div16 + numerical32 epsVal - targetQ| ≤ 3 / 10000000000 := by
    dsimp only [targetQ]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hDivSumE rmsEps_bound).trans (by decide +kernel))
  have hTgtLo : (1 / 400 + 1 / 100000 : ℚ) ≤ targetQ :=
    add_le_add ((by decide +kernel : (1 / 400 : ℚ) ≤ (1 / 25) / 16).trans
      (div_le_div_of_nonneg_right hSumLo' q_nn16)) le_rfl
  have hTgtHi : targetQ ≤ 4 + 1 / 100000 :=
    add_le_add ((div_le_div_of_nonneg_right hSumHi q_nn16).trans (by decide +kernel)) le_rfl
  have hTgtAbs : |targetQ| ≤ 4 + 1 / 100000 := by
    rw [abs_of_nonneg ((by decide +kernel : (0 : ℚ) ≤ 1 / 400 + 1 / 100000).trans hTgtLo)]
    exact hTgtHi
  have hRad := binary64_add_finite_error div16 (Conversion.widen epsVal)
    hDiv.1 (Conversion.widen_finite _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1) (by
      rw [numerical_widen_exact _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1]
      exact (q_abs_le_of_sub hSumPreE hTgtAbs).trans (by decide +kernel))
  have hRadAddE := hRad.2.trans q_eps100
  let rad := rmsMeanSqPlusEps64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hRadF : rad.Finite := hRad.1
  have hRadErr : |numerical64 rad - targetQ| ≤ 1 / 100000000 := by
    rw [numerical_widen_exact _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1] at hRadAddE
    have hTri := abs_add_le
      (numerical64 rad - (numerical64 div16 + numerical32 epsVal))
      (numerical64 div16 + numerical32 epsVal - targetQ)
    rw [sub_add_sub_cancel] at hTri
    exact hTri.trans ((add_le_add hRadAddE hSumPreE).trans (by decide +kernel))
  have hRadLo : (1 / 401 : ℚ) ≤ numerical64 rad := by
    have h1 : targetQ - 1 / 100000000 ≤ numerical64 rad := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hRadErr).1
    exact (by decide +kernel : (1 / 401 : ℚ) ≤ (1 / 400 + 1 / 100000) - 1 / 100000000).trans
      ((sub_le_sub_right hTgtLo _).trans h1)
  have hRadHi : numerical64 rad ≤ 41 / 10 :=
    (sub_le_iff_le_add'.mp (abs_le.mp hRadErr).2).trans
      ((add_le_add hTgtHi le_rfl).trans (by decide +kernel))
  have hSmall : rad.less rmsScaleThreshold64 = true := by
    rw [numerical64_less rad rmsScaleThreshold64 hRadF rmsThreshold_fin, rmsThreshold_val,
      decide_eq_true_eq]
    exact lt_of_le_of_lt hRadHi
      ((by decide +kernel : (41 / 10 : ℚ) < (2 : ℚ) ^ (3 : Int)).trans_le
        (zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2) (by decide)))
  have hDenEq : rmsDenom64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps =
      Conversion.widen (Portable.sqrt (Conversion.narrow rad)) := by
    unfold rmsDenom64 rmsDenomOfRad64; rw [hSmall]; rfl
  have hNRad := narrow_error_of_abs_le rad hRadF
    (by
      rw [abs_of_nonneg ((by decide +kernel : (0 : ℚ) ≤ 1 / 401).trans hRadLo)]
      exact hRadHi.trans (by decide +kernel))
  have hNRadLo : (1 / 402 : ℚ) ≤ numerical32 (Conversion.narrow rad) := by
    have h1 : numerical64 rad - 1 / 1048576 ≤ numerical32 (Conversion.narrow rad) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hNRad.2).1
    exact (by decide +kernel : (1 / 402 : ℚ) ≤ 1 / 401 - 1 / 1048576).trans
      ((sub_le_sub_right hRadLo _).trans h1)
  have hNRadHi : numerical32 (Conversion.narrow rad) ≤ 42 / 10 :=
    (sub_le_iff_le_add'.mp (abs_le.mp hNRad.2).2).trans
      ((add_le_add hRadHi le_rfl).trans (by decide +kernel))
  have hSq := sqrt_error (Conversion.narrow rad) hNRad.1
    ((by decide +kernel : (0 : ℚ) ≤ 1 / 402).trans hNRadLo)
  have hSqF := hSq.1
  have hUlp : ulp Format.binary32 (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ)) ≤
      (2 : ℝ) ^ (-21 : Int) := by
    have hSqLe : Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) ≤
        (2 : ℝ) ^ (2 : Int) := by
      have h : (numerical32 (Conversion.narrow rad) : ℝ) ≤ ((2 : ℝ) ^ (2 : Int)) ^ 2 := by
        have hq := Rat.cast_le (K := ℝ).mpr
          (hNRadHi.trans (by decide +kernel : (42 / 10 : ℚ) ≤ ((2 : ℚ) ^ (2 : Int)) ^ 2))
        rwa [Rat.cast_pow, Rat.cast_zpow, Rat.cast_ofNat] at hq
      have h2 := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (zpow_pos zero_lt_two _).le] at h2
    have hU := ulp_mono Format.binary32 (Real.sqrt_nonneg _) hSqLe
    rw [ulp_zpow] at hU
    exact hU
  have hSqE1 : |(numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
      Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ)| ≤ ((1 / 1000000 : ℚ) : ℝ) := by
    have hBound : (2 : ℝ) ^ (-21 : Int) / 2 ≤ ((1 / 1000000 : ℚ) : ℝ) := by
      have h21 : (2 : ℚ) ^ (-21 : Int) = (1 : ℚ) / 2097152 := by
        rw [show (-21 : Int) = -((21 : Nat) : Int) from rfl, zpow_neg, zpow_natCast,
          show (2 : ℚ) ^ (21 : Nat) = 2097152 by
            rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact congrArg Nat.cast rfl,
          one_div]
      have hq := Rat.cast_le (K := ℝ).mpr
        (show (2 : ℚ) ^ (-21 : Int) / 2 ≤ 1 / 1000000 by rw [h21]; decide +kernel)
      rwa [Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat] at hq
    exact hSq.2.2.trans ((div_le_div_of_nonneg_right hUlp zero_le_two).trans hBound)
  have hDiffTight : |Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) -
      Real.sqrt targetR| ≤ ((15 / 1000000 : ℚ) : ℝ) := by
    have ha : ((1 / 402 : ℚ) : ℝ) ≤ (numerical32 (Conversion.narrow rad) : ℝ) :=
      Rat.cast_le.mpr hNRadLo
    have hb : ((1 / 401 : ℚ) : ℝ) ≤ targetR :=
      Rat.cast_le.mpr ((by decide +kernel : (1 / 401 : ℚ) ≤ 1 / 400 + 1 / 100000).trans hTgtLo)
    have h121NN : (0 : ℝ) ≤ ((1 / 21 : ℚ) : ℝ) :=
      Rat.cast_nonneg.mpr (by decide +kernel)
    have h121Pos : (0 : ℝ) < ((1 / 21 : ℚ) : ℝ) :=
      Rat.cast_pos.mpr (by decide +kernel)
    have hSqa : ((1 / 21 : ℚ) : ℝ) ≤ Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) := by
      have hsq : ((1 / 21 : ℚ) : ℝ) ^ 2 ≤ ((1 / 402 : ℚ) : ℝ) := by
        rw [← Rat.cast_pow]; exact Rat.cast_le.mpr (by decide +kernel)
      have h := Real.sqrt_le_sqrt (hsq.trans ha)
      rwa [Real.sqrt_sq h121NN] at h
    have hSqb : ((1 / 21 : ℚ) : ℝ) ≤ Real.sqrt targetR := by
      have hsq : ((1 / 21 : ℚ) : ℝ) ^ 2 ≤ ((1 / 401 : ℚ) : ℝ) := by
        rw [← Rat.cast_pow]; exact Rat.cast_le.mpr (by decide +kernel)
      have h := Real.sqrt_le_sqrt (hsq.trans hb)
      rwa [Real.sqrt_sq h121NN] at h
    have hDiffAB :
        |(numerical32 (Conversion.narrow rad) : ℝ) - targetR| ≤ ((1 / 1000000 : ℚ) : ℝ) := by
      have hQ : |numerical32 (Conversion.narrow rad) - targetQ| ≤ 1 / 1000000 := by
        have hTri := abs_add_le
          (numerical32 (Conversion.narrow rad) - numerical64 rad) (numerical64 rad - targetQ)
        rw [sub_add_sub_cancel] at hTri
        exact hTri.trans ((add_le_add hNRad.2 hRadErr).trans (by decide +kernel))
      dsimp only [targetR]
      rw [← Rat.cast_sub, ← Rat.cast_abs]
      exact Rat.cast_le.mpr hQ
    have hA0 : (0 : ℝ) ≤ ((1 / 402 : ℚ) : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hB0 : (0 : ℝ) ≤ ((1 / 401 : ℚ) : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hTail : ((1 / 1000000 : ℚ) : ℝ) / (2 * ((1 / 21 : ℚ) : ℝ)) ≤
        ((15 / 1000000 : ℚ) : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℚ) : ℝ) by rw [Rat.cast_ofNat], ← Rat.cast_mul, ← Rat.cast_div]
      exact Rat.cast_le.mpr (by decide +kernel)
    exact (sqrt_diff_le_of_lower (hA0.trans ha) (hB0.trans hb) hSqa hSqb h121Pos hDiffAB).trans
      hTail
  have hTotErrQ : |(numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
      Real.sqrt targetR| ≤ ((1 / 50000 : ℚ) : ℝ) := by
    have hTri := abs_add_le
      ((numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
        Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ))
      (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) - Real.sqrt targetR)
    rw [sub_add_sub_cancel] at hTri
    have hSumB : ((1 / 1000000 : ℚ) : ℝ) + ((15 / 1000000 : ℚ) : ℝ) ≤ ((1 / 50000 : ℚ) : ℝ) := by
      rw [← Rat.cast_add]; exact Rat.cast_le.mpr (by decide +kernel)
    exact hTri.trans ((add_le_add hSqE1 hDiffTight).trans hSumB)
  have hTotErr : |(numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
      Real.sqrt targetR| ≤ 1 / 50000 := by
    have h := hTotErrQ
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  dsimp only; rw [hDenEq]
  refine ⟨Conversion.widen_finite _ hSqF, ?_, ?_, ?_⟩
  · rw [numerical_widen_exact _ hSqF]; exact hTotErr
  · rw [numerical_widen_exact _ hSqF]
    have hSqrtLo : ((1 / 20 + 1 / 20000 : ℚ) : ℝ) ≤ Real.sqrt targetR := by
      have h1 : ((1 / 20 + 1 / 20000 : ℚ) : ℝ) ^ 2 ≤ targetR := by
        rw [← Rat.cast_pow]
        exact Rat.cast_le.mpr
          ((by decide +kernel : (1 / 20 + 1 / 20000 : ℚ) ^ 2 ≤ 1 / 400 + 1 / 100000).trans hTgtLo)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (Rat.cast_nonneg.mpr (by decide +kernel))] at h2
    have h1 : Real.sqrt targetR - ((1 / 50000 : ℚ) : ℝ) ≤
        (numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hTotErrQ).1
    have hC : ((1 / 20 : ℚ) : ℝ) ≤ ((1 / 20 + 1 / 20000 : ℚ) : ℝ) - ((1 / 50000 : ℚ) : ℝ) := by
      rw [← Rat.cast_sub]; exact Rat.cast_le.mpr (by decide +kernel)
    exact Rat.cast_le (K := ℝ).mp (hC.trans ((sub_le_sub_right hSqrtLo _).trans h1))
  · rw [numerical_widen_exact _ hSqF]
    have hSqrtHi : Real.sqrt targetR ≤ ((201 / 100 : ℚ) : ℝ) := by
      have h1 : targetR ≤ ((201 / 100 : ℚ) : ℝ) ^ 2 := by
        rw [← Rat.cast_pow]
        exact Rat.cast_le.mpr
          (hTgtHi.trans (by decide +kernel : (4 + 1 / 100000 : ℚ) ≤ (201 / 100) ^ 2))
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (Rat.cast_nonneg.mpr (by decide +kernel))] at h2
    have hC : ((201 / 100 : ℚ) : ℝ) + ((1 / 50000 : ℚ) : ℝ) ≤ ((21 / 10 : ℚ) : ℝ) := by
      rw [← Rat.cast_add]; exact Rat.cast_le.mpr (by decide +kernel)
    exact Rat.cast_le (K := ℝ).mp
      ((sub_le_iff_le_add'.mp (abs_le.mp hTotErrQ).2).trans ((add_le_add hSqrtHi le_rfl).trans hC))

private theorem dot64Step_err (acc : Binary64) (wi : Weight32) (xi : Binary32)
    (hF : acc.Finite) (hxF : xi.Finite) (hAccB : |numerical64 acc| ≤ 81)
    (hTermLe : |numerical32 wi.value * numerical32 xi| ≤ 5) :
    (dot64Step acc wi xi).Finite ∧
      |numerical64 (dot64Step acc wi xi) -
          (numerical64 acc + numerical32 wi.value * numerical32 xi)| ≤
        1 / 10000000000 := by
  unfold dot64Step
  split
  · rename_i hMag0
    have hW0 : numerical32 wi.value = 0 := by
      have hM : wi.value.magnitude = 0 := of_decide_eq_true hMag0
      have hK : wi.value.key = 0 := by rw [Binary32.key_eq_negative, hM]; split <;> rfl
      have hZFin : Binary32.zero.Finite := by decide
      have h1 := (numerical32_order .zero wi.value hZFin wi.legal.1).mpr (by rw [hK]; decide)
      have h2 := (numerical32_order wi.value .zero wi.legal.1 hZFin).mpr (by rw [hK]; decide)
      have hZ0 : numerical32 Binary32.zero = 0 := by decide
      rw [hZ0] at h1 h2
      exact le_antisymm h2 h1
    rw [hW0, zero_mul, add_zero, sub_self, abs_zero]; exact ⟨hF, by decide +kernel⟩
  · have hWF := Conversion.widen_finite _ wi.legal.1
    have hXF := Conversion.widen_finite _ hxF
    have hWN := numerical_widen_exact _ wi.legal.1
    have hXN := numerical_widen_exact _ hxF
    let prod := (Conversion.widen wi.value).mul (Conversion.widen xi)
    have hM := binary64_mul_finite_error (Conversion.widen wi.value) (Conversion.widen xi)
      hWF hXF (by rw [hWN, hXN]; exact hTermLe.trans (by decide +kernel))
    have hME : |numerical64 prod - numerical32 wi.value * numerical32 xi| ≤ 1 / 100000000000 := by
      have h := hM.2; rw [hWN, hXN] at h; exact h.trans q_eps100
    have hMB : |numerical64 prod| ≤ 6 :=
      (q_abs_le_of_sub hME hTermLe).trans (by decide +kernel)
    have hA := binary64_add_finite_error acc prod hF hM.1
      ((abs_add_le _ _).trans ((add_le_add hAccB hMB).trans (by decide +kernel)))
    have hAE := hA.2.trans q_eps100
    refine ⟨hA.1, ?_⟩
    rw [q_sub_add_sub_r (d := numerical64 prod)]
    exact (abs_add_le _ _).trans ((add_le_add hAE hME).trans (by decide +kernel))

private theorem list_sum_diag_dom {d : Nat} (k : Fin d) (f : Fin d → ℚ) (b : ℚ)
    (hOff : ∀ j : Fin d, j ≠ k → |f j| ≤ b) :
    |((List.finRange d).map f).sum - f k| ≤ ((d - 1 : Nat) : ℚ) * b := by
  have hSplit : ∀ (xs : List (Fin d)), xs.Nodup →
      if k ∈ xs then |(xs.map f).sum - f k| ≤ ((xs.length - 1 : Nat) : ℚ) * b
      else |(xs.map f).sum| ≤ (xs.length : ℚ) * b := by
    intro xs
    induction xs with
    | nil =>
      intro _
      rw [ite_eq_right List.not_mem_nil, List.map_nil, List.sum_nil, abs_zero,
        List.length_nil, Nat.cast_zero, zero_mul]
    | cons a tl ih =>
      intro hNd
      rcases List.nodup_cons.mp hNd with ⟨haNotIn, hTlNd⟩
      have hIh := ih hTlNd
      rw [List.map_cons, List.sum_cons, List.length_cons]
      by_cases hak : k = a
      · subst hak
        rw [ite_eq_left List.mem_cons_self, add_sub_cancel_left, Nat.add_sub_cancel]
        rw [ite_eq_right haNotIn] at hIh
        exact hIh
      · have hTa : |f a| ≤ b := hOff a (Ne.symm hak)
        by_cases hkIn : k ∈ tl
        · have hkMem : k ∈ a :: tl := List.mem_cons_of_mem a hkIn
          rw [ite_eq_left hkIn] at hIh
          rw [ite_eq_left hkMem]
          have hPos : 0 < tl.length := List.length_pos_of_mem hkIn
          have hCast : ((tl.length + 1 - 1 : Nat) : ℚ) = ((tl.length - 1 : Nat) : ℚ) + 1 := by
            have h : tl.length + 1 - 1 = (tl.length - 1) + 1 := by omega
            rw [h, Nat.cast_add, Nat.cast_one]
          rw [hCast, add_mul, one_mul, add_comm _ b, add_sub_assoc]
          exact le_trans (abs_add_le _ _) (add_le_add hTa hIh)
        · have hkNot : ¬ k ∈ a :: tl := fun hm =>
            (List.mem_cons.mp hm).elim hak hkIn
          rw [ite_eq_right hkIn] at hIh
          rw [ite_eq_right hkNot]
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ b]
          exact le_trans (abs_add_le _ _) (add_le_add hTa hIh)
  have hF := hSplit (List.finRange d) (List.nodup_finRange d)
  rw [ite_eq_left (List.mem_finRange k), List.length_finRange] at hF
  exact hF

private theorem dot64_fold_err {d : Nat} (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hxF : ∀ j : Fin d, (x.get j).Finite)
    (hTerm : ∀ j : Fin d, |numerical32 (w.get j).value * numerical32 (x.get j)| ≤ 5) :
    ∀ (xs : List (Fin d)) (acc : Binary64) (accExact : ℚ),
      acc.Finite → |accExact| ≤ ((16 - xs.length : Nat) : ℚ) * 5 →
      |numerical64 acc - accExact| ≤ ((16 - xs.length : Nat) : ℚ) * (1 / 10000000000) →
      xs.length ≤ 16 →
      (xs.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc).Finite ∧
      |numerical64 (xs.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc) -
          (accExact + (xs.map fun j => numerical32 (w.get j).value * numerical32 (x.get j)).sum)| ≤
        (16 : ℚ) * (1 / 10000000000) := by
  intro xs
  induction xs with
  | nil =>
    intro acc accExact hF _ hE _
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero,
      List.length_nil, Nat.sub_zero] at hE ⊢
    exact ⟨hF, hE⟩
  | cons j tl ih =>
    intro acc accExact hF hAB hE hLen
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons] at hAB hE hLen ⊢
    let wj := w.get j
    let xj := x.get j
    let prodQ := numerical32 wj.value * numerical32 xj
    let nextAcc := dot64Step acc wj xj
    have hRemLe : ((16 - (tl.length + 1) : Nat) : ℚ) ≤ 16 := by
      have h := (Nat.cast_le (α := ℚ)).mpr (Nat.sub_le 16 (tl.length + 1))
      rwa [Nat.cast_ofNat] at h
    have hAccB : |numerical64 acc| ≤ 81 := by
      have hAB' : |accExact| ≤ 80 :=
        hAB.trans ((mul_le_mul_of_nonneg_right hRemLe (Nat.cast_nonneg 5)).trans
          (by decide +kernel))
      exact (q_abs_le_of_sub hE hAB').trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hRemLe (by decide +kernel))).trans
          (by decide +kernel))
    have hStep := dot64Step_err acc wj xj hF (hxF j) hAccB (hTerm j)
    have hCast : ((16 - tl.length : Nat) : ℚ) = ((16 - (tl.length + 1) : Nat) : ℚ) + 1 := by
      have h : 16 - tl.length = (16 - (tl.length + 1)) + 1 := by omega
      rw [h, Nat.cast_add, Nat.cast_one]
    have hNextErr : |numerical64 nextAcc - (accExact + prodQ)| ≤
        ((16 - tl.length : Nat) : ℚ) * (1 / 10000000000) := by
      rw [hCast, add_mul, one_mul]
      have hId : numerical64 nextAcc - (accExact + prodQ) =
          (numerical64 acc - accExact) +
          (numerical64 nextAcc - (numerical64 acc + prodQ)) := by
        rw [← add_sub_add_right_eq_sub (numerical64 acc) accExact prodQ,
          add_comm (_ - _), sub_add_sub_cancel]
      rw [hId]
      exact (abs_add_le _ _).trans (add_le_add hE hStep.2)
    have hNextAB : |accExact + prodQ| ≤ ((16 - tl.length : Nat) : ℚ) * 5 := by
      rw [hCast, add_mul, one_mul]
      exact le_trans (abs_add_le _ _) (add_le_add hAB (hTerm j))
    have hRes := ih nextAcc (accExact + prodQ) hStep.1 hNextAB hNextErr (Nat.le_of_succ_le hLen)
    rw [add_assoc] at hRes
    exact hRes

theorem dot64_diag_dom_rowk {d : Nat} (hd : d ≤ 16) (k : Fin d)
    (w : Vector Weight32 d) (x : Vector Binary32 d)
    (offW xMax : ℚ) (hOffNN : 0 ≤ offW) (_hxMaxNN : 0 ≤ xMax) (hxMaxLe : xMax ≤ 5)
    (hOffLe : offW ≤ 1 / 1000)
    (hDiag : |numerical32 (w[k]).value| = 1)
    (hOff : ∀ j : Fin d, j ≠ k → |numerical32 (w[j]).value| ≤ offW)
    (hx : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ xMax) :
    (dot64 w x).Finite ∧
      |numerical64 (dot64 w x) - numerical32 (w[k]).value * numerical32 x[k]| ≤
        ((d - 1 : Nat) : ℚ) * (offW * xMax) + 1 / 100000000 := by
  have hx' : ∀ j : Fin d, (x.get j).Finite ∧ |numerical32 (x.get j)| ≤ xMax := hx
  have hTerm : ∀ j : Fin d, |numerical32 (w.get j).value * numerical32 (x.get j)| ≤ 5 := fun j => by
    have hWjLe : |numerical32 (w.get j).value| ≤ 1 := by
      by_cases hjk : j = k
      · subst hjk; exact le_of_eq hDiag
      · exact (hOff j hjk).trans (hOffLe.trans (by decide +kernel))
    rw [abs_mul]
    exact le_trans (mul_le_mul hWjLe (hx' j).2 (abs_nonneg _) zero_le_one)
      (by rw [one_mul]; exact hxMaxLe)
  let exactSum := ((List.finRange d).map fun j =>
    numerical32 (w.get j).value * numerical32 (x.get j)).sum
  have hDiffSum : |exactSum - numerical32 (w.get k).value * numerical32 (x.get k)| ≤
      ((d - 1 : Nat) : ℚ) * (offW * xMax) :=
    list_sum_diag_dom k
      (fun j => numerical32 (w.get j).value * numerical32 (x.get j))
      (offW * xMax)
      (fun j hNe => by
        rw [abs_mul]; exact mul_le_mul (hOff j hNe) (hx' j).2 (abs_nonneg _) hOffNN)
  have hRes := dot64_fold_err w x (fun j => (hx' j).1) hTerm
    (List.finRange d) CompactTrunk.zero64 0 compactZero64_fin
    (by rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg 5))
    (by
      rw [compactZero64_num, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by decide +kernel))
    (by rw [List.length_finRange]; exact hd)
  rw [zero_add] at hRes
  refine ⟨hRes.1, ?_⟩
  change |numerical64 (dot64 w x) - numerical32 (w.get k).value * numerical32 (x.get k)| ≤ _
  have hTri := abs_add_le
    (numerical64 (dot64 w x) - exactSum)
    (exactSum - numerical32 (w.get k).value * numerical32 (x.get k))
  rw [sub_add_sub_cancel, add_comm] at hTri
  have hRes2 : |numerical64 (dot64 w x) - exactSum| ≤ (16 : ℚ) * (1 / 10000000000) := hRes.2
  exact hTri.trans (add_le_add hDiffSum (hRes2.trans (by decide +kernel)))

end AcornVerif.V2.AgentV2PerceivingFrame2Trunk
