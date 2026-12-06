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

theorem list_sum_le_sum {α : Type} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h hd List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem hd hx))

theorem list_sum_const {α : Type} (l : List α) (c : ℚ) :
    (l.map fun _ => c).sum = (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

theorem list_sum_add {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_mul_left {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem rmsSumSq64_exact_err {d : Nat} (hd : d ≤ 16) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 2) :
    (rmsSumSq64 x).Finite ∧
      |numerical64 (rmsSumSq64 x) -
          ((List.finRange d).map fun j => numerical32 x[j] ^ 2).sum| ≤
        1 / 1000000000 := by
  have hFold : ∀ (xs : List (Fin d)) (acc : Binary64) (accExact : ℚ),
      acc.Finite → 0 ≤ accExact →
      accExact ≤ ((16 - xs.length : Nat) : ℚ) * 4 →
      |numerical64 acc - accExact| ≤ ((16 - xs.length : Nat) : ℚ) * (1 / 50000000000) →
      xs.length ≤ 16 →
      (xs.foldl (fun a j => rmsSumSq64Step a x[j]) acc).Finite ∧
      |numerical64 (xs.foldl (fun a j => rmsSumSq64Step a x[j]) acc) -
          (accExact + (xs.map fun j => numerical32 x[j] ^ 2).sum)| ≤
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
      have hxj := hx j
      have hSqLe : numerical32 x[j] ^ 2 ≤ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hxj.2 2
        rw [sq_abs] at h; linarith only [h]
      have hMul := binary64_mul_finite_error (Conversion.widen x[j]) (Conversion.widen x[j])
        (Conversion.widen_finite _ hxj.1) (Conversion.widen_finite _ hxj.1)
        (by
          rw [numerical_widen_exact _ hxj.1, ← sq, abs_of_nonneg (sq_nonneg _)]
          linarith only [hSqLe])
      have hMulE := hMul.2; rw [numerical_widen_exact _ hxj.1, ← sq] at hMulE
      have hRemLe : ((16 - (tl.length + 1) : Nat) : ℚ) ≤ 16 := by
        exact_mod_cast (Nat.sub_le 16 _)
      have hAccLe : |numerical64 acc| ≤ 65 := by
        have hAB' : |accExact| ≤ 64 := by
          rw [abs_of_nonneg hNN]; linarith only [hAB, hRemLe]
        have h1 := q_abs_le_of_sub hE hAB'
        linarith only [h1, hRemLe]
      have hMulB : |numerical64 ((Conversion.widen x[j]).mul (Conversion.widen x[j]))| ≤ 5 := by
        have h1 := q_abs_le_of_sub hMulE
          (show |numerical32 x[j] ^ 2| ≤ 4 by rw [abs_of_nonneg (sq_nonneg _)]; exact hSqLe)
        linarith only [h1]
      have hAdd := binary64_add_finite_error acc
        ((Conversion.widen x[j]).mul (Conversion.widen x[j])) hF hMul.1 (by
        have hTri := abs_add_le (numerical64 acc)
          (numerical64 ((Conversion.widen x[j]).mul (Conversion.widen x[j])))
        linarith only [hTri, hAccLe, hMulB])
      have hCast : ((16 - tl.length : Nat) : ℚ) = ((16 - (tl.length + 1) : Nat) : ℚ) + 1 := by
        have : 16 - tl.length = (16 - (tl.length + 1)) + 1 := by omega
        exact_mod_cast this
      have hNextAB : accExact + numerical32 x[j] ^ 2 ≤ ((16 - tl.length : Nat) : ℚ) * 4 := by
        rw [hCast]; linarith only [hAB, hSqLe]
      have hStepE : |numerical64 (rmsSumSq64Step acc x[j]) -
          (accExact + numerical32 x[j] ^ 2)| ≤
          ((16 - tl.length : Nat) : ℚ) * (1 / 50000000000) := by
        unfold rmsSumSq64Step
        have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hMulE; have h3 := abs_le.mp hE
        rw [hCast]
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1],
          by linarith only [h1.2, h2.2, h3.2]⟩
      have hRes := ih (rmsSumSq64Step acc x[j]) (accExact + numerical32 x[j] ^ 2)
        hAdd.1 (add_nonneg hNN (sq_nonneg _)) hNextAB hStepE (by omega)
      simpa only [add_assoc] using hRes
  have hRes := hFold (List.finRange d) CompactTrunk.zero64 0 compactZero64_fin le_rfl
    (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by
      rw [compactZero64_num, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by rw [List.length_finRange]; exact hd)
  rw [zero_add] at hRes
  exact ⟨hRes.1, le_trans hRes.2 (by norm_num)⟩

theorem rmsDenom_exact_err (x : Vector Binary32 16)
    (hx : ∀ j : Fin 16, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 2)
    (hSumLo : (1 / 25 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 x[j] ^ 2).sum) :
    let sumSq := ((List.finRange 16).map fun j => numerical32 x[j] ^ 2).sum
    let denom := rmsDenom64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    denom.Finite ∧
      |((numerical64 denom : ℝ)) - Real.sqrt ((sumSq / 16 + 1 / 100000 : ℚ) : ℝ)| ≤
          1 / 50000 ∧
      (1 / 20 : ℚ) ≤ numerical64 denom ∧ numerical64 denom ≤ 21 / 10 := by
  set sumSq : ℚ := ((List.finRange 16).map fun j => numerical32 x[j] ^ 2).sum
  set targetQ : ℚ := sumSq / 16 + 1 / 100000
  set targetR : ℝ := (targetQ : ℝ)
  have hS := rmsSumSq64_exact_err (le_refl 16) x hx
  have hS2 : |numerical64 (rmsSumSq64 x) - sumSq| ≤ 1 / 1000000000 := hS.2
  have hSumHi : sumSq ≤ 64 := by
    have hUp := list_sum_le_sum (List.finRange 16)
      (fun j => numerical32 x[j] ^ 2) (fun _ => (4 : ℚ))
      (fun j _ => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hx j).2 2
        rw [sq_abs] at h; linarith only [h])
    rw [list_sum_const, List.length_finRange] at hUp; norm_num at hUp; exact hUp
  have h16F : (Binary64.ofUInt64 (16 : Nat).toUInt64).Finite := by decide
  have h16N : numerical64 (Binary64.ofUInt64 (16 : Nat).toUInt64) = 16 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-48 : Int) = 16; norm_num
  have hDiv := binary64_div_finite_error (rmsSumSq64 x) (Binary64.ofUInt64 (16 : Nat).toUInt64)
    hS.1 h16F (by rw [h16N]; norm_num) (by
      rw [h16N]
      have hA := q_abs_le_of_sub hS2
        (show |sumSq| ≤ 64 by rw [abs_of_nonneg (by linarith only [hSumLo])]; exact hSumHi)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 16)]; linarith only [hA])
  have hDivE := hDiv.2; rw [h16N] at hDivE
  have hEpsN : numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value =
      (1 : ℚ) * 10995116 * (2 : ℚ) ^ (-40 : Int) := by
    change numerical32 ⟨0x3727c5ac⟩ = _
    have h := normal_pos_word32_numerical 0x3727c5ac (by decide) (by decide)
    rw [h.2]; norm_num
  have hEpsB : |numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value - 1 / 100000| ≤
      1 / 10000000000 := by
    rw [hEpsN]; norm_num
  have hRad := binary64_add_finite_error _
    (Conversion.widen Acorn.CompactTrunk.Config.default.rmsEps.value)
    hDiv.1 (Conversion.widen_finite _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1) (by
      rw [numerical_widen_exact _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1]
      have h1 := abs_le.mp hDivE; have h2 := abs_le.mp hS2; have h3 := abs_le.mp hEpsB
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, hSumLo],
        by linarith only [h1.2, h2.2, h3.2, hSumHi]⟩)
  set rad := rmsMeanSqPlusEps64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hRadF : rad.Finite := hRad.1
  have hRadErr : |numerical64 rad - targetQ| ≤ 1 / 100000000 := by
    have h1 := abs_le.mp hRad.2; have h2 := abs_le.mp hDivE; have h3 := abs_le.mp hS2
    have h4 := abs_le.mp hEpsB
    rw [numerical_widen_exact _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1] at h1
    dsimp only [rad, rmsMeanSqPlusEps64, targetQ]
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, h4.1],
      by linarith only [h1.2, h2.2, h3.2, h4.2]⟩
  have hRadLo : (1 / 401 : ℚ) ≤ numerical64 rad := by
    have h1 := (abs_le.mp hRadErr).1; dsimp only [targetQ] at h1; linarith only [h1, hSumLo]
  have hRadHi : numerical64 rad ≤ 41 / 10 := by
    have h2 := (abs_le.mp hRadErr).2; dsimp only [targetQ] at h2; linarith only [h2, hSumHi]
  have hSmall : rad.less rmsScaleThreshold64 = true := by
    have hThF : rmsScaleThreshold64.Finite := by decide
    have hThV : numerical64 rmsScaleThreshold64 = (2 : ℚ) ^ (120 : Int) := by
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (68 : Int) = (2 : ℚ) ^ (120 : Int)
      norm_num
    rw [numerical64_less rad rmsScaleThreshold64 hRadF hThF, hThV, decide_eq_true_eq]
    exact lt_of_le_of_lt hRadHi (by norm_num)
  have hDenEq : rmsDenom64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps =
      Conversion.widen (Portable.sqrt (Conversion.narrow rad)) := by
    unfold rmsDenom64 rmsDenomOfRad64; rw [hSmall]; rfl
  have hNRad := narrow_error_of_abs_le rad hRadF
    (by rw [abs_of_nonneg (by linarith only [hRadLo])]; linarith only [hRadHi])
  have hNRadLo : (1 / 402 : ℚ) ≤ numerical32 (Conversion.narrow rad) := by
    linarith only [(abs_le.mp hNRad.2).1, hRadLo]
  have hNRadHi : numerical32 (Conversion.narrow rad) ≤ 42 / 10 := by
    linarith only [(abs_le.mp hNRad.2).2, hRadHi]
  have hSq := sqrt_error (Conversion.narrow rad) hNRad.1 (by linarith only [hNRadLo])
  have hSqF := hSq.1
  have hUlp : ulp Format.binary32 (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ)) ≤
      (2 : ℝ) ^ (-21 : Int) := by
    have hSqLe : Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) ≤
        (2 : ℝ) ^ (2 : Int) := by
      have h : (numerical32 (Conversion.narrow rad) : ℝ) ≤ ((2 : ℝ) ^ (2 : Int)) ^ 2 := by
        have h1 := (Rat.cast_le (K := ℝ)).mpr hNRadHi; push_cast at h1; linarith only [h1]
      have h2 := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (by norm_num)] at h2
    have hU := ulp_mono Format.binary32 (Real.sqrt_nonneg _) hSqLe
    rw [ulp_zpow] at hU
    simpa [Format.targetExponent, Format.mantissaBits, Format.minExponent] using hU
  have hSqE1 : |(numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
      Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ)| ≤ 1 / 1000000 :=
    le_trans hSq.2.2 (le_trans (div_le_div_of_nonneg_right hUlp (by norm_num)) (by norm_num))
  have hDiffTight : |Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) -
      Real.sqrt targetR| ≤ 15 / 1000000 := by
    have ha : (1 / 402 : ℝ) ≤ (numerical32 (Conversion.narrow rad) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hNRadLo; push_cast at h; exact h
    have hb : (1 / 401 : ℝ) ≤ targetR := by
      have hQ : (1 / 401 : ℚ) ≤ targetQ := by dsimp only [targetQ]; linarith only [hSumLo]
      have h := (Rat.cast_le (K := ℝ)).mpr hQ
      exact le_trans (by norm_num) h
    have hSqa : (1 / 21 : ℝ) ≤ Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) := by
      have h := Real.sqrt_le_sqrt
        (show (1 / 21 : ℝ) ^ 2 ≤ (numerical32 (Conversion.narrow rad) : ℝ) by
          linarith only [ha])
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hSqb : (1 / 21 : ℝ) ≤ Real.sqrt targetR := by
      have h := Real.sqrt_le_sqrt (show (1 / 21 : ℝ) ^ 2 ≤ targetR by linarith only [hb])
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hSumPos : (2 / 21 : ℝ) ≤ Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) +
        Real.sqrt targetR := by linarith only [hSqa, hSqb]
    have hMul : (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) - Real.sqrt targetR) *
        (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) + Real.sqrt targetR) =
        (numerical32 (Conversion.narrow rad) : ℝ) - targetR := by
      ring_nf; rw [Real.sq_sqrt (by linarith only [ha]), Real.sq_sqrt (by linarith only [hb])]
    have hDiffAB : |(numerical32 (Conversion.narrow rad) : ℝ) - targetR| ≤ 1 / 1000000 := by
      have hQ : |numerical32 (Conversion.narrow rad) - targetQ| ≤ 1 / 1000000 := by
        have h1 := abs_le.mp hNRad.2; have h2 := abs_le.mp hRadErr
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
      have hR := Rat.cast_le (K := ℝ).mpr hQ
      rw [Rat.cast_abs, Rat.cast_sub] at hR
      exact le_trans hR (by norm_num)
    have hSumGt : (0 : ℝ) < Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) +
        Real.sqrt targetR := by linarith only [hSumPos]
    have hAbsMul : |Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) - Real.sqrt targetR| *
        (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) + Real.sqrt targetR) ≤
        1 / 1000000 := by
      rw [← abs_of_pos hSumGt, ← abs_mul, hMul]; exact hDiffAB
    nlinarith only [hAbsMul, hSumPos,
      abs_nonneg (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) - Real.sqrt targetR)]
  have hTotErr : |(numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
      Real.sqrt targetR| ≤ 1 / 50000 := by
    have hTri := abs_add_le
      ((numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
        Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ))
      (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) - Real.sqrt targetR)
    rw [sub_add_sub_cancel] at hTri
    linarith only [hTri, hSqE1, hDiffTight]
  dsimp only; rw [hDenEq]
  refine ⟨Conversion.widen_finite _ hSqF, ?_, ?_, ?_⟩
  · rw [numerical_widen_exact _ hSqF]; exact hTotErr
  · rw [numerical_widen_exact _ hSqF]
    have hSqrtLo : (1 / 20 + 1 / 20000 : ℝ) ≤ Real.sqrt targetR := by
      have h1 : (1 / 20 + 1 / 20000 : ℝ) ^ 2 ≤ targetR := by
        have hQ : (1 / 20 + 1 / 20000 : ℚ) ^ 2 ≤ targetQ := by
          have hC : (1 / 20 + 1 / 20000 : ℚ) ^ 2 ≤ 1 / 25 / 16 + 1 / 100000 := by norm_num
          dsimp only [targetQ]; linarith only [hC, hSumLo]
        exact le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).mpr hQ)
      have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at h2
    exact Rat.cast_le (K := ℝ).mp (by push_cast; linarith only [(abs_le.mp hTotErr).1, hSqrtLo])
  · rw [numerical_widen_exact _ hSqF]
    have hSqrtHi : Real.sqrt targetR ≤ 201 / 100 := by
      have h1 : targetR ≤ (201 / 100 : ℝ) ^ 2 := by
        have hQ : targetQ ≤ (201 / 100 : ℚ) ^ 2 := by
          dsimp only [targetQ]; linarith only [hSumHi]
        exact le_trans ((Rat.cast_le (K := ℝ)).mpr hQ) (by norm_num)
      have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at h2
    exact Rat.cast_le (K := ℝ).mp (by push_cast; linarith only [(abs_le.mp hTotErr).2, hSqrtHi])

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
    rw [hW0, zero_mul, add_zero, sub_self, abs_zero]; exact ⟨hF, by norm_num⟩
  · have hWF := Conversion.widen_finite _ wi.legal.1
    have hXF := Conversion.widen_finite _ hxF
    have hWN := numerical_widen_exact _ wi.legal.1
    have hXN := numerical_widen_exact _ hxF
    have hM := binary64_mul_finite_error (Conversion.widen wi.value) (Conversion.widen xi)
      hWF hXF (by rw [hWN, hXN]; linarith only [hTermLe])
    have hME : |numerical64 ((Conversion.widen wi.value).mul (Conversion.widen xi)) -
        numerical32 wi.value * numerical32 xi| ≤ 1 / 137438953472 := by
      have h := hM.2; rw [hWN, hXN] at h; exact h
    have hMB : |numerical64 ((Conversion.widen wi.value).mul (Conversion.widen xi))| ≤ 6 := by
      have h1 := q_abs_le_of_sub hME hTermLe; linarith only [h1]
    have hA := binary64_add_finite_error acc
      ((Conversion.widen wi.value).mul (Conversion.widen xi)) hF hM.1 (by
      have hTri := abs_add_le (numerical64 acc)
        (numerical64 ((Conversion.widen wi.value).mul (Conversion.widen xi)))
      linarith only [hTri, hAccB, hMB])
    refine ⟨hA.1, ?_⟩
    have h1 := abs_le.mp hA.2; have h2 := abs_le.mp hME
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩

private theorem list_sum_diag_dom {d : Nat} (k : Fin d) (f : Fin d → ℚ) (b : ℚ)
    (hOff : ∀ j : Fin d, j ≠ k → |f j| ≤ b) :
    |((List.finRange d).map f).sum - f k| ≤ ((d - 1 : Nat) : ℚ) * b := by
  have hSplit : ∀ (xs : List (Fin d)), xs.Nodup →
      if k ∈ xs then |(xs.map f).sum - f k| ≤ ((xs.length - 1 : Nat) : ℚ) * b
      else |(xs.map f).sum| ≤ (xs.length : ℚ) * b := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hNd
      rcases List.nodup_cons.mp hNd with ⟨haNotIn, hTlNd⟩
      have hIh := ih hTlNd
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      by_cases hak : k = a
      · subst hak
        simp only [List.mem_cons_self, ↓reduceIte, haNotIn] at hIh ⊢
        rw [add_sub_cancel_left]
        simpa only [Nat.add_sub_cancel] using hIh
      · have hTa : |f a| ≤ b := hOff a (Ne.symm hak)
        by_cases hkIn : k ∈ tl
        · have hkMem : k ∈ a :: tl := List.mem_cons_of_mem a hkIn
          simp only [hkIn, hkMem, ↓reduceIte] at hIh ⊢
          have hPos : 0 < tl.length := List.length_pos_of_mem hkIn
          have hCast : ((tl.length + 1 - 1 : Nat) : ℚ) = ((tl.length - 1 : Nat) : ℚ) + 1 := by
            have : tl.length + 1 - 1 = (tl.length - 1) + 1 := by omega
            exact_mod_cast this
          rw [hCast, add_mul, one_mul, add_comm _ b, add_sub_assoc]
          exact le_trans (abs_add_le _ _) (add_le_add hTa hIh)
        · have hkNot : ¬ k ∈ a :: tl := by simp [hak, hkIn]
          simp only [hkIn, hkNot, ↓reduceIte] at hIh ⊢
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ b]
          exact le_trans (abs_add_le _ _) (add_le_add hTa hIh)
  have hF := hSplit (List.finRange d) (List.nodup_finRange d)
  simp only [List.mem_finRange, ↓reduceIte, List.length_finRange] at hF
  exact hF

private theorem dot64_fold_err {d : Nat} (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hxF : ∀ j : Fin d, (x[j]).Finite)
    (hTerm : ∀ j : Fin d, |numerical32 (w[j]).value * numerical32 x[j]| ≤ 5) :
    ∀ (xs : List (Fin d)) (acc : Binary64) (accExact : ℚ),
      acc.Finite → |accExact| ≤ ((16 - xs.length : Nat) : ℚ) * 5 →
      |numerical64 acc - accExact| ≤ ((16 - xs.length : Nat) : ℚ) * (1 / 10000000000) →
      xs.length ≤ 16 →
      (xs.foldl (fun a j => dot64Step a w[j] x[j]) acc).Finite ∧
      |numerical64 (xs.foldl (fun a j => dot64Step a w[j] x[j]) acc) -
          (accExact + (xs.map fun j => numerical32 (w[j]).value * numerical32 x[j]).sum)| ≤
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
    have hRemLe : ((16 - (tl.length + 1) : Nat) : ℚ) ≤ 16 := by
      exact_mod_cast (Nat.sub_le 16 _)
    have hAccB : |numerical64 acc| ≤ 81 := by
      have hAB' : |accExact| ≤ 80 := by linarith only [hAB, hRemLe]
      have h1 := q_abs_le_of_sub hE hAB'
      linarith only [h1, hRemLe]
    have hStep := dot64Step_err acc w[j] x[j] hF (hxF j) hAccB (hTerm j)
    have hCast : ((16 - tl.length : Nat) : ℚ) = ((16 - (tl.length + 1) : Nat) : ℚ) + 1 := by
      have : 16 - tl.length = (16 - (tl.length + 1)) + 1 := by omega
      exact_mod_cast this
    have hNextErr : |numerical64 (dot64Step acc w[j] x[j]) -
        (accExact + numerical32 (w[j]).value * numerical32 x[j])| ≤
        ((16 - tl.length : Nat) : ℚ) * (1 / 10000000000) := by
      have h1 := abs_le.mp hStep.2; have h2 := abs_le.mp hE
      rw [hCast]
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
    have hNextAB : |accExact + numerical32 (w[j]).value * numerical32 x[j]| ≤
        ((16 - tl.length : Nat) : ℚ) * 5 := by
      have hTri := abs_add_le accExact (numerical32 (w[j]).value * numerical32 x[j])
      rw [hCast]; linarith only [hTri, hAB, hTerm j]
    have hRes := ih (dot64Step acc w[j] x[j])
      (accExact + numerical32 (w[j]).value * numerical32 x[j])
      hStep.1 hNextAB hNextErr (by omega)
    simpa only [add_assoc] using hRes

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
  have hTerm : ∀ j : Fin d, |numerical32 (w[j]).value * numerical32 x[j]| ≤ 5 := fun j => by
    have hWjLe : |numerical32 (w[j]).value| ≤ 1 := by
      by_cases hjk : j = k
      · subst hjk; exact le_of_eq hDiag
      · exact le_trans (hOff j hjk) (by linarith only [hOffLe])
    rw [abs_mul]
    have h := mul_le_mul hWjLe (hx j).2 (abs_nonneg _) zero_le_one
    linarith only [h, hxMaxLe]
  have hDiffSum := list_sum_diag_dom k
    (fun j => numerical32 (w[j]).value * numerical32 x[j])
    (offW * xMax)
    (fun j hNe => by
      rw [abs_mul]; exact mul_le_mul (hOff j hNe) (hx j).2 (abs_nonneg _) hOffNN)
  have hRes := dot64_fold_err w x (fun j => (hx j).1) hTerm
    (List.finRange d) CompactTrunk.zero64 0 compactZero64_fin
    (by rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by
      rw [compactZero64_num, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by rw [List.length_finRange]; exact hd)
  rw [zero_add] at hRes
  refine ⟨hRes.1, ?_⟩
  have hTri := abs_add_le
    (numerical64 (dot64 w x) -
      ((List.finRange d).map fun j => numerical32 (w[j]).value * numerical32 x[j]).sum)
    (((List.finRange d).map fun j => numerical32 (w[j]).value * numerical32 x[j]).sum -
      numerical32 (w[k]).value * numerical32 x[k])
  rw [sub_add_sub_cancel] at hTri
  have hRes2 : |numerical64 (dot64 w x) -
      ((List.finRange d).map fun j => numerical32 (w[j]).value * numerical32 x[j]).sum| ≤
      (16 : ℚ) * (1 / 10000000000) := hRes.2
  linarith only [hTri, hRes2, hDiffSum]

end AcornVerif.V2.AgentV2PerceivingFrame2Trunk
