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
  have hEps100 : (1 / 137438953472 : ℚ) ≤ 1 / 100000000000 := by norm_num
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
    have hSqLe : numerical32 (x.get j) ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hxj.2 2
      rw [sq_abs] at h; exact le_trans h (by norm_num)
    have hMul := binary64_mul_finite_error (Conversion.widen (x.get j))
      (Conversion.widen (x.get j))
      (Conversion.widen_finite _ hxj.1) (Conversion.widen_finite _ hxj.1)
      (by
        rw [numerical_widen_exact _ hxj.1, ← sq, abs_of_nonneg (sq_nonneg _)]
        exact le_trans hSqLe (by norm_num))
    have hMulE : |numerical64 ((Conversion.widen (x.get j)).mul (Conversion.widen (x.get j))) -
        numerical32 (x.get j) ^ 2| ≤ 1 / 100000000000 := by
      have h0 := hMul.2; rw [numerical_widen_exact _ hxj.1, ← sq] at h0
      exact le_trans h0 hEps100
    have hRemLe : ((16 - (tl.length + 1) : Nat) : ℚ) ≤ 16 := by
      exact_mod_cast (Nat.sub_le 16 _)
    have hAccLe : |numerical64 acc| ≤ 65 := by
      have hAB' : |accExact| ≤ 64 := by
        rw [abs_of_nonneg hNN]
        exact le_trans hAB (le_trans (mul_le_mul_of_nonneg_right hRemLe (by norm_num))
          (by norm_num))
      exact le_trans (q_abs_le_of_sub hE hAB')
        (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hRemLe (by norm_num)))
          (by norm_num))
    have hMulB : |numerical64 ((Conversion.widen (x.get j)).mul
        (Conversion.widen (x.get j)))| ≤ 5 :=
      le_trans (q_abs_le_of_sub hMulE
        (show |numerical32 (x.get j) ^ 2| ≤ 4 by rw [abs_of_nonneg (sq_nonneg _)]; exact hSqLe))
        (by norm_num)
    have hAdd := binary64_add_finite_error acc
      ((Conversion.widen (x.get j)).mul (Conversion.widen (x.get j))) hF hMul.1
      (le_trans (abs_add_le _ _) (le_trans (add_le_add hAccLe hMulB) (by norm_num)))
    have hAddE := le_trans hAdd.2 hEps100
    have hCast : ((16 - tl.length : Nat) : ℚ) = ((16 - (tl.length + 1) : Nat) : ℚ) + 1 := by
      have : 16 - tl.length = (16 - (tl.length + 1)) + 1 := by omega
      exact_mod_cast this
    have hNextAB : accExact + numerical32 (x.get j) ^ 2 ≤ ((16 - tl.length : Nat) : ℚ) * 4 := by
      rw [hCast, add_mul, one_mul]; exact add_le_add hAB hSqLe
    have hStepE : |numerical64 (rmsSumSq64Step acc (x.get j)) -
        (accExact + numerical32 (x.get j) ^ 2)| ≤
        ((16 - tl.length : Nat) : ℚ) * (1 / 50000000000) := by
      unfold rmsSumSq64Step
      rw [hCast, add_mul, one_mul]
      have hId : numerical64 (acc.add ((Conversion.widen (x.get j)).mul
            (Conversion.widen (x.get j)))) - (accExact + numerical32 (x.get j) ^ 2) =
          (numerical64 acc - accExact) +
          ((numerical64 (acc.add ((Conversion.widen (x.get j)).mul
            (Conversion.widen (x.get j)))) - (numerical64 acc +
            numerical64 ((Conversion.widen (x.get j)).mul (Conversion.widen (x.get j))))) +
          (numerical64 ((Conversion.widen (x.get j)).mul (Conversion.widen (x.get j))) -
            numerical32 (x.get j) ^ 2)) := by ring
      rw [hId]
      exact le_trans (abs_add_le _ _) (add_le_add hE
        (le_trans (abs_add_le _ _) (le_trans (add_le_add hAddE hMulE) (by norm_num))))
    have hRes := ih (rmsSumSq64Step acc (x.get j)) (accExact + numerical32 (x.get j) ^ 2)
      hAdd.1 (add_nonneg hNN (sq_nonneg _)) hNextAB hStepE (by omega)
    simpa only [add_assoc] using hRes

theorem rmsSumSq64_exact_err {d : Nat} (hd : d ≤ 16) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 2) :
    (rmsSumSq64 x).Finite ∧
      |numerical64 (rmsSumSq64 x) -
          ((List.finRange d).map fun j => numerical32 x[j] ^ 2).sum| ≤
        1 / 1000000000 := by
  have hRes := rmsSumSq64_fold_err x hx (List.finRange d) CompactTrunk.zero64 0
    compactZero64_fin le_rfl
    (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by
      rw [compactZero64_num, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by rw [List.length_finRange]; exact hd)
  rw [zero_add] at hRes
  exact ⟨hRes.1, le_trans hRes.2 (by norm_num)⟩

private theorem sqrt_diff_le_of_lower {a b c e : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : c ≤ Real.sqrt a) (hb : c ≤ Real.sqrt b) (hc : 0 < c)
    (hDiff : |a - b| ≤ e) : |Real.sqrt a - Real.sqrt b| ≤ e / (2 * c) := by
  have hSumGe : 2 * c ≤ Real.sqrt a + Real.sqrt b := by rw [two_mul]; exact add_le_add ha hb
  have h2cPos : (0 : ℝ) < 2 * c := mul_pos (by norm_num) hc
  have hSumPos : 0 < Real.sqrt a + Real.sqrt b := lt_of_lt_of_le h2cPos hSumGe
  have hMul : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have hAbs : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) ≤ e := by
    rw [← abs_of_pos hSumPos, ← abs_mul, hMul]; exact hDiff
  have hStep := mul_le_mul_of_nonneg_left hSumGe (abs_nonneg (Real.sqrt a - Real.sqrt b))
  rw [le_div_iff₀ h2cPos]
  exact le_trans hStep hAbs

theorem rmsDenom_exact_err (x : Vector Binary32 16)
    (hx : ∀ j : Fin 16, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 2)
    (hSumLo : (1 / 25 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 x[j] ^ 2).sum) :
    let sumSq := ((List.finRange 16).map fun j => numerical32 x[j] ^ 2).sum
    let denom := rmsDenom64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    denom.Finite ∧
      |((numerical64 denom : ℝ)) - Real.sqrt ((sumSq / 16 + 1 / 100000 : ℚ) : ℝ)| ≤
          1 / 50000 ∧
      (1 / 20 : ℚ) ≤ numerical64 denom ∧ numerical64 denom ≤ 21 / 10 := by
  set sumSq : ℚ := ((List.finRange 16).map fun j => numerical32 (x.get j) ^ 2).sum
  set targetQ : ℚ := sumSq / 16 + 1 / 100000
  set targetR : ℝ := (targetQ : ℝ)
  have hx' : ∀ j : Fin 16, (x.get j).Finite ∧ |numerical32 (x.get j)| ≤ 2 := hx
  have hSumLo' : (1 / 25 : ℚ) ≤ sumSq := hSumLo
  have hEps100 : (1 / 137438953472 : ℚ) ≤ 1 / 100000000000 := by norm_num
  have hS := rmsSumSq64_exact_err (le_refl 16) x hx
  have hS2 : |numerical64 (rmsSumSq64 x) - sumSq| ≤ 1 / 1000000000 := hS.2
  have hSumHi : sumSq ≤ 64 := by
    have hUp := list_sum_le_sum (List.finRange 16)
      (fun j => numerical32 (x.get j) ^ 2) (fun _ => (4 : ℚ))
      (fun j _ => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hx' j).2 2
        rw [sq_abs] at h; exact le_trans h (by norm_num))
    rw [list_sum_const, List.length_finRange] at hUp; norm_num at hUp; exact hUp
  have h16F : (Binary64.ofUInt64 (16 : Nat).toUInt64).Finite := by decide
  have h16N : numerical64 (Binary64.ofUInt64 (16 : Nat).toUInt64) = 16 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-48 : Int) = 16; norm_num
  have hDiv := binary64_div_finite_error (rmsSumSq64 x) (Binary64.ofUInt64 (16 : Nat).toUInt64)
    hS.1 h16F (by rw [h16N]; norm_num) (by
      rw [h16N]
      have hA := q_abs_le_of_sub hS2
        (show |sumSq| ≤ 64 by rw [abs_of_nonneg (le_trans (by norm_num) hSumLo')]; exact hSumHi)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 16)]
      exact le_trans (div_le_div_of_nonneg_right hA (by norm_num)) (by norm_num))
  have hDivE : |numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) -
      numerical64 (rmsSumSq64 x) / 16| ≤ 1 / 10000000000 := by
    have h0 := hDiv.2; rw [h16N] at h0; exact le_trans h0 (by norm_num)
  have hEpsN : numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value =
      (1 : ℚ) * 10995116 * (2 : ℚ) ^ (-40 : Int) := by
    change numerical32 ⟨0x3727c5ac⟩ = _
    have h := normal_pos_word32_numerical 0x3727c5ac (by decide) (by decide)
    rw [h.2]; norm_num
  have hEpsB : |numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value - 1 / 100000| ≤
      1 / 10000000000 := by
    rw [hEpsN]; norm_num
  have hDivSumE : |numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) -
      sumSq / 16| ≤ 2 / 10000000000 := by
    have hId : numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) -
        sumSq / 16 =
        (numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) -
          numerical64 (rmsSumSq64 x) / 16) + (numerical64 (rmsSumSq64 x) - sumSq) / 16 := by ring
    rw [hId]
    have h2 : |(numerical64 (rmsSumSq64 x) - sumSq) / 16| ≤ 1 / 16000000000 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 16)]
      exact le_trans (div_le_div_of_nonneg_right hS2 (by norm_num)) (by norm_num)
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add hDivE h2) (by norm_num))
  have hSumPreE : |numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) +
      numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value - targetQ| ≤
      3 / 10000000000 := by
    have hId : numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) +
        numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value - targetQ =
        (numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) - sumSq / 16) +
        (numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value - 1 / 100000) := by
      dsimp only [targetQ]; ring
    rw [hId]
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add hDivSumE hEpsB) (by norm_num))
  have hTgtLo : (1 / 400 + 1 / 100000 : ℚ) ≤ targetQ :=
    add_le_add (le_trans (by norm_num) (div_le_div_of_nonneg_right hSumLo' (by norm_num))) le_rfl
  have hTgtHi : targetQ ≤ 4 + 1 / 100000 :=
    add_le_add (le_trans (div_le_div_of_nonneg_right hSumHi (by norm_num)) (by norm_num)) le_rfl
  have hTgtAbs : |targetQ| ≤ 4 + 1 / 100000 := by
    rw [abs_of_nonneg (le_trans (by norm_num) hTgtLo)]; exact hTgtHi
  have hRad := binary64_add_finite_error _
    (Conversion.widen Acorn.CompactTrunk.Config.default.rmsEps.value)
    hDiv.1 (Conversion.widen_finite _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1) (by
      rw [numerical_widen_exact _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1]
      exact le_trans (q_abs_le_of_sub hSumPreE hTgtAbs) (by norm_num))
  have hRadAddE := le_trans hRad.2 hEps100
  set rad := rmsMeanSqPlusEps64 x (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hRadF : rad.Finite := hRad.1
  have hRadErr : |numerical64 rad - targetQ| ≤ 1 / 100000000 := by
    rw [numerical_widen_exact _ Acorn.CompactTrunk.Config.default.rmsEps.legal.1] at hRadAddE
    have hTri := abs_add_le
      (numerical64 rad - (numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) +
        numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value))
      (numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 (16 : Nat).toUInt64)) +
        numerical32 Acorn.CompactTrunk.Config.default.rmsEps.value - targetQ)
    rw [sub_add_sub_cancel] at hTri
    exact le_trans hTri (le_trans (add_le_add hRadAddE hSumPreE) (by norm_num))
  have hRadLo : (1 / 401 : ℚ) ≤ numerical64 rad := by
    have h1 : targetQ - 1 / 100000000 ≤ numerical64 rad := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hRadErr).1
    exact le_trans (by norm_num) (le_trans (sub_le_sub_right hTgtLo _) h1)
  have hRadHi : numerical64 rad ≤ 41 / 10 :=
    le_trans (sub_le_iff_le_add'.mp (abs_le.mp hRadErr).2)
      (le_trans (add_le_add hTgtHi le_rfl) (by norm_num))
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
    (by rw [abs_of_nonneg (le_trans (by norm_num) hRadLo)]; exact le_trans hRadHi (by norm_num))
  have hNRadLo : (1 / 402 : ℚ) ≤ numerical32 (Conversion.narrow rad) := by
    have h1 : numerical64 rad - 1 / 1048576 ≤ numerical32 (Conversion.narrow rad) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hNRad.2).1
    exact le_trans (by norm_num) (le_trans (sub_le_sub_right hRadLo _) h1)
  have hNRadHi : numerical32 (Conversion.narrow rad) ≤ 42 / 10 :=
    le_trans (sub_le_iff_le_add'.mp (abs_le.mp hNRad.2).2)
      (le_trans (add_le_add hRadHi le_rfl) (by norm_num))
  have hSq := sqrt_error (Conversion.narrow rad) hNRad.1 (le_trans (by norm_num) hNRadLo)
  have hSqF := hSq.1
  have hUlp : ulp Format.binary32 (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ)) ≤
      (2 : ℝ) ^ (-21 : Int) := by
    have hSqLe : Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) ≤
        (2 : ℝ) ^ (2 : Int) := by
      have h : (numerical32 (Conversion.narrow rad) : ℝ) ≤ ((2 : ℝ) ^ (2 : Int)) ^ 2 :=
        le_trans ((Rat.cast_le (K := ℝ)).mpr hNRadHi) (by norm_num)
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
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hNRadLo
    have hb : (1 / 401 : ℝ) ≤ targetR :=
      le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).mpr hTgtLo)
    have hSqa : (1 / 21 : ℝ) ≤ Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) := by
      have h := Real.sqrt_le_sqrt (le_trans (by norm_num : (1 / 21 : ℝ) ^ 2 ≤ 1 / 402) ha)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hSqb : (1 / 21 : ℝ) ≤ Real.sqrt targetR := by
      have h := Real.sqrt_le_sqrt (le_trans (by norm_num : (1 / 21 : ℝ) ^ 2 ≤ 1 / 401) hb)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hDiffAB : |(numerical32 (Conversion.narrow rad) : ℝ) - targetR| ≤ 1 / 1000000 := by
      have hQ : |numerical32 (Conversion.narrow rad) - targetQ| ≤ 1 / 1000000 := by
        have hTri := abs_add_le
          (numerical32 (Conversion.narrow rad) - numerical64 rad) (numerical64 rad - targetQ)
        rw [sub_add_sub_cancel] at hTri
        exact le_trans hTri (le_trans (add_le_add hNRad.2 hRadErr) (by norm_num))
      have hR := Rat.cast_le (K := ℝ).mpr hQ
      rw [Rat.cast_abs, Rat.cast_sub] at hR
      exact le_trans hR (by norm_num)
    exact le_trans (sqrt_diff_le_of_lower (le_trans (by norm_num) ha) (le_trans (by norm_num) hb)
      hSqa hSqb (by norm_num) hDiffAB) (by norm_num)
  have hTotErr : |(numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
      Real.sqrt targetR| ≤ 1 / 50000 := by
    have hTri := abs_add_le
      ((numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) -
        Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ))
      (Real.sqrt (numerical32 (Conversion.narrow rad) : ℝ) - Real.sqrt targetR)
    rw [sub_add_sub_cancel] at hTri
    exact le_trans hTri (le_trans (add_le_add hSqE1 hDiffTight) (by norm_num))
  dsimp only; rw [hDenEq]
  refine ⟨Conversion.widen_finite _ hSqF, ?_, ?_, ?_⟩
  · rw [numerical_widen_exact _ hSqF]; exact hTotErr
  · rw [numerical_widen_exact _ hSqF]
    have hSqrtLo : (1 / 20 + 1 / 20000 : ℝ) ≤ Real.sqrt targetR := by
      have h1 : (1 / 20 + 1 / 20000 : ℝ) ^ 2 ≤ targetR :=
        le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).mpr hTgtLo)
      have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at h2
    have h1 : Real.sqrt targetR - 1 / 50000 ≤
        (numerical32 (Portable.sqrt (Conversion.narrow rad)) : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hTotErr).1
    exact Rat.cast_le (K := ℝ).mp
      (le_trans (by norm_num) (le_trans (sub_le_sub_right hSqrtLo _) h1))
  · rw [numerical_widen_exact _ hSqF]
    have hSqrtHi : Real.sqrt targetR ≤ 201 / 100 := by
      have h1 : targetR ≤ (201 / 100 : ℝ) ^ 2 :=
        le_trans ((Rat.cast_le (K := ℝ)).mpr hTgtHi) (by norm_num)
      have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at h2
    exact Rat.cast_le (K := ℝ).mp
      (le_trans (sub_le_iff_le_add'.mp (abs_le.mp hTotErr).2)
        (le_trans (add_le_add hSqrtHi le_rfl) (by norm_num)))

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
      hWF hXF (by rw [hWN, hXN]; exact le_trans hTermLe (by norm_num))
    have hEps100 : (1 / 137438953472 : ℚ) ≤ 1 / 100000000000 := by norm_num
    have hME : |numerical64 ((Conversion.widen wi.value).mul (Conversion.widen xi)) -
        numerical32 wi.value * numerical32 xi| ≤ 1 / 100000000000 := by
      have h := hM.2; rw [hWN, hXN] at h; exact le_trans h hEps100
    have hMB : |numerical64 ((Conversion.widen wi.value).mul (Conversion.widen xi))| ≤ 6 :=
      le_trans (q_abs_le_of_sub hME hTermLe) (by norm_num)
    have hA := binary64_add_finite_error acc
      ((Conversion.widen wi.value).mul (Conversion.widen xi)) hF hM.1
      (le_trans (abs_add_le _ _) (le_trans (add_le_add hAccB hMB) (by norm_num)))
    have hAE := le_trans hA.2 hEps100
    refine ⟨hA.1, ?_⟩
    have hId : numerical64 (acc.add ((Conversion.widen wi.value).mul (Conversion.widen xi))) -
        (numerical64 acc + numerical32 wi.value * numerical32 xi) =
        (numerical64 (acc.add ((Conversion.widen wi.value).mul (Conversion.widen xi))) -
          (numerical64 acc +
            numerical64 ((Conversion.widen wi.value).mul (Conversion.widen xi)))) +
        (numerical64 ((Conversion.widen wi.value).mul (Conversion.widen xi)) -
          numerical32 wi.value * numerical32 xi) := by ring
    rw [hId]
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add hAE hME) (by norm_num))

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
    have hRemLe : ((16 - (tl.length + 1) : Nat) : ℚ) ≤ 16 := by
      exact_mod_cast (Nat.sub_le 16 _)
    have hAccB : |numerical64 acc| ≤ 81 := by
      have hAB' : |accExact| ≤ 80 :=
        le_trans hAB (le_trans (mul_le_mul_of_nonneg_right hRemLe (by norm_num)) (by norm_num))
      exact le_trans (q_abs_le_of_sub hE hAB')
        (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hRemLe (by norm_num)))
          (by norm_num))
    have hStep := dot64Step_err acc (w.get j) (x.get j) hF (hxF j) hAccB (hTerm j)
    have hCast : ((16 - tl.length : Nat) : ℚ) = ((16 - (tl.length + 1) : Nat) : ℚ) + 1 := by
      have : 16 - tl.length = (16 - (tl.length + 1)) + 1 := by omega
      exact_mod_cast this
    have hNextErr : |numerical64 (dot64Step acc (w.get j) (x.get j)) -
        (accExact + numerical32 (w.get j).value * numerical32 (x.get j))| ≤
        ((16 - tl.length : Nat) : ℚ) * (1 / 10000000000) := by
      rw [hCast, add_mul, one_mul]
      have hId : numerical64 (dot64Step acc (w.get j) (x.get j)) -
          (accExact + numerical32 (w.get j).value * numerical32 (x.get j)) =
          (numerical64 acc - accExact) +
          (numerical64 (dot64Step acc (w.get j) (x.get j)) -
            (numerical64 acc + numerical32 (w.get j).value * numerical32 (x.get j))) := by ring
      rw [hId]
      exact le_trans (abs_add_le _ _) (add_le_add hE hStep.2)
    have hNextAB : |accExact + numerical32 (w.get j).value * numerical32 (x.get j)| ≤
        ((16 - tl.length : Nat) : ℚ) * 5 := by
      rw [hCast, add_mul, one_mul]
      exact le_trans (abs_add_le _ _) (add_le_add hAB (hTerm j))
    have hRes := ih (dot64Step acc (w.get j) (x.get j))
      (accExact + numerical32 (w.get j).value * numerical32 (x.get j))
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
  have hx' : ∀ j : Fin d, (x.get j).Finite ∧ |numerical32 (x.get j)| ≤ xMax := hx
  have hTerm : ∀ j : Fin d, |numerical32 (w.get j).value * numerical32 (x.get j)| ≤ 5 := fun j => by
    have hWjLe : |numerical32 (w.get j).value| ≤ 1 := by
      by_cases hjk : j = k
      · subst hjk; exact le_of_eq hDiag
      · exact le_trans (hOff j hjk) (le_trans hOffLe (by norm_num))
    rw [abs_mul]
    exact le_trans (mul_le_mul hWjLe (hx' j).2 (abs_nonneg _) zero_le_one)
      (by rw [one_mul]; exact hxMaxLe)
  have hDiffSum := list_sum_diag_dom k
    (fun j => numerical32 (w.get j).value * numerical32 (x.get j))
    (offW * xMax)
    (fun j hNe => by
      rw [abs_mul]; exact mul_le_mul (hOff j hNe) (hx' j).2 (abs_nonneg _) hOffNN)
  have hRes := dot64_fold_err w x (fun j => (hx' j).1) hTerm
    (List.finRange d) CompactTrunk.zero64 0 compactZero64_fin
    (by rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by
      rw [compactZero64_num, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by rw [List.length_finRange]; exact hd)
  rw [zero_add] at hRes
  refine ⟨hRes.1, ?_⟩
  change |numerical64 (dot64 w x) - numerical32 (w.get k).value * numerical32 (x.get k)| ≤ _
  have hTri := abs_add_le
    (numerical64 (dot64 w x) -
      ((List.finRange d).map fun j => numerical32 (w.get j).value * numerical32 (x.get j)).sum)
    (((List.finRange d).map fun j => numerical32 (w.get j).value * numerical32 (x.get j)).sum -
      numerical32 (w.get k).value * numerical32 (x.get k))
  rw [sub_add_sub_cancel] at hTri
  have hRes2 : |numerical64 (dot64 w x) -
      ((List.finRange d).map fun j => numerical32 (w.get j).value * numerical32 (x.get j)).sum| ≤
      (16 : ℚ) * (1 / 10000000000) := hRes.2
  rw [add_comm] at hTri
  exact le_trans hTri (add_le_add hDiffSum (le_trans hRes2 (by norm_num)))

end AcornVerif.V2.AgentV2PerceivingFrame2Trunk
