module

public import AcornPrimitives.DiagonalRtu
public import AcornVerif.PortableActivationError
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Acorn Acorn.DiagonalRtu Acorn.PortableTrig Float.Model.UnpackedFloat
open Float.Model (Format UnpackedFloat)
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentIntervals AcornVerif.CurrentExponential AcornVerif.CurrentLogarithm
open AcornVerif.CurrentReduction AcornVerif.CurrentSeries AcornVerif.CurrentRounding
open AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableActivationError

namespace AcornVerif.V2.DiagonalRtu
noncomputable def realNu (nuLog : ℝ) : ℝ := Real.exp nuLog
noncomputable def realTheta (thetaLog : ℝ) : ℝ := Real.exp thetaLog
noncomputable def realR (nuLog : ℝ) : ℝ := Real.exp (-realNu nuLog)
noncomputable def realG (nuLog thetaLog : ℝ) : ℝ := realR nuLog * Real.cos (realTheta thetaLog)
noncomputable def realPhi (nuLog thetaLog : ℝ) : ℝ := realR nuLog * Real.sin (realTheta thetaLog)
noncomputable def realGamma (nuLog : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-(2 * realNu nuLog)))
noncomputable def realDGammaDNuLog (nuLog : ℝ) : ℝ :=
  (realR nuLog) ^ 2 * realNu nuLog / realGamma nuLog
private theorem hasDerivAt_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (he : b = a) :
    HasDerivAt f b x := he ▸ h
theorem realNu_pos (nuLog : ℝ) : 0 < realNu nuLog := Real.exp_pos nuLog
theorem realTheta_pos (thetaLog : ℝ) : 0 < realTheta thetaLog := Real.exp_pos thetaLog
theorem realR_pos (nuLog : ℝ) : 0 < realR nuLog := Real.exp_pos (-realNu nuLog)
theorem realR_lt_one (nuLog : ℝ) : realR nuLog < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [realNu_pos nuLog])
theorem realR_sq_eq (nuLog : ℝ) : (realR nuLog) ^ 2 = Real.exp (-(2 * realNu nuLog)) := by
  unfold realR; rw [sq, ← Real.exp_add]; congr 1; ring
theorem one_sub_realR_sq_pos (nuLog : ℝ) : 0 < 1 - Real.exp (-(2 * realNu nuLog)) := by
  linarith [Real.exp_lt_one_iff.mpr (show -(2 * realNu nuLog) < 0 by linarith [realNu_pos nuLog])]
theorem realGamma_pos (nuLog : ℝ) : 0 < realGamma nuLog :=
  Real.sqrt_pos.mpr (one_sub_realR_sq_pos nuLog)
theorem realGamma_sq (nuLog : ℝ) : (realGamma nuLog) ^ 2 = 1 - (realR nuLog) ^ 2 := by
  rw [realGamma, Real.sq_sqrt (le_of_lt (one_sub_realR_sq_pos nuLog)), realR_sq_eq]
theorem realG_sq_add_realPhi_sq (nuLog thetaLog : ℝ) :
    (realG nuLog thetaLog) ^ 2 + (realPhi nuLog thetaLog) ^ 2 = (realR nuLog) ^ 2 := by
  unfold realG realPhi; nlinarith [Real.sin_sq_add_cos_sq (realTheta thetaLog)]
theorem hasDerivAt_realR (nuLog : ℝ) : HasDerivAt realR (-(realR nuLog * realNu nuLog)) nuLog :=
  hasDerivAt_eq (Real.hasDerivAt_exp nuLog).neg.exp
    (by unfold realR realNu; simp only [Pi.neg_apply]; ring)
theorem hasDerivAt_realG_nuLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun x => realG x thetaLog) (-(realG nuLog thetaLog * realNu nuLog)) nuLog :=
  hasDerivAt_eq ((hasDerivAt_realR nuLog).mul_const _) (by unfold realG; ring)
theorem hasDerivAt_realPhi_nuLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun x => realPhi x thetaLog) (-(realPhi nuLog thetaLog * realNu nuLog)) nuLog :=
  hasDerivAt_eq ((hasDerivAt_realR nuLog).mul_const _) (by unfold realPhi; ring)
theorem hasDerivAt_realG_thetaLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun t => realG nuLog t) (-(realPhi nuLog thetaLog * realTheta thetaLog)) thetaLog :=
  hasDerivAt_eq (((Real.hasDerivAt_cos (realTheta thetaLog)).comp thetaLog
    (Real.hasDerivAt_exp thetaLog)).const_mul (realR nuLog)) (by unfold realPhi realTheta; ring)
theorem hasDerivAt_realPhi_thetaLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun t => realPhi nuLog t) (realG nuLog thetaLog * realTheta thetaLog) thetaLog :=
  hasDerivAt_eq (((Real.hasDerivAt_sin (realTheta thetaLog)).comp thetaLog
    (Real.hasDerivAt_exp thetaLog)).const_mul (realR nuLog)) (by unfold realG realTheta; ring)
theorem hasDerivAt_realGamma (nuLog : ℝ) : HasDerivAt realGamma (realDGammaDNuLog nuLog) nuLog := by
  have hIn := hasDerivAt_eq ((hasDerivAt_const nuLog (1 : ℝ)).sub
    (((Real.hasDerivAt_exp nuLog).const_mul 2).neg).exp)
    (show 2 * Real.exp (-(2 * Real.exp nuLog)) * Real.exp nuLog =
      0 - Real.exp (-(2 * Real.exp nuLog)) * -(2 * Real.exp nuLog) by ring)
  refine hasDerivAt_eq (hIn.sqrt (ne_of_gt (one_sub_realR_sq_pos nuLog))) ?_
  unfold realDGammaDNuLog realGamma realNu; rw [realR_sq_eq]; unfold realNu
  simp only [Pi.sub_apply, Pi.neg_apply]
  have hne := ne_of_gt (realGamma_pos nuLog); field_simp [hne]
theorem realDGammaDNuLog_pos_and_smooth_bound (nuLog : ℝ) :
    0 < realDGammaDNuLog nuLog ∧ realDGammaDNuLog nuLog ≤ Real.sqrt (realNu nuLog / 2) ∧
      realDGammaDNuLog nuLog ≤ 1 / 2 := by
  have hNu := realNu_pos nuLog; have hGam := realGamma_pos nuLog
  have hR := realR_pos nuLog; have hRlt := realR_lt_one nuLog
  have hPos : 0 < realDGammaDNuLog nuLog := div_pos (mul_pos (sq_pos_of_pos hR) hNu) hGam
  have hExpGe : 1 + 2 * realNu nuLog ≤ Real.exp (2 * realNu nuLog) := by
    linarith [Real.add_one_le_exp (2 * realNu nuLog)]
  have hInv : Real.exp (-(2 * realNu nuLog)) * Real.exp (2 * realNu nuLog) = 1 := by
    rw [← Real.exp_add]; simp
  have hR2Le : (realR nuLog) ^ 2 * (2 * realNu nuLog) ≤ (realGamma nuLog) ^ 2 := by
    rw [realGamma_sq, realR_sq_eq]
    nlinarith [mul_le_mul_of_nonneg_left hExpGe (le_of_lt (Real.exp_pos (-(2 * realNu nuLog))))]
  have hSq1 : (realDGammaDNuLog nuLog) ^ 2 ≤ realNu nuLog / 2 := by
    unfold realDGammaDNuLog; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hGam), mul_pow]
    have hR2le1 : (realR nuLog) ^ 2 ≤ 1 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right
      (show ((realR nuLog) ^ 2) ^ 2 ≤ (realR nuLog) ^ 2 by nlinarith) (sq_nonneg (realNu nuLog))
    have h2 := mul_le_mul_of_nonneg_right hR2Le (le_of_lt hNu)
    nlinarith [show (realR nuLog) ^ 2 * (2 * realNu nuLog) * realNu nuLog =
      2 * ((realR nuLog) ^ 2 * (realNu nuLog) ^ 2) by ring]
  have hSq2 : (realDGammaDNuLog nuLog) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    unfold realDGammaDNuLog
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hGam), realGamma_sq, realR_sq_eq]
    have hm := mul_le_mul_of_nonneg_left
      (show 4 * (realNu nuLog) ^ 2 ≤
        Real.exp (2 * realNu nuLog) * (Real.exp (2 * realNu nuLog) - 1) by nlinarith)
      (le_of_lt (Real.exp_pos (-(4 * realNu nuLog))))
    have hA : Real.exp (-(4 * realNu nuLog)) * Real.exp (2 * realNu nuLog) =
        Real.exp (-(2 * realNu nuLog)) := by rw [← Real.exp_add]; congr 1; ring
    have hR4 : (Real.exp (-(2 * realNu nuLog))) ^ 2 = Real.exp (-(4 * realNu nuLog)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hR4]; nlinarith [mul_assoc (Real.exp (-(4 * realNu nuLog)))
      (Real.exp (2 * realNu nuLog)) (Real.exp (2 * realNu nuLog) - 1), hA, hInv]
  exact ⟨hPos, by rw [← Real.sqrt_sq (le_of_lt hPos)]; exact Real.sqrt_le_sqrt hSq1, by nlinarith⟩
def linearFullWxTrace (g phi gamma : ℝ) (xs : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (0, 0, 0, 0)
  | t + 1 => let p := linearFullWxTrace g phi gamma xs t
    (g * p.1 - phi * p.2.1 + gamma * xs t, phi * p.1 + g * p.2.1,
     g * p.2.2.1 - phi * p.2.2.2, phi * p.2.2.1 + g * p.2.2.2 + gamma * xs t)
def linearHalfWxTrace (g phi gamma : ℝ) (xs : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let p := linearHalfWxTrace g phi gamma xs t
    (g * p.1 - phi * p.2 + gamma * xs t, phi * p.1 + g * p.2)
theorem linear_cauchy_riemann_trace_equivalence (g phi gamma : ℝ) (xs : ℕ → ℝ) (t : ℕ) :
    let full := linearFullWxTrace g phi gamma xs t; let half := linearHalfWxTrace g phi gamma xs t
    full.1 = half.1 ∧ full.2.1 = half.2 ∧ full.2.2.1 = -half.2 ∧ full.2.2.2 = half.1 := by
  induction t with
  | zero => simp [linearFullWxTrace, linearHalfWxTrace]
  | succ t ih =>
    obtain ⟨h11, h21, h12, h22⟩ := ih
    simp only [linearFullWxTrace, linearHalfWxTrace, h11, h21, h12, h22]
    exact ⟨trivial, trivial, by ring, by ring⟩
theorem linear_cauchy_riemann_grad_equivalence (g phi gamma : ℝ) (xs : ℕ → ℝ) (t : ℕ)
    (dy1 dy2 : ℝ) :
    let full := linearFullWxTrace g phi gamma xs t; let half := linearHalfWxTrace g phi gamma xs t
    dy1 * full.1 + dy2 * full.2.1 = dy1 * half.1 + dy2 * half.2 ∧
      dy1 * full.2.2.1 + dy2 * full.2.2.2 = dy2 * half.1 - dy1 * half.2 := by
  obtain ⟨h11, h21, h12, h22⟩ := linear_cauchy_riemann_trace_equivalence g phi gamma xs t
  dsimp only; rw [h11, h21, h12, h22]; constructor <;> ring
def linearTrajScalar (g phi gamma : ℝ) (u1 u2 : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let p := linearTrajScalar g phi gamma u1 u2 t
    (g * p.1 - phi * p.2 + gamma * u1 t, phi * p.1 + g * p.2 + gamma * u2 t)
theorem linear_wx_rtrl_exact_hasDerivAt (g phi gamma : ℝ) (xs : ℕ → ℝ) (w1 w2 : ℝ) (t : ℕ) :
    let half := linearHalfWxTrace g phi gamma xs t
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w * xs s)
      (fun s => w2 * xs s) t).1) half.1 w1 ∧
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w * xs s)
      (fun s => w2 * xs s) t).2) half.2 w1 ∧
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w1 * xs s)
      (fun s => w * xs s) t).1) (-half.2) w2 ∧
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w1 * xs s)
      (fun s => w * xs s) t).2) half.1 w2 := by
  induction t with
  | zero =>
    simp only [linearTrajScalar, linearHalfWxTrace, neg_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ t ih =>
    obtain ⟨ih11, ih21, ih12, ih22⟩ := ih; simp only [linearTrajScalar, linearHalfWxTrace]
    exact ⟨hasDerivAt_eq (((ih11.const_mul g).sub (ih21.const_mul phi)).add
        (((hasDerivAt_id w1).mul_const (xs t)).const_mul gamma)) (by ring),
      hasDerivAt_eq (((ih11.const_mul phi).add (ih21.const_mul g)).add
        (hasDerivAt_const w1 _)) (by ring),
      hasDerivAt_eq (((ih12.const_mul g).sub (ih22.const_mul phi)).add
        (hasDerivAt_const w2 _)) (by ring),
      hasDerivAt_eq (((ih12.const_mul phi).add (ih22.const_mul g)).add
        (((hasDerivAt_id w2).mul_const (xs t)).const_mul gamma)) (by ring)⟩
noncomputable def nonLinearTraj (f : ℝ → ℝ) (thetaLog : ℝ) (u1 u2 : ℕ → ℝ) (nuLog : ℝ) :
    ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let p := nonLinearTraj f thetaLog u1 u2 nuLog t
    let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
    (f (g * p.1 - phi * p.2 + gam * u1 t), f (phi * p.1 + g * p.2 + gam * u2 t))
noncomputable def nonLinearEq33PrintedStep (f' : ℝ → ℝ) (thetaLog nuLog s1 s2 e1 e2 u1 u2 : ℝ) :
    ℝ × ℝ :=
  let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
  let dg := -(g * realNu nuLog); let dphi := -(phi * realNu nuLog)
  (f' (g * s1 - phi * s2 + gam * u1) * (dg * s1 - dphi * s2 + g * e1 - phi * e2),
   f' (phi * s1 + g * s2 + gam * u2) * (dphi * s1 + dg * s2 + phi * e1 + g * e2))
noncomputable def nonLinearEq33CorrectedStep (f' : ℝ → ℝ) (thetaLog nuLog s1 s2 e1 e2 u1 u2 : ℝ) :
    ℝ × ℝ :=
  let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
  let dg := -(g * realNu nuLog); let dphi := -(phi * realNu nuLog)
  let dgam := realDGammaDNuLog nuLog
  (f' (g * s1 - phi * s2 + gam * u1) * (dg * s1 - dphi * s2 + g * e1 - phi * e2 + dgam * u1),
   f' (phi * s1 + g * s2 + gam * u2) * (dphi * s1 + dg * s2 + phi * e1 + g * e2 + dgam * u2))
noncomputable def nonLinearNuTraceCorrected (f f' : ℝ → ℝ) (thetaLog : ℝ) (u1 u2 : ℕ → ℝ)
    (nuLog : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let h := nonLinearTraj f thetaLog u1 u2 nuLog t
    let e := nonLinearNuTraceCorrected f f' thetaLog u1 u2 nuLog t
    nonLinearEq33CorrectedStep f' thetaLog nuLog h.1 h.2 e.1 e.2 (u1 t) (u2 t)
theorem nonLinear_eq33_corrected_hasDerivAt (f f' : ℝ → ℝ)
    (hf : ∀ z, HasDerivAt f (f' z) z) (thetaLog nuLog : ℝ) (u1 u2 : ℕ → ℝ) (t : ℕ) :
    let e := nonLinearNuTraceCorrected f f' thetaLog u1 u2 nuLog t
    HasDerivAt (fun x => (nonLinearTraj f thetaLog u1 u2 x t).1) e.1 nuLog ∧
      HasDerivAt (fun x => (nonLinearTraj f thetaLog u1 u2 x t).2) e.2 nuLog := by
  induction t with
  | zero => simp only [nonLinearTraj, nonLinearNuTraceCorrected]
            exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [nonLinearTraj, nonLinearNuTraceCorrected, nonLinearEq33CorrectedStep]
    have hg := hasDerivAt_realG_nuLog nuLog thetaLog
    have hphi := hasDerivAt_realPhi_nuLog nuLog thetaLog; have hgam := hasDerivAt_realGamma nuLog
    have hP1 := ((hg.mul ih1).sub (hphi.mul ih2)).add (hgam.mul_const (u1 t))
    have hP2 := ((hphi.mul ih1).add (hg.mul ih2)).add (hgam.mul_const (u2 t))
    refine ⟨?_, ?_⟩
    · convert (hf _).comp nuLog hP1 using 1; · funext x; rfl
      · congr 1; ring
    · convert (hf _).comp nuLog hP2 using 1; · funext x; rfl
      · congr 1; ring
theorem nonLinear_eq33_printed_erratum_gap (f' : ℝ → ℝ)
    (thetaLog nuLog s1 s2 e1 e2 u1 u2 : ℝ) :
    let c := nonLinearEq33CorrectedStep f' thetaLog nuLog s1 s2 e1 e2 u1 u2
    let p := nonLinearEq33PrintedStep f' thetaLog nuLog s1 s2 e1 e2 u1 u2
    let z1 := realG nuLog thetaLog * s1 - realPhi nuLog thetaLog * s2 + realGamma nuLog * u1
    let z2 := realPhi nuLog thetaLog * s1 + realG nuLog thetaLog * s2 + realGamma nuLog * u2
    c.1 - p.1 = f' z1 * (realDGammaDNuLog nuLog * u1) ∧
      c.2 - p.2 = f' z2 * (realDGammaDNuLog nuLog * u2) ∧
      (f' z1 ≠ 0 → u1 ≠ 0 → c.1 ≠ p.1) ∧ (f' z2 ≠ 0 → u2 ≠ 0 → c.2 ≠ p.2) := by
  have hdNe := ne_of_gt (realDGammaDNuLog_pos_and_smooth_bound nuLog).1; dsimp only
  set c := nonLinearEq33CorrectedStep f' thetaLog nuLog s1 s2 e1 e2 u1 u2
  set p := nonLinearEq33PrintedStep f' thetaLog nuLog s1 s2 e1 e2 u1 u2
  have hd1 : c.1 - p.1 = f' (realG nuLog thetaLog * s1 - realPhi nuLog thetaLog * s2 +
      realGamma nuLog * u1) * (realDGammaDNuLog nuLog * u1) := by
    simp only [c, p, nonLinearEq33CorrectedStep, nonLinearEq33PrintedStep]; ring
  have hd2 : c.2 - p.2 = f' (realPhi nuLog thetaLog * s1 + realG nuLog thetaLog * s2 +
      realGamma nuLog * u2) * (realDGammaDNuLog nuLog * u2) := by
    simp only [c, p, nonLinearEq33CorrectedStep, nonLinearEq33PrintedStep]; ring
  exact ⟨hd1, hd2,
    fun hf' hu1 heq => mul_ne_zero hf' (mul_ne_zero hdNe hu1) (by linarith [hd1, heq]),
    fun hf' hu2 heq => mul_ne_zero hf' (mul_ne_zero hdNe hu2) (by linarith [hd2, heq])⟩
theorem linear_nu_rtrl_exact_hasDerivAt (thetaLog nuLog : ℝ) (u1 u2 : ℕ → ℝ) (t : ℕ) :
    let e := nonLinearNuTraceCorrected id (fun _ => 1) thetaLog u1 u2 nuLog t
    HasDerivAt (fun x => (nonLinearTraj id thetaLog u1 u2 x t).1) e.1 nuLog ∧
      HasDerivAt (fun x => (nonLinearTraj id thetaLog u1 u2 x t).2) e.2 nuLog :=
  nonLinear_eq33_corrected_hasDerivAt id (fun _ => 1) hasDerivAt_id thetaLog nuLog u1 u2 t
theorem rotation_l2_identity (g phi h1 h2 r : ℝ) (hnorm : g ^ 2 + phi ^ 2 = r ^ 2) :
    (g * h1 - phi * h2) ^ 2 + (phi * h1 + g * h2) ^ 2 = r ^ 2 * (h1 ^ 2 + h2 ^ 2) := by nlinarith
theorem realRelu_one_lipschitz_zero (z : ℝ) : |max 0 z| ≤ |z| := by
  rcases le_total 0 z with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
  · rw [max_eq_left h, abs_zero]; exact abs_nonneg z
theorem hasDerivAt_realTanh (z : ℝ) : HasDerivAt realTanh (1 - (realTanh z) ^ 2) z := by
  unfold realTanh
  have hE := Real.hasDerivAt_exp z
  have hNE := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
  have hNum := hasDerivAt_eq (hE.sub hNE) (show Real.exp z + Real.exp (-z) = _ by ring)
  have hDen := hasDerivAt_eq (hE.add hNE) (show Real.exp z - Real.exp (-z) = _ by ring)
  have hPos := add_pos (Real.exp_pos z) (Real.exp_pos (-z))
  exact hasDerivAt_eq (hNum.div hDen (ne_of_gt hPos))
    (by simp only [Pi.sub_apply, Function.comp_apply]; field_simp [ne_of_gt hPos])
theorem realTanh_one_lipschitz_zero (z : ℝ) : |realTanh z| ≤ |z| := by
  have hNonneg : ∀ x : ℝ, 0 ≤ x → realTanh x ≤ x := fun x hx => by
    have hmono : Monotone (fun t => t - realTanh t) := monotone_of_deriv_nonneg
      (fun t => ((hasDerivAt_id t).sub (hasDerivAt_realTanh t)).differentiableAt)
      (fun t => by
        have hd : HasDerivAt (fun s => s - realTanh s) _ t :=
          (hasDerivAt_id t).sub (hasDerivAt_realTanh t)
        rw [hd.deriv]; have hb := realTanh_bounds t; nlinarith [hb.1, hb.2])
    have h0 := hmono hx; have ht0 : realTanh 0 = 0 := by unfold realTanh; simp
    linarith
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (realTanh_nonneg_of_nonneg hz), abs_of_nonneg hz]; exact hNonneg z hz
  · have hpos : 0 ≤ -z := by linarith
    have h2 : realTanh z ≤ 0 := by linarith [realTanh_nonneg_of_nonneg hpos, realTanh_odd z]
    rw [abs_of_nonpos h2, abs_of_nonpos hz]; linarith [hNonneg (-z) hpos, realTanh_odd z]
theorem nonlinear_step_l2_contraction (f : ℝ → ℝ) (hfLip : ∀ z, |f z| ≤ |z|)
    (nuLog thetaLog h1 h2 u1 u2 : ℝ) :
    let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
    Real.sqrt ((f (g * h1 - phi * h2 + gam * u1)) ^ 2 +
      (f (phi * h1 + g * h2 + gam * u2)) ^ 2) ≤
      realR nuLog * Real.sqrt (h1 ^ 2 + h2 ^ 2) + gam * Real.sqrt (u1 ^ 2 + u2 ^ 2) := by
  set g := realG nuLog thetaLog; set phi := realPhi nuLog thetaLog; set gam := realGamma nuLog
  set a1 := g * h1 - phi * h2; set a2 := phi * h1 + g * h2; set b1 := gam * u1; set b2 := gam * u2
  have hSq : ∀ z, (f z) ^ 2 ≤ z ^ 2 := fun z => by
    rw [← sq_abs (f z), ← sq_abs z]; nlinarith [hfLip z, abs_nonneg (f z)]
  have hStep1 := Real.sqrt_le_sqrt (add_le_add (hSq (a1 + b1)) (hSq (a2 + b2)))
  have hAB : a1 * b1 + a2 * b2 ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]))
  have hTri : Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact Real.sqrt_le_sqrt (by
      nlinarith [Real.sq_sqrt (show 0 ≤ a1 ^ 2 + a2 ^ 2 by positivity),
        Real.sq_sqrt (show 0 ≤ b1 ^ 2 + b2 ^ 2 by positivity)])
  have hSqrtA : Real.sqrt (a1 ^ 2 + a2 ^ 2) = realR nuLog * Real.sqrt (h1 ^ 2 + h2 ^ 2) := by
    rw [rotation_l2_identity g phi h1 h2 (realR nuLog) (realG_sq_add_realPhi_sq nuLog thetaLog),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (realR_pos nuLog))]
  have hSqrtB : Real.sqrt (b1 ^ 2 + b2 ^ 2) = gam * Real.sqrt (u1 ^ 2 + u2 ^ 2) := by
    rw [show b1 ^ 2 + b2 ^ 2 = gam ^ 2 * (u1 ^ 2 + u2 ^ 2) by dsimp [b1, b2]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (realGamma_pos nuLog))]
  linarith
theorem rtu_trajectory_l2_bounded (f : ℝ → ℝ) (hfLip : ∀ z, |f z| ≤ |z|)
    (nuLog thetaLog M : ℝ) (hM : 0 ≤ M) (u1 u2 : ℕ → ℝ)
    (hu : ∀ t, Real.sqrt ((u1 t) ^ 2 + (u2 t) ^ 2) ≤ M) (t : ℕ) :
    let h := nonLinearTraj f thetaLog u1 u2 nuLog t
    Real.sqrt (h.1 ^ 2 + h.2 ^ 2) ≤ realGamma nuLog * M / (1 - realR nuLog) := by
  have hRpos := realR_pos nuLog; have h1mR : 0 < 1 - realR nuLog := by linarith [realR_lt_one nuLog]
  have hGam := realGamma_pos nuLog
  induction t with
  | zero => simp only [nonLinearTraj, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero]
            exact div_nonneg (mul_nonneg (le_of_lt hGam) hM) (le_of_lt h1mR)
  | succ t ih =>
    simp only [nonLinearTraj]; set p := nonLinearTraj f thetaLog u1 u2 nuLog t
    have hsum : realR nuLog * (realGamma nuLog * M / (1 - realR nuLog)) + realGamma nuLog * M =
        realGamma nuLog * M / (1 - realR nuLog) := by field_simp [ne_of_gt h1mR]; ring
    linarith [nonlinear_step_l2_contraction f hfLip nuLog thetaLog p.1 p.2 (u1 t) (u2 t),
      mul_le_mul_of_nonneg_left ih (le_of_lt hRpos),
      mul_le_mul_of_nonneg_left (hu t) (le_of_lt hGam)]
private theorem real_exp_neg_le (a : ℝ) (ha : 0 ≤ a) : Real.exp (-a) ≤ 1 / (1 + a) := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos a) (by linarith)]
  linarith [Real.add_one_le_exp a]
private theorem rat_le_real {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr h
private theorem real_le_rat {a b : ℚ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Rat.cast_le.mp h
private theorem rat_abs_le {a b : ℚ} (h : |a| ≤ b) : |(a : ℝ)| ≤ (b : ℝ) := by
  rw [← Rat.cast_abs]; exact Rat.cast_le.mpr h
private theorem real_abs_le_rat {a b : ℚ} (h : |(a : ℝ)| ≤ (b : ℝ)) : |a| ≤ b := by
  rw [← Rat.cast_abs] at h; exact Rat.cast_le.mp h
private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl
private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl
private theorem negate64_magnitude (x : Binary64) : x.negate.magnitude = x.magnitude := by
  unfold Binary64.negate Binary64.magnitude; simp only [UInt64.toNat_and, UInt64.toNat_xor]
  change ((x.bits.toNat ^^^ 2 ^ 63) &&& (2 ^ 63 - 1)) = (x.bits.toNat &&& (2 ^ 63 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]
private theorem negate64_finite (x : Binary64) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7ff0000000000000; rw [negate64_magnitude]; exact hx
private theorem numerical64_negate (x : Binary64) (hx : x.Finite) :
    numerical64 x.negate = -numerical64 x := by
  have hsb : unpackSign (spec := Format.binary64) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary64) x.bits.toBitVec ^^^ 1#1 := by
    have hlt := x.bits.toNat_lt; apply BitVec.eq_of_toNat_eq
    change ((x.bits.toNat ^^^ 2 ^ 63) >>> 63) % 2 = ((x.bits.toNat >>> 63) % 2) ^^^ 1
    simp only [Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 63)]
    rcases (by omega : x.bits.toNat / 2 ^ 63 = 0 ∨ x.bits.toNat / 2 ^ 63 = 1) with h | h <;>
      (rw [h]; rfl)
  rw [numerical64_units x.negate (negate64_finite x hx), numerical64_units x hx,
    show Conversion.magnitudeUnits64 x.negate = Conversion.magnitudeUnits64 x by
      simp [Conversion.magnitudeUnits64, negate64_magnitude], hsb]
  cases unpackSign (spec := Format.binary64) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    have hlt := s.isLt
    rcases (by omega : s.val = 0 ∨ s.val = 1) with h0 | h1
    · rw [show BitVec.ofFin s = 0#1 from BitVec.eq_of_toNat_eq h0,
        show (0#1 ^^^ 1#1 : BitVec 1) = 1#1 by decide, signOfBitVec0, signOfBitVec1]
      simp [signCoefficient]
    · rw [show BitVec.ofFin s = 1#1 from BitVec.eq_of_toNat_eq h1,
        show (1#1 ^^^ 1#1 : BitVec 1) = 0#1 by decide, signOfBitVec0, signOfBitVec1]
      simp [signCoefficient]
private theorem abs64_magnitude (x : Binary64) : (abs64 x).magnitude = x.magnitude := by
  unfold abs64 Binary64.magnitude
  rw [UInt64.and_assoc,
    show ((0x7fffffffffffffff : UInt64) &&& 0x7fffffffffffffff) = 0x7fffffffffffffff by decide]
private theorem abs64_finite (x : Binary64) (hx : x.Finite) : (abs64 x).Finite := by
  change (abs64 x).magnitude < 0x7ff0000000000000; rw [abs64_magnitude]; exact hx
private theorem numerical64_abs64 (x : Binary64) (hx : x.Finite) :
    numerical64 (abs64 x) = |numerical64 x| := by
  have hs0 : unpackSign (spec := Format.binary64) (abs64 x).bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change ((x.bits &&& 0x7fffffffffffffff).toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
      change x.bits.toNat &&& (2 ^ 63 - 1) < 2 ^ 63
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity))]
  rw [numerical64_units _ (abs64_finite x hx), numerical64_units x hx,
    show Conversion.magnitudeUnits64 (abs64 x) = Conversion.magnitudeUnits64 x by
      simp [Conversion.magnitudeUnits64, abs64_magnitude], hs0, signOfBitVec0]
  cases Sign.ofBitVec (unpackSign (spec := Format.binary64) x.bits.toBitVec) <;>
    simp [signCoefficient]
private theorem binary64_finite_not_nan (x : Binary64) (hx : x.Finite) : x.isNaN = false := by
  unfold Binary64.isNaN; change decide (0x7ff0000000000000 < x.magnitude) = false
  rw [decide_eq_false_iff_not]; change x.magnitude < 0x7ff0000000000000 at hx; omega
private theorem pos_not_zero64 (x : Binary64) (hx : x.Finite) (hpos : 0 < numerical64 x) :
    isZero64 x = false := by
  simp only [isZero64, beq_eq_false_iff_ne]; intro hz
  have hm0 : x.magnitude = 0 := congrArg UInt64.toNat hz; have hq := numerical64_units x hx
  rw [show Conversion.magnitudeUnits64 x = 0 by simp [Conversion.magnitudeUnits64, hm0]] at hq
  simp at hq; linarith
private theorem abs_tri {x y z a b : ℝ} (h1 : |x - y| ≤ a) (h2 : |y - z| ≤ b) :
    |x - z| ≤ a + b := by rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
private theorem sqrt_le_two {m : ℝ} (h : m ≤ 4) : Real.sqrt m ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
private theorem b64_add_err (a b : Binary64) (ha : a.Finite) (hb : b.Finite) (va vb ea eb : ℝ)
    (hea : |((numerical64 a : ℝ)) - va| ≤ ea) (heb : |((numerical64 b : ℝ)) - vb| ≤ eb)
    (hdom : |((numerical64 a : ℝ)) + ((numerical64 b : ℝ))| ≤ 65536) :
    (a.add b).Finite ∧ |((numerical64 (a.add b) : ℝ)) - (va + vb)| ≤ ea + eb + 1 / 137438953472 :=
      by
  have hp := binary64_add_finite_error a b ha hb
    (real_abs_le_rat (by simpa [Rat.cast_add] using hdom))
  have hr : |((numerical64 (a.add b) : ℝ)) - (((numerical64 a : ℝ)) + ((numerical64 b : ℝ)))| ≤
    1 / 137438953472 := by
    have := rat_abs_le hp.2; simpa [Rat.cast_sub, Rat.cast_add] using this
  refine ⟨hp.1, ?_⟩; rw [abs_le] at hea heb hr ⊢; constructor <;> linarith
private theorem b64_sub_err (a b : Binary64) (ha : a.Finite) (hb : b.Finite) (va vb ea eb : ℝ)
    (hea : |((numerical64 a : ℝ)) - va| ≤ ea) (heb : |((numerical64 b : ℝ)) - vb| ≤ eb)
    (hdom : |((numerical64 a : ℝ)) - ((numerical64 b : ℝ))| ≤ 65536) :
    (a.sub b).Finite ∧ |((numerical64 (a.sub b) : ℝ)) - (va - vb)| ≤ ea + eb + 1 / 137438953472 :=
      by
  have hp := binary64_sub_finite_error a b ha hb
    (real_abs_le_rat (by simpa [Rat.cast_sub] using hdom))
  have hr : |((numerical64 (a.sub b) : ℝ)) - (((numerical64 a : ℝ)) - ((numerical64 b : ℝ)))| ≤
    1 / 137438953472 := by
    have := rat_abs_le hp.2; simpa [Rat.cast_sub] using this
  refine ⟨hp.1, ?_⟩; rw [abs_le] at hea heb hr ⊢; constructor <;> linarith
private theorem b64_mul_err (a b : Binary64) (ha : a.Finite) (hb : b.Finite) (va vb ea eb : ℝ)
    (hea : |((numerical64 a : ℝ)) - va| ≤ ea) (heb : |((numerical64 b : ℝ)) - vb| ≤ eb)
    (hdom : |((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤ 65536) :
    (a.mul b).Finite ∧ |((numerical64 (a.mul b) : ℝ)) - va * vb| ≤
      |va| * eb + |vb| * ea + ea * eb + 1 / 137438953472 := by
  have hp := binary64_mul_finite_error a b ha hb
    (real_abs_le_rat (by simpa [Rat.cast_mul] using hdom))
  have hr : |((numerical64 (a.mul b) : ℝ)) - ((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤
    1 / 137438953472 := by
    have := rat_abs_le hp.2; simpa [Rat.cast_sub, Rat.cast_mul] using this
  have h1 : |((numerical64 a : ℝ)) * ((numerical64 b : ℝ)) - va * vb| ≤
    |va| * eb + |vb| * ea + ea * eb := by
    set da := ((numerical64 a : ℝ)) - va; set db := ((numerical64 b : ℝ)) - vb
    rw [show ((numerical64 a : ℝ)) * ((numerical64 b : ℝ)) - va * vb =
      va * db + vb * da + da * db by dsimp [da, db]; ring]
    have t1 := abs_add_le (va * db + vb * da) (da * db); have t2 := abs_add_le (va * db) (vb * da)
    rw [abs_mul] at t1; rw [abs_mul, abs_mul] at t2
    linarith [mul_le_mul_of_nonneg_left heb (abs_nonneg va),
      mul_le_mul_of_nonneg_left hea (abs_nonneg vb),
      mul_le_mul hea heb (abs_nonneg db) (le_trans (abs_nonneg da) hea)]
  exact ⟨hp.1, by linarith [abs_tri hr h1]⟩
private theorem b64_mul_self (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hdom : |((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤ 65536) :
    (a.mul b).Finite ∧
      |((numerical64 (a.mul b) : ℝ)) - ((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤
      1 / 137438953472 := by
  have h :=
    b64_mul_err a b ha hb ((numerical64 a : ℝ)) ((numerical64 b : ℝ)) 0 0 (by simp) (by simp) hdom
  exact ⟨h.1, by simpa using h.2⟩
private theorem cody_waite_sub_err (x cHi cLo : Binary64) (k : Int)
    (hxF : x.Finite) (hHiF : cHi.Finite) (hLoF : cLo.Finite) (hkAbs : k.natAbs < 2 ^ 53)
    (hB1 : |(k : ℝ) * ((numerical64 cHi : ℝ))| ≤
      65536) (hB2 : |((numerical64 x : ℝ)) - (k : ℝ) * ((numerical64 cHi : ℝ))| ≤ 65530)
    (hB3 : |(k : ℝ) * ((numerical64 cLo : ℝ))| ≤ 1) :
    let sc := Conversion.ofInt k
    ((x.sub (sc.mul cHi)).sub (sc.mul cLo)).Finite ∧
      |((numerical64 ((x.sub (sc.mul cHi)).sub (sc.mul cLo)) : ℝ)) -
        (((numerical64 x : ℝ)) - (k : ℝ) * (((numerical64 cHi : ℝ)) + ((numerical64 cLo : ℝ))))| ≤
          4 / 137438953472 := by
  set sc := Conversion.ofInt k; have hscF := ofInt_finite k hkAbs
  have hscV : ((numerical64 sc : ℝ)) = (k : ℝ) := by rw [numerical64_ofInt k hkAbs]; push_cast; rfl
  have hHiM := b64_mul_self sc cHi hscF hHiF (by rw [hscV]; exact hB1); rw [hscV] at hHiM
  have hMid :=
    b64_sub_err x (sc.mul cHi) hxF hHiM.1 ((numerical64 x : ℝ)) ((k : ℝ) *
    ((numerical64 cHi : ℝ))) 0
    (1 / 137438953472) (by simp) hHiM.2
    (by have := abs_le.mp hHiM.2; have := abs_le.mp hB2; rw [abs_le]; constructor <;> linarith)
  have hLoM := b64_mul_self sc cLo hscF hLoF (by rw [hscV]; linarith); rw [hscV] at hLoM
  have hRem := b64_sub_err (x.sub (sc.mul cHi)) (sc.mul cLo) hMid.1 hLoM.1
    (((numerical64 x : ℝ)) -
      (k : ℝ) * ((numerical64 cHi : ℝ))) ((k : ℝ) *
      ((numerical64 cLo : ℝ))) (2 / 137438953472) (1 / 137438953472)
    (le_trans hMid.2 (by norm_num)) hLoM.2
    (by have := abs_le.mp hMid.2; have := abs_le.mp hLoM.2; have := abs_le.mp hB2
        have := abs_le.mp hB3; rw [abs_le]; constructor <;> linarith)
  refine ⟨hRem.1, ?_⟩; have h1 := hRem.2
  rw [show ((numerical64 x : ℝ)) - (k : ℝ) * ((numerical64 cHi : ℝ)) -
    (k : ℝ) * ((numerical64 cLo : ℝ)) =
    ((numerical64 x : ℝ)) - (k : ℝ) * (((numerical64 cHi : ℝ)) +
      ((numerical64 cLo : ℝ))) by ring] at h1; linarith
private theorem b64q (x : Binary64) {q : ℚ} (s m : ℚ) (e : Int)
    (h1 : numerical64 x = s * m * (2 : ℚ) ^ e) (h2 : s * m * (2 : ℚ) ^ e = q) :
    numerical64 x = q := h1.trans h2
private theorem zero64_val : numerical64 zero64 = 0 := by decide
private theorem one64_val : numerical64 one64 = 1 :=
  b64q _ 1 4503599627370496 (-52) rfl (by norm_num)
private theorem half64_val : numerical64 half64 = 1 / 2 :=
  b64q _ 1 4503599627370496 (-53) rfl (by norm_num)
private theorem two64_val : numerical64 two64 = 2 :=
  b64q _ 1 4503599627370496 (-51) rfl (by norm_num)
private theorem twoOverPi_val :
    numerical64 twoOverPi = 5734161139222659 * (2 : ℚ) ^ (-53 : Int) :=
  b64q _ 1 5734161139222659 (-53) rfl (by ring)
private theorem piHalfHi_val :
    numerical64 piHalfHi = 7074237751754752 * (2 : ℚ) ^ (-52 : Int) :=
  b64q _ 1 7074237751754752 (-52) rfl (by ring)
private theorem piHalfLo_val :
    numerical64 piHalfLo = 4701928774853425 * (2 : ℚ) ^ (-86 : Int) :=
  b64q _ 1 4701928774853425 (-86) rfl (by ring)
private theorem piHalf_constants_error :
    |((numerical64 piHalfHi : ℝ)) + ((numerical64 piHalfLo : ℝ)) - Real.pi / 2| ≤
      (2 : ℝ) ^ (-66 : Int) ∧
    |((numerical64 twoOverPi : ℝ)) - 2 / Real.pi| ≤ (2 : ℝ) ^ (-53 : Int) := by
  have hpiLo := Real.pi_gt_d20; have hpiHi := Real.pi_lt_d20
  rw [piHalfHi_val, piHalfLo_val, twoOverPi_val]; push_cast
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
  have h1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by linarith) hpiHi
  have h2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) hpiLo
  rw [abs_le]; constructor <;> linarith
private theorem bits_in_range (y lo hi : Binary64) (hyF : y.Finite) (hloF : lo.Finite)
    (hhiF : hi.Finite) (hloPos : 0 < lo.key) (hlo : numerical64 lo ≤ numerical64 y)
    (hhi : numerical64 y ≤ numerical64 hi) :
    lo.key ≤ (y.bits.toNat : Int) ∧ (y.bits.toNat : Int) ≤ hi.key := by
  have hL := (numerical64_order lo y hloF hyF).mp hlo
  have hH := (numerical64_order y hi hyF hhiF).mp hhi
  have hw := binary64_positive_key_word y (by omega); rw [hw.2] at hL hH; exact ⟨hL, hH⟩
private theorem scale_unit_exact (y : Binary64) (exponent : Int)
    (lo : 0x3fe0000000000000 ≤ y.bits.toNat) (hi : y.bits.toNat ≤ 0x4008000000000000)
    (hk : -500 ≤ exponent) (hk' : exponent ≤ 500) :
    (y.mul (Portable.powerOfTwo exponent)).Finite ∧
      numerical64 (y.mul (Portable.powerOfTwo exponent)) = numerical64 y * (2 : ℚ) ^ exponent := by
  let ev : UInt64 := (y.bits >>> 52) &&& 0x7ff; let fv : UInt64 := y.bits &&& 0xfffffffffffff
  have hmag : y.magnitude = y.bits.toNat := by
    change y.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : y.bits.toNat = ev.toNat * 2 ^ 52 + fv.toNat := by
    have h := Conversion.fields64_decomposition y; rw [hmag] at h; exact h
  have hf : fv.toNat < 2 ^ 52 := Conversion.fraction64_bound y.bits
  have hev : 1022 ≤ ev.toNat ∧ ev.toNat ≤ 1024 := by omega
  have hyEq := model_positive_normal_word y (by omega)
    (by change 0 < ev.toNat; omega) (by change ev.toNat < 2047; omega)
  let m : Nat := 2 ^ 52 + fv.toNat; let e : Int := (ev.toNat : Int) - 1075
  have hmulEq : y.mul (Portable.powerOfTwo exponent) =
      ⟨(Float.Model.pack (.finite .positive m (e + exponent) (by omega))).toBits⟩ := by
    conv_lhs => rw [hyEq]
    exact binary64_scale_normal_model m e exponent (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hdecY : decoded64 y = .finite .positive m e (by omega) := by
    conv_lhs => rw [hyEq]
    exact model_unpack_pack_normal .positive m e (by omega) (by omega) (by omega) (by omega)
  have hdecM : decoded64 (y.mul (Portable.powerOfTwo exponent)) =
      .finite .positive m (e + exponent) (by omega) := by
    rw [hmulEq]
    exact model_unpack_pack_normal .positive m (e + exponent)
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨(model_decoded64_finite _).mp (by rw [hdecM]; rfl), ?_⟩
  unfold numerical64; rw [hdecM, hdecY]
  simp only [unpackedValue, signCoefficient, one_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
theorem expWide64_rel_error (wide : Binary64) (hfin : wide.Finite)
    (hlo : -104 ≤ numerical64 wide) (hhi : numerical64 wide ≤ 89) :
    (expWide64 wide).Finite ∧ 0 < numerical64 (expWide64 wide) ∧
      |((numerical64 (expWide64 wide) : ℝ)) - Real.exp ((numerical64 wide : ℝ))| ≤
        (1 / 1000000000 : ℝ) * Real.exp ((numerical64 wide : ℝ)) := by
  rw [expWide64_in_range wide (binary64_finite_not_nan wide hfin)
    (by rw [numerical64_less _ _ hfin (by decide),
          b64q expWideMax64 1 6157265115545600 (-43) rfl (by norm_num : _ = (700 : ℚ)),
          decide_eq_true_eq]; linarith)
    (by rw [numerical64_less _ _ (by decide) hfin,
          b64q expWideMin64 (-1) 6157265115545600 (-43) rfl (by norm_num : _ = (-700 : ℚ)),
          decide_eq_true_eq]; linarith)]
  have hred := expReduce_contract wide hfin hlo hhi
  set k : Int := (Portable.expReduce wide).1; set r : Binary64 := (Portable.expReduce wide).2
  have hrBdR : |((numerical64 r : ℝ))| ≤ 349 / 1000 := by
    have := rat_abs_le hred.2.2.2.1; norm_num at this; exact this
  have hrDef : r = (wide.sub ((Conversion.ofInt k).mul Portable.ln2Hi)).sub
      ((Conversion.ofInt k).mul Portable.ln2Lo) := by
    simp [r, k, Portable.expReduce, Portable.expReduceWord, Portable.expRemainder,
      Conversion.ofI32Word_eq]
  have hkR : |(k : ℝ)| ≤ 151 := by
    rw [abs_le]; exact ⟨by exact_mod_cast hred.1, by exact_mod_cast (by omega : k ≤ 151)⟩
  have hWideR : |((numerical64 wide : ℝ))| ≤ 104 := by
    have h1 := rat_le_real hlo; have h2 := rat_le_real hhi; norm_num at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hHiR : ((numerical64 Portable.ln2Hi : ℝ)) = 2977044471 / 4294967296 := by
    rw [ln2Hi_value]; push_cast; rfl
  have hLoR : ((numerical64 Portable.ln2Lo : ℝ)) = 7382048951581815 / 38685626227668133590597632 :=
    by
    rw [ln2Lo_value]; push_cast; rfl
  have hCW := cody_waite_sub_err wide Portable.ln2Hi Portable.ln2Lo k hfin (by decide) (by decide)
    (by omega)
    (by rw [hHiR, abs_mul]; norm_num; linarith [hkR])
    (by rw [hHiR]; have := abs_le.mp hWideR; have := abs_le.mp hkR
        rw [abs_le]; constructor <;> nlinarith)
    (by rw [hLoR, abs_mul]; norm_num; linarith [hkR])
  set r0 : ℝ := ((numerical64 wide : ℝ)) - (k : ℝ) * Real.log 2
  have hrErr : |((numerical64 r : ℝ)) - r0| ≤ 1 / 10000000000 := by
    rw [hrDef]; dsimp only at hCW
    have hLn : |(k : ℝ) * (((numerical64 Portable.ln2Hi : ℝ)) +
      ((numerical64 Portable.ln2Lo : ℝ))) - (k : ℝ) * Real.log 2| ≤
        1 / 1000000000000 := by
      rw [← mul_sub, abs_mul]
      exact le_trans (mul_le_mul hkR ln2_constants_error (abs_nonneg _) (by norm_num)) (by norm_num)
    have := abs_le.mp hCW.2; have := abs_le.mp hLn; rw [abs_le]; constructor <;> linarith
  have hSer := expSeries_error r hred.2.2.1 hrBdR
  have hSerC := expSeries_contract r hred.2.2.1 (le_trans hred.2.2.2.1 (by norm_num))
  have hWords := exp_polynomial_words (Portable.expSeries r) hSer.1 hSerC.2.1 hSerC.2.2.1
  have hScale := expScale_wide_exact (Portable.expSeries r) k hWords.1 hWords.2.1 hred.1 hred.2.1
  refine ⟨hScale.1, by rw [hScale.2]
                       exact mul_pos (by linarith [hSerC.2.1]) (zpow_pos (by norm_num) _), ?_⟩
  set δ : ℝ := ((numerical64 r : ℝ)) - r0
  have hDelta : |Real.exp δ - 1| ≤ 2 / 10000000000 := by
    have hbd := Real.exp_bound (le_trans hrErr (by norm_num : (1 / 10000000000 : ℝ) ≤ 1))
      (by decide : 0 < 1)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_one, mul_one, pow_one] at hbd
    norm_num at hbd; linarith
  have hR0Lo : (1 / 2 : ℝ) ≤ Real.exp r0 := by
    have hb : -(35 / 100 : ℝ) ≤ r0 := by rw [abs_le] at hrBdR hrErr; linarith
    linarith [Real.exp_le_exp.mpr hb, Real.add_one_le_exp (-(35 / 100 : ℝ))]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  rw [show ((numerical64 ((Portable.expSeries r).mul (Portable.powerOfTwo k)) : ℝ)) =
        ((numerical64 (Portable.expSeries r) : ℝ)) * (2 : ℝ) ^ k by rw [hScale.2]; push_cast; rfl,
    show Real.exp ((numerical64 wide : ℝ)) = Real.exp r0 * (2 : ℝ) ^ k by
        rw [← exp_zpow_log2 k, ← Real.exp_add]; congr 1; dsimp [r0]; ring,
    ← sub_mul, abs_mul, abs_of_pos h2k]
  have hE2 : |Real.exp ((numerical64 r : ℝ)) - Real.exp r0| ≤
    (2 / 10000000000 : ℝ) * Real.exp r0 := by
    rw [show Real.exp ((numerical64 r : ℝ)) - Real.exp r0 = Real.exp r0 * (Real.exp δ - 1) by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; dsimp [δ, r0]; ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos r0]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_tri hSer.2 hE2]) (le_of_lt h2k)
private theorem hex_coeff_ok {c : Binary64} {q C : ℝ} (s m : ℚ) (e : Int)
    (hv : numerical64 c = s * m * (2 : ℚ) ^ e) (hfin : c.Finite)
    (h1 : |(s : ℝ) * (m : ℝ) * (2 : ℝ) ^ e| ≤ C)
    (h2 : |(s : ℝ) * (m : ℝ) * (2 : ℝ) ^ e - q| ≤ (2 : ℝ) ^ (-53 : Int)) :
    c.Finite ∧ |((numerical64 c : ℝ))| ≤ C ∧ |((numerical64 c : ℝ)) - q| ≤ (2 : ℝ) ^ (-53 : Int) :=
      by
  have hvr : ((numerical64 c : ℝ)) = (s : ℝ) * (m : ℝ) * (2 : ℝ) ^ e := by
    rw [hv]; simp only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat]
  rw [hvr]; exact ⟨hfin, h1, h2⟩
private def expm1HexList : List Binary64 :=
  [⟨0x3e927e4fb7789f5c⟩, ⟨0x3ec71de3a556c734⟩, ⟨0x3efa01a01a01a01a⟩, ⟨0x3f2a01a01a01a01a⟩,
   ⟨0x3f56c16c16c16c17⟩, ⟨0x3f81111111111111⟩, ⟨0x3fa5555555555555⟩, ⟨0x3fc5555555555555⟩,
   ⟨0x3fe0000000000000⟩, ⟨0x3ff0000000000000⟩]
private noncomputable def expm1ExactR : List ℝ :=
  [1 / 3628800, 1 / 362880, 1 / 40320, 1 / 5040, 1 / 720, 1 / 120, 1 / 24, 1 / 6, 1 / 2, 1]
private theorem expm1_forall₂ :
    List.Forall₂ (fun (c : Binary64) (r : ℝ) =>
      c.Finite ∧ |((numerical64 c : ℝ))| ≤ 1 ∧ |((numerical64 c : ℝ)) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      expm1HexList expm1ExactR := by
  unfold expm1HexList expm1ExactR; repeat' apply List.Forall₂.cons
  · apply hex_coeff_ok 1 5205430426443612 (-74) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 6506788033054516 (-71) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 7320136537186330 (-68) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 7320136537186330 (-65) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 6405119470038039 (-62) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 4803839602528529 (-59) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 6004799503160661 (-57) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 6004799503160661 (-55) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 4503599627370496 (-53) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 4503599627370496 (-52) <;> first | rfl | decide | norm_num
  · exact List.Forall₂.nil
theorem expm1NegWide_error (x : Binary64) (hfin : x.Finite) (hnn : 0 ≤ numerical64 x) :
    (expm1NegWide x).Finite ∧ 0 ≤ numerical64 (expm1NegWide x) ∧
      numerical64 (expm1NegWide x) ≤ 1 + 1 / 100000000 ∧
      |((numerical64 (expm1NegWide x) : ℝ)) - (1 - Real.exp (-((numerical64 x : ℝ))))| ≤
        1 / 100000000 := by
  have hNotNeg : x.less zero64 = false := by
    rw [numerical64_less _ _ hfin (by decide), zero64_val, decide_eq_false_iff_not]; linarith
  unfold expm1NegWide
  simp only [binary64_finite_not_nan x hfin, hNotNeg, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hZero : isZero64 x = true
  · simp only [hZero, ↓reduceIte]
    have hx0 : numerical64 x = 0 := by
      have hm0 : x.magnitude = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hZero)
      have hq := numerical64_units x hfin
      rw [show Conversion.magnitudeUnits64 x = 0 by simp [Conversion.magnitudeUnits64, hm0]] at hq
      simpa using hq
    rw [zero64_val, hx0]; refine ⟨by decide, by norm_num, by norm_num, by simp⟩
  · simp only [Bool.eq_false_iff.mpr hZero, Bool.false_eq_true, ↓reduceIte]
    have hltQ := numerical64_less x quarter64 hfin (by decide)
    rw [b64q quarter64 1 4503599627370496 (-54) rfl (by norm_num : _ = (1 / 4 : ℚ))] at hltQ
    by_cases hSmall : numerical64 x < 1 / 4
    · simp only [show x.less quarter64 = true by rw [hltQ, decide_eq_true_eq]; exact hSmall,
        ↓reduceIte]
      have hNegF := negate64_finite x hfin; have hNegV := numerical64_negate x hfin
      have hxR0 : (0 : ℝ) ≤ ((numerical64 x : ℝ)) := by simpa using rat_le_real hnn
      have hxR1 : ((numerical64 x : ℝ)) ≤ 1 / 4 := by
        have := rat_le_real (le_of_lt hSmall); norm_num at this; exact this
      set u : ℝ := -((numerical64 x : ℝ)); have huEq : ((numerical64 x.negate : ℝ)) = u := by
        rw [hNegV]; push_cast; rfl
      have huBd : |u| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
      have hH := hornerFrom_error x.negate u expm1HexList expm1ExactR (1 / 4) (3 / 2) 1 0
        ((2 : ℝ) ^ (-53 : Int)) 0 1 hNegF (by norm_num) (by norm_num) (by positivity)
        (by rw [huEq]; exact huBd) huBd (by rw [huEq]; simp) (by omega) (by omega) (by omega)
        (by omega) (by norm_num) (by norm_num) (by norm_num) expm1_forall₂
      rw [← show Portable.expm1Series x.negate = Binary64.hornerFrom x.negate ⟨0⟩ expm1HexList
        from rfl] at hH
      have hEval : u * evalHorner u 0 expm1ExactR =
          (∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)) - 1 := by
        simp only [evalHorner, expm1ExactR, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        push_cast; norm_num; ring
      have hTruncNum : |Real.exp u - ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ)| ≤
          1 / 100000000000000 := by
        refine le_trans (Real.exp_bound (le_trans huBd (by norm_num)) (by decide : 0 < 11)) ?_
        have := pow_le_pow_left₀ (abs_nonneg u) huBd 11
        rw [show ((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ)) =
          12 / (39916800 * 11) by rw [show Nat.factorial 11 = 39916800 by decide]; norm_num]
        nlinarith
      have hMul := b64_mul_err x (Portable.expm1Series x.negate) hfin hH.1 ((numerical64 x : ℝ))
        (evalHorner u 0 expm1ExactR) 0 (1 / 1000000000000000) (by simp)
        (le_trans hH.2.2 (by norm_num)) (by rw [abs_mul, abs_of_nonneg hxR0]; nlinarith [hH.2.1])
      have hMain : |((numerical64 (x.mul (Portable.expm1Series x.negate)) : ℝ)) - (1 -
        Real.exp u)| ≤
          1 / 10000000000 := by
        have h1 := hMul.2
        rw [show ((numerical64 x : ℝ)) * evalHorner u 0 expm1ExactR =
          1 - ∑ m ∈ Finset.range 11, u ^ m / (m.factorial : ℝ) by
            rw [show ((numerical64 x : ℝ)) = -u by dsimp [u]; ring, neg_mul, hEval]; ring,
          abs_of_nonneg hxR0] at h1
        have := abs_le.mp h1; have := abs_le.mp hTruncNum; rw [abs_le]; constructor <;> linarith
      have hSerPos : (0 : ℝ) ≤ ((numerical64 (Portable.expm1Series x.negate) : ℝ)) := by
        have hE : (4 / 5 : ℝ) ≤ evalHorner u 0 expm1ExactR := by
          simp only [evalHorner, expm1ExactR, List.foldl_cons, List.foldl_nil]
          have h2 : u ^ 2 ≤ 1 / 16 := by nlinarith
          have h4 : u ^ 4 ≤ 1 / 256 := by nlinarith [sq_nonneg u]
          have h6 : u ^ 6 ≤ 1 / 4096 := by nlinarith [sq_nonneg (u ^ 2)]
          nlinarith [sq_nonneg u, sq_nonneg (u ^ 2), sq_nonneg (u ^ 3), sq_nonneg (u ^ 4)]
        have := abs_le.mp (le_trans hH.2.2 (by norm_num : _ ≤ (1 / 10 : ℝ))); linarith
      have hNn : 0 ≤ numerical64 (x.mul (Portable.expm1Series x.negate)) := by
        have hR := binary64_mul_roundNearestEven x (Portable.expm1Series x.negate) hfin hH.1 hMul.1
        have h0 := roundNearestEven_mono Format.binary64 (mul_nonneg hxR0 hSerPos)
        rw [roundNearestEven_zero] at h0; exact real_le_rat (by rw [Rat.cast_zero, hR]; exact h0)
      exact ⟨hMul.1, hNn,
        real_le_rat (by have := abs_le.mp hMain; push_cast; linarith [Real.exp_pos u]),
        le_trans hMain (by norm_num)⟩
    · simp only [show x.less quarter64 = false by
        rw [hltQ, decide_eq_false_iff_not]; exact hSmall, Bool.false_eq_true, ↓reduceIte]
      have hlt40 := numerical64_less x forty64 hfin (by decide)
      rw [b64q forty64 1 5629499534213120 (-47) rfl (by norm_num : _ = (40 : ℚ))] at hlt40
      by_cases hMid40 : numerical64 x < 40
      · simp only [show x.less forty64 = true by rw [hlt40, decide_eq_true_eq]; exact hMid40,
          ↓reduceIte]
        have hNegV := numerical64_negate x hfin
        have hExp := expWide64_rel_error x.negate (negate64_finite x hfin)
          (by rw [hNegV]; linarith) (by rw [hNegV]; linarith)
        have hExpLe : Real.exp (-((numerical64 x : ℝ))) ≤ 4 / 5 := by
          have : (1 / 4 : ℝ) ≤ ((numerical64 x : ℝ)) := by
            have := rat_le_real (not_lt.mp hSmall); norm_num at this; exact this
          linarith [Real.exp_le_exp.mpr (by linarith : -((numerical64 x : ℝ)) ≤ -(1 / 4 : ℝ)),
            real_exp_neg_le (1 / 4) (by norm_num)]
        have hExpE : |((numerical64 (expWide64 x.negate) : ℝ)) -
          Real.exp (-((numerical64 x : ℝ)))| ≤ 1 / 1000000000 := by
          have hE := hExp.2.2; rw [hNegV] at hE; push_cast at hE
          exact le_trans hE (by nlinarith [Real.exp_pos (-((numerical64 x : ℝ)))])
        have hSub := b64_sub_err one64 (expWide64 x.negate) (by decide) hExp.1 1
          (Real.exp (-((numerical64 x : ℝ)))) 0 (1 / 1000000000) (by rw [one64_val]; simp) hExpE
          (by rw [one64_val]; push_cast; have := abs_le.mp hExpE
              rw [abs_le]; constructor <;> linarith [Real.exp_pos (-((numerical64 x : ℝ)))])
        have := abs_le.mp hSub.2
        exact ⟨hSub.1, real_le_rat (by rw [Rat.cast_zero]; linarith),
          real_le_rat (by push_cast; linarith [Real.exp_pos (-((numerical64 x : ℝ)))]),
          le_trans hSub.2 (by norm_num)⟩
      · simp only [show x.less forty64 = false by
          rw [hlt40, decide_eq_false_iff_not]; exact hMid40, Bool.false_eq_true, ↓reduceIte]
        rw [one64_val]; refine ⟨by decide, by norm_num, by norm_num, ?_⟩; push_cast
        rw [show (1 : ℝ) - (1 - Real.exp (-((numerical64 x : ℝ)))) =
          Real.exp (-((numerical64 x : ℝ))) by ring,
          abs_of_pos (Real.exp_pos _)]
        have : (40 : ℝ) ≤ ((numerical64 x : ℝ)) := by
          have := rat_le_real (not_lt.mp hMid40); norm_num at this; exact this
        have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
          (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]) 40
        rw [← Real.exp_nat_mul, show ((40 : Nat) : ℝ) * 1 = 40 by norm_num] at hp
        have hinv : (Real.exp 40)⁻¹ ≤ 1 / 100000000 := by
          rw [one_div]
          exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (le_trans (by norm_num) hp)
        linarith [Real.exp_le_exp.mpr (by linarith : -((numerical64 x : ℝ)) ≤ -40), Real.exp_neg 40]
private theorem sqrtStep_contract' (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite) (hmEq : ((numerical64 mantissa : ℝ)) = m)
    (hsEq : s = Real.sqrt m) (hmLo : 1 ≤ m) (hmHi : m ≤ 4) (hεHi : ε ≤ 1 / 2)
    (hgErr : |((numerical64 guess : ℝ)) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |((numerical64 (Portable.sqrtStep mantissa guess) : ℝ)) - s| ≤
        ε ^ 2 + (2 : ℝ) ^ (-35 : Int) := by
  unfold Portable.sqrtStep
  have hsLo : 1 ≤ s := by rw [hsEq, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 := hsEq ▸ sqrt_le_two hmHi; have hgB := abs_le.mp hgErr
  have hgNeQ : numerical64 guess ≠ 0 := fun hz => by
    have : ((numerical64 guess : ℝ)) = 0 := by rw [hz]; simp
    linarith
  have hDiv := binary64_div_finite_error mantissa guess hmFin hgFin hgNeQ (real_abs_le_rat (by
    rw [Rat.cast_div, hmEq, abs_div, abs_of_pos (by linarith), abs_of_pos (by linarith),
      div_le_iff₀ (by linarith)]; norm_num; linarith))
  have hDivR : |((numerical64 (mantissa.div guess) : ℝ)) - m / ((numerical64 guess : ℝ))| ≤
    1 / 34359738368 := by
    have := rat_abs_le hDiv.2; simpa [Rat.cast_sub, Rat.cast_div, hmEq] using this
  have hmq : 0 ≤ m / ((numerical64 guess : ℝ)) ∧ m / ((numerical64 guess : ℝ)) ≤ 8 :=
    ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have hAdd :=
    b64_add_err guess (mantissa.div guess) hgFin hDiv.1 ((numerical64 guess : ℝ)) (m /
    ((numerical64 guess : ℝ)))
    0 (1 / 34359738368) (by simp) hDivR
    (by have := abs_le.mp hDivR; rw [abs_le]; constructor <;> linarith)
  have hHalfR : ((numerical64 (⟨0x3fe0000000000000⟩ : Binary64) : ℝ)) = 1 / 2 := by
    change ((numerical64 half64 : ℝ)) = 1 / 2; rw [half64_val]; push_cast; rfl
  have hMul := b64_mul_err (guess.add (mantissa.div guess)) ⟨0x3fe0000000000000⟩ hAdd.1 (by decide)
    (((numerical64 guess : ℝ)) + m / ((numerical64 guess : ℝ))) (1 / 2) (1 / 34359738368 +
      1 / 137438953472) 0
    (le_trans hAdd.2 (by norm_num)) (by rw [hHalfR]; simp)
    (by rw [hHalfR]; have := abs_le.mp hAdd.2; rw [abs_le]; constructor <;> linarith)
  have hQuad : |(((numerical64 guess : ℝ)) + m / ((numerical64 guess : ℝ))) * (1 / 2) - s| ≤
    ε ^ 2 := by
    rw [show (((numerical64 guess : ℝ)) + m / ((numerical64 guess : ℝ))) * (1 / 2) - s =
        (((numerical64 guess : ℝ)) - s) ^ 2 / (2 * ((numerical64 guess : ℝ))) by
      rw [show m = s ^ 2 by rw [hsEq, Real.sq_sqrt (by linarith)]]
      field_simp [show ((numerical64 guess : ℝ)) ≠ 0 by linarith]; ring,
      abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (by linarith : (0 : ℝ) < 2 * _),
      div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ε]
  refine ⟨hMul.1, ?_⟩
  have h1 := hMul.2; simp only [mul_zero, add_zero, zero_add] at h1
  linarith [abs_tri (le_trans h1 (by norm_num : _ ≤ (2 : ℝ) ^ (-35 : Int))) hQuad]
private theorem heron6_error (mantissa : Binary64) (m : ℝ) (hmFin : mantissa.Finite)
    (hmEq : ((numerical64 mantissa : ℝ)) = m) (hmLo : 1 ≤ m) (hmHi : m ≤ 4) :
    let y0 : Binary64 := ⟨0x3ff8000000000000⟩
    let y6 := Portable.sqrtStep mantissa (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa
      (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa y0)))))
    y6.Finite ∧ |((numerical64 y6 : ℝ)) - Real.sqrt m| ≤ (2 : ℝ) ^ (-33 : Int) := by
  have hy0V : numerical64 ⟨0x3ff8000000000000⟩ = 3 / 2 :=
    b64q _ 1 6755399441055744 (-52) rfl (by norm_num)
  have hsLo : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : Real.sqrt m ≤ 2 := sqrt_le_two hmHi
  have step := fun {g : Binary64} {ε : ℝ} (hg : g.Finite) (hε : ε ≤ 1 / 2)
    (h : |((numerical64 g : ℝ)) - Real.sqrt m| ≤ ε) =>
    sqrtStep_contract' mantissa g m (Real.sqrt m) ε hmFin hg hmEq rfl hmLo hmHi hε h
  have h1 := step (by decide) (by norm_num)
    (show |((numerical64 (⟨0x3ff8000000000000⟩ : Binary64) : ℝ)) - Real.sqrt m| ≤ 1 / 2 by
      rw [hy0V]; push_cast; rw [abs_le]; constructor <;> linarith)
  have h2 := step h1.1 (by norm_num : (26 / 100 : ℝ) ≤ 1 / 2) (le_trans h1.2 (by norm_num))
  have h3 := step h2.1 (by norm_num : (7 / 100 : ℝ) ≤ 1 / 2) (le_trans h2.2 (by norm_num))
  have h4 := step h3.1 (by norm_num : (5 / 1000 : ℝ) ≤ 1 / 2) (le_trans h3.2 (by norm_num))
  have h5 := step h4.1 (by norm_num : (3 / 100000 : ℝ) ≤ 1 / 2) (le_trans h4.2 (by norm_num))
  have h6 := step h5.1 (by norm_num : (1 / 1000000000 : ℝ) ≤ 1 / 2) (le_trans h5.2 (by norm_num))
  exact ⟨h6.1, le_trans h6.2 (by norm_num)⟩
theorem sqrtWide_normal_error (x : Binary64) (hfin : x.Finite)
    (hlo : (2 : ℝ) ^ (-200 : Int) ≤ ((numerical64 x : ℝ))) (hhi : ((numerical64 x : ℝ)) ≤
      (2 : ℝ) ^ (200 : Int)) :
    (sqrtWide x).Finite ∧ 0 < numerical64 (sqrtWide x) ∧
      |((numerical64 (sqrtWide x) : ℝ)) - Real.sqrt ((numerical64 x : ℝ))| ≤
        (2 : ℝ) ^ (-33 : Int) * Real.sqrt ((numerical64 x : ℝ)) := by
  have hxPosQ : 0 < numerical64 x :=
    (Rat.cast_pos (K := ℝ)).mp (lt_of_lt_of_le (zpow_pos (by norm_num) _) hlo)
  have hloV : numerical64 ⟨0x3370000000000000⟩ = (2 : ℚ) ^ (-200 : Int) :=
    b64q _ 1 4503599627370496 (-252) rfl (by norm_num)
  have hhiV : numerical64 ⟨0x4c70000000000000⟩ = (2 : ℚ) ^ (200 : Int) :=
    b64q _ 1 4503599627370496 148 rfl (by norm_num)
  have hxBits := bits_in_range x ⟨0x3370000000000000⟩ ⟨0x4c70000000000000⟩ hfin (by decide)
    (by decide) (by decide)
    (real_le_rat (by rw [hloV, Rat.cast_zpow, Rat.cast_ofNat]; exact hlo))
    (real_le_rat (by rw [hhiV, Rat.cast_zpow, Rat.cast_ofNat]; exact hhi))
  have hxBnd : 0x3370000000000000 ≤ x.bits.toNat ∧ x.bits.toNat ≤ 0x4c70000000000000 := by
    change (0x3370000000000000 : Int) ≤ _ ∧ _ ≤ (0x4c70000000000000 : Int) at hxBits; omega
  set expBiased : UInt64 := (x.bits >>> 52) &&& 0x7ff
  set frac64 : Nat := (x.bits &&& (0xfffffffffffff : UInt64)).toNat
  have hfracLt : frac64 < 2 ^ 52 := Conversion.fraction64_bound x.bits
  have hmag : x.magnitude = x.bits.toNat := by
    change x.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hdecomp : x.bits.toNat = expBiased.toNat * 2 ^ 52 + frac64 := by
    have h := Conversion.fields64_decomposition x; rw [hmag] at h; exact h
  have heBnd : 823 ≤ expBiased.toNat ∧ expBiased.toNat ≤ 1223 := by omega
  have hSqrtEq : sqrtWide x = sqrtWideNormal x.bits := by
    unfold sqrtWide
    have hNotNeg : x.less zero64 = false := by
      rw [numerical64_less _ _ hfin (by decide), zero64_val, decide_eq_false_iff_not]; linarith
    have hNotInf : ((x.bits &&& 0x7fffffffffffffff) == 0x7ff0000000000000) = false := by
      simp only [beq_eq_false_iff_ne]; intro hInf
      have : x.magnitude = 0x7ff0000000000000 := congrArg UInt64.toNat hInf; omega
    have hNotSub : (expBiased == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h0
      have : expBiased.toNat = 0 := congrArg UInt64.toNat h0; omega
    simp only [binary64_finite_not_nan x hfin, hNotNeg, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, pos_not_zero64 x hfin hxPosQ, hNotInf]
    change (if expBiased == 0 then _ else sqrtWideNormal x.bits) = _; rw [hNotSub]; rfl
  rw [hSqrtEq]; unfold sqrtWideNormal
  set oddExp : Bool := (expBiased &&& 1) == 0
  set mantissaExp : UInt64 := if oddExp then 1024 else 1023
  set mantissa : Binary64 := ⟨(x.bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
  set qExp : Int := ((expBiased.toNat + 1023) / 2 : Nat) - 1023
  have hoddIff : oddExp = true ↔ expBiased.toNat % 2 = 0 := by
    dsimp [oddExp]; simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    change (expBiased.toNat &&& 1) = 0 ↔ expBiased.toNat % 2 = 0; rw [Nat.and_one_is_mod]
  have hmExpVal : mantissaExp.toNat = if oddExp then 1024 else 1023 := by
    dsimp [mantissaExp]; cases oddExp <;> rfl
  have hmExpB : 1023 ≤ mantissaExp.toNat ∧ mantissaExp.toNat ≤ 1024 := by
    rw [hmExpVal]; cases oddExp <;> decide
  have hmBits : mantissa.bits.toNat = mantissaExp.toNat * 2 ^ 52 + frac64 := by
    have hw := Conversion.wideFields_exact mantissaExp
      (x.bits &&& 0xfffffffffffff) (by omega) hfracLt
    rw [UInt64.or_comm] at hw; exact hw
  have hmFin : mantissa.Finite := by
    change mantissa.bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by rw [hmBits]; omega)
  have hNumOf : ∀ (z : Binary64) (ev : Nat), z.Finite → 1 ≤ ev → ev < 2047 →
      z.bits.toNat = ev * 2 ^ 52 + frac64 →
      ((numerical64 z : ℝ)) = ((2 ^ 52 + frac64 : Nat) : ℝ) * (2 : ℝ) ^ ((ev : Int) - 1075) := by
    intro z ev hzF he1 he2 hzb
    have hzs : unpackSign (spec := Format.binary64) z.bits.toBitVec = 0#1 := by
      apply BitVec.eq_of_toNat_eq; change (z.bits.toNat >>> 63) % 2 = 0
      rw [Nat.shiftRight_eq_div_pow, hzb]; omega
    have hzm : z.magnitude = ev * 2 ^ 52 + frac64 := by
      change z.bits.toNat &&& (2 ^ 63 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hzb, Nat.mod_eq_of_lt (by omega)]
    have hq := numerical64_fieldUnits z hzF
    rw [hzs, signOfBitVec0, hzm, fieldUnits_fields 52 ev frac64 hfracLt,
      ite_eq_right (by omega : ¬ ev = 0)] at hq
    simp only [signCoefficient, one_mul] at hq
    rw [hq, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast (2 : ℝ) (ev - 1),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  have hmNumR := hNumOf mantissa mantissaExp.toNat hmFin (by omega) (by omega) hmBits
  have hxNumR := hNumOf x expBiased.toNat hfin (by omega) (by omega) hdecomp
  have hmLo : (1 : ℝ) ≤ ((numerical64 mantissa : ℝ)) := by
    rw [hmNumR, show (1 : ℝ) = (2 : ℝ) ^ (52 : Nat) * (2 : ℝ) ^ (-52 : Int) by norm_num]
    exact mul_le_mul (by exact_mod_cast Nat.le_add_right (2 ^ 52) frac64)
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have hmHi : ((numerical64 mantissa : ℝ)) ≤ 4 := by
    rw [hmNumR, show (4 : ℝ) = (2 : ℝ) ^ (53 : Nat) * (2 : ℝ) ^ (-51 : Int) by norm_num]
    exact mul_le_mul (by exact_mod_cast (by omega : 2 ^ 52 + frac64 ≤ 2 ^ 53))
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have hxFactor : ((numerical64 x : ℝ)) = ((numerical64 mantissa : ℝ)) * ((2 : ℝ) ^ qExp) ^ 2 := by
    rw [hxNumR, hmNumR, mul_assoc, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; rw [hmExpVal]; cases ho : oddExp
    · have : expBiased.toNat % 2 ≠ 0 := fun he => by have := hoddIff.mpr he; simp [ho] at this
      simp; omega
    · have := hoddIff.mp ho; simp; omega
  have hHeron := heron6_error mantissa ((numerical64 mantissa : ℝ)) hmFin rfl hmLo hmHi
  set y6 : Binary64 := Portable.sqrtStep mantissa (Portable.sqrtStep mantissa
    (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa
      (Portable.sqrtStep mantissa ⟨0x3ff8000000000000⟩)))))
  have hScaleEq : (⟨((expBiased + 1023) >>> 1) <<< 52⟩ : Binary64) = Portable.powerOfTwo qExp := by
    apply congrArg Binary64.mk; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (((expBiased + 1023) >>> 1) <<< 52).toNat = (Portable.powerOfTwo qExp).bits.toNat
    rw [powerOfTwo_word qExp (by omega) (by omega), UInt64.toNat_shiftLeft,
      show (52 : UInt64).toNat % 64 = 52 by decide, Nat.shiftLeft_eq]
    have h1 : ((expBiased + 1023) >>> 1).toNat = (expBiased.toNat + 1023) / 2 := by
      change ((expBiased.toNat + 1023) % 2 ^ 64) >>> 1 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    rw [h1, show (qExp + 1023).toNat = (expBiased.toNat + 1023) / 2 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hsLo : 1 ≤ Real.sqrt ((numerical64 mantissa : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : Real.sqrt ((numerical64 mantissa : ℝ)) ≤ 2 := sqrt_le_two hmHi; dsimp only at hHeron
  have hHeronN : |((numerical64 y6 : ℝ)) - Real.sqrt ((numerical64 mantissa : ℝ))| ≤ 1 / 1000 :=
    le_trans hHeron.2 (by norm_num)
  have hyB := bits_in_range y6 ⟨0x3fe0000000000000⟩ ⟨0x4008000000000000⟩ hHeron.1 (by decide)
    (by decide) (by decide)
    (real_le_rat (by change ((numerical64 half64 : ℝ)) ≤ _; rw [half64_val]; push_cast
                     have := abs_le.mp hHeronN; linarith))
    (real_le_rat (by rw [b64q ⟨0x4008000000000000⟩ 1 6755399441055744 (-51) rfl
      (by norm_num : _ = (3 : ℚ))]; push_cast; have := abs_le.mp hHeronN; linarith))
  have hyBn : 0x3fe0000000000000 ≤ y6.bits.toNat ∧ y6.bits.toNat ≤ 0x4008000000000000 := by
    change (0x3fe0000000000000 : Int) ≤ _ ∧ _ ≤ (0x4008000000000000 : Int) at hyB; omega
  dsimp only; rw [hScaleEq]
  have hSc := scale_unit_exact y6 qExp hyBn.1 hyBn.2 (by omega) (by omega)
  refine ⟨hSc.1, by rw [hSc.2]; exact mul_pos ((Rat.cast_pos (K := ℝ)).mp (by
    have := abs_le.mp hHeronN; linarith)) (zpow_pos (by norm_num) _), ?_⟩
  have h2p : (0 : ℝ) < (2 : ℝ) ^ qExp := zpow_pos (by norm_num) qExp
  rw [show ((numerical64 (y6.mul (Portable.powerOfTwo qExp)) : ℝ)) =
    ((numerical64 y6 : ℝ)) * (2 : ℝ) ^ qExp by
      rw [hSc.2]; push_cast; rfl,
    show Real.sqrt ((numerical64 x : ℝ)) =
      Real.sqrt ((numerical64 mantissa : ℝ)) * (2 : ℝ) ^ qExp by
      rw [hxFactor, Real.sqrt_mul (by linarith), Real.sqrt_sq (le_of_lt h2p)],
    ← sub_mul, abs_mul, abs_of_pos h2p, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans hHeron.2 (by
    have h1 := mul_le_mul_of_nonneg_left hsLo (show (0 : ℝ) ≤ (2 : ℝ) ^ (-33 : Int) by positivity)
    linarith)) (le_of_lt h2p)
private noncomputable def cosExactR : List ℝ :=
  [1 / 20922789888000, -(1 / 87178291200), 1 / 479001600, -(1 / 3628800),
   1 / 40320, -(1 / 720), 1 / 24, -(1 / 2)]
private noncomputable def sinExactR : List ℝ :=
  [-(1 / 1307674368000), 1 / 6227020800, -(1 / 39916800), 1 / 362880,
   -(1 / 5040), 1 / 120, -(1 / 6)]
private theorem cos_forall₂ :
    List.Forall₂ (fun (c : Binary64) (r : ℝ) =>
      c.Finite ∧ |((numerical64 c : ℝ))| ≤ (1 / 2 : ℝ) ∧
        |((numerical64 c : ℝ)) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      cosPolyCoeffs cosExactR := by
  unfold cosPolyCoeffs cosExactR; repeat' apply List.Forall₂.cons
  · apply hex_coeff_ok 1 7573384136472607 (-97) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok (-1) 7100047627943069 (-89) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 5047690110490776 (-81) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok (-1) 5205430426443612 (-74) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 7320136537186330 (-68) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok (-1) 6405119470038039 (-62) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 6004799503160661 (-57) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok (-1) 4503599627370496 (-53) <;> first | rfl | decide | norm_num
  · exact List.Forall₂.nil
private theorem sin_forall₂ :
    List.Forall₂ (fun (c : Binary64) (r : ℝ) =>
      c.Finite ∧ |((numerical64 c : ℝ))| ≤ (1 / 2 : ℝ) ∧
        |((numerical64 c : ℝ)) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      sinPolyCoeffs sinExactR := by
  unfold sinPolyCoeffs sinExactR; repeat' apply List.Forall₂.cons
  · apply hex_coeff_ok (-1) 7573384136472607 (-93) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 6212541674450185 (-85) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok (-1) 7571535165736164 (-78) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 6506788033054516 (-71) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok (-1) 7320136537186330 (-65) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok 1 4803839602528529 (-59) <;> first | rfl | decide | norm_num
  · apply hex_coeff_ok (-1) 6004799503160661 (-55) <;> first | rfl | decide | norm_num
  · exact List.Forall₂.nil
private theorem trig_taylor_bounds (r : ℝ) (hr : |r| ≤ 79 / 100) :
    |(1 + r ^ 2 * evalHorner (r ^ 2) 0 cosExactR) - Real.cos r| ≤ 1 / 100000000000000 ∧
    |(r + r * (r ^ 2 * evalHorner (r ^ 2) 0 sinExactR)) - Real.sin r| ≤ 1 / 100000000000000 := by
  have hCe := Complex.exp_bound (x := (r : ℂ) * Complex.I)
    (by simp [Complex.norm_real, Complex.norm_I]; linarith) (by decide : 0 < 17)
  have hEuler : Complex.exp ((r : ℂ) * Complex.I) =
      (Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  set S : ℂ := ∑ m ∈ Finset.range 17, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  have hSre : S.re = 1 + r ^ 2 * evalHorner (r ^ 2) 0 cosExactR := by
    dsimp [S]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      evalHorner, cosExactR, List.foldl_cons, List.foldl_nil, Complex.add_re, pow_succ, pow_zero]
    simp [Complex.mul_re, Complex.div_ofNat_re]; norm_num; ring
  have hSim : S.im = r + r * (r ^ 2 * evalHorner (r ^ 2) 0 sinExactR) := by
    dsimp [S]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      evalHorner, sinExactR, List.foldl_cons, List.foldl_nil, Complex.add_im, pow_succ, pow_zero]
    simp [Complex.mul_im, Complex.div_ofNat_im]; norm_num; ring
  have hNormBd : ‖Complex.exp ((r : ℂ) * Complex.I) - S‖ ≤ 1 / 100000000000000 := by
    refine le_trans hCe ?_
    rw [show ‖(r : ℂ) * Complex.I‖ = |r| by simp [Complex.norm_real, Complex.norm_I]]
    have := pow_le_pow_left₀ (abs_nonneg r) hr 17
    rw [show ((Nat.succ 17 : ℕ) : ℝ) * (((Nat.factorial 17 : ℕ) : ℝ) * ((17 : ℕ) : ℝ))⁻¹ =
        18 / (355687428096000 * 17) by
      rw [show Nat.factorial 17 = 355687428096000 by decide]; norm_num]
    nlinarith
  refine ⟨by
    rw [← hSre, abs_sub_comm, show Real.cos r - S.re = (Complex.exp ((r : ℂ) * Complex.I) - S).re by
      simp only [hEuler, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring]
    exact le_trans (Complex.abs_re_le_norm _) hNormBd, by
    rw [← hSim, abs_sub_comm, show Real.sin r - S.im = (Complex.exp ((r : ℂ) * Complex.I) - S).im by
      simp only [hEuler, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring]
    exact le_trans (Complex.abs_im_le_norm _) hNormBd⟩
private theorem trigReduced_error (r : Binary64) (hrFin : r.Finite) (hrBd : |((numerical64 r : ℝ))|
  ≤ 79 / 100) :
    (cosReduced r).Finite ∧ (sinReduced r).Finite ∧
      |((numerical64 (cosReduced r) : ℝ)) - Real.cos ((numerical64 r : ℝ))| ≤ 1 / 10000000000 ∧
      |((numerical64 (sinReduced r) : ℝ)) - Real.sin ((numerical64 r : ℝ))| ≤ 1 / 10000000000 := by
  unfold cosReduced sinReduced cosTailSeries sinTailSeries; dsimp only
  set rr : ℝ := ((numerical64 r : ℝ))
  have hr2Bd : |rr ^ 2| ≤ 63 / 100 := by
    rw [abs_of_nonneg (sq_nonneg rr)]; have := abs_le.mp hrBd; nlinarith
  have huMul := b64_mul_self r r hrFin hrFin (by rw [abs_mul]; nlinarith [abs_nonneg rr, hrBd])
  set u : Binary64 := r.mul r
  have huBd : |((numerical64 u : ℝ))| ≤ 63 / 100 := by
    have := abs_le.mp huMul.2; have := abs_le.mp hrBd; rw [abs_le]; constructor <;> nlinarith
  have hTail : ∀ (cs : List Binary64) (es : List ℝ),
      List.Forall₂ (fun (c : Binary64) (v : ℝ) =>
        c.Finite ∧ |((numerical64 c : ℝ))| ≤ (1 / 2 : ℝ) ∧
          |((numerical64 c : ℝ)) - v| ≤ (2 : ℝ) ^ (-53 : Int)) cs es →
      let p := u.mul (Binary64.hornerFrom u ⟨0⟩ cs)
      p.Finite ∧ |rr ^ 2 * evalHorner (rr ^ 2) 0 es| ≤ 2 ∧
        |((numerical64 p : ℝ)) - rr ^ 2 * evalHorner (rr ^ 2) 0 es| ≤ 9 / 100000000000 :=
          fun cs es hF => by
    have hH := hornerFrom_error u (rr ^ 2) cs es (63 / 100) 2 (1 / 2) (1 / 137438953472)
      ((2 : ℝ) ^ (-53 : Int)) 1 1 huMul.1 (by norm_num) (by norm_num) (by positivity) huBd hr2Bd
      (by simpa [sq] using huMul.2) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) hF
    have hP := b64_mul_err u (Binary64.hornerFrom u ⟨0⟩ cs) huMul.1 hH.1 (rr ^ 2)
      (evalHorner (rr ^ 2) 0 es) (1 / 137438953472) (1 / 10000000000)
      (by simpa [sq] using huMul.2) (le_trans hH.2.2 (by norm_num))
      (by rw [abs_mul]; nlinarith [huBd, hH.2.1, abs_nonneg ((numerical64 u : ℝ))])
    have hEV : |evalHorner (rr ^ 2) 0 es| ≤ 21 / 10 := by
      have := abs_le.mp hH.2.1
      have := abs_le.mp (le_trans hH.2.2 (by norm_num : _ ≤ (1 / 10 : ℝ)))
      rw [abs_le]; constructor <;> linarith
    exact ⟨hP.1, by rw [abs_mul]; nlinarith [abs_nonneg (rr ^ 2)], le_trans hP.2 (by nlinarith)⟩
  have hCosP := hTail cosPolyCoeffs cosExactR cos_forall₂
  have hSinP1 := hTail sinPolyCoeffs sinExactR sin_forall₂; dsimp only at hCosP hSinP1
  have hCosA := b64_add_err one64 (u.mul (Binary64.hornerFrom u ⟨0⟩ cosPolyCoeffs)) (by decide)
    hCosP.1 1 (rr ^ 2 * evalHorner (rr ^ 2) 0 cosExactR) 0 (9 / 100000000000)
    (by rw [one64_val]; simp) hCosP.2.2
    (by rw [one64_val]; push_cast; have := abs_le.mp hCosP.2.2
        have := abs_le.mp hCosP.2.1; rw [abs_le]; constructor <;> linarith)
  have hSinP2 := b64_mul_err r (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs)) hrFin hSinP1.1 rr
    (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR) 0 (9 / 100000000000) (by simp [rr]) hSinP1.2.2
    (by have := abs_le.mp hSinP1.2.2; have := abs_le.mp hSinP1.2.1
        have : |((numerical64 (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs)) : ℝ))| ≤ 3 := by
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul]; nlinarith [abs_nonneg rr])
  have hSinP2E : |((numerical64 (r.mul (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs))) : ℝ)) -
      rr * (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR)| ≤ 9 / 100000000000 :=
    le_trans hSinP2.2 (by nlinarith)
  have hSinA := b64_add_err r (r.mul (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs))) hrFin
    hSinP2.1 rr (rr * (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR)) 0 (9 / 100000000000)
    (by simp [rr]) hSinP2E
    (by have := abs_le.mp hSinP2E; have := abs_le.mp hrBd
        have := abs_le.mp (show |rr * (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR)| ≤ 2 by
          rw [abs_mul]; nlinarith [abs_nonneg rr, hSinP1.2.1,
            abs_nonneg (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR)])
        rw [abs_le]; constructor <;> linarith)
  have hTay := trig_taylor_bounds rr hrBd
  exact ⟨hCosA.1, hSinA.1, le_trans (abs_tri hCosA.2 hTay.1) (by norm_num),
    le_trans (abs_tri hSinA.2 hTay.2) (by norm_num)⟩
private theorem trigReduce_error (x : Binary64) (hxFin : x.Finite) (hxBd : |((numerical64 x : ℝ))|
  ≤ 32768) :
    let q := trigQuadrant x; let r := trigRemainder x q
    r.Finite ∧ |((numerical64 r : ℝ))| ≤ 79 / 100 ∧
      |((numerical64 r : ℝ)) - (((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2))| ≤
        1 / 10000000000 := by
  have hxQ : |numerical64 x| ≤ 32768 := real_abs_le_rat (by simpa using hxBd)
  have hProd := binary64_mul_finite_error x twoOverPi hxFin (by decide)
    (by rw [twoOverPi_val, abs_mul]; norm_num; linarith [hxQ])
  let half : Binary64 := if x.less zero64 then negHalf64 else half64
  have hHalfF : half.Finite := by dsimp [half]; split_ifs <;> decide
  have hHalfV : numerical64 half = if numerical64 x < 0 then -(1 / 2 : ℚ) else 1 / 2 := by
    have hlt := numerical64_less x zero64 hxFin (by decide); rw [zero64_val] at hlt
    have hNH := b64q negHalf64 (-1) 4503599627370496 (-53) rfl (by norm_num : _ = -(1 / 2 : ℚ))
    dsimp [half]; rw [hlt]; by_cases hx : numerical64 x < 0 <;> simp [hx, hNH, half64_val]
  have hHalfB : -(1 / 2 : ℚ) ≤ numerical64 half ∧ numerical64 half ≤ 1 / 2 := by
    rw [hHalfV]; split_ifs <;> norm_num
  have hSel := binary64_add_finite_error (x.mul twoOverPi) half hProd.1 hHalfF (by
    have h1 := abs_le.mp hProd.2; rw [twoOverPi_val] at h1; have := abs_le.mp hxQ
    rw [abs_le]; constructor <;> linarith)
  have hSelBd : |numerical64 ((x.mul twoOverPi).add half)| ≤ 20900 := by
    have h1 := abs_le.mp hProd.2; have := abs_le.mp hSel.2; have := abs_le.mp hxQ
    rw [twoOverPi_val] at h1; rw [abs_le]; constructor <;> linarith
  set q : Int32 := trigQuadrant x
  have hqEq : q.toInt = Conversion.trunc64 ((x.mul twoOverPi).add half) :=
    numerical64_toI32_trunc _ hSel.1 (le_trans hSelBd (by norm_num))
  have hqAbs : |(q.toInt : ℚ)| ≤ 20900 := by
    rw [hqEq]; exact le_trans (numerical64_trunc_abs _ hSel.1) hSelBd
  have hqNat : q.toInt.natAbs < 2 ^ 53 := by
    have h1 := abs_le.mp hqAbs
    have : (-20900 : Int) ≤ q.toInt ∧ q.toInt ≤ 20900 :=
      ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  have hBand : |(q.toInt : ℚ) - numerical64 x * numerical64 twoOverPi| ≤
      1 / 2 + 1 / 1000000000 := by
    have hNear : |numerical64 ((x.mul twoOverPi).add half) -
        (numerical64 x * numerical64 twoOverPi +
          if numerical64 x < 0 then -(1 / 2 : ℚ) else 1 / 2)| ≤ 1 / 1000000000 := by
      have := abs_le.mp hProd.2; have h2 := abs_le.mp hSel.2
      rw [hHalfV] at h2; rw [abs_le]; constructor <;> linarith
    have hpos : (0 : ℚ) < numerical64 twoOverPi := by rw [twoOverPi_val]; norm_num
    have hiff : numerical64 x * numerical64 twoOverPi < 0 ↔ numerical64 x < 0 :=
      mul_neg_iff.trans ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith,
        fun h => Or.inr ⟨h, hpos⟩⟩
    have htb := numerical64_trunc_toward_zero _ hSel.1; rw [← hqEq] at htb; rw [abs_sub_comm]
    exact trunc_selection_band (numerical64 x * numerical64 twoOverPi)
      (numerical64 ((x.mul twoOverPi).add half)) q.toInt (1 / 1000000000)
      (by norm_num) (by simpa [hiff] using hNear) htb
  have hqR : |(q.toInt : ℝ)| ≤ 20900 := by have := rat_abs_le hqAbs; simpa using this
  have hPiC := piHalf_constants_error
  have hExactBd : |((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2)| ≤ 786 / 1000 := by
    have hBandR : |(q.toInt : ℝ) - ((numerical64 x : ℝ)) * ((numerical64 twoOverPi : ℝ))| ≤
      1 / 2 + 1 / 1000000000 := by
      have := rat_abs_le hBand; simpa [Rat.cast_sub, Rat.cast_mul] using this
    have h2pi : |((numerical64 x : ℝ)) * (((numerical64 twoOverPi : ℝ)) - 2 / Real.pi)| ≤
      32768 * (2 : ℝ) ^ (-53 : Int) := by
      rw [abs_mul]; exact mul_le_mul hxBd hPiC.2 (abs_nonneg _) (by norm_num)
    have hQd : |(q.toInt : ℝ) - ((numerical64 x : ℝ)) * (2 / Real.pi)| ≤ 500001 / 1000000 := by
      have := abs_le.mp hBandR; have := abs_le.mp h2pi; rw [abs_le]; constructor <;> linarith
    rw [show ((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2) =
        -((q.toInt : ℝ) - ((numerical64 x : ℝ)) * (2 / Real.pi)) * (Real.pi / 2) by
      field_simp [ne_of_gt Real.pi_pos]; ring, abs_mul, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
    nlinarith [Real.pi_lt_d4, abs_nonneg ((q.toInt : ℝ) - ((numerical64 x : ℝ)) * (2 / Real.pi))]
  have hLoP : |(q.toInt : ℝ) * ((numerical64 piHalfLo : ℝ))| ≤ 1 / 1000 := by
    rw [piHalfLo_val, abs_mul]; push_cast; norm_num; linarith [hqR]
  have hPi1 : |(q.toInt : ℝ) * (((numerical64 piHalfHi : ℝ)) +
    ((numerical64 piHalfLo : ℝ)) - Real.pi / 2)| ≤
      20900 * (2 : ℝ) ^ (-66 : Int) := by
    rw [abs_mul]; exact mul_le_mul hqR hPiC.1 (abs_nonneg _) (by norm_num)
  have hCW := cody_waite_sub_err x piHalfHi piHalfLo q.toInt hxFin (by decide) (by decide) hqNat
    (by rw [piHalfHi_val, abs_mul]; push_cast; norm_num; linarith [hqR])
    (by have := abs_le.mp hExactBd; have := abs_le.mp hLoP; have := abs_le.mp hPi1
        rw [abs_le]; constructor <;> linarith)
    (le_trans hLoP (by norm_num))
  dsimp only
  set rem := (x.sub ((Conversion.ofInt q.toInt).mul piHalfHi)).sub
    ((Conversion.ofInt q.toInt).mul piHalfLo)
  rw [show trigRemainder x q = rem by unfold trigRemainder; rw [Conversion.ofI32Word_eq]]
  have hErr : |((numerical64 rem : ℝ)) - (((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2))| ≤
    1 / 10000000000 := by
    have := abs_le.mp hCW.2; have := abs_le.mp hPi1; rw [abs_le]; constructor <;> linarith
  exact ⟨hCW.1, by have := abs_le.mp hErr; have := abs_le.mp hExactBd
                   rw [abs_le]; constructor <;> linarith, hErr⟩
private theorem trig_quadrant_identity (k : Int) (r : ℝ) :
    let x := r + (k : ℝ) * (Real.pi / 2)
    ((k % 4 = 0 → Real.cos x = Real.cos r ∧ Real.sin x = Real.sin r) ∧
     (k % 4 = 1 → Real.cos x = -Real.sin r ∧ Real.sin x = Real.cos r) ∧
     (k % 4 = 2 → Real.cos x = -Real.cos r ∧ Real.sin x = -Real.sin r) ∧
     (k % 4 = 3 → Real.cos x = Real.sin r ∧ Real.sin x = -Real.cos r)) := by
  have hdiv : k = 4 * (k / 4) + k % 4 := by omega
  have hsh : ∀ m : Int, k % 4 = m →
      Real.cos (r + (k : ℝ) * (Real.pi / 2)) = Real.cos (r + (m : ℝ) * (Real.pi / 2)) ∧
      Real.sin (r + (k : ℝ) * (Real.pi / 2)) = Real.sin (r + (m : ℝ) * (Real.pi / 2)) := by
    intro m hm
    have hx : r + (k : ℝ) * (Real.pi / 2) =
        (r + (m : ℝ) * (Real.pi / 2)) + ((k / 4 : Int) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hdiv, hm]
      push_cast; ring
    rw [hx, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
  refine ⟨fun hm => by simpa using hsh 0 hm,
    fun hm => by simpa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using hsh 1 hm,
    fun hm => by
      have h := hsh 2 hm
      rwa [show r + ((2 : Int) : ℝ) * (Real.pi / 2) = r + Real.pi by push_cast; ring,
        Real.cos_add_pi, Real.sin_add_pi] at h,
    fun hm => by
      have h := hsh 3 hm
      rwa [show r + ((3 : Int) : ℝ) * (Real.pi / 2) = (r + Real.pi) + Real.pi / 2 by
          push_cast; ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi,
        neg_neg] at h⟩
private theorem unit_circle_from_err (x : ℝ) (a b : Binary64)
    (ha : |((numerical64 a : ℝ)) - Real.cos x| ≤ 1 / 1000000000)
    (hb : |((numerical64 b : ℝ)) - Real.sin x| ≤ 1 / 1000000000) :
    |((numerical64 a : ℝ)) ^ 2 + ((numerical64 b : ℝ)) ^ 2 - 1| ≤ 5 / 1000000000 := by
  have := Real.sin_sq_add_cos_sq x; have := abs_le.mp (Real.abs_cos_le_one x)
  have := abs_le.mp (Real.abs_sin_le_one x); have := abs_le.mp ha; have := abs_le.mp hb
  set da := ((numerical64 a : ℝ)) - Real.cos x; set db := ((numerical64 b : ℝ)) - Real.sin x
  rw [show ((numerical64 a : ℝ)) ^ 2 + ((numerical64 b : ℝ)) ^ 2 - 1 =
    2 * Real.cos x * da + da ^ 2 + 2 * Real.sin x * db + db ^ 2 by dsimp [da, db]; nlinarith]
  rw [abs_le]; constructor <;> nlinarith
theorem sincosWide_error_and_unit_circle (x : Binary64) (hxFin : x.Finite)
    (hxBd : |((numerical64 x : ℝ))| ≤ 32768) :
    let sc := sincosWide x
    sc.1.Finite ∧ sc.2.Finite ∧
      |((numerical64 sc.1 : ℝ)) - Real.cos ((numerical64 x : ℝ))| ≤ 1 / 1000000000 ∧
      |((numerical64 sc.2 : ℝ)) - Real.sin ((numerical64 x : ℝ))| ≤ 1 / 1000000000 ∧
      |((numerical64 sc.1 : ℝ)) ^ 2 + ((numerical64 sc.2 : ℝ)) ^ 2 - 1| ≤ 5 / 1000000000 := by
  have hDomF : trigDomainBound64.less (abs64 x) = false := by
    rw [numerical64_less _ _ (by decide) (abs64_finite x hxFin),
      b64q trigDomainBound64 1 4503599627370496 (-37) rfl (by norm_num : _ = (32768 : ℚ)),
      numerical64_abs64 x hxFin, decide_eq_false_iff_not]
    have :=
      real_abs_le_rat (by simpa using hxBd : |((numerical64 x : ℝ))| ≤ ((32768 : ℚ) : ℝ)); linarith
  have hRed := trigReduce_error x hxFin hxBd
  set q := trigQuadrant x; set r := trigRemainder x q
  have hTrig := trigReduced_error r hRed.1 hRed.2.1
  set c := cosReduced r; set s := sinReduced r
  set rE : ℝ := ((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2)
  have hcE : |((numerical64 c : ℝ)) - Real.cos rE| ≤ 1 / 1000000000 :=
    le_trans (abs_tri hTrig.2.2.1 (le_trans (Real.abs_cos_sub_cos_le _ _) hRed.2.2)) (by norm_num)
  have hsE : |((numerical64 s : ℝ)) - Real.sin rE| ≤ 1 / 1000000000 :=
    le_trans (abs_tri hTrig.2.2.2 (le_trans (Real.abs_sin_sub_sin_le _ _) hRed.2.2)) (by norm_num)
  have hNegE : ∀ (y : Binary64) (v : ℝ), y.Finite → |((numerical64 y : ℝ)) - v| ≤ 1 / 1000000000 →
      |((numerical64 y.negate : ℝ)) - (-v)| ≤ 1 / 1000000000 := fun y v hy he => by
    rw [numerical64_negate y hy]; push_cast
    rw [show -((numerical64 y : ℝ)) - -v = -(((numerical64 y : ℝ)) - v) by ring, abs_neg]; exact he
  have hId := trig_quadrant_identity q.toInt rE
  rw [show rE + (q.toInt : ℝ) * (Real.pi / 2) = ((numerical64 x : ℝ)) by dsimp [rE]; ring] at hId
  have hUnfold : sincosWide x =
      if quadrantMod4 q == 0 then (c, s)
      else if quadrantMod4 q == 1 then (s.negate, c)
      else if quadrantMod4 q == 2 then (c.negate, s.negate) else (s, c.negate) := by
    unfold sincosWide
    simp only [decide_eq_true hxFin, Bool.not_true, hDomF, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]; rfl
  rw [hUnfold]
  have hBeq : ∀ n : UInt32, (quadrantMod4 q == n) = decide ((q.toInt % 4).toNat = n.toNat) :=
    fun n => by rw [← quadrantMod4_exact q]; apply Bool.eq_iff_iff.mpr
                simp only [beq_iff_eq, decide_eq_true_eq]
                exact ⟨fun h => by rw [h], fun h => UInt32.toNat.inj h⟩
  have hDone := fun {a b : Binary64} (ha : a.Finite) (hb : b.Finite)
    (heA : |((numerical64 a : ℝ)) - Real.cos ((numerical64 x : ℝ))| ≤ 1 / 1000000000)
    (heB : |((numerical64 b : ℝ)) - Real.sin ((numerical64 x : ℝ))| ≤ 1 / 1000000000) =>
    (⟨ha, hb, heA, heB, unit_circle_from_err _ a b heA heB⟩ : a.Finite ∧ b.Finite ∧ _ ∧ _ ∧ _)
  have hMR : 0 ≤ q.toInt % 4 ∧ q.toInt % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  rcases (by omega : q.toInt % 4 = 0 ∨ q.toInt % 4 = 1 ∨ q.toInt % 4 = 2 ∨ q.toInt % 4 = 3) with
    h0 | h1 | h2 | h3
  · simp only [hBeq, h0]; obtain ⟨hC, hS⟩ := hId.1 h0
    exact hDone hTrig.1 hTrig.2.1 (hC ▸ hcE) (hS ▸ hsE)
  · simp only [hBeq, h1]; obtain ⟨hC, hS⟩ := hId.2.1 h1
    exact hDone (negate64_finite s hTrig.2.1) hTrig.1 (hC ▸ hNegE s _ hTrig.2.1 hsE) (hS ▸ hcE)
  · simp only [hBeq, h2]; obtain ⟨hC, hS⟩ := hId.2.2.1 h2
    exact hDone (negate64_finite c hTrig.1) (negate64_finite s hTrig.2.1)
      (hC ▸ hNegE c _ hTrig.1 hcE) (hS ▸ hNegE s _ hTrig.2.1 hsE)
  · simp only [hBeq, h3]; obtain ⟨hC, hS⟩ := hId.2.2.2 h3
    exact hDone hTrig.2.1 (negate64_finite c hTrig.1) (hC ▸ hsE) (hS ▸ hNegE c _ hTrig.1 hcE)
private theorem narrow_trig_error (y : Binary64) (exactVal : ℝ) (hyFin : y.Finite)
    (hexBd : |exactVal| ≤ 1) (herr : |((numerical64 y : ℝ)) - exactVal| ≤ 1 / 1000000000) :
    (Conversion.narrow y).Finite ∧
      |(numerical32 (Conversion.narrow y) : ℝ) - exactVal| ≤ 1 / 1000000 := by
  have hyBd : |((numerical64 y : ℝ))| ≤ 2 := by
    rw [abs_le] at hexBd herr ⊢; constructor <;> linarith
  have hnFin := narrow_finite_of_abs_lt y hyFin (lt_of_le_of_lt hyBd (by norm_num))
  have hUlpBd : ulp Format.binary32 ((numerical64 y : ℝ)) ≤ (2 : ℝ) ^ (-22 : Int) := by
    rw [← ulp_abs]
    have hz := ulp_zpow Format.binary32 1; rw [zpow_one] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hyBd) (le_of_eq hz)
  refine ⟨hnFin, ?_⟩; rw [narrow_roundNearestEven y hyFin hnFin]
  exact le_trans (abs_tri (le_trans (roundNearestEven_half_ulp Format.binary32 ((numerical64 y :
    ℝ)))
    (le_trans (div_le_div_of_nonneg_right hUlpBd (by norm_num))
      (by norm_num : (2 : ℝ) ^ (-22 : Int) / 2 ≤ 1 / 8000000))) herr) (by norm_num)
theorem cos_sin_32_error (x : Binary32) (hxFin : x.Finite)
    (hxBd : |(numerical32 x : ℝ)| ≤ 32768) :
    (cos x).Finite ∧
      |(numerical32 (cos x) : ℝ) - Real.cos (numerical32 x : ℝ)| ≤ 1 / 1000000 ∧
      (sin x).Finite ∧
      |(numerical32 (sin x) : ℝ) - Real.sin (numerical32 x : ℝ)| ≤ 1 / 1000000 := by
  have hwVal : ((numerical64 (Conversion.widen x) : ℝ)) = (numerical32 x : ℝ) := by
    rw [numerical_widen_exact x hxFin]
  have hsc := sincosWide_error_and_unit_circle (Conversion.widen x)
    (Conversion.widen_finite x hxFin) (by rw [hwVal]; exact hxBd)
  rw [hwVal] at hsc
  have hcN := narrow_trig_error _ (Real.cos _) hsc.1 (Real.abs_cos_le_one _) hsc.2.2.1
  have hsN := narrow_trig_error _ (Real.sin _) hsc.2.1 (Real.abs_sin_le_one _) hsc.2.2.2.1
  have hB := decide_eq_true hxFin
  rw [show cos x = Conversion.narrow (sincosWide (Conversion.widen x)).1 by
        unfold cos cosWide; simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          binary64_finite_not_nan _ hsc.1],
      show sin x = Conversion.narrow (sincosWide (Conversion.widen x)).2 by
        unfold sin sinWide; simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          binary64_finite_not_nan _ hsc.2.1]]
  exact ⟨hcN.1, hcN.2, hsN.1, hsN.2⟩
private theorem b32q (x : Binary32) {q : ℚ} (s m : ℚ) (e : Int)
    (h1 : numerical32 x = s * m * (2 : ℚ) ^ e) (h2 : s * m * (2 : ℚ) ^ e = q) :
    numerical32 x = q := h1.trans h2
private theorem bounded32_bounds (r : Interval32) (v : Binary32) (hL : r.Contains v) :
    v.Finite ∧ numerical32 r.lower ≤ numerical32 v ∧ numerical32 v ≤ numerical32 r.upper := by
  obtain ⟨hf, hlo, hhi⟩ := (Interval32.contains_word_iff r v).mpr hL
  have h1 := numerical32_less v r.lower hf r.lowerFinite; rw [hlo] at h1
  have h2 := numerical32_less r.upper v r.upperFinite hf; rw [hhi] at h2
  exact ⟨hf, not_lt.mp (of_decide_eq_false h1.symm), not_lt.mp (of_decide_eq_false h2.symm)⟩
theorem nuLogParam_bounds (p : NuLogParam) :
    p.value.Finite ∧ -9 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 4 := by
  have h := bounded32_bounds nuLogRange p.value p.legal
  rw [b32q nuLogRange.lower (-1) 9437184 (-20) rfl (by norm_num : _ = (-9 : ℚ)),
    b32q nuLogRange.upper 1 8388608 (-21) rfl (by norm_num : _ = (4 : ℚ))] at h
  exact h
theorem thetaLogParam_bounds (p : ThetaLogParam) :
    p.value.Finite ∧ -12 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 4 := by
  have h := bounded32_bounds thetaLogRange p.value p.legal
  rw [b32q thetaLogRange.lower (-1) 12582912 (-20) rfl (by norm_num : _ = (-12 : ℚ)),
    b32q thetaLogRange.upper 1 8388608 (-21) rfl (by norm_num : _ = (4 : ℚ))] at h
  exact h
private theorem exp_clamp_numbers :
    (1 / 8104 : ℝ) < Real.exp (-9) ∧ Real.exp 4 < 55 ∧ (1 / 163000 : ℝ) < Real.exp (-12) := by
  have heHi : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have hP : ∀ (n : Nat) (b : ℝ), (2718281829 / 1000000000 : ℝ) ^ n ≤ b → 0 < n →
      Real.exp (n : ℝ) < b := fun n b hb hn => by
    rw [show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul]; simp]
    exact lt_of_lt_of_le (pow_lt_pow_left₀ heHi (le_of_lt (Real.exp_pos 1)) (by omega)) hb
  exact ⟨by rw [show (-9 : ℝ) = -(9 : ℝ) by ring, Real.exp_neg, one_div]
            exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 9)).mpr
              (by simpa using hP 9 8104 (by norm_num) (by decide)),
         by simpa using hP 4 55 (by norm_num) (by decide),
         by rw [show (-12 : ℝ) = -(12 : ℝ) by ring, Real.exp_neg, one_div]
            exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 12)).mpr
              (by simpa using hP 12 163000 (by norm_num) (by decide))⟩
private theorem expWide_of_clamped32 (v : Binary32) (hFin : v.Finite)
    (hLo : -104 < numerical32 v) (hHi : numerical32 v < 89) :
    (Portable.expWide v).Finite ∧
      |((numerical64 (Portable.expWide v) : ℝ)) - Real.exp (numerical32 v : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 v : ℝ) := by
  have hsat : Portable.expSaturation v = none := by
    unfold Portable.expSaturation
    have hovf : v.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
      rw [numerical32_less _ _ hFin (by decide),
        b32q ⟨Acorn.Constants.expOverflowBits⟩ 1 11665408 (-17) rfl (by norm_num : _ = (89 : ℚ)),
        decide_eq_true_eq]; exact hHi
    have hund : (Binary32.mk Acorn.Constants.expUnderflowBits).less v = true := by
      rw [numerical32_less _ _ (by decide) hFin,
        b32q ⟨Acorn.Constants.expUnderflowBits⟩ (-1) 13631488 (-17) rfl
          (by norm_num : _ = (-104 : ℚ)), decide_eq_true_eq]; exact hLo
    simp [Binary32.finite_not_nan v hFin, hovf, hund]
  have h := exp_admitted_wide_rel_error v hsat; rw [Portable.expWide_eq_spec]; exact ⟨h.1, h.2.2⟩
private theorem b64_mul_nonneg (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (ha0 : 0 ≤ ((numerical64 a : ℝ))) (hb0 : 0 ≤
      ((numerical64 b : ℝ))) (hdom : ((numerical64 a : ℝ)) * ((numerical64 b : ℝ)) ≤ 65536) :
    (a.mul b).Finite ∧ 0 ≤ ((numerical64 (a.mul b) : ℝ)) ∧
      |((numerical64 (a.mul b) : ℝ)) - ((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤
        1 / 137438953472 := by
  have hm := b64_mul_self a b ha hb (by rw [abs_of_nonneg (mul_nonneg ha0 hb0)]; exact hdom)
  refine ⟨hm.1, ?_, hm.2⟩
  rw [binary64_mul_roundNearestEven a b ha hb hm.1]
  have h0 := roundNearestEven_mono Format.binary64 (mul_nonneg ha0 hb0)
  rw [roundNearestEven_zero] at h0; exact h0
theorem unitDynamics_finite_and_contractive (nuLog : NuLogParam) (thetaLog : ThetaLogParam) :
    let dyn := UnitDynamics.compute nuLog thetaLog
    dyn.nu.Finite ∧ dyn.theta.Finite ∧ dyn.r.Finite ∧ dyn.cosTheta.Finite ∧
      dyn.sinTheta.Finite ∧ dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.s.Finite ∧
      dyn.gamma.Finite ∧ dyn.dgDNuLog.Finite ∧ dyn.dphiDNuLog.Finite ∧
      dyn.dgDThetaLog.Finite ∧ dyn.dphiDThetaLog.Finite ∧ dyn.dgammaDNuLog.Finite ∧
      0 < numerical64 dyn.r ∧ numerical64 dyn.r ≤ 1 - 1 / 10000 ∧
      ((numerical64 dyn.g : ℝ)) ^ 2 + ((numerical64 dyn.phi : ℝ)) ^ 2 ≤ (1 - 1 / 10000 : ℝ) ^ 2 ∧
      0 < numerical64 dyn.gamma ∧ 0 ≤ numerical64 dyn.dgammaDNuLog := by
  unfold UnitDynamics.compute; dsimp only
  obtain ⟨hNuF32, hNuLo32, hNuHi32⟩ := nuLogParam_bounds nuLog
  obtain ⟨hThF32, hThLo32, hThHi32⟩ := thetaLogParam_bounds thetaLog
  obtain ⟨hExpN9, hExp4, hExpN12⟩ := exp_clamp_numbers
  have hNuExp := expWide_of_clamped32 nuLog.value hNuF32 (by linarith) (by linarith)
  have hThExp := expWide_of_clamped32 thetaLog.value hThF32 (by linarith) (by linarith)
  set nu := Portable.expWide nuLog.value; set theta := Portable.expWide thetaLog.value
  have h2_41 : (2 : ℝ) ^ (-41 : Int) ≤ 1 / 1000000000 := by norm_num
  have hNuErr := abs_le.mp (le_trans hNuExp.2
    (mul_le_mul_of_nonneg_right h2_41 (le_of_lt (Real.exp_pos _))))
  have hThErr := abs_le.mp (le_trans hThExp.2
    (mul_le_mul_of_nonneg_right h2_41 (le_of_lt (Real.exp_pos _))))
  have hNuLo : (1 / 8105 : ℝ) < ((numerical64 nu : ℝ)) := by
    linarith only [hNuErr.1, lt_of_lt_of_le hExpN9
      (Real.exp_le_exp.mpr (by simpa using rat_le_real hNuLo32))]
  have hNuHi : ((numerical64 nu : ℝ)) < 56 := by
    linarith only [hNuErr.2, lt_of_le_of_lt
      (Real.exp_le_exp.mpr (by simpa using rat_le_real hNuHi32)) hExp4]
  have hThPos : (0 : ℝ) < ((numerical64 theta : ℝ)) := by
    linarith only [hThErr.1, lt_of_lt_of_le hExpN12
      (Real.exp_le_exp.mpr (by simpa using rat_le_real hThLo32))]
  have hThHi : ((numerical64 theta : ℝ)) < 56 := by
    linarith only [hThErr.2, lt_of_le_of_lt
      (Real.exp_le_exp.mpr (by simpa using rat_le_real hThHi32)) hExp4]
  have hNegNuV := numerical64_negate nu hNuExp.1
  have hrP := expWide64_rel_error nu.negate (negate64_finite nu hNuExp.1)
    (real_le_rat (by rw [hNegNuV]; push_cast; linarith only [hNuHi]))
    (real_le_rat (by rw [hNegNuV]; push_cast; linarith only [hNuLo]))
  set r := expWide64 nu.negate
  have hExpNNu : Real.exp (-((numerical64 nu : ℝ))) ≤ 1 - 1 / 8200 := by
    linarith only [Real.exp_le_exp.mpr (by linarith only [hNuLo] : -((numerical64 nu : ℝ)) ≤
      -(1 / 8105 : ℝ)),
      real_exp_neg_le (1 / 8105) (by norm_num)]
  have hrLeR : ((numerical64 r : ℝ)) ≤ 1 - 1 / 8300 := by
    have h1 := hrP.2.2; rw [hNegNuV] at h1; push_cast at h1
    linarith only [(abs_le.mp h1).2, hExpNNu, Real.exp_pos (-((numerical64 nu : ℝ)))]
  have hrPosR : (0 : ℝ) < ((numerical64 r : ℝ)) := by simpa using (Rat.cast_lt (K := ℝ)).mpr hrP.2.1
  have hsc := sincosWide_error_and_unit_circle theta hThExp.1
    (by rw [abs_of_pos hThPos]; linarith only [hThHi])
  set sc := sincosWide theta
  have hScMul : ∀ (v : Binary64) (t : ℝ), v.Finite → |t| ≤ 1 →
    |((numerical64 v : ℝ)) - t| ≤ 1 / 1000000000 →
      (r.mul v).Finite ∧
        |((numerical64 (r.mul v) : ℝ)) - ((numerical64 r : ℝ)) * ((numerical64 v : ℝ))| ≤
        1 / 137438953472 ∧
        |((numerical64 (r.mul v) : ℝ))| ≤ 1 := fun v t hv ht he => by
    have hvB : |((numerical64 v : ℝ))| ≤ 1 + 1 / 1000000000 := by
      have h1 := abs_le.mp he; have h2 := abs_le.mp ht
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hrv : |((numerical64 r : ℝ)) * ((numerical64 v : ℝ))| ≤
      (1 - 1 / 8300) * (1 + 1 / 1000000000) := by
      rw [abs_mul, abs_of_pos hrPosR]; nlinarith only [hrPosR, hrLeR, hvB,
        abs_nonneg ((numerical64 v : ℝ))]
    have hm := b64_mul_self r v hrP.1 hv (le_trans hrv (by norm_num))
    have h1 := abs_le.mp hm.2; have h2 := abs_le.mp hrv
    exact ⟨hm.1, hm.2, by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]⟩
  have hgP :=
    hScMul sc.1 (Real.cos ((numerical64 theta : ℝ))) hsc.1 (Real.abs_cos_le_one _) hsc.2.2.1
  have hphiP :=
    hScMul sc.2 (Real.sin ((numerical64 theta : ℝ))) hsc.2.1 (Real.abs_sin_le_one _) hsc.2.2.2.1
  set g := r.mul sc.1; set phi := r.mul sc.2
  have hSpec : ((numerical64 g : ℝ)) ^ 2 + ((numerical64 phi : ℝ)) ^ 2 ≤ (1 - 1 / 10000 : ℝ) ^ 2 :=
    by
    have hcs1 := abs_le.mp hsc.2.2.2.2
    have hsum : (((numerical64 r : ℝ)) * ((numerical64 sc.1 : ℝ))) ^ 2 +
      (((numerical64 r : ℝ)) * ((numerical64 sc.2 : ℝ))) ^ 2 ≤
        (1 - 1 / 8300 : ℝ) ^ 2 * (1 + 5 / 1000000000) := by
      rw [show (((numerical64 r : ℝ)) * ((numerical64 sc.1 : ℝ))) ^ 2 +
        (((numerical64 r : ℝ)) * ((numerical64 sc.2 : ℝ))) ^ 2 =
        ((numerical64 r : ℝ)) ^ 2 * (((numerical64 sc.1 : ℝ)) ^ 2 +
          ((numerical64 sc.2 : ℝ)) ^ 2) by ring]
      have hr2 : ((numerical64 r : ℝ)) ^ 2 ≤ (1 - 1 / 8300 : ℝ) ^ 2 := by
        nlinarith only [hrPosR, hrLeR]
      nlinarith only [hr2, hcs1.2, sq_nonneg ((numerical64 r : ℝ)),
        sq_nonneg ((numerical64 sc.1 : ℝ)), sq_nonneg ((numerical64 sc.2 : ℝ))]
    have hge := abs_le.mp hgP.2.1; have hpe := abs_le.mp hphiP.2.1
    have h1 := abs_le.mp hgP.2.2; have h2 := abs_le.mp hphiP.2.2
    nlinarith only [hge.1, hge.2, hpe.1, hpe.2, h1.1, h1.2, h2.1, h2.2, hsum]
  have hTwoNu := b64_mul_nonneg two64 nu (by decide) hNuExp.1
    (by rw [two64_val]; norm_num) (by linarith) (by rw [two64_val]; push_cast; linarith)
  have hTwoNuLo : (2 / 8110 : ℝ) ≤ ((numerical64 (two64.mul nu) : ℝ)) := by
    have := abs_le.mp hTwoNu.2.2; rw [two64_val] at this; push_cast at this; linarith
  have hsP := expm1NegWide_error (two64.mul nu) hTwoNu.1
    (real_le_rat (by rw [Rat.cast_zero]; linarith))
  set s := expm1NegWide (two64.mul nu)
  have hsLo : (1 / 5000 : ℝ) ≤ ((numerical64 s : ℝ)) := by
    have := abs_le.mp hsP.2.2.2
    have :=
      Real.exp_le_exp.mpr (by linarith : -((numerical64 (two64.mul nu) : ℝ)) ≤ -(2 / 8110 : ℝ))
    linarith [real_exp_neg_le (2 / 8110) (by norm_num)]
  have hGamP := sqrtWide_normal_error s hsP.1 (le_trans (by norm_num) hsLo)
    (le_trans (by have := rat_le_real hsP.2.2.1; norm_num at this; exact this) (by norm_num))
  set gamma := sqrtWide s
  have hGamLo : (1 / 100 : ℝ) ≤ ((numerical64 gamma : ℝ)) := by
    have h1 := abs_le.mp (le_trans hGamP.2.2
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ (-33 : Int) ≤ 1 / 1000)
        (Real.sqrt_nonneg _)))
    have hSq : (1 / 80 : ℝ) ≤ Real.sqrt ((numerical64 s : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 80)]
      exact Real.sqrt_le_sqrt (by linarith only [hsLo])
    linarith only [h1.1, hSq]
  have hMulF : ∀ (a b : Binary64), a.Finite → b.Finite → |((numerical64 a : ℝ))| ≤ 1 →
    |((numerical64 b : ℝ))| ≤ 56 →
      (a.mul b).Finite := fun a b ha hb haB hbB => (b64_mul_self a b ha hb (by
    rw [abs_mul]; nlinarith only [haB, hbB, abs_nonneg ((numerical64 a : ℝ)),
      abs_nonneg ((numerical64 b : ℝ))])).1
  have hNegF : ∀ (a b : Binary64), a.Finite → b.Finite → |((numerical64 a : ℝ))| ≤ 1 →
      0 < ((numerical64 b : ℝ)) → ((numerical64 b : ℝ)) < 56 → (a.negate.mul b).Finite :=
    fun a b ha hb haB hb0 hb1 => hMulF a.negate b (negate64_finite a ha) hb
      (by rw [numerical64_negate a ha]; push_cast; rw [abs_neg]; exact haB)
      (by rw [abs_of_pos hb0]; linarith only [hb1])
  have hdgamP : (dgammaDNuLogWide nu r gamma).Finite ∧
      0 ≤ numerical64 (dgammaDNuLogWide nu r gamma) := by
    unfold dgammaDNuLogWide
    have hNuPosQ : 0 < numerical64 nu := (Rat.cast_pos (K := ℝ)).mp (by linarith only [hNuLo])
    have hNuNotNeg : nu.less zero64 = false := by
      rw [numerical64_less _ _ hNuExp.1 (by decide), zero64_val, decide_eq_false_iff_not]
      linarith only [hNuPosQ]
    have hNuNotSm : nu.less dgammaSmallThreshold = false := by
      rw [numerical64_less _ _ hNuExp.1 (by decide),
        b64q dgammaSmallThreshold 1 4503599627370496 (-92) rfl
          (by norm_num : _ = (2 : ℚ) ^ (-40 : Int)), decide_eq_false_iff_not]
      have : (2 : ℚ) ^ (-40 : Int) ≤ numerical64 nu :=
        real_le_rat (by norm_num; linarith only [hNuLo])
      linarith only [this]
    simp only [binary64_finite_not_nan nu hNuExp.1, binary64_finite_not_nan r hrP.1,
      binary64_finite_not_nan gamma hGamP.1, hNuNotNeg, pos_not_zero64 nu hNuExp.1 hNuPosQ,
      hNuNotSm, pos_not_zero64 gamma hGamP.1 hGamP.2.1, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
    have hr2 := b64_mul_nonneg r r hrP.1 hrP.1 (le_of_lt hrPosR) (le_of_lt hrPosR)
      (by nlinarith only [hrPosR, hrLeR])
    have hr2Le : ((numerical64 (r.mul r) : ℝ)) ≤ 2 := by
      have := abs_le.mp hr2.2.2; nlinarith only [this.2, hrPosR, hrLeR]
    have hNum := b64_mul_nonneg (r.mul r) nu hr2.1 hNuExp.1 hr2.2.1 (by linarith only [hNuLo])
      (by nlinarith only [hr2.2.1, hr2Le, hNuLo, hNuHi])
    have hNumLe : ((numerical64 ((r.mul r).mul nu) : ℝ)) ≤ 120 := by
      have := abs_le.mp hNum.2.2; nlinarith only [this.2, hr2.2.1, hr2Le, hNuLo, hNuHi]
    have hDiv := binary64_div_finite_error ((r.mul r).mul nu) gamma hNum.1 hGamP.1
      (ne_of_gt hGamP.2.1) (real_abs_le_rat (by
        rw [Rat.cast_div, abs_div, abs_of_nonneg hNum.2.1, abs_of_pos (by linarith only [hGamLo]),
          div_le_iff₀ (by linarith only [hGamLo])]; norm_num; linarith only [hNumLe, hGamLo]))
    refine ⟨hDiv.1, real_le_rat (by
      rw [Rat.cast_zero, binary64_div_roundNearestEven ((r.mul r).mul nu) gamma hNum.1 hGamP.1
        (ne_of_gt hGamP.2.1) hDiv.1]
      have h0 := roundNearestEven_mono Format.binary64
        (div_nonneg hNum.2.1 (by linarith only [hGamLo] : (0 : ℝ) ≤ ((numerical64 gamma : ℝ))))
      rw [roundNearestEven_zero] at h0; exact h0)⟩
  exact ⟨hNuExp.1, hThExp.1, hrP.1, hsc.1, hsc.2.1, hgP.1, hphiP.1, hsP.1, hGamP.1,
    hNegF g nu hgP.1 hNuExp.1 hgP.2.2 (by linarith only [hNuLo]) hNuHi,
    hNegF phi nu hphiP.1 hNuExp.1 hphiP.2.2 (by linarith only [hNuLo]) hNuHi,
    hNegF phi theta hphiP.1 hThExp.1 hphiP.2.2 hThPos hThHi,
    hMulF g theta hgP.1 hThExp.1 hgP.2.2 (by rw [abs_of_pos hThPos]; linarith only [hThHi]),
    hdgamP.1, hrP.2.1, real_le_rat (by norm_num; linarith), hSpec, hGamP.2.1, hdgamP.2⟩
theorem linearCheckpoint_roundtrip_and_canonical (units inputDim : Nat) :
    (linearCheckpointFormat units inputDim).Exact ∧
      ∀ cp, ((linearCheckpointFormat units inputDim).encode cp).length ≤
        (linearCheckpointFormat_boundedExact units inputDim).bounds.maxBytes :=
  ⟨(linearCheckpointFormat_boundedExact units inputDim).exact,
    (linearCheckpointFormat_boundedExact units inputDim).encodedBounded⟩
theorem nonLinearCheckpoint_roundtrip_and_canonical (units inputDim : Nat) :
    (nonLinearCheckpointFormat units inputDim).Exact ∧
      ∀ cp, ((nonLinearCheckpointFormat units inputDim).encode cp).length ≤
        (nonLinearCheckpointFormat_boundedExact units inputDim).bounds.maxBytes :=
  ⟨(nonLinearCheckpointFormat_boundedExact units inputDim).exact,
    (nonLinearCheckpointFormat_boundedExact units inputDim).encodedBounded⟩
theorem nuLogParam_decode_refuses_illegal (raw : Binary32) (suffix : List UInt8)
    (hIllegal : ¬ nuLogRange.Contains raw) :
    nuLogParamFormat.decode (binary32Format.encode raw ++ suffix) = none := by
  unfold nuLogParamFormat Checkpoint.Format.filterMap NuLogParam.admit
  dsimp only; rw [binary32Format_boundedExact.exact.lawful raw suffix]
  simp only [Bind.bind, Option.bind_some, Bounded32.admit, dite_eq_right hIllegal, Option.bind_none]
theorem thetaLogParam_decode_refuses_illegal (raw : Binary32) (suffix : List UInt8)
    (hIllegal : ¬ thetaLogRange.Contains raw) :
    thetaLogParamFormat.decode (binary32Format.encode raw ++ suffix) = none := by
  unfold thetaLogParamFormat Checkpoint.Format.filterMap ThetaLogParam.admit
  dsimp only; rw [binary32Format_boundedExact.exact.lawful raw suffix]
  simp only [Bind.bind, Option.bind_some, Bounded32.admit, dite_eq_right hIllegal, Option.bind_none]
theorem linearStep_work_linear (act : PostActivation) {units inputDim : Nat}
    (params : Params units inputDim) (state : LinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    (linearStepCosted act params state x).Within (fun _ => 1)
      (11 + 30 * units + 10 * (units * inputDim)) :=
  CostedWith.Within.mono (linearStepCosted_within act params state x (fun _ => 1))
    (linearStepWork_unit_bound units inputDim)
theorem nonLinearStep_work_linear (act : RecurrentActivation) {units inputDim : Nat}
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    (nonLinearStepCosted act params state x).Within (fun _ => 1)
      (13 + 36 * units + 14 * (units * inputDim)) :=
  CostedWith.Within.mono (nonLinearStepCosted_within act params state x (fun _ => 1))
    (nonLinearStepWork_unit_bound units inputDim)
theorem linearBackward_dx_trace_independent {units inputDim : Nat}
    (act : PostActivation) (params : Params units inputDim)
    (s1 s2 : LinearState units inputDim) (dy1 dy2 : Vector Binary32 units)
    (hh1 : s1.h1 = s2.h1) (hh2 : s1.h2 = s2.h2) :
    (linearBackward act params s1 dy1 dy2).2.dxInstantaneous =
      (linearBackward act params s2 dy1 dy2).2.dxInstantaneous := by
  unfold linearBackward linearBackwardCosted
  simp only [CostedWith.bind_val, CostedWith.pure_val]
  rw [hh1, hh2]
theorem nonLinearBackward_dx_trace_independent {units inputDim : Nat}
    (params : Params units inputDim) (s1 s2 : NonLinearState units inputDim)
    (stepOut : NonLinearStepOutput units) (dy1 dy2 : Vector Binary32 units) :
    (nonLinearBackward params s1 stepOut dy1 dy2).2.dxInstantaneous =
      (nonLinearBackward params s2 stepOut dy1 dy2).2.dxInstantaneous := by
  unfold nonLinearBackward nonLinearBackwardCosted
  simp only [CostedWith.bind_val, CostedWith.pure_val]
theorem spatialTemporalBoundary_enforced {units inputDim : Nat}
    (act : PostActivation) (params : Params units inputDim)
    (s1 s2 : LinearState units inputDim) (nl1 nl2 : NonLinearState units inputDim)
    (stepOut : NonLinearStepOutput units) (dy1 dy2 : Vector Binary32 units) :
    let lb := (linearBackward act params s1 dy1 dy2).2
    let nlb := (nonLinearBackward params nl1 stepOut dy1 dy2).2
    lb.stopGradientOnPrevState = true ∧ lb.temporalCreditToInput = false ∧
      nlb.stopGradientOnPrevState = true ∧ nlb.temporalCreditToInput = false ∧
      (s1.h1 = s2.h1 → s1.h2 = s2.h2 →
        (linearBackward act params s1 dy1 dy2).2.dxInstantaneous =
          (linearBackward act params s2 dy1 dy2).2.dxInstantaneous) ∧
      (nonLinearBackward params nl1 stepOut dy1 dy2).2.dxInstantaneous =
        (nonLinearBackward params nl2 stepOut dy1 dy2).2.dxInstantaneous :=
  ⟨(linearBackward act params s1 dy1 dy2).2.stopGradientEnforced,
   (linearBackward act params s1 dy1 dy2).2.instantaneousOnly,
   (nonLinearBackward params nl1 stepOut dy1 dy2).2.stopGradientEnforced,
   (nonLinearBackward params nl1 stepOut dy1 dy2).2.instantaneousOnly,
   fun hh1 hh2 => linearBackward_dx_trace_independent act params s1 s2 dy1 dy2 hh1 hh2,
   nonLinearBackward_dx_trace_independent params nl1 nl2 stepOut dy1 dy2⟩
private theorem twenty64_val : numerical64 twenty64 = 20 :=
  b64q _ 1 5629499534213120 (-48) rfl (by norm_num)
private theorem forty64_val : numerical64 forty64 = 40 :=
  b64q _ 1 5629499534213120 (-47) rfl (by norm_num)
private theorem exp_neg_forty_le : Real.exp (-40 : ℝ) ≤ 1 / 1000000000000 := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]) 40
  rw [← Real.exp_nat_mul, show ((40 : Nat) : ℝ) * 1 = 40 by norm_num] at hp
  rw [Real.exp_neg, show (1 / 1000000000000 : ℝ) = (1000000000000 : ℝ)⁻¹ by norm_num]
  exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (le_trans (by norm_num) hp)
private theorem round64_self (x : Binary64) (hx : x.Finite) :
    roundNearestEven Format.binary64 ((numerical64 x : ℝ)) = ((numerical64 x : ℝ)) :=
  roundNearestEven_exact Format.binary64 (decoded64 x) (canonical64 x hx).2.1
private theorem round64_one : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
  have h := round64_self one64 (by decide); rw [one64_val] at h; simpa using h
private theorem b64_div_unit_bounds (num den : Binary64) (hNumF : num.Finite) (hDenF : den.Finite)
    (hNum0 : 0 ≤ numerical64 num) (hDen1 : 1 ≤ numerical64 den)
    (hLe : numerical64 num ≤ numerical64 den) :
    (num.div den).Finite ∧ 0 ≤ numerical64 (num.div den) ∧ numerical64 (num.div den) ≤ 1 ∧
      |((numerical64 (num.div den) : ℝ)) - ((numerical64 num : ℝ)) / ((numerical64 den : ℝ))| ≤
        1 / 34359738368 := by
  have hDenPos : (0 : ℚ) < numerical64 den := lt_of_lt_of_le (by norm_num) hDen1
  have hDivQ : |numerical64 num / numerical64 den| ≤ 65536 := by
    rw [abs_of_nonneg (div_nonneg hNum0 (le_of_lt hDenPos))]
    exact le_trans ((div_le_one hDenPos).mpr hLe) (by norm_num)
  have hDiv := binary64_div_finite_error num den hNumF hDenF (ne_of_gt hDenPos) hDivQ
  have hR := binary64_div_roundNearestEven num den hNumF hDenF (ne_of_gt hDenPos) hDiv.1
  have hNumR0 : (0 : ℝ) ≤ ((numerical64 num : ℝ)) := by exact_mod_cast hNum0
  have hDenRPos : (0 : ℝ) < ((numerical64 den : ℝ)) := by exact_mod_cast hDenPos
  have hLeR : ((numerical64 num : ℝ)) ≤ ((numerical64 den : ℝ)) := by exact_mod_cast hLe
  have hLo := roundNearestEven_mono Format.binary64 (div_nonneg hNumR0 (le_of_lt hDenRPos))
  have hHi := roundNearestEven_mono Format.binary64 ((div_le_one hDenRPos).mpr hLeR)
  rw [roundNearestEven_zero] at hLo; rw [round64_one] at hHi
  have hErr : |((numerical64 (num.div den) : ℝ)) - ((numerical64 num : ℝ)) /
      ((numerical64 den : ℝ))| ≤ 1 / 34359738368 := by
    have := rat_abs_le hDiv.2; simpa [Rat.cast_sub, Rat.cast_div] using this
  exact ⟨hDiv.1, real_le_rat (by rw [Rat.cast_zero, hR]; exact hLo),
    real_le_rat (by rw [Rat.cast_one, hR]; exact hHi), hErr⟩
private theorem frac_div_err (a b A B ea eb : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hA0 : 0 ≤ A) (hAle : A ≤ B) (hea : |a - A| ≤ ea) (heb : |b - B| ≤ eb) :
    |a / b - A / B| ≤ ea + eb := by
  have hbPos : 0 < b := by linarith
  have hBPos : 0 < B := by linarith
  have hEq : a / b - A / B = ((a - A) * B - A * (b - B)) / (b * B) := by
    field_simp [ne_of_gt hbPos, ne_of_gt hBPos]; ring
  rw [hEq, abs_div, abs_of_pos (mul_pos hbPos hBPos), div_le_iff₀ (mul_pos hbPos hBPos)]
  have h1 : |(a - A) * B - A * (b - B)| ≤ |a - A| * B + A * |b - B| := by
    have ht := abs_sub ((a - A) * B) (A * (b - B))
    rw [abs_mul, abs_mul, abs_of_pos hBPos, abs_of_nonneg hA0] at ht; exact ht
  have h2 : |a - A| * B + A * |b - B| ≤ (ea + eb) * B := by
    have hEa := mul_le_mul_of_nonneg_right hea (le_of_lt hBPos)
    have hEb := mul_le_mul hAle heb (abs_nonneg _) (le_of_lt hBPos)
    linarith
  have hEaEb : 0 ≤ ea + eb := by linarith [abs_nonneg (a - A), abs_nonneg (b - B)]
  have h3 : (ea + eb) * B ≤ (ea + eb) * (b * B) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hEaEb
  linarith
private theorem b64_one_add_pos (e : Binary64) (heF : e.Finite) (hePos : 0 < numerical64 e)
    (heHi : ((numerical64 e : ℝ)) ≤ 2) :
    (one64.add e).Finite ∧ 1 ≤ numerical64 (one64.add e) ∧
      numerical64 e ≤ numerical64 (one64.add e) ∧
      |((numerical64 (one64.add e) : ℝ)) - (1 + ((numerical64 e : ℝ)))| ≤ 1 / 137438953472 := by
  have heRPos : (0 : ℝ) < ((numerical64 e : ℝ)) := by exact_mod_cast hePos
  have hAdd := b64_add_err one64 e (by decide) heF 1 ((numerical64 e : ℝ)) 0 0
    (by rw [one64_val]; simp) (by simp)
    (by rw [one64_val]; push_cast; rw [abs_of_pos (by linarith)]; linarith)
  have hR := binary64_add_roundNearestEven one64 e (by decide) heF hAdd.1
  rw [one64_val] at hR; push_cast at hR
  have hGe1 := roundNearestEven_mono Format.binary64
    (by linarith : (1 : ℝ) ≤ 1 + ((numerical64 e : ℝ)))
  rw [round64_one] at hGe1
  have hGeE := roundNearestEven_mono Format.binary64
    (by linarith : ((numerical64 e : ℝ)) ≤ 1 + ((numerical64 e : ℝ)))
  rw [round64_self e heF] at hGeE
  refine ⟨hAdd.1, real_le_rat (by rw [Rat.cast_one, hR]; exact hGe1),
    real_le_rat (by rw [hR]; exact hGeE), ?_⟩
  simpa using hAdd.2
theorem sigmoidWide64_finite_bounds_and_error (x : Binary64) (hfin : x.Finite) :
    (sigmoidWide64 x).Finite ∧ 0 ≤ numerical64 (sigmoidWide64 x) ∧
      numerical64 (sigmoidWide64 x) ≤ 1 ∧
      |((numerical64 (sigmoidWide64 x) : ℝ)) - realSigmoid ((numerical64 x : ℝ))| ≤
        1 / 100000000 := by
  unfold sigmoidWide64
  simp only [binary64_finite_not_nan x hfin, Bool.false_eq_true, ↓reduceIte]
  have hlt40 := numerical64_less x forty64 hfin (by decide)
  rw [forty64_val] at hlt40
  by_cases hHi : numerical64 x < 40
  · simp only [show x.less forty64 = true by rw [hlt40, decide_eq_true_eq]; exact hHi,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hNeg40F : forty64.negate.Finite := negate64_finite forty64 (by decide)
    have hNeg40V : numerical64 forty64.negate = -40 := by
      rw [numerical64_negate forty64 (by decide), forty64_val]
    have hgtM40 := numerical64_less forty64.negate x hNeg40F hfin
    rw [hNeg40V] at hgtM40
    by_cases hLo : -40 < numerical64 x
    · simp only [show forty64.negate.less x = true by rw [hgtM40, decide_eq_true_eq]; exact hLo,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hlt0 := numerical64_less x zero64 hfin (by decide)
      rw [zero64_val] at hlt0
      by_cases hNeg : numerical64 x < 0
      · simp only [show x.less zero64 = true by rw [hlt0, decide_eq_true_eq]; exact hNeg,
          ↓reduceIte]
        have hExp := expWide64_rel_error x hfin (by linarith) (by linarith)
        set e := expWide64 x
        have hExLt1 : Real.exp ((numerical64 x : ℝ)) < 1 :=
          Real.exp_lt_one_iff.mpr (by exact_mod_cast hNeg)
        have heErr : |((numerical64 e : ℝ)) - Real.exp ((numerical64 x : ℝ))| ≤ 1 / 1000000000 :=
          le_trans hExp.2.2 (by nlinarith [Real.exp_pos ((numerical64 x : ℝ))])
        have heHi : ((numerical64 e : ℝ)) ≤ 2 := by have := abs_le.mp heErr; linarith
        have hDen := b64_one_add_pos e hExp.1 hExp.2.1 heHi
        set d := one64.add e
        have hDiv := b64_div_unit_bounds e d hExp.1 hDen.1 (le_of_lt hExp.2.1) hDen.2.1 hDen.2.2.1
        have hdErr : |((numerical64 d : ℝ)) - (1 + Real.exp ((numerical64 x : ℝ)))| ≤
            1 / 1000000000 + 1 / 137438953472 := by
          have := abs_le.mp hDen.2.2.2; have := abs_le.mp heErr
          rw [abs_le]; constructor <;> linarith
        have hFrac := frac_div_err ((numerical64 e : ℝ)) ((numerical64 d : ℝ))
          (Real.exp ((numerical64 x : ℝ))) (1 + Real.exp ((numerical64 x : ℝ)))
          (1 / 1000000000) (1 / 1000000000 + 1 / 137438953472)
          (by exact_mod_cast hDen.2.1) (by linarith [Real.exp_pos ((numerical64 x : ℝ))])
          (le_of_lt (Real.exp_pos _)) (by linarith) heErr hdErr
        rw [realSigmoid_eq_exp_div]
        exact ⟨hDiv.1, hDiv.2.1, hDiv.2.2.1, le_trans (abs_tri hDiv.2.2.2 hFrac) (by norm_num)⟩
      · simp only [show x.less zero64 = false by rw [hlt0, decide_eq_false_iff_not]; exact hNeg,
          Bool.false_eq_true, ↓reduceIte]
        have hNegV := numerical64_negate x hfin
        have hExp := expWide64_rel_error x.negate (negate64_finite x hfin)
          (by rw [hNegV]; linarith) (by rw [hNegV]; linarith)
        set e := expWide64 x.negate
        have hExLe1 : Real.exp (-((numerical64 x : ℝ))) ≤ 1 := by
          have hx0 : (0 : ℝ) ≤ ((numerical64 x : ℝ)) := by exact_mod_cast (not_lt.mp hNeg)
          exact Real.exp_le_one_iff.mpr (by linarith)
        have heErr : |((numerical64 e : ℝ)) - Real.exp (-((numerical64 x : ℝ)))| ≤
            1 / 1000000000 := by
          have hE := hExp.2.2; rw [hNegV] at hE; push_cast at hE
          exact le_trans hE (by nlinarith [Real.exp_pos (-((numerical64 x : ℝ)))])
        have heHi : ((numerical64 e : ℝ)) ≤ 2 := by have := abs_le.mp heErr; linarith
        have hDen := b64_one_add_pos e hExp.1 hExp.2.1 heHi
        set d := one64.add e
        have hDiv := b64_div_unit_bounds one64 d (by decide) hDen.1
          (by rw [one64_val]; norm_num) hDen.2.1 (by rw [one64_val]; exact hDen.2.1)
        have hdErr : |((numerical64 d : ℝ)) - (1 + Real.exp (-((numerical64 x : ℝ))))| ≤
            1 / 1000000000 + 1 / 137438953472 := by
          have := abs_le.mp hDen.2.2.2; have := abs_le.mp heErr
          rw [abs_le]; constructor <;> linarith
        have hFrac := frac_div_err ((numerical64 one64 : ℝ)) ((numerical64 d : ℝ))
          1 (1 + Real.exp (-((numerical64 x : ℝ)))) 0 (1 / 1000000000 + 1 / 137438953472)
          (by exact_mod_cast hDen.2.1) (by linarith [Real.exp_pos (-((numerical64 x : ℝ)))])
          (by norm_num) (by linarith [Real.exp_pos (-((numerical64 x : ℝ)))])
          (by rw [one64_val]; simp) hdErr
        rw [realSigmoid_eq_div]
        exact ⟨hDiv.1, hDiv.2.1, hDiv.2.2.1, le_trans (abs_tri hDiv.2.2.2 hFrac) (by norm_num)⟩
    · simp only [show forty64.negate.less x = false by
        rw [hgtM40, decide_eq_false_iff_not]; exact hLo, Bool.not_false, ↓reduceIte]
      rw [zero64_val]; refine ⟨by decide, by norm_num, by norm_num, ?_⟩
      push_cast; rw [zero_sub, abs_neg, abs_of_pos (realSigmoid_pos _), realSigmoid_eq_exp_div]
      have hxLe : ((numerical64 x : ℝ)) ≤ -40 := by exact_mod_cast (not_lt.mp hLo)
      have hDivLe : Real.exp ((numerical64 x : ℝ)) / (1 + Real.exp ((numerical64 x : ℝ))) ≤
          Real.exp ((numerical64 x : ℝ)) := by
        rw [div_le_iff₀ (by linarith [Real.exp_pos ((numerical64 x : ℝ))])]
        nlinarith [Real.exp_pos ((numerical64 x : ℝ))]
      linarith [hDivLe, Real.exp_le_exp.mpr hxLe, exp_neg_forty_le]
  · simp only [show x.less forty64 = false by rw [hlt40, decide_eq_false_iff_not]; exact hHi,
      Bool.not_false, ↓reduceIte]
    rw [one64_val]; refine ⟨by decide, by norm_num, by norm_num, ?_⟩
    push_cast; rw [abs_of_pos (by linarith [realSigmoid_lt_one ((numerical64 x : ℝ))]),
      realSigmoid_eq_div]
    have hxGe : (40 : ℝ) ≤ ((numerical64 x : ℝ)) := by exact_mod_cast (not_lt.mp hHi)
    have hExpPos := Real.exp_pos (-((numerical64 x : ℝ)))
    have hDiff : 1 - 1 / (1 + Real.exp (-((numerical64 x : ℝ)))) ≤
        Real.exp (-((numerical64 x : ℝ))) := by
      have hEq : 1 - 1 / (1 + Real.exp (-((numerical64 x : ℝ)))) =
          Real.exp (-((numerical64 x : ℝ))) / (1 + Real.exp (-((numerical64 x : ℝ)))) := by
        field_simp [ne_of_gt (by linarith : 0 < 1 + Real.exp (-((numerical64 x : ℝ))))]; ring
      rw [hEq, div_le_iff₀ (by linarith)]; nlinarith
    linarith [hDiff, Real.exp_le_exp.mpr (by linarith : -((numerical64 x : ℝ)) ≤ -40),
      exp_neg_forty_le]
private theorem expm1NegWide_le_one (x : Binary64) (hfin : x.Finite) (hnn : 0 ≤ numerical64 x) :
    numerical64 (expm1NegWide x) ≤ 1 := by
  have hNotNeg : x.less zero64 = false := by
    rw [numerical64_less _ _ hfin (by decide), zero64_val, decide_eq_false_iff_not]; linarith
  have hErr := expm1NegWide_error x hfin hnn
  unfold expm1NegWide
  simp only [binary64_finite_not_nan x hfin, hNotNeg, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hZero : isZero64 x = true
  · simp only [hZero, ↓reduceIte, zero64_val]; norm_num
  · simp only [Bool.eq_false_iff.mpr hZero, Bool.false_eq_true, ↓reduceIte]
    have hltQ := numerical64_less x quarter64 hfin (by decide)
    rw [b64q quarter64 1 4503599627370496 (-54) rfl (by norm_num : _ = (1 / 4 : ℚ))] at hltQ
    by_cases hSmall : numerical64 x < 1 / 4
    · have hEq : expm1NegWide x = x.mul (Portable.expm1Series x.negate) := by
        unfold expm1NegWide
        simp only [binary64_finite_not_nan x hfin, hNotNeg, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, Bool.eq_false_iff.mpr hZero,
          show x.less quarter64 = true by rw [hltQ, decide_eq_true_eq]; exact hSmall]
      simp only [show x.less quarter64 = true by rw [hltQ, decide_eq_true_eq]; exact hSmall,
        ↓reduceIte]
      rw [hEq] at hErr
      have hxR : ((numerical64 x : ℝ)) < 1 / 4 := by
        have h := (Rat.cast_lt (K := ℝ)).mpr hSmall; norm_num at h; exact h
      have hExpGe : (3 / 4 : ℝ) ≤ Real.exp (-((numerical64 x : ℝ))) := by
        linarith [Real.add_one_le_exp (-((numerical64 x : ℝ)))]
      have h1 := (abs_le.mp hErr.2.2.2).2
      exact real_le_rat (by push_cast; linarith)
    · simp only [show x.less quarter64 = false by
        rw [hltQ, decide_eq_false_iff_not]; exact hSmall, Bool.false_eq_true, ↓reduceIte]
      have hlt40 := numerical64_less x forty64 hfin (by decide)
      rw [forty64_val] at hlt40
      by_cases hMid40 : numerical64 x < 40
      · have hEq : expm1NegWide x = one64.sub (expWide64 x.negate) := by
          unfold expm1NegWide
          simp only [binary64_finite_not_nan x hfin, hNotNeg, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, Bool.eq_false_iff.mpr hZero,
            show x.less quarter64 = false by rw [hltQ, decide_eq_false_iff_not]; exact hSmall,
            show x.less forty64 = true by rw [hlt40, decide_eq_true_eq]; exact hMid40]
        simp only [show x.less forty64 = true by rw [hlt40, decide_eq_true_eq]; exact hMid40,
          ↓reduceIte]
        rw [hEq] at hErr
        have hNegV := numerical64_negate x hfin
        have hExp := expWide64_rel_error x.negate (negate64_finite x hfin)
          (by rw [hNegV]; linarith) (by rw [hNegV]; linarith)
        have hR := binary64_sub_roundNearestEven one64 (expWide64 x.negate) (by decide) hExp.1
          hErr.1
        rw [one64_val] at hR; push_cast at hR
        have hPosR : (0 : ℝ) < ((numerical64 (expWide64 x.negate) : ℝ)) := by
          exact_mod_cast hExp.2.1
        have hLe := roundNearestEven_mono Format.binary64
          (by linarith : (1 : ℝ) - ((numerical64 (expWide64 x.negate) : ℝ)) ≤ 1)
        rw [round64_one] at hLe
        exact real_le_rat (by rw [Rat.cast_one, hR]; exact hLe)
      · simp only [show x.less forty64 = false by
          rw [hlt40, decide_eq_false_iff_not]; exact hMid40, Bool.false_eq_true, ↓reduceIte,
          one64_val]
        norm_num
private theorem exp_neg_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hOne : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have hExpLe1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hDiff : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have h2 : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -(v - u) ≤ 0)]
    rw [hDiff]; nlinarith [Real.exp_pos (-u)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (by linarith)]
    linarith [hOne a b ha hab]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonneg (by linarith)]
    linarith [hOne b a hb hba]
private theorem tanhMagnitudeWide64_bounds_and_error (a : Binary64) (hfin : a.Finite)
    (hnn : 0 ≤ numerical64 a) :
    (tanhMagnitudeWide64 a).Finite ∧ 0 ≤ numerical64 (tanhMagnitudeWide64 a) ∧
      numerical64 (tanhMagnitudeWide64 a) ≤ 1 ∧
      |((numerical64 (tanhMagnitudeWide64 a) : ℝ)) - realTanh ((numerical64 a : ℝ))| ≤
        3 / 100000000 := by
  unfold tanhMagnitudeWide64
  have hlt20 := numerical64_less a twenty64 hfin (by decide)
  rw [twenty64_val] at hlt20
  by_cases hLt : numerical64 a < 20
  · simp only [show a.less twenty64 = true by rw [hlt20, decide_eq_true_eq]; exact hLt,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have haR0 : (0 : ℝ) ≤ ((numerical64 a : ℝ)) := by exact_mod_cast hnn
    have haR20 : ((numerical64 a : ℝ)) < 20 := by exact_mod_cast hLt
    have hu := b64_mul_nonneg two64 a (by decide) hfin (by rw [two64_val]; norm_num) haR0
      (by rw [two64_val]; push_cast; linarith)
    set u := two64.mul a
    have hu0Q : 0 ≤ numerical64 u := real_le_rat (by rw [Rat.cast_zero]; exact hu.2.1)
    have huErr : |((numerical64 u : ℝ)) - 2 * ((numerical64 a : ℝ))| ≤ 1 / 137438953472 := by
      have h := hu.2.2; rw [two64_val] at h; push_cast at h; exact h
    have he := expm1NegWide_error u hu.1 hu0Q
    have heLe1 := expm1NegWide_le_one u hu.1 hu0Q
    set e := expm1NegWide u
    have hLip := exp_neg_lipschitz hu.2.1 (by linarith : (0 : ℝ) ≤ 2 * ((numerical64 a : ℝ)))
    have heExact : |((numerical64 e : ℝ)) - (1 - Real.exp (-(2 * ((numerical64 a : ℝ)))))| ≤
        1 / 100000000 + 1 / 137438953472 := by
      have h1 := abs_le.mp he.2.2.2; have h2 := abs_le.mp hLip; have h3 := abs_le.mp huErr
      rw [abs_le]; constructor <;> linarith
    have heLe1R : ((numerical64 e : ℝ)) ≤ 1 := by exact_mod_cast heLe1
    have he0R : (0 : ℝ) ≤ ((numerical64 e : ℝ)) := by exact_mod_cast he.2.1
    have hSub := b64_sub_err two64 e (by decide) he.1 2 ((numerical64 e : ℝ)) 0 0
      (by rw [two64_val]; simp) (by simp)
      (by rw [two64_val]; push_cast; rw [abs_of_nonneg (by linarith)]; linarith)
    set d := two64.sub e
    have hdR := binary64_sub_roundNearestEven two64 e (by decide) he.1 hSub.1
    rw [two64_val] at hdR; push_cast at hdR
    have hdGe1 := roundNearestEven_mono Format.binary64
      (by linarith : (1 : ℝ) ≤ 2 - ((numerical64 e : ℝ)))
    rw [round64_one] at hdGe1
    have hdGe1Q : 1 ≤ numerical64 d := real_le_rat (by rw [Rat.cast_one, hdR]; exact hdGe1)
    have hDiv := b64_div_unit_bounds e d he.1 hSub.1 he.2.1 hdGe1Q (le_trans heLe1 hdGe1Q)
    have hdExact : |((numerical64 d : ℝ)) - (1 + Real.exp (-(2 * ((numerical64 a : ℝ)))))| ≤
        1 / 100000000 + 2 / 137438953472 := by
      have h1 := abs_le.mp hSub.2; have h2 := abs_le.mp heExact
      rw [abs_le]; constructor <;> linarith
    have hExpPos := Real.exp_pos (-(2 * ((numerical64 a : ℝ))))
    have hExpLe1 : Real.exp (-(2 * ((numerical64 a : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hFrac := frac_div_err ((numerical64 e : ℝ)) ((numerical64 d : ℝ))
      (1 - Real.exp (-(2 * ((numerical64 a : ℝ))))) (1 + Real.exp (-(2 * ((numerical64 a : ℝ)))))
      (1 / 100000000 + 1 / 137438953472) (1 / 100000000 + 2 / 137438953472)
      (by exact_mod_cast hdGe1Q) (by linarith) (by linarith) (by linarith) heExact hdExact
    rw [realTanh_eq_neg_exp]
    exact ⟨hDiv.1, hDiv.2.1, hDiv.2.2.1, le_trans (abs_tri hDiv.2.2.2 hFrac) (by norm_num)⟩
  · simp only [show a.less twenty64 = false by rw [hlt20, decide_eq_false_iff_not]; exact hLt,
      Bool.not_false, ↓reduceIte, one64_val]
    refine ⟨by decide, by norm_num, by norm_num, ?_⟩
    push_cast; rw [abs_of_pos (by linarith [(realTanh_bounds ((numerical64 a : ℝ))).2]),
      realTanh_eq_neg_exp]
    have haGe : (20 : ℝ) ≤ ((numerical64 a : ℝ)) := by exact_mod_cast (not_lt.mp hLt)
    have hExpPos := Real.exp_pos (-(2 * ((numerical64 a : ℝ))))
    have hDiff : 1 - (1 - Real.exp (-(2 * ((numerical64 a : ℝ))))) /
        (1 + Real.exp (-(2 * ((numerical64 a : ℝ))))) ≤
        2 * Real.exp (-(2 * ((numerical64 a : ℝ)))) := by
      have hEq : 1 - (1 - Real.exp (-(2 * ((numerical64 a : ℝ))))) /
          (1 + Real.exp (-(2 * ((numerical64 a : ℝ))))) =
          2 * Real.exp (-(2 * ((numerical64 a : ℝ)))) /
            (1 + Real.exp (-(2 * ((numerical64 a : ℝ))))) := by
        field_simp [ne_of_gt (by linarith : 0 < 1 + Real.exp (-(2 * ((numerical64 a : ℝ)))))]; ring
      rw [hEq, div_le_iff₀ (by linarith)]; nlinarith
    linarith [hDiff, Real.exp_le_exp.mpr (by linarith : -(2 * ((numerical64 a : ℝ))) ≤ -40),
      exp_neg_forty_le]
theorem tanhWide64_finite_bounds_and_error (x : Binary64) (hfin : x.Finite) :
    (tanhWide64 x).Finite ∧ -1 ≤ numerical64 (tanhWide64 x) ∧
      numerical64 (tanhWide64 x) ≤ 1 ∧
      |((numerical64 (tanhWide64 x) : ℝ)) - realTanh ((numerical64 x : ℝ))| ≤
        3 / 100000000 := by
  unfold tanhWide64
  simp only [binary64_finite_not_nan x hfin, Bool.false_eq_true, ↓reduceIte]
  by_cases hZero : isZero64 x = true
  · simp only [hZero, ↓reduceIte, zero64_val]
    have hx0 : numerical64 x = 0 := by
      have hm0 : x.magnitude = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hZero)
      have hq := numerical64_units x hfin
      rw [show Conversion.magnitudeUnits64 x = 0 by simp [Conversion.magnitudeUnits64, hm0]] at hq
      simpa using hq
    rw [hx0]; refine ⟨by decide, by norm_num, by norm_num, ?_⟩
    unfold realTanh; simp; norm_num
  · simp only [Bool.eq_false_iff.mpr hZero, Bool.false_eq_true, ↓reduceIte]
    have hAbsF := abs64_finite x hfin
    have hAbsV := numerical64_abs64 x hfin
    have hMag := tanhMagnitudeWide64_bounds_and_error (abs64 x) hAbsF
      (by rw [hAbsV]; exact abs_nonneg _)
    set mag := tanhMagnitudeWide64 (abs64 x)
    have hlt0 := numerical64_less x zero64 hfin (by decide)
    rw [zero64_val] at hlt0
    by_cases hNeg : numerical64 x < 0
    · simp only [show x.less zero64 = true by rw [hlt0, decide_eq_true_eq]; exact hNeg,
        ↓reduceIte]
      have hNegF := negate64_finite mag hMag.1
      have hNegV := numerical64_negate mag hMag.1
      have hAbsNeg : ((numerical64 (abs64 x) : ℝ)) = -((numerical64 x : ℝ)) := by
        rw [hAbsV, abs_of_neg hNeg]; push_cast; rfl
      have hErr := hMag.2.2.2
      rw [hAbsNeg, realTanh_odd] at hErr
      refine ⟨hNegF, by rw [hNegV]; linarith [hMag.2.2.1], by rw [hNegV]; linarith [hMag.2.1], ?_⟩
      rw [hNegV]; push_cast
      rw [show -((numerical64 mag : ℝ)) - realTanh ((numerical64 x : ℝ)) =
        -(((numerical64 mag : ℝ)) - -realTanh ((numerical64 x : ℝ))) by ring, abs_neg]
      exact hErr
    · simp only [show x.less zero64 = false by rw [hlt0, decide_eq_false_iff_not]; exact hNeg,
        Bool.false_eq_true, ↓reduceIte]
      have hAbsPos : ((numerical64 (abs64 x) : ℝ)) = ((numerical64 x : ℝ)) := by
        rw [hAbsV, abs_of_nonneg (not_lt.mp hNeg)]
      have hErr := hMag.2.2.2; rw [hAbsPos] at hErr
      exact ⟨hMag.1, by linarith [hMag.2.1], hMag.2.2.1, hErr⟩
theorem finite32Format_decode_refuses_nonfinite (raw : Binary32) (suffix : List UInt8)
    (hNonFin : ¬ raw.Finite) :
    finite32Format.decode (binary32Format.encode raw ++ suffix) = none := by
  unfold finite32Format Checkpoint.Format.filterMap Finite32.admit
  dsimp only; rw [binary32Format_boundedExact.exact.lawful raw suffix]
  simp only [Bind.bind, Option.bind_some, dite_eq_right hNonFin, Option.bind_none]
private theorem flatMap_binary32_length :
    ∀ ws : List Binary32, (ws.flatMap binary32Format.encode).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, flatMap_binary32_length ws]
    have hw : (binary32Format.encode w).length = 4 := Checkpoint.Codec.binary32Codec_length w
    omega
private def matrixToWords {units inputDim : Nat} (m : Vector (Vector Finite32 inputDim) units) :
    List Binary32 :=
  m.toList.flatMap fun row => row.toList.map Finite32.value
private theorem matrixToWords_spec {units inputDim : Nat}
    (m : Vector (Vector Finite32 inputDim) units) :
    (finiteMatrixFormat units inputDim).encode m =
      (matrixToWords m).flatMap binary32Format.encode ∧
    (matrixToWords m).length = units * inputDim ∧
    ∀ w ∈ matrixToWords m, w.Finite := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [finiteMatrixFormat, Checkpoint.Format.vector, finite32Format,
      Checkpoint.Format.filterMap, matrixToWords, List.flatMap_assoc, List.flatMap_map]
  · unfold matrixToWords
    have hRow : ∀ rows : List (Vector Finite32 inputDim),
        (rows.flatMap fun row => row.toList.map Finite32.value).length =
          rows.length * inputDim := by
      intro rows; induction rows with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, Vector.length_toList,
          List.length_cons, ih, Nat.succ_mul]
        omega
    rw [hRow m.toList, Vector.length_toList]
  · intro w hw
    simp only [matrixToWords, List.mem_flatMap, List.mem_map] at hw
    rcases hw with ⟨_, _, ⟨f, _, rfl⟩⟩
    exact f.finite
private def paramsToWords {units inputDim : Nat} (p : Params units inputDim) : List Binary32 :=
  p.nuLog.toList.map Bounded32.value ++ p.thetaLog.toList.map Bounded32.value ++
    matrixToWords p.wx1 ++ matrixToWords p.wx2
private theorem paramsToWords_spec {units inputDim : Nat} (p : Params units inputDim) :
    (paramsFormat units inputDim).encode p = (paramsToWords p).flatMap binary32Format.encode ∧
    (paramsToWords p).length = 2 * units + 2 * (units * inputDim) ∧
    ∀ w ∈ paramsToWords p, w.Finite := by
  have h1 := matrixToWords_spec p.wx1; have h2 := matrixToWords_spec p.wx2
  refine ⟨?_, ?_, ?_⟩
  · simp only [paramsFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
      Checkpoint.Format.pair, Checkpoint.Format.vector, nuLogParamFormat, thetaLogParamFormat,
      paramsToWords, List.flatMap_append, List.flatMap_map, h1.1, h2.1, List.append_assoc]
  · simp only [paramsToWords, List.length_append, List.length_map, Vector.length_toList,
      h1.2.1, h2.2.1]; omega
  · intro w hw
    simp only [paramsToWords, List.mem_append, List.mem_map] at hw
    rcases hw with (((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | hx) | hx)
    · exact x.legal.1
    · exact x.legal.1
    · exact h1.2.2 w hx
    · exact h2.2.2 w hx
private def linearStateToWords {units inputDim : Nat} (s : LinearState units inputDim) :
    List Binary32 :=
  s.h1.toList.map Finite32.value ++ s.h2.toList.map Finite32.value ++
    s.dNu1.toList.map Finite32.value ++ s.dNu2.toList.map Finite32.value ++
    s.dTheta1.toList.map Finite32.value ++ s.dTheta2.toList.map Finite32.value ++
    matrixToWords s.dWxDiag ++ matrixToWords s.dWxCross
private theorem linearStateToWords_spec {units inputDim : Nat} (s : LinearState units inputDim) :
    (linearStateFormat units inputDim).encode s =
      (linearStateToWords s).flatMap binary32Format.encode ∧
    (linearStateToWords s).length = 6 * units + 2 * (units * inputDim) ∧
    ∀ w ∈ linearStateToWords s, w.Finite := by
  have h1 := matrixToWords_spec s.dWxDiag; have h2 := matrixToWords_spec s.dWxCross
  refine ⟨?_, ?_, ?_⟩
  · simp only [linearStateFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
      Checkpoint.Format.pair, Checkpoint.Format.vector, finite32Format, linearStateToWords,
      List.flatMap_append, List.flatMap_map, h1.1, h2.1, List.append_assoc]
  · simp only [linearStateToWords, List.length_append, List.length_map, Vector.length_toList,
      h1.2.1, h2.2.1]; omega
  · intro w hw
    simp only [linearStateToWords, List.mem_append, List.mem_map] at hw
    rcases hw with (((((((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) |
      ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | hx) | hx)
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact h1.2.2 w hx
    · exact h2.2.2 w hx
private def nonLinearStateToWords {units inputDim : Nat} (s : NonLinearState units inputDim) :
    List Binary32 :=
  s.h1.toList.map Finite32.value ++ s.h2.toList.map Finite32.value ++
    s.dNu1.toList.map Finite32.value ++ s.dNu2.toList.map Finite32.value ++
    s.dTheta1.toList.map Finite32.value ++ s.dTheta2.toList.map Finite32.value ++
    matrixToWords s.dWx11 ++ matrixToWords s.dWx21 ++
    matrixToWords s.dWx12 ++ matrixToWords s.dWx22
private theorem nonLinearStateToWords_spec {units inputDim : Nat}
    (s : NonLinearState units inputDim) :
    (nonLinearStateFormat units inputDim).encode s =
      (nonLinearStateToWords s).flatMap binary32Format.encode ∧
    (nonLinearStateToWords s).length = 6 * units + 4 * (units * inputDim) ∧
    ∀ w ∈ nonLinearStateToWords s, w.Finite := by
  have h1 := matrixToWords_spec s.dWx11; have h2 := matrixToWords_spec s.dWx21
  have h3 := matrixToWords_spec s.dWx12; have h4 := matrixToWords_spec s.dWx22
  refine ⟨?_, ?_, ?_⟩
  · simp only [nonLinearStateFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
      Checkpoint.Format.pair, Checkpoint.Format.vector, finite32Format, nonLinearStateToWords,
      List.flatMap_append, List.flatMap_map, h1.1, h2.1, h3.1, h4.1, List.append_assoc]
  · simp only [nonLinearStateToWords, List.length_append, List.length_map, Vector.length_toList,
      h1.2.1, h2.2.1, h3.2.1, h4.2.1]; omega
  · intro w hw
    simp only [nonLinearStateToWords, List.mem_append, List.mem_map] at hw
    rcases hw with (((((((((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) |
      ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | hx) | hx) | hx) | hx)
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact x.finite
    · exact h1.2.2 w hx
    · exact h2.2.2 w hx
    · exact h3.2.2 w hx
    · exact h4.2.2 w hx
private theorem format_refuses_nonfinite_words {α : Type} (fmt : Checkpoint.Format α)
    (hCan : fmt.Canonical) (toWords : α → List Binary32) (n : Nat)
    (hEnc : ∀ x, fmt.encode x = (toWords x).flatMap binary32Format.encode)
    (hLen : ∀ x, (toWords x).length = n) (hFin : ∀ x w, w ∈ toWords x → w.Finite)
    (words : List Binary32) (hwLen : words.length = n) (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      fmt.decode (words.flatMap binary32Format.encode ++ suffix) = none) ∧
    (∀ (spec : Checkpoint.EnvelopeSpec), spec.maxPayloadBytes = 4 * n →
      let payload := words.flatMap binary32Format.encode
      let header := Checkpoint.envelopeHeaderFormat.encode
        ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩
      Checkpoint.decodeEnvelopeExact spec fmt (header ++ payload) = .error .invalidPayload) := by
  have hRaw : ∀ suffix : List UInt8,
      fmt.decode (words.flatMap binary32Format.encode ++ suffix) = none := by
    intro suffix
    cases hDec : fmt.decode (words.flatMap binary32Format.encode ++ suffix) with
    | none => rfl
    | some found =>
      obtain ⟨x, rest⟩ := found
      have hBytes := hCan _ x rest hDec
      rw [hEnc x] at hBytes
      have hL := Checkpoint.Format.decodeInto_lawful binary32Format_boundedExact.exact.lawful
        words suffix []
      have hR := Checkpoint.Format.decodeInto_lawful binary32Format_boundedExact.exact.lawful
        (toWords x) rest []
      rw [hwLen, hBytes] at hL
      rw [hLen x] at hR
      rw [hL] at hR
      simp only [List.reverse_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hR
      obtain ⟨w, hwMem, hwNonFin⟩ := hBad
      exact False.elim (hwNonFin (hFin x w (hR.1 ▸ hwMem)))
  refine ⟨hRaw, fun spec hMax => ?_⟩
  dsimp only
  set payload := words.flatMap binary32Format.encode
  have hPayLen : payload.length = spec.maxPayloadBytes := by
    rw [flatMap_binary32_length, hwLen, hMax]
  let env : Checkpoint.Envelope spec := ⟨payload, Nat.le_of_eq hPayLen⟩
  have hEnvFmt := (Checkpoint.envelopeFormat_exact spec).lawful env []
  have hEnvBytes := (Checkpoint.decodeEnvelopeBytes_ok_iff spec
    ((Checkpoint.envelopeFormat spec).encode env ++ []) env []).mpr hEnvFmt
  have hEncEq : (Checkpoint.envelopeFormat spec).encode env ++ [] =
      Checkpoint.envelopeHeaderFormat.encode
        ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩ ++ payload := by
    simp only [Checkpoint.envelopeFormat, Checkpoint.admittedEnvelopeHeaderFormat,
      Checkpoint.Format.filterMap, List.append_nil, env]
  rw [hEncEq] at hEnvBytes
  have hNone : fmt.decode payload = none := by simpa [payload] using hRaw []
  simp [Checkpoint.decodeEnvelopeExact, hEnvBytes, Checkpoint.decodeEnvelopePayloadExact,
    env, hNone, bind, Except.bind]
theorem linearCheckpoint_refuses_nonfinite (units inputDim : Nat)
    (words : List Binary32) (hLen : words.length = linearCheckpointWords units inputDim)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      (linearCheckpointFormat units inputDim).decode
        (words.flatMap binary32Format.encode ++ suffix) = none) ∧
    (∀ (fits : linearCheckpointMaxBytes units inputDim < 2 ^ 32),
      let payload := words.flatMap binary32Format.encode
      let header := Checkpoint.envelopeHeaderFormat.encode
        ⟨1, linearCheckpointSchemaTag, payload.length.toUInt32⟩
      Checkpoint.decodeEnvelopeExact (linearEnvelopeSpec units inputDim fits)
        (linearCheckpointFormat units inputDim) (header ++ payload) =
        .error .invalidPayload) := by
  have h := format_refuses_nonfinite_words (linearCheckpointFormat units inputDim)
    (linearCheckpointFormat_boundedExact units inputDim).exact.canonical
    (fun cp => paramsToWords cp.1 ++ linearStateToWords cp.2)
    (linearCheckpointWords units inputDim)
    (fun cp => by
      simp only [linearCheckpointFormat, Checkpoint.Format.pair, List.flatMap_append,
        (paramsToWords_spec cp.1).1, (linearStateToWords_spec cp.2).1])
    (fun cp => by
      simp only [List.length_append, (paramsToWords_spec cp.1).2.1,
        (linearStateToWords_spec cp.2).2.1, linearCheckpointWords]; omega)
    (fun cp w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact (paramsToWords_spec cp.1).2.2 w h1
      · exact (linearStateToWords_spec cp.2).2.2 w h2)
    words hLen hBad
  exact ⟨h.1, fun fits => h.2 (linearEnvelopeSpec units inputDim fits) rfl⟩
theorem nonLinearCheckpoint_refuses_nonfinite (units inputDim : Nat)
    (words : List Binary32) (hLen : words.length = nonLinearCheckpointWords units inputDim)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      (nonLinearCheckpointFormat units inputDim).decode
        (words.flatMap binary32Format.encode ++ suffix) = none) ∧
    (∀ (fits : nonLinearCheckpointMaxBytes units inputDim < 2 ^ 32),
      let payload := words.flatMap binary32Format.encode
      let header := Checkpoint.envelopeHeaderFormat.encode
        ⟨1, nonLinearCheckpointSchemaTag, payload.length.toUInt32⟩
      Checkpoint.decodeEnvelopeExact (nonLinearEnvelopeSpec units inputDim fits)
        (nonLinearCheckpointFormat units inputDim) (header ++ payload) =
        .error .invalidPayload) := by
  have h := format_refuses_nonfinite_words (nonLinearCheckpointFormat units inputDim)
    (nonLinearCheckpointFormat_boundedExact units inputDim).exact.canonical
    (fun cp => paramsToWords cp.1 ++ nonLinearStateToWords cp.2)
    (nonLinearCheckpointWords units inputDim)
    (fun cp => by
      simp only [nonLinearCheckpointFormat, Checkpoint.Format.pair, List.flatMap_append,
        (paramsToWords_spec cp.1).1, (nonLinearStateToWords_spec cp.2).1])
    (fun cp => by
      simp only [List.length_append, (paramsToWords_spec cp.1).2.1,
        (nonLinearStateToWords_spec cp.2).2.1, nonLinearCheckpointWords]; omega)
    (fun cp w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact (paramsToWords_spec cp.1).2.2 w h1
      · exact (nonLinearStateToWords_spec cp.2).2.2 w h2)
    words hLen hBad
  exact ⟨h.1, fun fits => h.2 (nonLinearEnvelopeSpec units inputDim fits) rfl⟩
def EnvelopeExactBundle {α : Type} (spec : Checkpoint.EnvelopeSpec)
    (payload : Checkpoint.Format α) (envFmt : Checkpoint.Format α) : Prop :=
  payload.Exact ∧ envFmt.Exact ∧
    (∀ x : α, Checkpoint.decodeEnvelopeExact spec payload
      (Checkpoint.encodeEnvelope spec payload x) = .ok x) ∧
    (∀ bytes x, Checkpoint.decodeEnvelopeExact spec payload bytes = .ok x →
      bytes = Checkpoint.encodeEnvelope spec payload x)
theorem linearEnvelope_exact (units inputDim : Nat)
    (fits : linearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    EnvelopeExactBundle (linearEnvelopeSpec units inputDim fits)
      (linearCheckpointFormat units inputDim)
      (linearEnvelopeFormat units inputDim fits) := by
  let hBe := linearCheckpointFormat_boundedExact units inputDim
  have hFits : hBe.bounds.maxBytes ≤ (linearEnvelopeSpec units inputDim fits).maxPayloadBytes :=
    Nat.le_of_eq (linearCheckpointFormat_maxBytes units inputDim)
  exact ⟨hBe.exact, (linearEnvelopeFormat_boundedExact units inputDim fits).exact,
    fun cp => Checkpoint.decodeEnvelopeExact_roundtrip _ hBe hFits cp,
    fun bytes cp h => Checkpoint.decodeEnvelopeExact_canonical _ hBe hFits bytes cp h⟩
theorem nonLinearEnvelope_exact (units inputDim : Nat)
    (fits : nonLinearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    EnvelopeExactBundle (nonLinearEnvelopeSpec units inputDim fits)
      (nonLinearCheckpointFormat units inputDim)
      (nonLinearEnvelopeFormat units inputDim fits) := by
  let hBe := nonLinearCheckpointFormat_boundedExact units inputDim
  have hFits : hBe.bounds.maxBytes ≤ (nonLinearEnvelopeSpec units inputDim fits).maxPayloadBytes :=
    Nat.le_of_eq (nonLinearCheckpointFormat_maxBytes units inputDim)
  exact ⟨hBe.exact, (nonLinearEnvelopeFormat_boundedExact units inputDim fits).exact,
    fun cp => Checkpoint.decodeEnvelopeExact_roundtrip _ hBe hFits cp,
    fun bytes cp h => Checkpoint.decodeEnvelopeExact_canonical _ hBe hFits bytes cp h⟩
private theorem safeBoundedSubStep32_retains_nonfinite {range : Interval32}
    (current : Bounded32 range) (grad stepSize : Binary32)
    (hNonFin : ¬ grad.Finite ∨ ¬ stepSize.Finite ∨
      ¬ (Conversion.narrow
          ((Conversion.widen current.value).sub
            ((Conversion.widen stepSize).mul (Conversion.widen grad)))).Finite) :
    safeBoundedSubStep32 current grad stepSize = current := by
  unfold safeBoundedSubStep32
  rcases hNonFin with hG | hS | hNext
  · simp [decide_eq_false hG]
  · simp [decide_eq_false hS]
  · by_cases hGuard : (!decide grad.Finite || !decide stepSize.Finite) = true
    · simp [hGuard]
    · simp [hGuard, decide_eq_false hNext]
private theorem safeSubStep32_retains_nonfinite (current grad stepSize : Binary32)
    (hNonFin : ¬ grad.Finite ∨ ¬ stepSize.Finite ∨
      ¬ (Conversion.narrow
          ((Conversion.widen current).sub
            ((Conversion.widen stepSize).mul (Conversion.widen grad)))).Finite) :
    safeSubStep32 current grad stepSize = current := by
  unfold safeSubStep32
  rcases hNonFin with hG | hS | hNext
  · simp [decide_eq_false hG]
  · simp [decide_eq_false hS]
  · by_cases hGuard : (!decide grad.Finite || !decide stepSize.Finite) = true
    · simp [hGuard]
    · simp [hGuard, decide_eq_false hNext]
private theorem vector_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp
theorem applyParamUpdate_nonfinite_retains_nuLog_thetaLog {units inputDim : Nat}
    (params : Params units inputDim) (grad : ParamGrad units inputDim)
    (stepSize : Binary32) (i : Fin units) :
    ((¬ (grad.dNuLog.get i).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen (params.nuLog.get i).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen (grad.dNuLog.get i))))).Finite) →
      (applyParamUpdate params grad stepSize).nuLog.get i = params.nuLog.get i) ∧
    ((¬ (grad.dThetaLog.get i).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen (params.thetaLog.get i).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen (grad.dThetaLog.get i))))).Finite) →
      (applyParamUpdate params grad stepSize).thetaLog.get i = params.thetaLog.get i) := by
  constructor
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn]
    exact safeBoundedSubStep32_retains_nonfinite (params.nuLog.get i) (grad.dNuLog.get i) stepSize h
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn]
    exact safeBoundedSubStep32_retains_nonfinite
      (params.thetaLog.get i) (grad.dThetaLog.get i) stepSize h
theorem applyParamUpdate_nonfinite_retains_wx {units inputDim : Nat}
    (params : Params units inputDim) (grad : ParamGrad units inputDim)
    (stepSize : Binary32) (i : Fin units) (j : Fin inputDim) :
    ((¬ ((grad.dWx1.get i).get j).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen ((params.wx1.get i).get j).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen ((grad.dWx1.get i).get j))))).Finite) →
      ((applyParamUpdate params grad stepSize).wx1.get i).get j = (params.wx1.get i).get j) ∧
    ((¬ ((grad.dWx2.get i).get j).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen ((params.wx2.get i).get j).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen ((grad.dWx2.get i).get j))))).Finite) →
      ((applyParamUpdate params grad stepSize).wx2.get i).get j = (params.wx2.get i).get j) := by
  constructor
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn, safeSubStepFinite32]
    cases hp : (params.wx1.get i).get j with
    | mk v hf =>
      rw [hp] at h
      simp only [Finite32.mk.injEq]
      exact safeSubStep32_retains_nonfinite v ((grad.dWx1.get i).get j) stepSize h
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn, safeSubStepFinite32]
    cases hp : (params.wx2.get i).get j with
    | mk v hf =>
      rw [hp] at h
      simp only [Finite32.mk.injEq]
      exact safeSubStep32_retains_nonfinite v ((grad.dWx2.get i).get j) stepSize h
end AcornVerif.V2.DiagonalRtu
