module

public import AcornVerif.Intent.R2A2CapImplOps
import AcornVerif.CurrentBackupBounds
public import AcornVerif.PortableExpError
import AcornVerif.PortableLnError

@[expose] public section

namespace AcornVerif.Intent.R2A2CapImplementation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableLnError
open Float.Model (Format)
open AcornVerif.Intent.R2A2CapImplementation.Internal

namespace Internal

theorem exp_zpow_log2_le {x : ℝ} {k : Int} (h : (k : ℝ) * Real.log 2 ≤ x) :
    (2 : ℝ) ^ k ≤ Real.exp x := by
  rw [← PortableExpError.exp_zpow_log2 k]
  exact Real.exp_le_exp.mpr h

theorem exp_le_zpow_log2 {x : ℝ} {k : Int} (h : x ≤ (k : ℝ) * Real.log 2) :
    Real.exp x ≤ (2 : ℝ) ^ k := by
  rw [← PortableExpError.exp_zpow_log2 k]
  exact Real.exp_le_exp.mpr h

private theorem exp_le_ratExpDenom_real {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    Real.exp x + x ^ 6 / 1800 ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 300 := by
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hdiv : ‖(x : ℂ)‖ / ((6 : Nat).succ : ℝ) ≤ 1 / 2 := by
    rw [hnorm]; norm_num; linarith only [hx3]
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := 6) hdiv
  have hreal : |Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)| ≤
      x ^ 6 / ((6 : Nat).factorial : ℝ) * 2 := by
    have hcast :
        (Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) : ℂ) =
          Complex.exp (x : ℂ) - ∑ m ∈ Finset.range 6, (x : ℂ) ^ m / (m.factorial : ℂ) := by
      push_cast; rfl
    have h1 :
        ‖((Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ)‖ =
          |Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← h1, Complex.ofReal_sub, hcast, hnorm] at *
    exact hb
  have hsum :
      (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, zero_add]
    ring
  rw [hsum] at hreal
  have hfac : ((6 : Nat).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at hreal
  have hup := (abs_sub_le_iff.mp hreal).1
  linarith only [hup]

private theorem ratExp_le_of_log_approx {eQ yQ : Rat} {δ : ℝ}
    (hLoR : (1 / 16 : ℝ) ≤ (eQ : ℝ)) (hyLo : (-278 / 100 : ℝ) < (yQ : ℝ))
    (hyHi : (yQ : ℝ) < -138 / 100) (hδLe : δ ≤ 1 / 2097152)
    (hδDef : (yQ : ℝ) = Real.log (eQ : ℝ) + δ) :
    ratExp yQ ≤ eQ := by
  have hePosR : (0 : ℝ) < (eQ : ℝ) := lt_of_lt_of_le (by norm_num) hLoR
  have hLe0 : yQ ≤ 0 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith only [hyHi]
  unfold ratExp
  rw [ite_eq_left hLe0]
  let x : Rat := -yQ
  have hxLo : (138 / 100 : ℝ) < (x : ℝ) := by
    dsimp only [x]; rw [Rat.cast_neg]; linarith only [hyHi]
  have hxHi : (x : ℝ) < 278 / 100 := by
    dsimp only [x]; rw [Rat.cast_neg]; linarith only [hyLo]
  have hDenomReal := exp_le_ratExpDenom_real (x := (x : ℝ))
    (by linarith only [hxLo]) (by linarith only [hxHi])
  have hExpNeg : Real.exp (x : ℝ) = (eQ : ℝ)⁻¹ * Real.exp (-δ) := by
    have hEq : (x : ℝ) = -Real.log (eQ : ℝ) + (-δ) := by
      dsimp only [x]; rw [Rat.cast_neg, hδDef]; ring
    rw [hEq, Real.exp_add, Real.exp_neg, Real.exp_log hePosR]
  have hExpNegδ : 1 - 1 / 1048576 ≤ Real.exp (-δ) := by
    have h1 := Real.add_one_le_exp (-δ)
    linarith only [h1, hδLe]
  have hInvLe : (eQ : ℝ)⁻¹ ≤ 16 := by
    rw [inv_le_comm₀ hePosR (by norm_num : (0 : ℝ) < 16)]
    linarith only [hLoR]
  have hExpNegLo : (eQ : ℝ)⁻¹ - 16 / 1048576 ≤ Real.exp (x : ℝ) := by
    rw [hExpNeg]
    have hMul := mul_le_mul_of_nonneg_left hExpNegδ (inv_nonneg.mpr hePosR.le)
    have hErr := mul_le_mul_of_nonneg_right hInvLe (by norm_num : (0 : ℝ) ≤ 1 / 1048576)
    linarith only [hMul, hErr]
  have hx6Lo : (6 : ℝ) ≤ (x : ℝ) ^ 6 := by
    have hPow : ((138 / 100 : ℝ)) ^ 6 ≤ (x : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt hxLo) 6
    have hNum : (6 : ℝ) ≤ (138 / 100 : ℝ) ^ 6 := by norm_num
    exact hNum.trans hPow
  have hDenGt : (eQ : ℝ)⁻¹ ≤ (ratExpDenom x : ℝ) := by
    have hCast : (ratExpDenom x : ℝ) =
        1 + (x : ℝ) + (x : ℝ) ^ 2 / 2 + (x : ℝ) ^ 3 / 6 + (x : ℝ) ^ 4 / 24 +
          (x : ℝ) ^ 5 / 120 + (x : ℝ) ^ 6 / 300 := by
      unfold ratExpDenom; push_cast; rfl
    rw [hCast]
    linarith only [hDenomReal, hExpNegLo, hx6Lo]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  have hdPos : (0 : ℝ) < (ratExpDenom x : ℝ) := by
    have h1 : (1 : ℝ) ≤ (ratExpDenom x : ℝ) := by
      exact_mod_cast ratExpDenom_ge_one (x := x) (neg_nonneg.mpr hLe0)
    exact lt_of_lt_of_le zero_lt_one h1
  rw [div_le_iff₀ hdPos]
  have hMul := mul_le_mul_of_nonneg_left hDenGt hePosR.le
  rw [mul_inv_cancel₀ (ne_of_gt hePosR)] at hMul
  exact hMul

private theorem exp_ln_eta_core (e : Binary32) (heFin : e.Finite)
    (hLo : (1 / 16 : ℚ) ≤ numerical32 e) (hHi : numerical32 e ≤ 1 / 4) :
    (Portable.ln e).Finite ∧
      (Portable.exp (Portable.ln e)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln e) ∧
      numerical32 (Portable.ln e) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln e)) - numerical32 e| ≤ 1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln e)) ≤ numerical32 e ∧
      |Real.exp (numerical32 (Portable.ln e) : ℝ) - (numerical32 e : ℝ)| ≤ 1 / 4194304 := by
  have hePos : (0 : ℚ) < numerical32 e := lt_of_lt_of_le (by norm_num) hLo
  have hePosR : (0 : ℝ) < (numerical32 e : ℝ) := Rat.cast_pos.mpr hePos
  have hLoR : (1 / 16 : ℝ) ≤ (numerical32 e : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hLo; push_cast at h; exact h
  have hHiR : (numerical32 e : ℝ) ≤ 1 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hHi; push_cast at h; exact h
  have hLog2 := PortableExpError.log2_bounds
  have hLogLo : (-2773 / 1000 : ℝ) < Real.log (numerical32 e : ℝ) := by
    have h1 : Real.log ((1 / 16 : ℝ)) ≤ Real.log (numerical32 e : ℝ) :=
      Real.log_le_log (by norm_num) hLoR
    have h2 : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    linarith only [h1, h2, hLog2.2]
  have hLogHi : Real.log (numerical32 e : ℝ) < -1386 / 1000 := by
    have h1 : Real.log (numerical32 e : ℝ) ≤ Real.log (1 / 4 : ℝ) :=
      Real.log_le_log hePosR hHiR
    have h2 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    linarith only [h1, h2, hLog2.1]
  have hLn := PortableLnError.ln_error e heFin hePos
  have hLogAbs : |Real.log (numerical32 e : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
    have h4 : (2 : ℝ) ^ (2 : Int) = 4 := by norm_num
    rw [h4, abs_le]
    exact ⟨by linarith only [hLogLo], by linarith only [hLogHi]⟩
  have hUlpLn : ulp Format.binary32 (Real.log (numerical32 e : ℝ)) ≤ (2 : ℝ) ^ (-21 : Int) :=
    ulp32_le_m21 hLogAbs
  let δ : ℝ := (numerical32 (Portable.ln e) : ℝ) - Real.log (numerical32 e : ℝ)
  have hδAbs : |δ| ≤ 1 / 2097152 := by
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have hU := ulp_pos Format.binary32 (Real.log (numerical32 e : ℝ))
    have h21 : (2 : ℝ) ^ (-21 : Int) = 1 / 2097152 := by norm_num
    exact hLn.2.1.trans ((mul_le_mul_of_nonneg_right hC hU.le).trans (by
      rw [← h21]; simpa using hUlpLn))
  have hδB := abs_le.mp hδAbs
  have hLnLoR : (-278 / 100 : ℝ) < (numerical32 (Portable.ln e) : ℝ) := by
    have h1 := hδB.1; dsimp only [δ] at h1; linarith only [hLogLo, h1]
  have hLnHiR : (numerical32 (Portable.ln e) : ℝ) < -138 / 100 := by
    have h1 := hδB.2; dsimp only [δ] at h1; linarith only [hLogHi, h1]
  have hLnLoQ : (-4 : ℚ) ≤ numerical32 (Portable.ln e) := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith only [hLnLoR]
  have hLnHiQ : numerical32 (Portable.ln e) ≤ -1 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith only [hLnHiR]
  have hBelowOvf : (Portable.ln e).key ≤ 0x42b17217 :=
    key_le_expMax_of_nonpos hLn.1 (le_trans hLnHiQ (by norm_num))
  have hExp := PortableExpError.exp_error (Portable.ln e) hLn.1 hBelowOvf
  have hδDef : (numerical32 (Portable.ln e) : ℝ) = Real.log (numerical32 e : ℝ) + δ := by
    dsimp only [δ]; ring
  have hExpSplit :
      Real.exp (numerical32 (Portable.ln e) : ℝ) = (numerical32 e : ℝ) * Real.exp δ := by
    rw [hδDef, Real.exp_add, Real.exp_log hePosR]
  have hExpδ : |Real.exp δ - 1| ≤ 2 * |δ| :=
    Real.abs_exp_sub_one_le (hδAbs.trans (by norm_num))
  have hExpRealDiff :
      |Real.exp (numerical32 (Portable.ln e) : ℝ) - (numerical32 e : ℝ)| ≤ 1 / 4194304 := by
    rw [hExpSplit,
      show (numerical32 e : ℝ) * Real.exp δ - (numerical32 e : ℝ) =
        (numerical32 e : ℝ) * (Real.exp δ - 1) by ring,
      abs_mul, abs_of_pos hePosR]
    have h1 := mul_le_mul hHiR (hExpδ.trans (mul_le_mul_of_nonneg_left hδAbs (by norm_num)))
      (abs_nonneg _) (by norm_num)
    exact h1.trans (by norm_num)
  have hExpAbs : |Real.exp (numerical32 (Portable.ln e) : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) := by
    rw [abs_of_pos (Real.exp_pos _)]
    have h2 := (abs_le.mp hExpRealDiff).2
    have hHalf : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by norm_num
    rw [hHalf]; linarith only [h2, hHiR]
  have hUlpExp : ulp Format.binary32 (Real.exp (numerical32 (Portable.ln e) : ℝ)) ≤
      (2 : ℝ) ^ (-24 : Int) :=
    ulp32_le_m24 hExpAbs
  have hExpErr :
      |(numerical32 (Portable.exp (Portable.ln e)) : ℝ) -
        Real.exp (numerical32 (Portable.ln e) : ℝ)| ≤ 1 / 16777216 := by
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have hU := ulp_pos Format.binary32 (Real.exp (numerical32 (Portable.ln e) : ℝ))
    have h24 : (2 : ℝ) ^ (-24 : Int) = 1 / 16777216 := by norm_num
    exact hExp.2.1.trans ((mul_le_mul_of_nonneg_right hC hU.le).trans (by
      rw [← h24]; simpa using hUlpExp))
  have hTot : |numerical32 (Portable.exp (Portable.ln e)) - numerical32 e| ≤ 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have hTri := abs_add_le
      ((numerical32 (Portable.exp (Portable.ln e)) : ℝ) -
        Real.exp (numerical32 (Portable.ln e) : ℝ))
      (Real.exp (numerical32 (Portable.ln e) : ℝ) - (numerical32 e : ℝ))
    rw [sub_add_sub_cancel] at hTri
    exact hTri.trans ((add_le_add hExpErr hExpRealDiff).trans (by norm_num))
  have hRatLe : ratExp (numerical32 (Portable.ln e)) ≤ numerical32 e :=
    ratExp_le_of_log_approx hLoR hLnLoR hLnHiR hδB.2 hδDef
  exact ⟨hLn.1, hExp.1, hLnLoQ, hLnHiQ, hTot, hRatLe, hExpRealDiff⟩

theorem etaLin_ln_spec :
    (Portable.ln defaultEtaLin).Finite ∧
      (Portable.exp (Portable.ln defaultEtaLin)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln defaultEtaLin) ∧
      numerical32 (Portable.ln defaultEtaLin) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln defaultEtaLin)) - numerical32 defaultEtaLin| ≤
        1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln defaultEtaLin)) ≤ numerical32 defaultEtaLin ∧
      |Real.exp (numerical32 (Portable.ln defaultEtaLin) : ℝ) -
        (numerical32 defaultEtaLin : ℝ)| ≤ 1 / 4194304 :=
  exp_ln_eta_core defaultEtaLin (by decide)
    (by rw [defaultEtaLin_val]; norm_num) (by rw [defaultEtaLin_val]; norm_num)

theorem etaNl_ln_spec :
    (Portable.ln defaultEtaNl).Finite ∧
      (Portable.exp (Portable.ln defaultEtaNl)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln defaultEtaNl) ∧
      numerical32 (Portable.ln defaultEtaNl) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln defaultEtaNl)) - numerical32 defaultEtaNl| ≤
        1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln defaultEtaNl)) ≤ numerical32 defaultEtaNl ∧
      |Real.exp (numerical32 (Portable.ln defaultEtaNl) : ℝ) -
        (numerical32 defaultEtaNl : ℝ)| ≤ 1 / 4194304 :=
  etaLin_ln_spec

theorem etaBias_ln_spec :
    (Portable.ln defaultEtaBias).Finite ∧
      (Portable.exp (Portable.ln defaultEtaBias)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln defaultEtaBias) ∧
      numerical32 (Portable.ln defaultEtaBias) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln defaultEtaBias)) - numerical32 defaultEtaBias| ≤
        1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln defaultEtaBias)) ≤ numerical32 defaultEtaBias ∧
      |Real.exp (numerical32 (Portable.ln defaultEtaBias) : ℝ) -
        (numerical32 defaultEtaBias : ℝ)| ≤ 1 / 4194304 :=
  exp_ln_eta_core defaultEtaBias (by decide)
    (by rw [defaultEtaBias_val]; norm_num) (by rw [defaultEtaBias_val]; norm_num)

private theorem ulp32_le_of_ge_sub {x : ℝ} (hsub : (2 : ℝ) ^ (-126 : Int) ≤ x) :
    ulp Format.binary32 x ≤ x * (2 : ℝ) ^ (-23 : Int) := by
  have hxpos : 0 < x := lt_of_lt_of_le (zpow_pos zero_lt_two (-126)) hsub
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hbm : (-126 : Int) ≤ binade x := by
    have h1 := binade_mono (zpow_pos zero_lt_two (-126)) hsub
    rwa [binade_zpow] at h1
  have hcexp : cexp Format.binary32 x = binade x - 23 := by
    unfold cexp Format.targetExponent Format.binary32
    rw [ite_eq_right hxne]
    change max (binade x + 1 - 24) (-149) = binade x - 23
    omega
  have hbs := (binade_spec x hxne).1
  rw [abs_of_pos hxpos] at hbs
  unfold ulp
  rw [hcexp, sub_eq_add_neg, zpow_add₀ two_ne_zero]
  exact mul_le_mul_of_nonneg_right hbs (zpow_pos zero_lt_two (-23)).le

theorem exp_error_m5_lt_m4 (y5 y4 : Binary32)
    (h5 : |(numerical32 y5 : ℝ) - Real.exp (numerical32 (⟨0xc0a00000⟩ : Binary32) : ℝ)| ≤
      (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
        ulp Format.binary32 (Real.exp (numerical32 (⟨0xc0a00000⟩ : Binary32) : ℝ)))
    (h4 : |(numerical32 y4 : ℝ) - Real.exp (numerical32 (⟨0xc0800000⟩ : Binary32) : ℝ)| ≤
      (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
        ulp Format.binary32 (Real.exp (numerical32 (⟨0xc0800000⟩ : Binary32) : ℝ))) :
    numerical32 y5 < numerical32 y4 := by
  have hx5Val : numerical32 (⟨0xc0a00000⟩ : Binary32) = -5 := by
    change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-21 : Int) = -5; norm_num
  have hx4Val : numerical32 (⟨0xc0800000⟩ : Binary32) = -4 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
  have hLog2 := PortableExpError.log2_bounds
  apply (Rat.cast_lt (K := ℝ)).mp
  have hE5Upper : Real.exp (-5 : ℝ) ≤ 1 / 128 := by
    have h1 := exp_le_zpow_log2 (x := (-5 : ℝ)) (k := (-7 : Int))
      (by push_cast; linarith only [hLog2.2])
    have h7 : (2 : ℝ) ^ (-7 : Int) = 1 / 128 := by norm_num
    rwa [h7] at h1
  have hUlp5 : ulp Format.binary32 (Real.exp (numerical32 (⟨0xc0a00000⟩ : Binary32) : ℝ)) ≤
      (2 : ℝ) ^ (-24 : Int) := by
    rw [hx5Val]; push_cast
    exact ulp32_le_m24
      (show |Real.exp (-5 : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
        rw [abs_of_pos (Real.exp_pos _)]; norm_num; linarith only [hE5Upper])
  have hErr5 := (abs_le.mp (h5.trans (mul_le_mul_of_nonneg_left hUlp5
    (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).2
  have hE4Lower : (1 / 64 : ℝ) ≤ Real.exp (-4 : ℝ) := by
    have h1 := exp_zpow_log2_le (x := (-4 : ℝ)) (k := (-6 : Int))
      (by push_cast; linarith only [hLog2.1])
    have h6 : (2 : ℝ) ^ (-6 : Int) = 1 / 64 := by norm_num
    rwa [h6] at h1
  have hE4Upper : Real.exp (-4 : ℝ) ≤ (2 : ℝ) ^ (-1 : Int) :=
    exp_le_zpow_log2 (x := (-4 : ℝ)) (k := (-1 : Int)) (by push_cast; linarith only [hLog2.2])
  have hUlp4 : ulp Format.binary32 (Real.exp (numerical32 (⟨0xc0800000⟩ : Binary32) : ℝ)) ≤
      (2 : ℝ) ^ (-24 : Int) := by
    rw [hx4Val]; push_cast
    exact ulp32_le_m24
      (show |Real.exp (-4 : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
        rw [abs_of_pos (Real.exp_pos _)]; exact hE4Upper)
  have hErr4 := (abs_le.mp (h4.trans (mul_le_mul_of_nonneg_left hUlp4
    (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).1
  have hSmall :
      (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ 1 / 10000 := by norm_num
  rw [hx5Val] at hErr5; push_cast at hErr5
  rw [hx4Val] at hErr4; push_cast at hErr4
  linarith only [hE5Upper, hE4Lower, hErr5, hErr4, hSmall]

end Internal

theorem forWire_betaMax_eq_ln_eta (w : WireInterface) (b : Acorn.R2A2Cap.Block) :
    let cfg := Config.forWire w
    cfg.betaMaxOf b = Portable.ln (cfg.etaOf b) ∧
      (cfg.betaMaxOf b).Finite ∧
      (Portable.exp (cfg.betaMaxOf b)).Finite ∧
      |numerical32 (Portable.exp (cfg.betaMaxOf b)) - numerical32 (cfg.etaOf b)| ≤ 1 / 1000000 := by
  cases b with
  | linear =>
    dsimp only
    rw [forWire_betaMaxOf_linear, forWire_etaOf_linear]
    exact ⟨rfl, etaLin_ln_spec.1, etaLin_ln_spec.2.1, etaLin_ln_spec.2.2.2.2.1⟩
  | nonlinear =>
    dsimp only
    rw [forWire_betaMaxOf_nonlinear, forWire_etaOf_nonlinear]
    exact ⟨rfl, etaNl_ln_spec.1, etaNl_ln_spec.2.1, etaNl_ln_spec.2.2.2.2.1⟩
  | bias =>
    dsimp only
    rw [forWire_betaMaxOf_bias, forWire_etaOf_bias]
    exact ⟨rfl, etaBias_ln_spec.1, etaBias_ln_spec.2.1, etaBias_ln_spec.2.2.2.2.1⟩

theorem stepSize32_exp_error (w : WireInterface) (b : Acorn.R2A2Cap.Block) (β : Binary32)
    (hFin : β.Finite)
    (hLo : numerical32 (Config.forWire w).betaMin ≤ numerical32 β)
    (hHi : numerical32 β ≤ numerical32 ((Config.forWire w).betaMaxOf b)) :
    (stepSize32 β).Finite ∧
      0 < numerical32 (stepSize32 β) ∧
      |(numerical32 (stepSize32 β) : ℝ) - Real.exp (numerical32 β : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (Real.exp (numerical32 β : ℝ)) := by
  have hMaxHi : numerical32 ((Config.forWire w).betaMaxOf b) ≤ -1 := by
    cases b with
    | linear => rw [forWire_betaMaxOf_linear]; exact etaLin_ln_spec.2.2.2.1
    | nonlinear => rw [forWire_betaMaxOf_nonlinear]; exact etaNl_ln_spec.2.2.2.1
    | bias => rw [forWire_betaMaxOf_bias]; exact etaBias_ln_spec.2.2.2.1
  have hβLo : (-16 : ℚ) ≤ numerical32 β := by
    rw [forWire_betaMin, defaultBetaMin_val] at hLo
    exact hLo
  have hBelowOvf : β.key ≤ 0x42b17217 :=
    key_le_expMax_of_nonpos hFin (le_trans (le_trans hHi hMaxHi) (by norm_num))
  have hExp := PortableExpError.exp_error β hFin hBelowOvf
  have hStepEq : stepSize32 β = Portable.exp β := by
    unfold stepSize32
    rw [admit32_of_finite β hFin, admit32_of_finite (Portable.exp β) hExp.1]
  have hExpPos : (0 : ℚ) < numerical32 (Portable.exp β) := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    have hErr := hExp.2.1
    have hExpLb : (2 : ℝ) ^ (-24 : Int) ≤ Real.exp (numerical32 β : ℝ) := by
      have hLog2 := PortableExpError.log2_bounds
      have hLoR : (-16 : ℝ) ≤ (numerical32 β : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hβLo; push_cast at h; exact h
      exact exp_zpow_log2_le (k := (-24 : Int)) (by push_cast; linarith only [hLoR, hLog2.1])
    have hUlpBound :
        |(numerical32 (Portable.exp β) : ℝ) - Real.exp (numerical32 β : ℝ)| ≤
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
            (Real.exp (numerical32 β : ℝ) * (2 : ℝ) ^ (-23 : Int)) := by
      have hSub : (2 : ℝ) ^ (-126 : Int) ≤ Real.exp (numerical32 β : ℝ) :=
        le_trans (by norm_num) hExpLb
      have hU2 := Internal.ulp32_le_of_ge_sub hSub
      exact hErr.trans (mul_le_mul_of_nonneg_left hU2 (by norm_num))
    have hLoB := (abs_le.mp hUlpBound).1
    have hSmall : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 2 := by norm_num
    have hPosE := Real.exp_pos (numerical32 β : ℝ)
    have hHalf := mul_le_mul_of_nonneg_left hSmall hPosE.le
    linarith only [hLoB, hHalf, hPosE]
  rw [hStepEq]
  exact ⟨hExp.1, hExpPos, hExp.2.1⟩

theorem updateBeta32_and_stepSize32_bounds (w : WireInterface) (b : Acorn.R2A2Cap.Block)
    (β dβ : Binary32) :
    let cfg := Config.forWire w
    let β' := updateBeta32 cfg b β dβ
    β'.Finite ∧
      numerical32 cfg.betaMin ≤ numerical32 β' ∧
      numerical32 β' ≤ numerical32 (cfg.betaMaxOf b) ∧
      (stepSize32 β').Finite ∧
      0 < numerical32 (stepSize32 β') ∧
      numerical32 (stepSize32 β') ≤ numerical32 (cfg.etaOf b) + 1 / 1000000 := by
  intro cfg β'
  have hMinFin : cfg.betaMin.Finite := by
    rw [show cfg.betaMin = defaultBetaMin from forWire_betaMin w]; decide
  have hMaxSpec := forWire_betaMax_eq_ln_eta w b
  have hMaxLo : (-4 : ℚ) ≤ numerical32 (cfg.betaMaxOf b) := by
    cases b with
    | linear => dsimp only [cfg]; rw [forWire_betaMaxOf_linear]; exact etaLin_ln_spec.2.2.1
    | nonlinear => dsimp only [cfg]; rw [forWire_betaMaxOf_nonlinear]; exact etaNl_ln_spec.2.2.1
    | bias => dsimp only [cfg]; rw [forWire_betaMaxOf_bias]; exact etaBias_ln_spec.2.2.1
  have hOrd : numerical32 cfg.betaMin ≤ numerical32 (cfg.betaMaxOf b) := by
    rw [show cfg.betaMin = defaultBetaMin from forWire_betaMin w, defaultBetaMin_val]
    linarith only [hMaxLo]
  have hCl := saturate32_exact cfg.betaMin (cfg.betaMaxOf b)
    ((admit32 β).add (admit32 dβ)) hMinFin hMaxSpec.2.1 hOrd
  have hβ'Fin : β'.Finite := hCl.1
  have hβ'Hi : numerical32 β' ≤ numerical32 (cfg.betaMaxOf b) := hCl.2.2.1
  have hSt := stepSize32_exp_error w b β' hβ'Fin hCl.2.1 hβ'Hi
  have hStepLe : numerical32 (stepSize32 β') ≤ numerical32 (cfg.etaOf b) + 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have hExpMono : Real.exp (numerical32 β' : ℝ) ≤ Real.exp (numerical32 (cfg.betaMaxOf b) : ℝ) :=
      Real.exp_le_exp.mpr ((Rat.cast_le (K := ℝ)).mpr hβ'Hi)
    have hEtaHi : numerical32 (cfg.etaOf b) ≤ 1 / 4 := by
      cases b with
      | linear => dsimp only [cfg]; rw [forWire_etaOf_linear, defaultEtaLin_val]; norm_num
      | nonlinear => dsimp only [cfg]; rw [forWire_etaOf_nonlinear, defaultEtaNl_val]; norm_num
      | bias => dsimp only [cfg]; rw [forWire_etaOf_bias, defaultEtaBias_val]; norm_num
    have hDiffMax :
        |Real.exp (numerical32 (cfg.betaMaxOf b) : ℝ) - (numerical32 (cfg.etaOf b) : ℝ)| ≤
          1 / 4194304 := by
      cases b with
      | linear =>
        dsimp only [cfg]; rw [forWire_betaMaxOf_linear, forWire_etaOf_linear]
        exact etaLin_ln_spec.2.2.2.2.2.2
      | nonlinear =>
        dsimp only [cfg]; rw [forWire_betaMaxOf_nonlinear, forWire_etaOf_nonlinear]
        exact etaNl_ln_spec.2.2.2.2.2.2
      | bias =>
        dsimp only [cfg]; rw [forWire_betaMaxOf_bias, forWire_etaOf_bias]
        exact etaBias_ln_spec.2.2.2.2.2.2
    have hDiffMaxHi := (abs_le.mp hDiffMax).2
    have hHiR : (numerical32 (cfg.etaOf b) : ℝ) ≤ 1 / 4 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hEtaHi; push_cast at h; exact h
    have hExpBetaLeHalf : Real.exp (numerical32 β' : ℝ) ≤ (2 : ℝ) ^ (-1 : Int) := by
      have hHalf : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by norm_num
      rw [hHalf]; linarith only [hExpMono, hDiffMaxHi, hHiR]
    have hUlpBeta :
        ulp Format.binary32 (Real.exp (numerical32 β' : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) :=
      ulp32_le_m24
        (show |Real.exp (numerical32 β' : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
          rw [abs_of_pos (Real.exp_pos _)]; exact hExpBetaLeHalf)
    have hErrBeta : (numerical32 (stepSize32 β') : ℝ) - Real.exp (numerical32 β' : ℝ) ≤
        1 / 16777216 := by
      have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
      have h24 : (2 : ℝ) ^ (-24 : Int) = 1 / 16777216 := by norm_num
      have hB : |(numerical32 (stepSize32 β') : ℝ) - Real.exp (numerical32 β' : ℝ)| ≤
          1 / 16777216 :=
        hSt.2.2.trans ((mul_le_mul_of_nonneg_right hC
          (ulp_pos Format.binary32 _).le).trans (by rw [← h24]; simpa using hUlpBeta))
      exact (abs_le.mp hB).2
    linarith only [hErrBeta, hExpMono, hDiffMaxHi]
  exact ⟨hβ'Fin, hCl.2.1, hβ'Hi, hSt.1, hSt.2.1, hStepLe⟩

theorem stepSize32_strictMono_witness :
    numerical32 (stepSize32 ⟨0xc0a00000⟩) < numerical32 (stepSize32 ⟨0xc0800000⟩) := by
  have hx5Val : numerical32 (⟨0xc0a00000⟩ : Binary32) = -5 := by
    change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-21 : Int) = -5; norm_num
  have hx4Val : numerical32 (⟨0xc0800000⟩ : Binary32) = -4 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
  have h5 := stepSize32_exp_error probeWire .linear ⟨0xc0a00000⟩ (by decide)
    (by rw [forWire_betaMin, defaultBetaMin_val, hx5Val]; norm_num)
    (by
      rw [forWire_betaMaxOf_linear, hx5Val]
      linarith only [etaLin_ln_spec.2.2.1])
  have h4 := stepSize32_exp_error probeWire .linear ⟨0xc0800000⟩ (by decide)
    (by rw [forWire_betaMin, defaultBetaMin_val, hx4Val]; norm_num)
    (by
      rw [forWire_betaMaxOf_linear, hx4Val]
      linarith only [etaLin_ln_spec.2.2.1])
  exact exp_error_m5_lt_m4 _ _ h5.2.2 h4.2.2

theorem updateBeta32_exact (w : WireInterface) (b : Acorn.R2A2Cap.Block) (β dβ : Binary32) :
    let cfg := Config.forWire w
    let raw := (admit32 β).add (admit32 dβ)
    let res := updateBeta32 cfg b β dβ
    (raw.less cfg.betaMin = true → res = cfg.betaMin) ∧
      ((cfg.betaMaxOf b).less raw = true → res = cfg.betaMaxOf b) ∧
      (raw.Finite → numerical32 raw < numerical32 cfg.betaMin → res = cfg.betaMin) ∧
      (raw.Finite → numerical32 (cfg.betaMaxOf b) < numerical32 raw → res = cfg.betaMaxOf b) ∧
      (raw.Finite → numerical32 cfg.betaMin ≤ numerical32 raw →
        numerical32 raw ≤ numerical32 (cfg.betaMaxOf b) → res = raw) := by
  intro cfg raw res
  have hMinFin : cfg.betaMin.Finite := by
    rw [show cfg.betaMin = defaultBetaMin from forWire_betaMin w]; decide
  have hMaxSpec := forWire_betaMax_eq_ln_eta w b
  have hMaxLo : (-4 : ℚ) ≤ numerical32 (cfg.betaMaxOf b) := by
    cases b with
    | linear => dsimp only [cfg]; rw [forWire_betaMaxOf_linear]; exact etaLin_ln_spec.2.2.1
    | nonlinear => dsimp only [cfg]; rw [forWire_betaMaxOf_nonlinear]; exact etaNl_ln_spec.2.2.1
    | bias => dsimp only [cfg]; rw [forWire_betaMaxOf_bias]; exact etaBias_ln_spec.2.2.1
  have hOrd : numerical32 cfg.betaMin ≤ numerical32 (cfg.betaMaxOf b) := by
    rw [show cfg.betaMin = defaultBetaMin from forWire_betaMin w, defaultBetaMin_val]
    linarith only [hMaxLo]
  exact (saturate32_exact cfg.betaMin (cfg.betaMaxOf b) raw hMinFin hMaxSpec.2.1 hOrd).2.2.2

private theorem twoStepBiasNewConst_ne_zero : twoStepBiasNewConst ≠ .zero := by
  intro hEq
  have hTd : (Binary32.one.add ((defaultGamma.mul Binary32.zero).sub Binary32.zero)).project
      ⟨0x43800000⟩ = Binary32.one := by
    decide
  have hZeroStep : admit32 ((defaultMetaStep.mul Binary32.one).mul Binary32.zero) =
      Binary32.zero := by decide
  let cfg := Config.forWire probeWire
  let bInit := updateBeta32 cfg .bias (Portable.ln defaultAlphaInitBias) .zero
  let b0 := updateBeta32 cfg .bias bInit .zero
  have hStepBounds := updateBeta32_and_stepSize32_bounds probeWire .bias bInit .zero
  have haFin : (stepSize32 b0).Finite := hStepBounds.2.2.2.1
  have haPos : (0 : ℚ) < numerical32 (stepSize32 b0) := hStepBounds.2.2.2.2.1
  have haLe : numerical32 (stepSize32 b0) ≤ numerical32 defaultEtaBias + 1 / 1000000 := by
    have h := hStepBounds.2.2.2.2.2
    rwa [forWire_etaOf_bias] at h
  have hAlphaSpec := Internal.exp_ln_eta_core defaultAlphaInitBias (by decide)
    (by rw [defaultAlphaInitBias_val]) (by rw [defaultAlphaInitBias_val]; norm_num)
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  have hAd0 : admit32 Binary32.zero = .zero := admit32_of_finite .zero hZFin
  have hAddZero : ∀ x : Binary32, x.Finite → (-16 : ℚ) ≤ numerical32 x → numerical32 x ≤ -1 →
      (x.add .zero).Finite ∧ numerical32 (x.add .zero) = numerical32 x := by
    intro x hxFin hxLo hxHi
    have hAbs : |numerical32 x + numerical32 Binary32.zero| ≤ 8589934592 := by
      rw [hZVal, add_zero, abs_le]; exact ⟨by linarith only [hxLo], by linarith only [hxHi]⟩
    have hFin := (AcornVerif.CurrentBackupBounds.binary32_rounded_add x .zero hxFin hZFin hAbs).1
    have hRne := binary32_add_roundNearestEven x .zero hxFin hZFin hFin
    rw [hZVal, Rat.cast_zero, add_zero, roundNearestEven_exact32 x hxFin] at hRne
    exact ⟨hFin, Rat.cast_injective hRne⟩
  have hClampLe : ∀ x : Binary32, x.Finite → (-16 : ℚ) ≤ numerical32 x → numerical32 x ≤ -1 →
      numerical32 (updateBeta32 cfg .bias x .zero) ≤ numerical32 x := by
    intro x hxFin hxLo hxHi
    have hAZ := hAddZero x hxFin hxLo hxHi
    have hEx := updateBeta32_exact probeWire .bias x .zero
    dsimp only at hEx
    rw [admit32_of_finite x hxFin, hAd0] at hEx
    by_cases hHiC : numerical32 (cfg.betaMaxOf .bias) < numerical32 (x.add .zero)
    · have hEqC := hEx.2.2.2.1 hAZ.1 hHiC
      change updateBeta32 cfg .bias x .zero = cfg.betaMaxOf .bias at hEqC
      rw [hEqC]; linarith only [hHiC, hAZ.2]
    · have hEqC := hEx.2.2.2.2 hAZ.1
        (by rw [forWire_betaMin, defaultBetaMin_val, hAZ.2]; exact hxLo)
        (not_lt.mp hHiC)
      change updateBeta32 cfg .bias x .zero = x.add .zero at hEqC
      rw [hEqC, hAZ.2]
  have hInitBounds := updateBeta32_and_stepSize32_bounds probeWire .bias
    (Portable.ln defaultAlphaInitBias) .zero
  have hbInitFin : bInit.Finite := hInitBounds.1
  have hbInitLo : (-16 : ℚ) ≤ numerical32 bInit := by
    have h := hInitBounds.2.1
    rwa [forWire_betaMin, defaultBetaMin_val] at h
  have hbInitHi : numerical32 bInit ≤ numerical32 (Portable.ln defaultAlphaInitBias) :=
    hClampLe _ hAlphaSpec.1 (by linarith only [hAlphaSpec.2.2.1]) hAlphaSpec.2.2.2.1
  have hb0Le : numerical32 b0 ≤ numerical32 (Portable.ln defaultAlphaInitBias) :=
    le_trans (hClampLe bInit hbInitFin hbInitLo (le_trans hbInitHi hAlphaSpec.2.2.2.1)) hbInitHi
  have hNotOver : defaultEtaBias.less (stepSize32 b0) = false := by
    have hb0Fin : b0.Finite := hStepBounds.1
    have hb0Key : b0.key ≤ 0x42b17217 :=
      key_le_expMax_of_nonpos hb0Fin (by linarith only [hb0Le, hAlphaSpec.2.2.2.1])
    have hExp := PortableExpError.exp_error b0 hb0Fin hb0Key
    have hStepEq : stepSize32 b0 = Portable.exp b0 := by
      unfold stepSize32
      rw [admit32_of_finite b0 hb0Fin, admit32_of_finite _ hExp.1]
    have haLtEta : numerical32 (stepSize32 b0) ≤ numerical32 defaultEtaBias := by
      rw [hStepEq, defaultEtaBias_val]
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hExpMono : Real.exp (numerical32 b0 : ℝ) ≤
          Real.exp (numerical32 (Portable.ln defaultAlphaInitBias) : ℝ) :=
        Real.exp_le_exp.mpr ((Rat.cast_le (K := ℝ)).mpr hb0Le)
      have hAlphaDiff := (abs_le.mp hAlphaSpec.2.2.2.2.2.2).2
      rw [defaultAlphaInitBias_val] at hAlphaDiff; push_cast at hAlphaDiff
      have hExpLe : Real.exp (numerical32 b0 : ℝ) ≤ 1 / 16 + 1 / 4194304 := by
        linarith only [hExpMono, hAlphaDiff]
      have hUlp : ulp Format.binary32 (Real.exp (numerical32 b0 : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) :=
        ulp32_le_m24
          (show |Real.exp (numerical32 b0 : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
            rw [abs_of_pos (Real.exp_pos _)]; norm_num; linarith only [hExpLe])
      have hErr := (abs_le.mp (hExp.2.1.trans (mul_le_mul_of_nonneg_left hUlp
        (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).2
      have hSmall :
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ 1 / 10000 := by norm_num
      linarith only [hErr, hExpLe, hSmall]
    have hEtaFin : defaultEtaBias.Finite := by decide
    rw [numerical32_less _ _ hEtaFin haFin]
    exact decide_eq_false (not_lt_of_ge haLtEta)
  have hEffPos :
      let eff :=
        if defaultEtaBias.less (stepSize32 b0) then
          admit32 ((stepSize32 b0).mul (admit32 (defaultEtaBias.div (stepSize32 b0))))
        else stepSize32 b0
      eff.Finite ∧ (0 : ℚ) < numerical32 eff ∧ numerical32 eff ≤ 1 := by
    dsimp only
    rw [hNotOver]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [defaultEtaBias_val] at haLe
    exact ⟨haFin, haPos, by linarith only [haLe]⟩
  have hOneFin : Binary32.one.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  let eff :=
    if defaultEtaBias.less (stepSize32 b0) then
      admit32 ((stepSize32 b0).mul (admit32 (defaultEtaBias.div (stepSize32 b0))))
    else stepSize32 b0
  have hMul1Abs : |numerical32 eff * numerical32 Binary32.one| ≤ 512 := by
    rw [hOneVal, mul_one, abs_le]
    exact ⟨by linarith only [hEffPos.2.1], by linarith only [hEffPos.2.2]⟩
  have hMul1 := AcornVerif.CurrentBackupBounds.binary32_rounded_mul
    eff .one hEffPos.1 hOneFin hMul1Abs
  have hMul1Eq : numerical32 (eff.mul .one) = numerical32 eff := by
    have hRne := binary32_mul_roundNearestEven eff .one hEffPos.1 hOneFin hMul1.1
    rw [hOneVal, Rat.cast_one, mul_one, roundNearestEven_exact32 eff hEffPos.1] at hRne
    exact Rat.cast_injective hRne
  have hAdd0Abs : |numerical32 Binary32.zero + numerical32 (eff.mul .one)| ≤ 8589934592 := by
    rw [hZVal, zero_add, hMul1Eq, abs_le]
    exact ⟨by linarith only [hEffPos.2.1], by linarith only [hEffPos.2.2]⟩
  have hAdd0 := AcornVerif.CurrentBackupBounds.binary32_rounded_add
    .zero (eff.mul .one) hZFin hMul1.1 hAdd0Abs
  have hAdd0Eq : numerical32 (Binary32.zero.add (eff.mul .one)) = numerical32 eff := by
    have hRne := binary32_add_roundNearestEven .zero (eff.mul .one) hZFin hMul1.1 hAdd0.1
    rw [hZVal, Rat.cast_zero, zero_add, roundNearestEven_exact32 (eff.mul .one) hMul1.1] at hRne
    exact (Rat.cast_injective hRne).trans hMul1Eq
  have hHiFin : defaultWeightBound.Finite := by decide
  have hLoFin : defaultWeightBound.negate.Finite := by decide
  have hLoVal : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hClampEq :
      (Binary32.zero.add (eff.mul .one)).saturate defaultWeightBound.negate defaultWeightBound =
        Binary32.zero.add (eff.mul .one) :=
    (saturate32_exact defaultWeightBound.negate defaultWeightBound
      (Binary32.zero.add (eff.mul .one)) hLoFin hHiFin
      (by rw [hLoVal, defaultWeightBound_val]; norm_num)).2.2.2.2.2.2.2
      hAdd0.1 (by rw [hLoVal, hAdd0Eq]; linarith only [hEffPos.2.1])
      (by rw [defaultWeightBound_val, hAdd0Eq]; linarith only [hEffPos.2.2])
  have hConstEq : twoStepBiasNewConst =
      (Binary32.zero.add (eff.mul .one)).saturate defaultWeightBound.negate defaultWeightBound := by
    have hb0Eq :
        ((admit32 (((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)).saturate
          defaultBetaMin (Portable.ln defaultEtaBias))).add (admit32 .zero)).saturate
          defaultBetaMin (Portable.ln defaultEtaBias) = b0 := by
      dsimp only [b0, bInit, updateBeta32]
      rw [forWire_betaMin, forWire_betaMaxOf_bias]
    dsimp only [twoStepBiasNewConst, biasStepFormula]
    rw [hTd, hZeroStep, hb0Eq]
  rw [hConstEq, hClampEq] at hEq
  have hNumEq := congrArg numerical32 hEq
  rw [hAdd0Eq, hZVal] at hNumEq
  linarith only [hNumEq, hEffPos.2.1]

theorem r2a2CapWireFactory_twoStep_wBias_changes (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface) (hRew : p1.reward = Binary32.one) :
    let s0 := r2a2CapWireFactory.init w seed
    let s1 := (r2a2CapWireFactory.step w s0 p0).2
    let s2 := (r2a2CapWireFactory.step w s1 p1).2
    s2.head.wBias ≠ s1.head.wBias := by
  intro s0 s1 s2 hEq
  rcases r2a2CapStep_twoStep_wBias_entry w seed p0 p1 hRew with ⟨pa, hs1, hs2⟩
  rw [hEq] at hs2
  rw [hs1] at hs2
  exact twoStepBiasNewConst_ne_zero (Option.some.inj hs2).symm

end AcornVerif.Intent.R2A2CapImplementation
