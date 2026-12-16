module

public import AcornVerif.V2.CsluRegimeShiftDefs

@[expose] public section

namespace AcornVerif.V2.CsluStreamRegimeShift

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format)
open AcornVerif.Intent.R2A2CapImplementation
  (admit32_of_finite admit32_finite updateBeta32_and_stepSize32_bounds)
open AcornVerif.Intent.R2A2CapImplementation.Internal
  (saturate32_exact ulp32_le_m23 forWire_betaMin forWire_betaMaxBias
    forWire_betaMaxOf_bias forWire_etaOf_bias defaultBetaMin_val etaBias_ln_spec)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.CsluRegimeShift

set_option maxRecDepth 16384 in
private theorem rs_g0Val_lower_k (k : Nat) (_hk : k < 8) :
    (k = 0 → 1 / 2 ≤ g0Val (2 * k)) ∧
    (k = 1 → 26 / 100 ≤ g0Val (2 * k)) ∧
    (k = 2 → 14 / 100 ≤ g0Val (2 * k)) ∧
    (k = 3 → 8 / 100 ≤ g0Val (2 * k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hEq : Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 0) = ⟨0x3f000000⟩ := by decide
    unfold g0Val; rw [hEq]
    change (1 : ℚ) / 2 ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int); norm_num
  · rintro rfl
    have hLt : (⟨0x3e880000⟩ : Binary32).less
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 2)) = true := by decide
    have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit 2)).1
    rw [numerical32_less _ _ (by decide) hF, decide_eq_true_eq] at hLt
    have hV : (26 : ℚ) / 100 ≤ numerical32 ⟨0x3e880000⟩ := by
      change (26 : ℚ) / 100 ≤ (1 : ℚ) * 8912896 * (2 : ℚ) ^ (-25 : Int); norm_num
    exact hV.trans (le_of_lt hLt)
  · rintro rfl
    have hLt : (⟨0x3e100000⟩ : Binary32).less
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 4)) = true := by decide
    have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit 4)).1
    rw [numerical32_less _ _ (by decide) hF, decide_eq_true_eq] at hLt
    have hV : (14 : ℚ) / 100 ≤ numerical32 ⟨0x3e100000⟩ := by
      change (14 : ℚ) / 100 ≤ (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-26 : Int); norm_num
    exact hV.trans (le_of_lt hLt)
  · rintro rfl
    have hLt : (⟨0x3da80000⟩ : Binary32).less
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 6)) = true := by decide
    have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit 6)).1
    rw [numerical32_less _ _ (by decide) hF, decide_eq_true_eq] at hLt
    have hV : (8 : ℚ) / 100 ≤ numerical32 ⟨0x3da80000⟩ := by
      change (8 : ℚ) / 100 ≤ (1 : ℚ) * 11010048 * (2 : ℚ) ^ (-27 : Int); norm_num
    exact hV.trans (le_of_lt hLt)

theorem rs_h6Upper_from_cube (k : Nat) (hk : k < 8) :
    (1 - (g0Val (2 * k) / (124 / 100) - 1 / 100000)) ^ 3 *
        ((160 / 1000) * initGateUpper (2 * k)) + 23 / 10000 ≤ rsH6Upper (2 * k) := by
  have hG0 := g0Val_bounds (2 * k) (by omega) (by omega)
  have hLo := rs_g0Val_lower_k k hk
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hLo.1 rfl
    have hA : 1 - (g0Val 0 / (124 / 100) - 1 / 100000) ≤ 597 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 0 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (64 / 128)) + 23 / 10000 ≤ 20 / 1000; nlinarith
  · have h1 := hLo.2.1 rfl
    have hA : 1 - (g0Val 2 / (124 / 100) - 1 / 100000) ≤ 791 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 2 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (36 / 128)) + 23 / 10000 ≤ 25 / 1000; nlinarith
  · have h1 := hLo.2.2.1 rfl
    have hA : 1 - (g0Val 4 / (124 / 100) - 1 / 100000) ≤ 888 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 4 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (20 / 128)) + 23 / 10000 ≤ 20 / 1000; nlinarith
  · have h1 := hLo.2.2.2 rfl
    have hA : 1 - (g0Val 6 / (124 / 100) - 1 / 100000) ≤ 936 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 6 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (12 / 128)) + 23 / 10000 ≤ 15 / 1000; nlinarith
  · have hA : 1 - (g0Val 8 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 8 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (6 / 128)) + 23 / 10000 ≤ 10 / 1000; nlinarith
  · have hA : 1 - (g0Val 10 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 10 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (4 / 128)) + 23 / 10000 ≤ 8 / 1000; nlinarith
  · have hA : 1 - (g0Val 12 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 12 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (2 / 128)) + 23 / 10000 ≤ 5 / 1000; nlinarith
  · have hA : 1 - (g0Val 14 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 14 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (1 / 128)) + 23 / 10000 ≤ 4 / 1000; nlinarith

def rsH6Abs (i : Nat) : ℚ := min ((570 / 1000) * initGateUpper i) (205 / 1000)

def rsH7Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 2336 / 10000 | 1 => 1920 / 10000 | 2 => 1205 / 10000 | 3 => 765 / 10000
  | 4 => 398 / 10000 | 5 => 269 / 10000 | 6 => 137 / 10000 | _ => 69 / 10000

def rsH8Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 2776 / 10000 | 1 => 2320 / 10000 | 2 => 1573 / 10000 | 3 => 1039 / 10000
  | 4 => 558 / 10000 | 5 => 381 / 10000 | 6 => 196 / 10000 | _ => 99 / 10000

def rsH9Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 3282 / 10000 | 1 => 2781 / 10000 | 2 => 1989 / 10000 | 3 => 1357 / 10000
  | 4 => 748 / 10000 | 5 => 516 / 10000 | 6 => 268 / 10000 | _ => 136 / 10000

def rsF9Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 3811 / 10000 | 1 => 3282 / 10000 | 2 => 2446 / 10000 | 3 => 1717 / 10000
  | 4 => 969 / 10000 | 5 => 674 / 10000 | 6 => 353 / 10000 | _ => 180 / 10000

def rsH8Neg (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 410 / 10000 | 1 => 350 / 10000 | 2 => 266 / 10000 | 3 => 196 / 10000
  | 4 => 126 / 10000 | 5 => 98 / 10000 | 6 => 60 / 10000 | _ => 45 / 10000

def rsH9Neg (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 487 / 10000 | 1 => 417 / 10000 | 2 => 321 / 10000 | 3 => 238 / 10000
  | 4 => 152 / 10000 | 5 => 117 / 10000 | 6 => 70 / 10000 | _ => 51 / 10000

def rsF9Neg (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 874 / 10000 | 1 => 663 / 10000 | 2 => 480 / 10000 | 3 => 345 / 10000
  | 4 => 211 / 10000 | 5 => 158 / 10000 | 6 => 92 / 10000 | _ => 62 / 10000

def rsH7Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 398 / 10000 | 1 => 261 / 10000 | 2 => 183 / 10000 | 3 => 143 / 10000
  | 4 => 114 / 10000 | 5 => 104 / 10000 | 6 => 94 / 10000 | _ => 89 / 10000

def rsH8Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 850 / 10000 | 1 => 565 / 10000 | 2 => 368 / 10000 | 3 => 259 / 10000
  | 4 => 174 / 10000 | 5 => 145 / 10000 | 6 => 115 / 10000 | _ => 100 / 10000

def rsH9Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 1360 / 10000 | 1 => 962 / 10000 | 2 => 631 / 10000 | 3 => 431 / 10000
  | 4 => 266 / 10000 | 5 => 208 / 10000 | 6 => 147 / 10000 | _ => 117 / 10000

def rsF9Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 1890 / 10000 | 1 => 1422 / 10000 | 2 => 961 / 10000 | 3 => 656 / 10000
  | 4 => 390 / 10000 | 5 => 293 / 10000 | 6 => 191 / 10000 | _ => 140 / 10000

theorem sum_rsH6Abs : ∑ k ∈ Finset.range 8, rsH6Abs (2 * k) = 7241 / 12800 := by
  simp [Finset.sum_range_succ, rsH6Abs, initGateUpper]; norm_num

theorem sum_rsH7Abs : ∑ k ∈ Finset.range 8, rsH7Abs (2 * k) = 7099 / 10000 := by
  simp [Finset.sum_range_succ, rsH7Abs]; norm_num

theorem sum_rsH8Abs : ∑ k ∈ Finset.range 8, rsH8Abs (2 * k) = 8942 / 10000 := by
  simp [Finset.sum_range_succ, rsH8Abs]; norm_num

theorem sum_rsH9Abs : ∑ k ∈ Finset.range 8, rsH9Abs (2 * k) = 11077 / 10000 := by
  simp [Finset.sum_range_succ, rsH9Abs]; norm_num

theorem sum_rsF9Neg : ∑ k ∈ Finset.range 8, rsF9Neg (2 * k) = 577 / 2000 := by
  simp [Finset.sum_range_succ, rsF9Neg]; norm_num

theorem sum_rsF9Pos : ∑ k ∈ Finset.range 8, rsF9Pos (2 * k) = 5943 / 10000 := by
  simp [Finset.sum_range_succ, rsF9Pos]; norm_num

theorem sum_rsDrift :
    ∑ k ∈ Finset.range 8,
      ((134 / 10000) * initGateUpper (2 * k) + (24 / 1000) * rsH7Abs (2 * k) +
        (6 / 1000) * rsH8Abs (2 * k) + 7 / 100000) * rsF9Abs (2 * k) ≤ 116 / 10000 := by
  simp [Finset.sum_range_succ, initGateUpper, rsH7Abs, rsH8Abs, rsF9Abs]; norm_num

end AcornVerif.V2.CsluStreamRegimeShift
