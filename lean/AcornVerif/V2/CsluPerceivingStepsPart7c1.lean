module

public import AcornVerif.V2.CsluPerceivingStepsPart4a

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluZeroObs

theorem perc_step3_dg_dv (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s3 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h3 : PercInv3 seed a0 rPos s3)
    (rec1 : Acorn.Cslu.RecState) (fwdG fwdV : Array Binary32)
    (hDyn : rec1.dyn = s3.mem.dyn)
    (hFwdG : ∀ i, i < 16 →
      getB32 fwdG i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
    (hFwdV : ∀ i, i < 16 → (getB32 fwdV i).Finite ∧ |numerical32 (getB32 fwdV i)| ≤ 102 / 1000) :
    ∀ i, i < 16 →
    let g := getB32 fwdG i
    let v := getB32 fwdV i
    let h := getB32 rec1.dyn.hCur i
    let g64 := Conversion.widen (admit32 g)
    let v64 := Conversion.widen (admit32 v)
    let h64 := Conversion.widen (admit32 h)
    let dg := admit32 (Conversion.narrow
      (((v64.sub h64).mul g64).mul (PortableTrig.one64.sub g64)))
    let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
    dg.Finite ∧ |numerical32 dg| ≤ 35 / 1000 ∧
    dv.Finite ∧ 0 ≤ numerical32 dv ∧ numerical32 dv ≤ g0Val i + 1 / 100000 := by
  intro i hi; dsimp only
  have hGF : (getB32 fwdG i).Finite := by rw [hFwdG i hi]; exact unitAct32_gate_init_fin i hi
  have hGVal : numerical32 (getB32 fwdG i) = g0Val i := by rw [hFwdG i hi]; rfl
  have hG := g0Val_all_bounds i hi
  have hGU : g0Val i ≤ 1 / 2 := hG.2.2
  have hG0NN : 0 ≤ g0Val i := by linarith only [hG.1]
  have hVF := (hFwdV i hi).1
  have hVB := (hFwdV i hi).2
  have hHF : (getB32 rec1.dyn.hCur i).Finite := by
    rw [hDyn]; exact (h3.hCur_props i hi).1
  have hHB : |numerical32 (getB32 rec1.dyn.hCur i)| ≤ 26 / 1000 := by
    rw [hDyn]; linarith only [(h3.hCur_props i hi).2.1, hGU]
  rw [admit32_of_finite _ hGF, admit32_of_finite _ hVF, admit32_of_finite _ hHF]
  have hWG := Conversion.widen_finite _ hGF
  have hWV := Conversion.widen_finite _ hVF
  have hWH := Conversion.widen_finite _ hHF
  have hWGV : numerical64 (Conversion.widen (getB32 fwdG i)) = g0Val i :=
    (numerical_widen_exact _ hGF).trans hGVal
  have hWVV := numerical_widen_exact _ hVF
  have hWHV := numerical_widen_exact _ hHF
  have hA := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen (getB32 fwdG i))
    one64_finite hWG (by rw [one64_val, hWGV, abs_le]; constructor <;> linarith only [hG.1, hGU])
  have hVH := binary64_sub_finite_error (Conversion.widen (getB32 fwdV i))
    (Conversion.widen (getB32 rec1.dyn.hCur i)) hWV hWH (by
      rw [hWVV, hWHV]
      have hT := abs_sub (numerical32 (getB32 fwdV i)) (numerical32 (getB32 rec1.dyn.hCur i))
      linarith only [hT, hVB, hHB])
  have hVHB : |numerical64 ((Conversion.widen (getB32 fwdV i)).sub
      (Conversion.widen (getB32 rec1.dyn.hCur i)))| ≤ 129 / 1000 := by
    have h1 := abs_le.mp hVH.2; rw [hWVV, hWHV] at h1
    have h2 := abs_le.mp hVB; have h3' := abs_le.mp hHB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  have hM1 := binary64_mul_finite_error _ _ hVH.1 hWG (by
    rw [abs_mul, hWGV, abs_of_nonneg hG0NN]; nlinarith only [hVHB, hGU, hG.1])
  have hM1B : |numerical64 (((Conversion.widen (getB32 fwdV i)).sub
      (Conversion.widen (getB32 rec1.dyn.hCur i))).mul
      (Conversion.widen (getB32 fwdG i)))| ≤ 65 / 1000 := by
    have h1 := abs_le.mp hM1.2; rw [hWGV] at h1
    have hP : |numerical64 ((Conversion.widen (getB32 fwdV i)).sub
        (Conversion.widen (getB32 rec1.dyn.hCur i))) * g0Val i| ≤ 645 / 10000 := by
      rw [abs_mul, abs_of_nonneg hG0NN]; nlinarith only [hVHB, hGU, hG.1]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hAB : |numerical64 (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))| ≤ 1 := by
    have h1 := abs_le.mp hA.2; rw [one64_val, hWGV] at h1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hG.1, hGU]
  have hM2 := binary64_mul_finite_error _ _ hM1.1 hA.1 (by
    rw [abs_mul]; exact (mul_le_mul hM1B hAB (abs_nonneg _) (by norm_num)).trans (by norm_num))
  set dg64 := (((Conversion.widen (getB32 fwdV i)).sub
    (Conversion.widen (getB32 rec1.dyn.hCur i))).mul (Conversion.widen (getB32 fwdG i))).mul
    (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))
  have hM2B : |numerical64 dg64| ≤ 34 / 1000 := by
    have h1 := abs_le.mp hM2.2
    have hG1G : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
    have h2' := abs_le.mp hA.2; rw [one64_val, hWGV] at h2'
    have hM1E := hM1.2; rw [hWGV] at hM1E
    have hAHi : |numerical64 (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))| ≤
        1 - g0Val i + 1 / 1000000 := by
      rw [abs_le]; constructor <;> linarith only [h2'.1, h2'.2, hG.1, hGU]
    have hM1Hi : |numerical64 (((Conversion.widen (getB32 fwdV i)).sub
        (Conversion.widen (getB32 rec1.dyn.hCur i))).mul
        (Conversion.widen (getB32 fwdG i)))| ≤ (129 / 1000) * g0Val i + 1 / 1000000 := by
      have h1' := abs_sub_abs_le_abs_sub
        (numerical64 (((Conversion.widen (getB32 fwdV i)).sub
          (Conversion.widen (getB32 rec1.dyn.hCur i))).mul (Conversion.widen (getB32 fwdG i))))
        (numerical64 ((Conversion.widen (getB32 fwdV i)).sub
          (Conversion.widen (getB32 rec1.dyn.hCur i))) * g0Val i)
      have hAbsM : |numerical64 ((Conversion.widen (getB32 fwdV i)).sub
          (Conversion.widen (getB32 rec1.dyn.hCur i))) * g0Val i| =
          |numerical64 ((Conversion.widen (getB32 fwdV i)).sub
            (Conversion.widen (getB32 rec1.dyn.hCur i)))| * g0Val i := by
        rw [abs_mul, abs_of_nonneg hG0NN]
      rw [hAbsM] at h1'
      have hMul' := mul_le_mul_of_nonneg_right hVHB hG0NN
      linarith only [h1', hM1E, hMul']
    have hProd : |numerical64 (((Conversion.widen (getB32 fwdV i)).sub
        (Conversion.widen (getB32 rec1.dyn.hCur i))).mul (Conversion.widen (getB32 fwdG i))) *
        numerical64 (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))| ≤
        33 / 1000 := by
      rw [abs_mul]
      have hMul2 := mul_le_mul hM1Hi hAHi (abs_nonneg _) (by linarith only [hG.1])
      have hExp : ((129 / 1000) * g0Val i + 1 / 1000000) *
          (1 - g0Val i + 1 / 1000000) ≤ 33 / 1000 := by
        nlinarith only [hG1G, hG.1, hGU]
      exact hMul2.trans hExp
    have hProd' := abs_le.mp hProd
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hProd'.1, hProd'.2]
  have hDgN := narrow_err_le dg64 hM2.1 0 (1 / 1000000) (by decide) (by decide) (by norm_num)
    (hM2B.trans (by norm_num))
  have hDgB : |numerical32 (admit32 (Conversion.narrow dg64))| ≤ 35 / 1000 := by
    rw [admit32_of_finite _ hDgN.1]
    have h1 := abs_le.mp hDgN.2; have h2' := abs_le.mp hM2B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
  set v2 := (Conversion.widen (getB32 fwdV i)).mul (Conversion.widen (getB32 fwdV i))
  have hV2 := binary64_mul_finite_error _ _ hWV hWV (by
    rw [hWVV, abs_mul]; nlinarith only [hVB, abs_nonneg (numerical32 (getB32 fwdV i))])
  have hV2B : 0 ≤ numerical64 v2 + 1 / 1000000000 ∧ numerical64 v2 ≤ 11 / 1000 := by
    have h1 := abs_le.mp hV2.2; rw [hWVV] at h1
    have hSq0 : 0 ≤ numerical32 (getB32 fwdV i) * numerical32 (getB32 fwdV i) := mul_self_nonneg _
    have hSqHi : numerical32 (getB32 fwdV i) * numerical32 (getB32 fwdV i) ≤ 105 / 10000 := by
      nlinarith only [abs_le.mp hVB]
    constructor <;> linarith only [h1.1, h1.2, hSq0, hSqHi]
  have h1mV2 := binary64_sub_finite_error PortableTrig.one64 v2 one64_finite hV2.1 (by
    rw [one64_val, abs_le]; constructor <;> linarith only [hV2B.1, hV2B.2])
  have h1mB : 98 / 100 ≤ numerical64 (PortableTrig.one64.sub v2) ∧
      numerical64 (PortableTrig.one64.sub v2) ≤ 1 + 1 / 100000000 := by
    have h1 := abs_le.mp h1mV2.2; rw [one64_val] at h1
    constructor <;> linarith only [h1.1, h1.2, hV2B.1, hV2B.2]
  set dv64 := (Conversion.widen (getB32 fwdG i)).mul (PortableTrig.one64.sub v2)
  have hDvM := binary64_mul_finite_error _ _ hWG h1mV2.1 (by
    rw [hWGV, abs_mul, abs_of_nonneg hG0NN, abs_of_nonneg (by linarith only [h1mB.1])]
    nlinarith only [hG.1, hGU, h1mB.2])
  have hDv64B : (98 / 100) * g0Val i - 1 / 100000000 ≤ numerical64 dv64 ∧
      numerical64 dv64 ≤ g0Val i + 1 / 10000000 := by
    have h1 := abs_le.mp hDvM.2; rw [hWGV] at h1
    constructor <;> nlinarith only [h1.1, h1.2, h1mB.1, h1mB.2, hG.1, hGU]
  have hDvN := narrow_err_le dv64 hDvM.1 0 (1 / 1000000) (by decide) (by decide) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [hDv64B.1, hDv64B.2, hG.1, hGU])
  have hDvB : 0 ≤ numerical32 (admit32 (Conversion.narrow dv64)) ∧
      numerical32 (admit32 (Conversion.narrow dv64)) ≤ g0Val i + 1 / 100000 := by
    rw [admit32_of_finite _ hDvN.1]
    have h1 := abs_le.mp hDvN.2
    constructor <;> linarith only [h1.1, h1.2, hDv64B.1, hDv64B.2, hG.1]
  exact ⟨by rw [admit32_of_finite _ hDgN.1]; exact hDgN.1, hDgB,
    by rw [admit32_of_finite _ hDvN.1]; exact hDvN.1, hDvB.1, hDvB.2⟩

end AcornVerif.V2.CsluPerceivingSteps
