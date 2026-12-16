module

public import AcornVerif.V2.CsluPerceivingStepsPart4a
public import AcornVerif.V2.CsluZeroObsPart1a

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

theorem perc_step2_dg_dv (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2)
    (rec1 : Acorn.Cslu.RecState) (fwdG fwdV : Array Binary32)
    (hDyn : rec1.dyn = s2.mem.dyn)
    (hFwdG : ∀ i, i < 16 →
      getB32 fwdG i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
    (hFwdV : ∀ i, i < 16 → (getB32 fwdV i).Finite ∧ |numerical32 (getB32 fwdV i)| ≤ 5025 / 100000) :
    ∀ i, i < 16 →
      let g := getB32 fwdG i
      let v := getB32 fwdV i
      let g64 := Conversion.widen (admit32 g)
      let v64 := Conversion.widen (admit32 v)
      let h64 := Conversion.widen (admit32 (getB32 rec1.dyn.hCur i))
      let a64 := PortableTrig.one64.sub g64
      let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      dg.Finite ∧ |numerical32 dg| ≤ 15 / 1000 ∧
      dv.Finite ∧ 0 ≤ numerical32 dv ∧ numerical32 dv ≤ g0Val i + 1 / 100000 := by
  have hW0 : Conversion.widen (admit32 Binary32.zero) = PortableTrig.zero64 := by decide
  intro i hi; dsimp only
  have hGF : (getB32 fwdG i).Finite := by rw [hFwdG i hi]; exact unitAct32_gate_init_fin i hi
  have hGVal : numerical32 (getB32 fwdG i) = g0Val i := by rw [hFwdG i hi]; rfl
  have hG := g0Val_all_bounds i hi
  have hG0NN : 0 ≤ g0Val i := by linarith only [hG.1]
  have hGU : g0Val i ≤ 1 / 2 := hG.2.2
  have hVF := (hFwdV i hi).1
  have hVB := (hFwdV i hi).2
  have hHZ : getB32 rec1.dyn.hCur i = .zero := by rw [hDyn]; exact h2.hCur_zero i
  rw [admit32_of_finite _ hGF, admit32_of_finite _ hVF, hHZ, hW0]
  have hWG := Conversion.widen_finite _ hGF
  have hWV := Conversion.widen_finite _ hVF
  have hWGV : numerical64 (Conversion.widen (getB32 fwdG i)) = g0Val i :=
    (numerical_widen_exact _ hGF).trans hGVal
  have hWVV := numerical_widen_exact _ hVF
  have hA := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen (getB32 fwdG i))
    one64_finite hWG (by rw [one64_val, hWGV, abs_le]; constructor <;> linarith only [hG.1, hGU])
  have hVH := binary64_sub_finite_error (Conversion.widen (getB32 fwdV i)) PortableTrig.zero64
    hWV zero64_finite (by rw [hWVV, zero64_val, sub_zero]; exact hVB.trans (by norm_num))
  have hVHB : |numerical64 ((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64)| ≤
      51 / 1000 := by
    have h1 := abs_le.mp hVH.2; rw [hWVV, zero64_val, sub_zero] at h1
    have h2' := abs_le.mp hVB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
  have hM1 := binary64_mul_finite_error _ _ hVH.1 hWG (by
    rw [abs_mul, hWGV, abs_of_nonneg hG0NN]
    nlinarith only [hVHB, hGU, hG.1])
  have hM1B : |numerical64 (((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64).mul
      (Conversion.widen (getB32 fwdG i)))| ≤ 26 / 1000 := by
    have h1 := abs_le.mp hM1.2; rw [hWGV] at h1
    have hP : |numerical64 ((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64) *
        g0Val i| ≤ 255 / 10000 := by
      rw [abs_mul, abs_of_nonneg hG0NN]; nlinarith only [hVHB, hGU, hG.1]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hAB : |numerical64 (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))| ≤ 1 := by
    have h1 := abs_le.mp hA.2; rw [one64_val, hWGV] at h1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hG.1, hGU]
  have hM2 := binary64_mul_finite_error _ _ hM1.1 hA.1 (by
    rw [abs_mul]; exact (mul_le_mul hM1B hAB (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hM2B : |numerical64 ((((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64).mul
      (Conversion.widen (getB32 fwdG i))).mul
      (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i))))| ≤ 14 / 1000 := by
    have h1 := abs_le.mp hM2.2
    have hG1G : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
    have h2' := abs_le.mp hA.2; rw [one64_val, hWGV] at h2'
    have h3 := abs_le.mp hM1.2; rw [hWGV] at h3
    have hProd : |numerical64 (((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64).mul
        (Conversion.widen (getB32 fwdG i))) *
        numerical64 (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))| ≤
        135 / 10000 := by
      have hAHi : |numerical64 (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))| ≤
          1 - g0Val i + 1 / 1000000 := by
        rw [abs_le]; constructor <;> linarith only [h2'.1, h2'.2, hG.1, hGU]
      have hM1Hi : |numerical64 (((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64).mul
          (Conversion.widen (getB32 fwdG i)))| ≤ (51 / 1000) * g0Val i + 1 / 1000000 := by
        have h1' := abs_sub_abs_le_abs_sub
          (numerical64 (((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64).mul
            (Conversion.widen (getB32 fwdG i))))
          (numerical64 ((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64) * g0Val i)
        have hAbsM : |numerical64 ((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64) *
            g0Val i| = |numerical64 ((Conversion.widen (getB32 fwdV i)).sub
            PortableTrig.zero64)| * g0Val i := by rw [abs_mul, abs_of_nonneg hG0NN]
        rw [hAbsM] at h1'
        have hM1E := hM1.2; rw [hWGV] at hM1E
        have hMul' := mul_le_mul_of_nonneg_right hVHB hG0NN
        linarith only [h1', hM1E, hMul']
      rw [abs_mul]
      have hMul2 := mul_le_mul hM1Hi hAHi (abs_nonneg _) (by linarith only [hG.1])
      have hExp : ((51 / 1000) * g0Val i + 1 / 1000000) *
          (1 - g0Val i + 1 / 1000000) ≤ 135 / 10000 := by
        nlinarith only [hG1G, hG.1, hGU]
      exact hMul2.trans hExp
    have hProd' := abs_le.mp hProd
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hProd'.1, hProd'.2]
  set dg64 := (((Conversion.widen (getB32 fwdV i)).sub PortableTrig.zero64).mul
    (Conversion.widen (getB32 fwdG i))).mul
    (PortableTrig.one64.sub (Conversion.widen (getB32 fwdG i)))
  have hDgN := narrow_err_le dg64 hM2.1 0 (1 / 1000000) (by decide) (by decide) (by norm_num)
    (hM2B.trans (by norm_num))
  have hDgB : |numerical32 (admit32 (Conversion.narrow dg64))| ≤ 15 / 1000 := by
    rw [admit32_of_finite _ hDgN.1]
    have h1 := abs_le.mp hDgN.2; have h2' := abs_le.mp hM2B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
  set v2 := (Conversion.widen (getB32 fwdV i)).mul (Conversion.widen (getB32 fwdV i))
  have hV2 := binary64_mul_finite_error _ _ hWV hWV (by
    rw [hWVV, abs_mul]; nlinarith only [hVB, abs_nonneg (numerical32 (getB32 fwdV i))])
  have hV2B : 0 ≤ numerical64 v2 + 1 / 1000000000 ∧ numerical64 v2 ≤ 3 / 1000 := by
    have h1 := abs_le.mp hV2.2; rw [hWVV] at h1
    have hSq0 : 0 ≤ numerical32 (getB32 fwdV i) * numerical32 (getB32 fwdV i) := mul_self_nonneg _
    have hSqHi : numerical32 (getB32 fwdV i) * numerical32 (getB32 fwdV i) ≤ 26 / 10000 := by
      nlinarith only [abs_le.mp hVB]
    constructor <;> linarith only [h1.1, h1.2, hSq0, hSqHi]
  have h1mV2 := binary64_sub_finite_error PortableTrig.one64 v2 one64_finite hV2.1 (by
    rw [one64_val, abs_le]; constructor <;> linarith only [hV2B.1, hV2B.2])
  have h1mB : 99 / 100 ≤ numerical64 (PortableTrig.one64.sub v2) ∧
      numerical64 (PortableTrig.one64.sub v2) ≤ 1 + 1 / 100000000 := by
    have h1 := abs_le.mp h1mV2.2; rw [one64_val] at h1
    constructor <;> linarith only [h1.1, h1.2, hV2B.1, hV2B.2]
  set dv64 := (Conversion.widen (getB32 fwdG i)).mul (PortableTrig.one64.sub v2)
  have hDvM := binary64_mul_finite_error _ _ hWG h1mV2.1 (by
    rw [hWGV, abs_mul, abs_of_nonneg (by linarith only [hG.1]),
      abs_of_nonneg (by linarith only [h1mB.1])]
    nlinarith only [hG.1, hGU, h1mB.2])
  have hDv64B : (99 / 100) * g0Val i - 1 / 100000000 ≤ numerical64 dv64 ∧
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

theorem perc_step2_eBv_step (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2)
    (rec1 : Acorn.Cslu.RecState) (fwdG fwdV : Array Binary32)
    (hEBv : rec1.traces.eBv = s2.mem.traces.eBv)
    (hFwdG : ∀ i, i < 16 →
      getB32 fwdG i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
    (i : Nat) (hi : i < 16)
    (hDv : let dv := admit32 (Conversion.narrow ((Conversion.widen (admit32 (getB32 fwdG i))).mul
      (PortableTrig.one64.sub ((Conversion.widen (admit32 (getB32 fwdV i))).mul
        (Conversion.widen (admit32 (getB32 fwdV i)))))))
      dv.Finite ∧ 0 ≤ numerical32 dv ∧ numerical32 dv ≤ g0Val i + 1 / 100000) :
    let dv := admit32 (Conversion.narrow ((Conversion.widen (admit32 (getB32 fwdG i))).mul
      (PortableTrig.one64.sub ((Conversion.widen (admit32 (getB32 fwdV i))).mul
        (Conversion.widen (admit32 (getB32 fwdV i)))))))
    let res := Acorn.Cslu.rtrlTrace32 (getB32 rec1.traces.eBv i) (getB32 fwdG i) dv
    res.Finite ∧ 0 ≤ numerical32 res ∧ numerical32 res ≤ 9 / 10 ∧
    numerical32 res ≤ (3 / 2) * (g0Val i * (2 - g0Val i)) + 1 / 10000 := by
  dsimp only at hDv ⊢
  have hGF : (getB32 fwdG i).Finite := by rw [hFwdG i hi]; exact unitAct32_gate_init_fin i hi
  have hGVal : numerical32 (getB32 fwdG i) = g0Val i := by rw [hFwdG i hi]; rfl
  have hG := g0Val_all_bounds i hi
  have hGU : g0Val i ≤ 1 / 2 := hG.2.2
  have hOld := h2.eBv_props i hi
  have hOldE := abs_le.mp hOld.2
  have hOld0 : 0 ≤ numerical32 (getB32 rec1.traces.eBv i) := by
    rw [hEBv]
    have hQ : 139 / 10000 ≤ g0Val i * (2 - g0Val i) := by nlinarith only [hG.1, hGU]
    linarith only [hOldE.1, hQ]
  have hOldHi : numerical32 (getB32 rec1.traces.eBv i) ≤
      g0Val i * (2 - g0Val i) + 5 / 100000 := by
    rw [hEBv]; linarith only [hOldE.2]
  set dv := admit32 (Conversion.narrow ((Conversion.widen (admit32 (getB32 fwdG i))).mul
    (PortableTrig.one64.sub ((Conversion.widen (admit32 (getB32 fwdV i))).mul
      (Conversion.widen (admit32 (getB32 fwdV i)))))))
  have hRt := rtrlTrace32_small_props (getB32 rec1.traces.eBv i) (getB32 fwdG i) dv
    (by rw [hEBv]; exact hOld.1) hGF hDv.1
    (by rw [abs_of_nonneg hOld0]; nlinarith only [hOldHi, hG.1, hGU])
    (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU])
    (by rw [abs_of_nonneg hDv.2.1]; linarith only [hDv.2.2, hGU])
  have hStepUp : numerical32 (Acorn.Cslu.rtrlTrace32 (getB32 rec1.traces.eBv i)
      (getB32 fwdG i) dv) ≤ (1 - g0Val i) * (g0Val i * (2 - g0Val i)) + g0Val i + 7 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := (abs_le.mp hRt.2.1).2; rw [hGVal] at h1
    have hO' := (Rat.cast_le (K := ℝ)).mpr hOldHi; push_cast at hO'
    have hD' := (Rat.cast_le (K := ℝ)).mpr hDv.2.2; push_cast at hD'
    have hG0R := (Rat.cast_le (K := ℝ)).mpr hG.1; push_cast at hG0R
    have hGUR := (Rat.cast_le (K := ℝ)).mpr hGU; push_cast at hGUR
    have hOm : 0 ≤ (1 : ℝ) - (g0Val i : ℝ) := by linarith only [hGUR]
    have hM := mul_le_mul_of_nonneg_left hO' hOm
    linarith only [h1, hM, hD', hG0R]
  have hCubic : (1 - g0Val i) * (g0Val i * (2 - g0Val i)) + g0Val i ≤ 7 / 8 := by
    have hEq : 7 / 8 - ((1 - g0Val i) * (g0Val i * (2 - g0Val i)) + g0Val i) =
        (1 - g0Val i) ^ 3 - 1 / 8 := by ring
    have hP : (1 / 2 : ℚ) ^ 3 ≤ (1 - g0Val i) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hGU]) 3
    linarith only [hEq, hP]
  have h32 : (1 - g0Val i) * (g0Val i * (2 - g0Val i)) + g0Val i ≤
      (3 / 2) * (g0Val i * (2 - g0Val i)) := by
    have hEq : (3 / 2) * (g0Val i * (2 - g0Val i)) -
        ((1 - g0Val i) * (g0Val i * (2 - g0Val i)) + g0Val i) =
        g0Val i ^ 2 * (3 / 2 - g0Val i) := by ring
    have hNN : 0 ≤ g0Val i ^ 2 * (3 / 2 - g0Val i) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hGU])
    linarith only [hEq, hNN]
  exact ⟨hRt.1, hRt.2.2 hOld0 hDv.2.1, by linarith only [hStepUp, hCubic],
    by linarith only [hStepUp, h32]⟩

end AcornVerif.V2.CsluPerceivingSteps
