module

public import AcornVerif.V2.CsluZeroObsPart1a
public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluRegimeShiftDefs

@[expose] public section

namespace AcornVerif.V2.CsluRegimeShift

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs

theorem cslu_rs_step7_fwd_eval {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s7 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    (hSt7 : RsCsluState7 seed a0 hit1 same s7) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let obs7 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s7.cfg)
      s7.cfg.baseCfg pAll0.obs).val
    let fwd7 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s7.cfg s7.mem obs7).val
    let fwdB7 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s7 obs7 fwd7.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s7 obs7 fwdB7.1
      fwd7.2.2).val
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd7.2.2 i).Finite ∧
      |numerical32 (getB32 fwd7.2.2 i)| ≤ (1300 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd7.2.2 i)| ≤ 306 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true → -(84 / 10000) - (170 / 1000) * ((130 / 100) * initGateUpper i + 1 / 100000) ≤
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd7.2.2 i)) ∧
        (same = false → s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd7.2.2 i) ≤ rsH7Upper i))) ∧
    (∀ a : Fin 2,
      (getB32 qVals a.val).Finite ∧
      |numerical32 (getB32 qVals a.val) - (numerical32 (getB32 s7.head.wBias a.val) +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s7.memHead.wMem (a.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd7.2.2 (2 * k)))| ≤ 1 / 10000) ∧
    (∀ a : Fin 2, |numerical32 (getB32 qVals a.val)| ≤ 16) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  have hObs7 : ∀ j, getB32 (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s7.cfg)
      s7.cfg.baseCfg pAll0.obs).val j = .zero :=
    encodeObs_allZero s7.cfg.baseCfg pAll0.obs (binaryProbePercept_empty_obs pAll0).1
      (binaryProbePercept_empty_obs pAll0).2
  have hRec7 := recForward_zeroObs s7.cfg s7.mem _ (by rw [hSt7.inv.cfg_eq]; rfl) hObs7
    hSt7.inv.bv_odd_zero hSt7.inv.hCur_odd_zero
  set obs7 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s7.cfg)
    s7.cfg.baseCfg pAll0.obs).val
  set fwd7 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s7.cfg s7.mem obs7).val
  have hFwd7 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd7.2.2 i).Finite ∧
      |numerical32 (getB32 fwd7.2.2 i)| ≤ (1300 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd7.2.2 i)| ≤ 306 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true → -(84 / 10000) - (170 / 1000) * ((130 / 100) * initGateUpper i + 1 / 100000) ≤
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd7.2.2 i)) ∧
        (same = false → s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd7.2.2 i) ≤ rsH7Upper i)) :=
          by
    intro i hi hEv
    obtain ⟨hg, hv, hh⟩ := hRec7.1 i hi
    have hG0 := g0Val_bounds i hi hEv
    have hGP := unitAct32_props (admit32 (getB32 s7.mem.params.bg i))
    have hGS := sigmoid_shift_bounds i hi (getB32 s7.mem.params.bg i) (hSt7.bg i hi hEv).1
      (d := 2510 / 10000) (s :=
        130 / 100) (by norm_num) (by norm_num) exp_bound_2510 (hSt7.bg i hi hEv).2
    have hVUp := unitAct32_value_sign_upper 1 (Or.inl rfl) (getB32 s7.mem.params.bv i)
      (hSt7.bv i hi).1 (B := 3012 / 10000) (by norm_num)
      (by rw [one_mul]; exact (abs_le.mp (hSt7.bv i hi).2).2)
    have hVDn := unitAct32_value_sign_upper (-1) (Or.inr rfl) (getB32 s7.mem.params.bv i)
      (hSt7.bv i hi).1 (B := 3012 / 10000) (by norm_num)
      (by linarith only [(abs_le.mp (hSt7.bv i hi).2).1])
    have hVB : |numerical32 (getB32 fwd7.2.1 i)| ≤ 302 / 1000 := by
      rw [hv, admit32_of_finite _ (hSt7.bv i hi).1, abs_le]
      constructor <;> linarith only [hVUp, hVDn]
    have hGF : (getB32 fwd7.1 i).Finite := by rw [hg]; exact hGP.1
    have hGLo : g0Val i / (130 / 100) - 1 / 100000 ≤ numerical32 (getB32 fwd7.1 i) := by
      rw [hg]; exact hGS.1
    have hG0L : 0 ≤ numerical32 (getB32 fwd7.1 i) := by rw [hg]; exact hGP.2.1
    have hG1U : numerical32 (getB32 fwd7.1 i) ≤ 1 := by rw [hg]; exact hGP.2.2.1
    have hGHi : numerical32 (getB32 fwd7.1 i) ≤ (130 / 100) * initGateUpper i + 1 / 100000 := by
      rw [hg]; linarith only [hGS.2, hG0.2.1]
    have hVF : (getB32 fwd7.2.1 i).Finite := by rw [hv]; exact (unitAct32_props _).2.2.2.1
    have hHC := hSt7.hCur i hi hEv
    have hStp := (csluStep32_props (getB32 s7.mem.dyn.hCur i) (getB32 fwd7.1 i)
      (getB32 fwd7.2.1 i)).2.1 hHC.1 hGF hVF
      (by linarith only [(abs_le.mp hHC.2.2.1).1])
      (by linarith only [(abs_le.mp hHC.2.2.1).2])
      hG0L hG1U (by linarith only [(abs_le.mp hVB).1]) (by linarith only [(abs_le.mp hVB).2])
    rw [← hg, ← hv] at hh
    have hE := abs_le.mp hStp.2.2; rw [← hh] at hE
    have hHA1 : |numerical32 (getB32 fwd7.2.2 i)| ≤ (1300 / 1000) * initGateUpper i := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp (cast_abs_le_real hHC.2.1); push_cast at h1
      have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
      have h3 : (numerical32 (getB32 fwd7.1 i) : ℝ) ≤ (130 / 100) * (initGateUpper i : ℝ) +
          1 / 100000 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
      have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd7.1 i) : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
      have h5 : (numerical32 (getB32 fwd7.1 i) : ℝ) ≤ 1 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
      have hIU : (1 / 128 : ℝ) ≤ (initGateUpper i : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr (initGateUpper_ge i hi); push_cast at h; exact h
      rw [abs_le]
      constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3, h4, h5, hIU]
    have hHA2 : |numerical32 (getB32 fwd7.2.2 i)| ≤ 306 / 1000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp (cast_abs_le_real hHC.2.2.1); push_cast at h1
      have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
      have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd7.1 i) : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
      have h5 : (numerical32 (getB32 fwd7.1 i) : ℝ) ≤ 1 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
      rw [abs_le]
      constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h4, h5]
    refine ⟨hRec7.2.1 i, hHA1, hHA2, fun hWBig => ?_⟩
    obtain ⟨hBv7LoFn, hBv7HiFn⟩ := hSt7.bvBig i hi hEv hWBig
    constructor
    · intro hS
      have hBv7Lo := hBv7LoFn hS
      have hVLo : -(111 / 1000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd7.2.1 i) := by
        rw [hv, admit32_of_finite _ (hSt7.bv i hi).1]
        have hNeg := unitAct32_value_sign_upper (-s0Sign a0 hit1 wMem0 i)
          (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
          (getB32 s7.mem.params.bv i) (hSt7.bv i hi).1 (B := 110 / 1000)
          (by norm_num) (by linarith only [hBv7Lo])
        linarith only [hNeg]
      have hUp := csluStep32_signed_upper (-s0Sign a0 hit1 wMem0 i)
        (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
        (getB32 s7.mem.dyn.hCur i) (getB32 fwd7.1 i) (getB32 fwd7.2.1 i)
        hHC.1 hGF hVF (hHC.2.2.1.trans (by norm_num))
        hG0L hG1U (hVB.trans (by norm_num))
        (H := 84 / 10000 + (60 / 1000) * ((124 / 100) * initGateUpper i + 1 / 100000)) (V :=
          111 / 1000)
        (by linarith only [(hHC.2.2.2 hWBig).1 hS]) (by linarith only [hVLo])
      rw [← hh] at hUp
      have hIU := initGateUpper_ge i hi
      nlinarith only [hUp, hGHi, hG0L, hG1U, hIU]
    · intro hS
      have hBv7Hi := hBv7HiFn hS
      have hVHi : s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd7.2.1 i) ≤ 525 / 10000 := by
        rw [hv, admit32_of_finite _ (hSt7.bv i hi).1]
        exact (unitAct32_value_sign_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
          (getB32 s7.mem.params.bv i) (hSt7.bv i hi).1 (B := 523 / 10000)
          (by norm_num) hBv7Hi).trans (by norm_num)
      have hUp := csluStep32_signed_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
        (getB32 s7.mem.dyn.hCur i) (getB32 fwd7.1 i) (getB32 fwd7.2.1 i)
        hHC.1 hGF hVF (hHC.2.2.1.trans (by norm_num))
        hG0L hG1U (hVB.trans (by norm_num)) (H := rsH6Upper i) (V := 525 / 10000)
        ((hHC.2.2.2 hWBig).2 hS) hVHi
      rw [← hh] at hUp
      have hK : i = 2 * (i / 2) := by omega
      have hStep7 := rsH7Upper_step (i / 2) (by omega) (numerical32 (getB32 fwd7.1 i))
        (by rwa [← hK]) hG0L (by rwa [← hK])
      rw [← hK] at hStep7
      exact hUp.trans hStep7
  have hQ7Eval : ∀ a : Fin 2,
      let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s7 obs7
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s7 obs7 fwd7.2.2).val.1
        fwd7.2.2).val
      (getB32 qVals a.val).Finite ∧
      |numerical32 (getB32 qVals a.val) - (numerical32 (getB32 s7.head.wBias a.val) +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s7.memHead.wMem (a.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd7.2.2 (2 * k)))| ≤ 1 / 10000 := fun a =>
    evalQValuesCslu_zeroObs2_approx s7 obs7
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s7 obs7 fwd7.2.2).val.1
      fwd7.2.2 hSt7.inv
      (fun j => by rw [hObs7 j]; exact isZero32_zero)
      (forwardBankCslu_zeroObs s7 obs7 fwd7.2.2 hSt7.inv hObs7 hRec7.2.1 hRec7.2.2).1
      hSt7.wBiasAll (fun idx => (hSt7.wMemB idx).trans (by norm_num))
      (fun i hi => by
        by_cases hEv : i % 2 = 0
        · exact ⟨(hFwd7 i hi hEv).1, (hFwd7 i hi hEv).2.2.1.trans (by norm_num)⟩
        · exact ⟨(hRec7.2.2 i (by omega)).1,
            by rw [(hRec7.2.2 i (by omega)).2, abs_zero]; norm_num⟩)
      (fun i _ hO => hRec7.2.2 i hO) a
  have hQ7Abs : ∀ a : Fin 2, |numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted
      Acorn.Cslu.defaultCsluOps s7 obs7
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s7 obs7 fwd7.2.2).val.1
      fwd7.2.2).val a.val)| ≤ 16 := fun a => by
    have h1 := abs_le.mp (hQ7Eval a).2; have h2 := abs_le.mp (hSt7.wBiasAll a).2
    have hS : |∑ k ∈ Finset.range 8, numerical32 (getB32 s7.memHead.wMem (a.val * 16 + 2 * k)) *
        numerical32 (getB32 fwd7.2.2 (2 * k))| ≤ 4 := by
      calc |∑ k ∈ Finset.range 8, _|
          ≤ ∑ k ∈ Finset.range 8, |numerical32 (getB32 s7.memHead.wMem (a.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd7.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range 8, (1 / 2 : ℚ) := Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk; rw [abs_mul]
            nlinarith only [hSt7.wMemB (a.val * 16 + 2 * k),
              (hFwd7 (2 * k) (by omega) (by omega)).2.2.1,
              abs_nonneg (numerical32 (getB32 s7.memHead.wMem (a.val * 16 + 2 * k)))]
        _ = 4 := by norm_num
    have hS' := abs_le.mp hS; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2,
      hS'.1, hS'.2]
  exact ⟨hFwd7, hQ7Eval, hQ7Abs⟩

end AcornVerif.V2.CsluRegimeShift
