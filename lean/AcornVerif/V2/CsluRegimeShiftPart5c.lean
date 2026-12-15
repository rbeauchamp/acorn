module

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

theorem cslu_rs_step6_fwd_eval {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 same s6 pr6) (p6 : PolyPercept binaryProbeInterface)
    (hTok : p6.obs.tokens = [])
    (hMask : ∀ i : Fin binaryProbeInterface.maxScalars, p6.obs.scalarMask.get i = false) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
      s6.cfg.baseCfg p6.obs).val
    let fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s6 obs fwd6.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs fwdB.1
      fwd6.2.2).val
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd6.2.2 i).Finite ∧
      |numerical32 (getB32 fwd6.2.2 i)| ≤ (890 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd6.2.2 i)| ≤ 256 / 1000 ∧
      |numerical32 (getB32 fwd6.2.2 i) - numerical32 (getB32 s6.mem.dyn.hCur i)| ≤
        (58 / 100) * initGateUpper i + 1 / 100000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true → -(84 / 10000) - (60 / 1000) * ((124 / 100) * initGateUpper i + 1 / 100000) ≤
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.2 i)) ∧
        (same = false →
          s0Sign a0 hit1 wMem0 i * (numerical32 (getB32 fwd6.2.2 i) -
            numerical32 (getB32 s6.mem.dyn.hCur i)) ≤ (14 / 1000) * initGateUpper i + 1 / 100000 ∧
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.2 i) ≤ rsH6Upper i))) ∧
    (∀ idx, |numerical32 (getB32 s6.memHead.wMem idx)| ≤ 93 / 1000) ∧
    (∀ a : Fin 2,
      (getB32 qVals a.val).Finite ∧
      |numerical32 (getB32 qVals a.val) - (numerical32 (getB32 s6.head.wBias a.val) +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s6.memHead.wMem (a.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd6.2.2 (2 * k)))| ≤ 1 / 10000) ∧
    (∀ a : Fin 2, |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s6.memHead.wMem (a.val * 16 + 2 * k)) *
        numerical32 (getB32 fwd6.2.2 (2 * k))| ≤ 95 / 1000) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
  have hObs : ∀ j, getB32 (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
      s6.cfg.baseCfg p6.obs).val j = .zero := encodeObs_allZero s6.cfg.baseCfg p6.obs hTok hMask
  have hRec6 := recForward_zeroObs s6.cfg s6.mem _ (by rw [hSt6.inv.cfg_eq]; rfl) hObs
    hSt6.inv.bv_odd_zero hSt6.inv.hCur_odd_zero
  set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
    s6.cfg.baseCfg p6.obs).val
  set fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs).val
  have hFwd6 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd6.2.2 i).Finite ∧
      |numerical32 (getB32 fwd6.2.2 i)| ≤ (890 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd6.2.2 i)| ≤ 256 / 1000 ∧
      |numerical32 (getB32 fwd6.2.2 i) - numerical32 (getB32 s6.mem.dyn.hCur i)| ≤
        (58 / 100) * initGateUpper i + 1 / 100000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true → -(84 / 10000) - (60 / 1000) * ((124 / 100) * initGateUpper i + 1 / 100000) ≤
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.2 i)) ∧
        (same = false →
          s0Sign a0 hit1 wMem0 i * (numerical32 (getB32 fwd6.2.2 i) -
            numerical32 (getB32 s6.mem.dyn.hCur i)) ≤ (14 / 1000) * initGateUpper i + 1 / 100000 ∧
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.2 i) ≤ rsH6Upper i)) := by
    intro i hi hEv
    obtain ⟨hg, hv, hh⟩ := hRec6.1 i hi
    have hG0 := g0Val_bounds i hi hEv
    have hGP := unitAct32_props (admit32 (getB32 s6.mem.params.bg i))
    have hGS := sigmoid_shift_bounds i hi (getB32 s6.mem.params.bg i) (hSt6.bg i hi).1
      (d := 2008 / 10000) (s :=
        124 / 100) (by norm_num) (by norm_num) exp_bound_2008 (hSt6.bg i hi).2
    have hVUp := unitAct32_value_sign_upper 1 (Or.inl rfl) (getB32 s6.mem.params.bv i)
      (hSt6.bv i hi).1 (B := 2510 / 10000) (by norm_num)
      (by rw [one_mul]; exact (abs_le.mp (hSt6.bv i hi).2).2)
    have hVDn := unitAct32_value_sign_upper (-1) (Or.inr rfl) (getB32 s6.mem.params.bv i)
      (hSt6.bv i hi).1 (B := 2510 / 10000) (by norm_num)
      (by linarith [(abs_le.mp (hSt6.bv i hi).2).1])
    have hVB : |numerical32 (getB32 fwd6.2.1 i)| ≤ 252 / 1000 := by
      rw [hv, admit32_of_finite _ (hSt6.bv i hi).1, abs_le]; constructor <;> linarith
    have hGF : (getB32 fwd6.1 i).Finite := by rw [hg]; exact hGP.1
    have hGLo : g0Val i / (124 / 100) - 1 / 100000 ≤ numerical32 (getB32 fwd6.1 i) := by
      rw [hg]; exact hGS.1
    have hG0L : 0 ≤ numerical32 (getB32 fwd6.1 i) := by rw [hg]; exact hGP.2.1
    have hG1U : numerical32 (getB32 fwd6.1 i) ≤ 1 := by rw [hg]; exact hGP.2.2.1
    have hGHi : numerical32 (getB32 fwd6.1 i) ≤ (124 / 100) * initGateUpper i + 1 / 100000 := by
      rw [hg]; nlinarith [hGS.2, hG0.2.1]
    have hVF : (getB32 fwd6.2.1 i).Finite := by rw [hv]; exact (unitAct32_props _).2.2.2.1
    have hHC := hSt6.hCur i hi hEv
    have hStp := (csluStep32_props (getB32 s6.mem.dyn.hCur i) (getB32 fwd6.1 i)
      (getB32 fwd6.2.1 i)).2.1 hHC.1 hGF hVF
      (by linarith [(abs_le.mp hHC.2.2).1]) (by linarith [(abs_le.mp hHC.2.2).2])
      hG0L hG1U (by linarith [(abs_le.mp hVB).1]) (by linarith [(abs_le.mp hVB).2])
    rw [← hg, ← hv] at hh
    have hE := abs_le.mp hStp.2.2; rw [← hh] at hE
    have hHA1 : |numerical32 (getB32 fwd6.2.2 i)| ≤ (890 / 1000) * initGateUpper i := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp (cast_abs_le_real hHC.2.1); push_cast at h1
      have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
      have h3 : (numerical32 (getB32 fwd6.1 i) : ℝ) ≤ (124 / 100) * (initGateUpper i : ℝ) +
          1 / 100000 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
      have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd6.1 i) : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
      have h5 : (numerical32 (getB32 fwd6.1 i) : ℝ) ≤ 1 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
      have hIU : (1 / 128 : ℝ) ≤ (initGateUpper i : ℝ) := by
        have hIUQ : (1 / 128 : ℚ) ≤ initGateUpper i := by
          have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
              i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
          unfold initGateUpper
          rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
        have h := (Rat.cast_le (K := ℝ)).mpr hIUQ; push_cast at h; exact h
      rw [abs_le]
      constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3, h4, h5, hIU]
    have hHA2 : |numerical32 (getB32 fwd6.2.2 i)| ≤ 256 / 1000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp (cast_abs_le_real hHC.2.2); push_cast at h1
      have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
      have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd6.1 i) : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
      have h5 : (numerical32 (getB32 fwd6.1 i) : ℝ) ≤ 1 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
      rw [abs_le]; constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h4, h5]
    have hHDiff : |numerical32 (getB32 fwd6.2.2 i) - numerical32 (getB32 s6.mem.dyn.hCur i)| ≤
        (58 / 100) * initGateUpper i + 1 / 100000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp (cast_abs_le_real hHC.2.2); push_cast at h1
      have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
      have h3 : (numerical32 (getB32 fwd6.1 i) : ℝ) ≤ (124 / 100) * (initGateUpper i : ℝ) +
          1 / 100000 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
      have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd6.1 i) : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
      rw [abs_le]; constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3, h4]
    refine ⟨hRec6.2.1 i, hHA1, hHA2, hHDiff, fun hWBig => ?_⟩
    obtain ⟨hB6T, hB6F⟩ := hSt6.bigW0 i hi hEv hWBig
    constructor
    · intro hS
      have hVLo : -(591 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.1 i) := by
        rw [hv, admit32_of_finite _ (hSt6.bv i hi).1]
        have hNeg := unitAct32_value_sign_upper (-s0Sign a0 hit1 wMem0 i)
          (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
          (getB32 s6.mem.params.bv i) (hSt6.bv i hi).1 (B := 59 / 1000) (by norm_num)
          (by have hT := (hB6T hS).2; dsimp only [wMem0, s0]; linarith only [hT])
        linarith only [hNeg]
      have hUp := csluStep32_signed_upper (-s0Sign a0 hit1 wMem0 i)
        (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
        (getB32 s6.mem.dyn.hCur i) (getB32 fwd6.1 i) (getB32 fwd6.2.1 i) hHC.1 hGF hVF
        (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num)) (H := 84 / 10000)
        (V := 591 / 10000)
        (by have hT := (hB6T hS).1; dsimp only [wMem0, s0]; linarith only [hT])
        (by linarith only [hVLo])
      have hIU : 1 / 128 ≤ initGateUpper i := by
        have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
            i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
        unfold initGateUpper; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
      rw [← hh] at hUp; nlinarith only [hUp, hGHi, hG0L, hIU]
    · intro hS
      obtain ⟨hBv6Hi, hH5Min, hH5Hi⟩ := hB6F hS
      have hVHi : s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.1 i) ≤ 21 / 10000 := by
        rw [hv, admit32_of_finite _ (hSt6.bv i hi).1]
        exact (unitAct32_value_sign_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
          (getB32 s6.mem.params.bv i) (hSt6.bv i hi).1 (B := 2 / 1000) (by norm_num)
          hBv6Hi).trans (by norm_num)
      have hDM := csluStep32_diff_monotone (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
        (getB32 s6.mem.dyn.hCur i) (getB32 fwd6.1 i) (getB32 fwd6.2.1 i) hHC.1 hGF hVF
        (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num))
        (eps := 83 / 10000) (δ := 21 / 10000)
        (by
          rw [hv]
          exact (min_le_min (by norm_num) (by dsimp only [wMem0, s0]; linarith)).trans hH5Min)
        hVHi (by norm_num)
      rw [← hh] at hDM
      refine ⟨by nlinarith only [hDM, hGHi, hG0L], ?_⟩
      have hUp := csluStep32_signed_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
        (getB32 s6.mem.dyn.hCur i) (getB32 fwd6.1 i) (getB32 fwd6.2.1 i) hHC.1 hGF hVF
        (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num))
        (H := (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) +
          221 / 100000) (V := 21 / 10000) hH5Hi hVHi
      rw [← hh] at hUp
      have hIU : 0 ≤ initGateUpper i := by linarith only [hG0.1, hG0.2.1]
      have hOmNn : 0 ≤ 1 - (g0Val i / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
      have h1 : 1 - numerical32 (getB32 fwd6.1 i) ≤ 1 - (g0Val i / (124 / 100) - 1 / 100000) := by
        linarith only [hGLo]
      have h2 : 1 - (g0Val i / (118 / 100) - 1 / 100000) ≤
          1 - (g0Val i / (124 / 100) - 1 / 100000) := by
        linarith only [hG0.1]
      have h3 : 0 ≤ 1 - (g0Val i / (118 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
      have hSq : (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 ≤
          (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 := pow_le_pow_left₀ h3 h2 2
      have hCube : (1 - numerical32 (getB32 fwd6.1 i)) *
          (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 ≤
          (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 3 := by
        rw [show (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 3 =
            (1 - (g0Val i / (124 / 100) - 1 / 100000)) *
            (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 by ring]
        exact mul_le_mul h1 hSq (sq_nonneg _) hOmNn
      have hK : i = 2 * (i / 2) := by omega
      have hRs := rsH6Upper_from_cube (i / 2) (by omega)
      rw [← hK] at hRs
      nlinarith only [hUp, hCube, hRs, hG0L, hG1U, hIU]
  have hBias6All : ∀ a : Fin 2, (getB32 s6.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s6.head.wBias a.val)| ≤ 10 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · refine ⟨hSt6.wBiasA2F, ?_⟩
      cases hS : same <;> cases hH : hit1
      · have h1 := hSt6.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
    · refine ⟨hSt6.wBiasOthF, ?_⟩
      cases hH : hit1
      · have h1 := abs_le.mp (hSt6.wBiasOthB.2 hH); rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasOthB.1 hH; rw [abs_le]; constructor <;> linarith
  have hWMem6B : ∀ idx, |numerical32 (getB32 s6.memHead.wMem idx)| ≤ 93 / 1000 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hEv : (idx % 16) % 2 = 0
      · let aIdx : Fin 2 := ⟨idx / 16, by omega⟩
        rw [show idx = aIdx.val * 16 + (idx % 16) by dsimp only [aIdx]; omega]
        have hW0 := hInitW (idx % 16) (by omega) hEv
        have hW0B : |numerical32 (getB32 wMem0 (aIdx.val * 16 + (idx % 16)))| ≤ 885 / 10000 := by
          have hC : aIdx.val = 0 ∨ aIdx.val = 1 := by omega
          rcases hC with h0 | h1 <;> [rw [h0]; rw [h1]]
          · simpa using hW0.2.2.1
          · simpa using hW0.2.2.2.1
        rcases fin2_eq_or_eq_other a2 aIdx with hA | hA
        · rw [hA] at hW0B ⊢
          have hD := abs_le.mp (hSt6.wMemA2 (idx % 16) (by omega) hEv)
          have hIU : initGateUpper (idx % 16) ≤ 1 / 2 := by
            have hC : (idx % 16) / 2 = 0 ∨ (idx % 16) / 2 = 1 ∨ (idx % 16) / 2 = 2 ∨
                (idx % 16) / 2 = 3 ∨ (idx % 16) / 2 = 4 ∨ (idx % 16) / 2 = 5 ∨
                (idx % 16) / 2 = 6 ∨ (idx % 16) / 2 = 7 := by omega
            unfold initGateUpper
            rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
          have hB0 := abs_le.mp hW0B; rw [abs_le]; constructor <;> linarith
        · rw [hA] at hW0B ⊢; rw [hSt6.wMemOth (idx % 16) (by omega)]; exact hW0B.trans (by norm_num)
      · have hZ := hSt6.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)
        rw [show idx = (idx / 16) * 16 + (idx % 16) by omega, hZ.2, abs_zero]; norm_num
    · unfold getB32
      rw [dite_eq_right (by rw [hSt6.inv.wMem_size]; exact hLt), zero32_val, abs_zero]
      norm_num
  have hQ6Eval : ∀ a : Fin 2,
      let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s6 obs fwd6.2.2).val.1
        fwd6.2.2).val
      (getB32 qVals a.val).Finite ∧
      |numerical32 (getB32 qVals a.val) - (numerical32 (getB32 s6.head.wBias a.val) +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s6.memHead.wMem (a.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd6.2.2 (2 * k)))| ≤ 1 / 10000 := fun a =>
    evalQValuesCslu_zeroObs2_approx s6 obs _ fwd6.2.2 hSt6.inv
      (fun j => by rw [hObs j]; exact isZero32_zero)
      (forwardBankCslu_zeroObs s6 obs fwd6.2.2 hSt6.inv hObs hRec6.2.1 hRec6.2.2).1
      hBias6All (fun idx => (hWMem6B idx).trans (by norm_num))
      (fun i hi => by
        by_cases hEv : i % 2 = 0
        · exact ⟨(hFwd6 i hi hEv).1, (hFwd6 i hi hEv).2.2.1.trans (by norm_num)⟩
        · exact ⟨(hRec6.2.2 i (by omega)).1,
            by rw [(hRec6.2.2 i (by omega)).2, abs_zero]; norm_num⟩)
      (fun i _ hO => hRec6.2.2 i hO) a
  have hQ6MemAbs : ∀ a : Fin 2, |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s6.memHead.wMem (a.val * 16 + 2 * k)) *
        numerical32 (getB32 fwd6.2.2 (2 * k))| ≤ 95 / 1000 := fun a => by
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8,
            |numerical32 (getB32 s6.memHead.wMem (a.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd6.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8, (93 / 1000) * ((890 / 1000) * initGateUpper (2 * k)) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk; rw [abs_mul]
            exact mul_le_mul (hWMem6B _) (hFwd6 (2 * k) (by omega) (by omega)).2.1
              (abs_nonneg _) (by norm_num)
      _ = (93 / 1000) * (890 / 1000) * (145 / 128) := by
          have : ∀ k, (93 / 1000 : ℚ) * ((890 / 1000) * initGateUpper (2 * k)) =
              ((93 / 1000) * (890 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, sum_initGateUpper]
      _ ≤ 95 / 1000 := by norm_num
  exact ⟨hFwd6, hWMem6B, hQ6Eval, hQ6MemAbs⟩

end AcornVerif.V2.CsluRegimeShift
