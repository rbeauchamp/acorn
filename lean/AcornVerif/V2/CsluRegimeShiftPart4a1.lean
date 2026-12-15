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

theorem rs_td4_arith (same hit1 : Bool) (q4v m4v w4v t4v p4v r4v : ℚ)
    (h1 : |t4v - (r4v + 15938355 / 16777216 * q4v - p4v)| ≤ 1 / 100000)
    (hQE : |q4v - (w4v + m4v)| ≤ 1 / 10000) (hQA : |m4v| ≤ 34 / 1000)
    (hRT : same = true → r4v = 1) (hRF : same = false → r4v = -1)
    (hMHi : same = false → m4v ≤ 21 / 1000)
    (hWTT : same = true → hit1 = true → 117 / 1000 ≤ w4v ∧ w4v ≤ 134 / 1000)
    (hWTF : same = true → hit1 = false → 54 / 1000 ≤ w4v ∧ w4v ≤ 72 / 1000)
    (hWFT : same = false → hit1 = true → -(9 / 1000) ≤ w4v ∧ w4v ≤ 71 / 10000)
    (hWFF : same = false → hit1 = false → -(72 / 1000) ≤ w4v ∧ w4v ≤ -(550 / 10000))
    (hPT : hit1 = true → 6248 / 100000 - 9 / 1000 ≤ p4v ∧ p4v ≤ 6252 / 100000 + 17 / 1000)
    (hPF : hit1 = false → -(4 / 10000) - 9 / 1000 ≤ p4v ∧ p4v ≤ 4 / 10000 + 17 / 1000) :
    (same = true → 98 / 100 ≤ t4v ∧ t4v ≤ 116 / 100) ∧
    (same = false → -(113 / 100) ≤ t4v ∧ t4v ≤ -(10225 / 10000)) ∧
    (same = false → hit1 = true → t4v ≤ -(1026 / 1000)) ∧
    (same = false → hit1 = false → t4v ≤ -(10227 / 10000)) := by
  have h1' := abs_le.mp h1; have hQE' := abs_le.mp hQE; have hQA' := abs_le.mp hQA
  refine ⟨fun hS => ?_, fun hS => ?_, fun hS hH => ?_, fun hS hH => ?_⟩
  · have hR := hRT hS
    rcases Bool.eq_false_or_eq_true hit1 with hH | hH
    · have hW := hWTT hS hH; have hP := hPT hH
      constructor <;>
        linarith only [h1'.1, h1'.2, hQE'.1, hQE'.2, hQA'.1, hQA'.2, hR, hW.1, hW.2, hP.1, hP.2]
    · have hW := hWTF hS hH; have hP := hPF hH
      constructor <;>
        linarith only [h1'.1, h1'.2, hQE'.1, hQE'.2, hQA'.1, hQA'.2, hR, hW.1, hW.2, hP.1, hP.2]
  · have hR := hRF hS; have hM := hMHi hS
    rcases Bool.eq_false_or_eq_true hit1 with hH | hH
    · have hW := hWFT hS hH; have hP := hPT hH
      constructor <;>
        linarith only [h1'.1, h1'.2, hQE'.1, hQE'.2, hQA'.1, hR, hM, hW.1, hW.2, hP.1, hP.2]
    · have hW := hWFF hS hH; have hP := hPF hH
      constructor <;>
        linarith only [h1'.1, h1'.2, hQE'.1, hQE'.2, hQA'.1, hR, hM, hW.1, hW.2, hP.1, hP.2]
  · have hR := hRF hS; have hM := hMHi hS; have hW := hWFT hS hH; have hP := hPT hH
    linarith only [h1'.2, hQE'.2, hR, hM, hW.2, hP.1]
  · have hR := hRF hS; have hM := hMHi hS; have hW := hWFF hS hH; have hP := hPF hH
    linarith only [h1'.2, hQE'.2, hR, hM, hW.2, hP.1]

theorem rs_wbias5_arith (same hit1 : Bool) (wNext wOld t4 eff : ℚ)
    (h1 : |wNext - (wOld + eff * t4)| ≤ 1 / 100000)
    (hEL : 5186 / 100000 ≤ eff) (hEU : eff ≤ 754 / 10000)
    (hTT : same = true → 98 / 100 ≤ t4 ∧ t4 ≤ 116 / 100)
    (hTF : same = false → -(113 / 100) ≤ t4 ∧ t4 ≤ -(10225 / 10000))
    (hTFT : same = false → hit1 = true → t4 ≤ -(1026 / 1000))
    (hTFF : same = false → hit1 = false → t4 ≤ -(10227 / 10000))
    (hWTT : same = true → hit1 = true → 117 / 1000 ≤ wOld ∧ wOld ≤ 134 / 1000)
    (hWTF : same = true → hit1 = false → 54 / 1000 ≤ wOld ∧ wOld ≤ 72 / 1000)
    (hWFT : same = false → hit1 = true → -(9 / 1000) ≤ wOld ∧ wOld ≤ 71 / 10000)
    (hWFF : same = false → hit1 = false → -(72 / 1000) ≤ wOld ∧ wOld ≤ -(550 / 10000)) :
    (same = true → hit1 = true → 167 / 1000 ≤ wNext ∧ wNext ≤ 225 / 1000) ∧
    (same = true → hit1 = false → 104 / 1000 ≤ wNext ∧ wNext ≤ 163 / 1000) ∧
    (same = false → hit1 = true → -(96 / 1000) ≤ wNext ∧ wNext ≤ -(46 / 1000)) ∧
    (same = false → hit1 = false → -(160 / 1000) ≤ wNext ∧ wNext ≤ -(108 / 1000)) := by
  have h1' := abs_le.mp h1
  refine ⟨fun hS hH => ?_, fun hS hH => ?_, fun hS hH => ?_, fun hS hH => ?_⟩
  · have hT := hTT hS; have hW := hWTT hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hW.1, hW.2]
  · have hT := hTT hS; have hW := hWTF hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hW.1, hW.2]
  · have hT := hTF hS; have hT2 := hTFT hS hH; have hW := hWFT hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hT2, hW.1, hW.2]
  · have hT := hTF hS; have hT2 := hTFF hS hH; have hW := hWFF hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hT2, hW.1, hW.2]

theorem cslu_rs_step4_fwd {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s4 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr4 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt4 : RsCsluState4 seed a0 hit1 same s4 pr4) (obs4 : Array Binary32)
    (hObsZ : ∀ j, getB32 obs4 j = .zero) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let fwd4 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s4.cfg s4.mem obs4).val
    ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd4.1 i).Finite ∧
      g0Val i / (112 / 100) - 1 / 100000 ≤ numerical32 (getB32 fwd4.1 i) ∧
      0 ≤ numerical32 (getB32 fwd4.1 i) ∧
      numerical32 (getB32 fwd4.1 i) ≤ (112 / 100) * initGateUpper i + 1 / 100000 ∧
      numerical32 (getB32 fwd4.1 i) ≤ 1 ∧
      (getB32 fwd4.2.1 i).Finite ∧ |numerical32 (getB32 fwd4.2.1 i)| ≤ 151 / 1000 ∧
      (getB32 fwd4.2.2 i).Finite ∧
      |numerical32 (getB32 fwd4.2.2 i)| ≤ (330 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd4.2.2 i)| ≤ 155 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true → -(83 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.2 i)) ∧
        (same = false →
          min (-(821 / 100000)) (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i) -
            1 / 100000) ≤
            s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.2 i) ∧
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.2 i) ≤
            (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
              22 / 10000)) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hRec4 := recForward_zeroObs s4.cfg s4.mem obs4 (by rw [hSt4.inv.cfg_eq]; rfl) hObsZ
    hSt4.inv.bv_odd_zero hSt4.inv.hCur_odd_zero
  set fwd4 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s4.cfg s4.mem obs4).val
  intro i hi hEv
  have hR := hRec4.1 i hi
  change getB32 fwd4.1 i = _ ∧ getB32 fwd4.2.1 i = _ ∧ getB32 fwd4.2.2 i = _ at hR
  obtain ⟨hg, hv, hh⟩ := hR
  have hG0 := g0Val_bounds i hi hEv
  have hGP := unitAct32_props (admit32 (getB32 s4.mem.params.bg i))
  have hGS := sigmoid_shift_bounds i hi (getB32 s4.mem.params.bg i) (hSt4.bg i hi).1
    (d := 1004 / 10000) (s :=
      112 / 100) (by norm_num) (by norm_num) exp_bound_1004 (hSt4.bg i hi).2
  have hVUp := unitAct32_value_sign_upper 1 (Or.inl rfl) (getB32 s4.mem.params.bv i)
    (hSt4.bv i hi).1 (B := 1506 / 10000) (by norm_num)
    (by rw [one_mul]; exact (abs_le.mp (hSt4.bv i hi).2).2)
  have hVDn := unitAct32_value_sign_upper (-1) (Or.inr rfl) (getB32 s4.mem.params.bv i)
    (hSt4.bv i hi).1 (B := 1506 / 10000) (by norm_num)
    (by linarith only [(abs_le.mp (hSt4.bv i hi).2).1])
  have hVB : |numerical32 (getB32 fwd4.2.1 i)| ≤ 151 / 1000 := by
    rw [hv, admit32_of_finite _ (hSt4.bv i hi).1, abs_le]
    constructor <;> linarith only [hVUp, hVDn]
  have hGF : (getB32 fwd4.1 i).Finite := by rw [hg]; exact hGP.1
  have hGLo : g0Val i / (112 / 100) - 1 / 100000 ≤ numerical32 (getB32 fwd4.1 i) := by
    rw [hg]; exact hGS.1
  have hG0L : 0 ≤ numerical32 (getB32 fwd4.1 i) := by rw [hg]; exact hGP.2.1
  have hG1U : numerical32 (getB32 fwd4.1 i) ≤ 1 := by rw [hg]; exact hGP.2.2.1
  have hGHi : numerical32 (getB32 fwd4.1 i) ≤ (112 / 100) * initGateUpper i + 1 / 100000 := by
    rw [hg]; linarith only [hGS.2, hG0.2.1]
  have hVF : (getB32 fwd4.2.1 i).Finite := by rw [hv]; exact (unitAct32_props _).2.2.2.1
  have hHC := hSt4.hCur i hi hEv
  have hStp := (csluStep32_props (getB32 s4.mem.dyn.hCur i) (getB32 fwd4.1 i)
    (getB32 fwd4.2.1 i)).2.1 hHC.1 hGF hVF
    (by linarith only [(abs_le.mp hHC.2.2).1]) (by linarith only [(abs_le.mp hHC.2.2).2])
    hG0L hG1U (by linarith only [(abs_le.mp hVB).1]) (by linarith only [(abs_le.mp hVB).2])
  rw [← hg, ← hv] at hh
  have hE := abs_le.mp hStp.2.2; rw [← hh] at hE
  have hHA1 : |numerical32 (getB32 fwd4.2.2 i)| ≤ (330 / 1000) * initGateUpper i := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp (cast_abs_le_real hHC.2.1); push_cast at h1
    have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
    have h3 : (numerical32 (getB32 fwd4.1 i) : ℝ) ≤ (112 / 100) * (initGateUpper i : ℝ) +
        1 / 100000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
    have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd4.1 i) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
    have h5 : (numerical32 (getB32 fwd4.1 i) : ℝ) ≤ 1 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
    have hIU : (1 / 128 : ℝ) ≤ (initGateUpper i : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr (initGateUpper_ge i hi); push_cast at h; exact h
    rw [abs_le]
    constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3, h4, h5, hIU]
  have hHA2 : |numerical32 (getB32 fwd4.2.2 i)| ≤ 155 / 1000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp (cast_abs_le_real hHC.2.2); push_cast at h1
    have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
    have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd4.1 i) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
    have h5 : (numerical32 (getB32 fwd4.1 i) : ℝ) ≤ 1 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
    rw [abs_le]
    constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h4, h5]
  refine ⟨hGF, hGLo, hG0L, hGHi, hG1U, hVF, hVB, hRec4.2.1 i, hHA1, hHA2, fun hWBig => ?_⟩
  obtain ⟨hH3Lo, hBv4T, hBv4F⟩ := hSt4.bigW0 i hi hEv hWBig
  constructor
  · intro hS
    have hVLo : -(81 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i) := by
      rw [hv, admit32_of_finite _ (hSt4.bv i hi).1]
      have hNeg := unitAct32_value_sign_upper (-s0Sign a0 hit1 wMem0 i)
        (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
        (getB32 s4.mem.params.bv i) (hSt4.bv i hi).1 (B := 8 / 1000) (by norm_num)
        (by have hT := hBv4T hS; dsimp only [wMem0, s0]; linarith only [hT])
      linarith only [hNeg]
    have hUp := csluStep32_signed_upper (-s0Sign a0 hit1 wMem0 i)
      (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
      (getB32 s4.mem.dyn.hCur i) (getB32 fwd4.1 i) (getB32 fwd4.2.1 i) hHC.1 hGF hVF
      (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num)) (H := 82 / 10000)
      (V := 82 / 10000) (by dsimp only [wMem0, s0]; linarith only [hH3Lo])
      (by linarith only [hVLo])
    rw [← hh] at hUp; linarith only [hUp]
  · intro hS
    have hVHi : s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i) ≤ 21 / 10000 := by
      rw [hv, admit32_of_finite _ (hSt4.bv i hi).1]
      exact (unitAct32_value_sign_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
        (getB32 s4.mem.params.bv i) (hSt4.bv i hi).1 (B := 2 / 1000) (by norm_num)
        (hBv4F hS)).trans (by norm_num)
    constructor
    · set m := min (-(82 / 10000 : ℚ))
        (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i))
      have hML : m ≤ -(82 / 10000) := min_le_left _ _
      have hMR : m ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i) := min_le_right _ _
      have hUp := csluStep32_signed_upper (-s0Sign a0 hit1 wMem0 i)
        (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
        (getB32 s4.mem.dyn.hCur i) (getB32 fwd4.1 i) (getB32 fwd4.2.1 i) hHC.1 hGF hVF
        (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num)) (H := -m) (V := -m)
        (by dsimp only [wMem0, s0]; linarith only [hH3Lo, hML])
        (by linarith only [hMR])
      rw [← hh] at hUp
      have hM1 : min (-(821 / 100000 : ℚ))
          (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i) - 1 / 100000) ≤
          m - 1 / 1000000 := by
        dsimp only [m]
        rcases le_total (-(82 / 10000 : ℚ))
            (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i)) with hL | hL
        · rw [min_eq_left hL]
          exact (min_le_left _ _).trans (by norm_num)
        · rw [min_eq_right hL]
          have hR := min_le_right (-(821 / 100000 : ℚ))
            (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i) - 1 / 100000)
          linarith only [hR]
      linarith only [hUp, hM1]
    · have hUp := csluStep32_signed_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
        (getB32 s4.mem.dyn.hCur i) (getB32 fwd4.1 i) (getB32 fwd4.2.1 i) hHC.1 hGF hVF
        (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num))
        (H := (160 / 1000) * initGateUpper i) (V := 21 / 10000)
        (by rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
              (rw [hSC]; have h1 := abs_le.mp hHC.2.1; simp only [one_mul, neg_mul]
               linarith only [h1.1, h1.2]))
        hVHi
      rw [← hh] at hUp
      have hIU := initGateUpper_nonneg i hi
      nlinarith only [hUp, hGLo, hG0L, hG1U, hIU]

theorem cslu_rs_step4_diffSum {a2 : Fin 2}
    (wMem4 wMem0 fwdH : Array Binary32)
    (hWMem : ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 wMem4 (a2.val * 16 + i)) -
        numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
        (11 / 10000) * initGateUpper i + 1 / 100000)
    (hFwdH : ∀ i, i < 16 → i % 2 = 0 → |numerical32 (getB32 fwdH i)| ≤ 155 / 1000) :
    |(∑ k ∈ Finset.range 8,
        numerical32 (getB32 wMem4 (a2.val * 16 + 2 * k)) * numerical32 (getB32 fwdH (2 * k))) -
      (∑ k ∈ Finset.range 8,
        numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) * numerical32 (getB32 fwdH (2 * k)))| ≤
      3 / 10000 := by
  have hSubEq : (∑ k ∈ Finset.range 8,
        numerical32 (getB32 wMem4 (a2.val * 16 + 2 * k)) * numerical32 (getB32 fwdH (2 * k))) -
      (∑ k ∈ Finset.range 8,
        numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) * numerical32 (getB32 fwdH (2 * k))) =
      ∑ k ∈ Finset.range 8,
        (numerical32 (getB32 wMem4 (a2.val * 16 + 2 * k)) -
         numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
          numerical32 (getB32 fwdH (2 * k)) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hSubEq]
  calc |∑ k ∈ Finset.range 8, _|
      ≤ ∑ k ∈ Finset.range 8,
          |(numerical32 (getB32 wMem4 (a2.val * 16 + 2 * k)) -
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
              numerical32 (getB32 fwdH (2 * k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range 8,
          ((11 / 10000) * initGateUpper (2 * k) + 1 / 100000) * (155 / 1000) :=
        Finset.sum_le_sum fun k hk => by
          have hk8 := Finset.mem_range.mp hk; rw [abs_mul]
          exact mul_le_mul (hWMem (2 * k) (by omega) (by omega))
            (hFwdH (2 * k) (by omega) (by omega)) (abs_nonneg _)
            (by have hIU := initGateUpper_nonneg (2 * k) (by omega); linarith only [hIU])
    _ = (11 / 10000) * (155 / 1000) * (145 / 128) + 8 * ((1 / 100000) * (155 / 1000)) := by
        have hSp : ∀ k, ((11 / 10000 : ℚ) * initGateUpper (2 * k) + 1 / 100000) *
          (155 / 1000) =
            ((11 / 10000) * (155 / 1000)) * initGateUpper (2 * k) +
            (1 / 100000) * (155 / 1000) := fun _ => by ring
        simp_rw [hSp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_initGateUpper,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    _ ≤ 3 / 10000 := by norm_num

theorem cslu_rs_step4_big5 {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s4 s5 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr4 : Acorn.Cslu.CsluPrevRecord 2} {td4 : Binary32}
    {fwd4 : Array Binary32 × Array Binary32 × Array Binary32}
    (hSt4 : RsCsluState4 seed a0 hit1 same s4 pr4)
    (hTd4Bnd : (same = true → 98 / 100 ≤ numerical32 td4 ∧ numerical32 td4 ≤ 116 / 100) ∧
      (same = false → -(113 / 100) ≤ numerical32 td4 ∧ numerical32 td4 ≤ -(10225 / 10000)))
    (hS4HCur : s5.mem.dyn.hCur = fwd4.2.2)
    (hS5BvF : ∀ i, i < 16 → (getB32 s5.mem.params.bv i).Finite)
    (hV4Eq : ∀ i, i < 16 → getB32 fwd4.2.1 i =
      Acorn.Cslu.unitAct32 .value (admit32 (getB32 s4.mem.params.bv i)))
    (hJP4Val : ∀ i, i < 16 → numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
      Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s4.memHead.wMem s4.head.wNl s4.cross.gateWMem pr4.base.pPre pr4.base.qPre
      pr4.base.action.val).val i) = numerical32 (getB32 s4.memHead.wMem (pr4.base.action.val * 16 +
        i)))
    (hMono : ∀ i, i < 16 → i % 2 = 0 →
      (0 ≤ numerical32 td4 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s4.memHead.wMem s4.head.wNl s4.cross.gateWMem pr4.base.pPre pr4.base.qPre
          pr4.base.action.val).val i) →
        numerical32 (getB32 s4.mem.params.bv i) ≤ numerical32 (getB32 s5.mem.params.bv i)) ∧
      (numerical32 td4 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s4.memHead.wMem s4.head.wNl s4.cross.gateWMem pr4.base.pPre pr4.base.qPre
          pr4.base.action.val).val i) ≤ 0 →
        numerical32 (getB32 s5.mem.params.bv i) ≤ numerical32 (getB32 s4.mem.params.bv i)))
    (hFwd4Big : ∀ i, i < 16 → i % 2 = 0 →
      let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
      let wMem0 := s0.memHead.wMem
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true → -(83 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.2 i)) ∧
      (same = false →
        min (-(821 / 100000)) (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.1 i) -
          1 / 100000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.2 i) ∧
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd4.2.2 i) ≤
          (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
            22 / 10000)) :
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let wMem0 := s0.memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
      let s := s0Sign a0 hit1 wMem0 i
      1 / 100 ≤ |w0| →
      (same = true →
        -(83 / 10000) ≤ s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
        -(8 / 1000) ≤ s * numerical32 (getB32 s5.mem.params.bv i)) ∧
      (same = false →
        s * numerical32 (getB32 s5.mem.params.bv i) ≤ 2 / 1000 ∧
        min (-(821 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
          (admit32 (getB32 s5.mem.params.bv i))) - 2 / 100000) ≤
          s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
        s * numerical32 (getB32 s5.mem.dyn.hCur i) ≤
          (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
            22 / 10000) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  intro i hi hEv hWBig
  let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
  let s := s0Sign a0 hit1 wMem0 i
  have hM := hMono i hi hEv
  have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW i hi hEv
  have hDW := abs_le.mp (hSt4.wMemA2 i hi hEv)
  have hIU := initGateUpper_le_half i hi
  have hSJPos : 0 ≤ s * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
      Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s4.memHead.wMem s4.head.wNl s4.cross.gateWMem pr4.base.pPre pr4.base.qPre
      pr4.base.action.val).val i) := by
    rw [hJP4Val i hi, hSt4.prAct]
    dsimp only [s]
    rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
      (have h1 := hW.2.2.2.2.2.2.1; rw [hSC] at h1 ⊢; simp only [one_mul,
        neg_mul] at h1 ⊢; linarith only [h1, hDW.1, hDW.2, hIU, hWBig])
  have hF4 := hFwd4Big i hi hEv hWBig
  obtain ⟨_, hBv4T, hBv4F⟩ := hSt4.bigW0 i hi hEv hWBig
  constructor
  · intro hS
    refine ⟨by rw [hS4HCur]; exact hF4.1 hS, ?_⟩
    have hTdPos : 98 / 100 ≤ numerical32 td4 := (hTd4Bnd.1 hS).1
    dsimp only [s] at hSJPos ⊢
    rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
      (rw [hSC] at hSJPos ⊢; simp only [one_mul, neg_mul] at hSJPos ⊢)
    · have hPrev : -(8 / 1000) ≤ numerical32 (getB32 s4.mem.params.bv i) := by
        have hP := hBv4T hS; rw [hSC, one_mul] at hP; exact hP
      exact hPrev.trans (hM.1 (by nlinarith only [hTdPos, hSJPos]))
    · have hPrev : -(8 / 1000) ≤ -numerical32 (getB32 s4.mem.params.bv i) := by
        have hP := hBv4T hS; rw [hSC, neg_mul, one_mul] at hP; exact hP
      linarith only [hM.2 (by nlinarith only [hTdPos, hSJPos]), hPrev]
  · intro hS
    have hTdNeg : numerical32 td4 ≤ -(10225 / 10000) := (hTd4Bnd.2 hS).2
    have hBvMono : s * numerical32 (getB32 s5.mem.params.bv i) ≤
        s * numerical32 (getB32 s4.mem.params.bv i) := by
      dsimp only [s] at hSJPos ⊢
      rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
        (rw [hSC] at hSJPos ⊢; simp only [one_mul, neg_mul] at hSJPos ⊢)
      · exact hM.2 (by nlinarith only [hTdNeg, hSJPos])
      · linarith only [hM.1 (by nlinarith only [hTdNeg, hSJPos])]
    have hBv5Le : s * numerical32 (getB32 s5.mem.params.bv i) ≤ 2 / 1000 :=
      hBvMono.trans (hBv4F hS)
    have hV5LeV4 : s *
      numerical32 (Acorn.Cslu.unitAct32 .value (admit32 (getB32 s5.mem.params.bv i))) ≤
        s * numerical32 (getB32 fwd4.2.1 i) + 1 / 1000000 := by
      rw [hV4Eq i hi, admit32_of_finite _ (hSt4.bv i hi).1, admit32_of_finite _ (hS5BvF i hi)]
      dsimp only [s] at hBvMono ⊢
      rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
        (rw [hSC] at hBvMono ⊢; simp only [one_mul, neg_mul] at hBvMono ⊢)
      · exact unitAct32_value_mono (hS5BvF i hi) (hSt4.bv i hi).1 hBvMono
      · have hM' := unitAct32_value_mono (hSt4.bv i hi).1 (hS5BvF i hi) (by linarith only [hBvMono])
        linarith only [hM']
    have hMinLe : min (-(821 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
          (admit32 (getB32 s5.mem.params.bv i))) - 2 / 100000) ≤
        min (-(821 / 100000)) (s * numerical32 (getB32 fwd4.2.1 i) - 1 / 100000) :=
      min_le_min_left _ (by linarith only [hV5LeV4])
    rw [hS4HCur]
    exact ⟨hBv5Le, hMinLe.trans (hF4.2 hS).1, (hF4.2 hS).2⟩

end AcornVerif.V2.CsluRegimeShift
