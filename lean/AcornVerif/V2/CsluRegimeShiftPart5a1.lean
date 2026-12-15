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

theorem cslu_rs_step5_sumDiff {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s5 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr5 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt5 : RsCsluState5 seed a0 hit1 false s5 pr5) (fwdH : Array Binary32)
    (hF : ∀ i, i < 16 → i % 2 = 0 →
      let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
      |numerical32 (getB32 fwdH i)| ≤ 205 / 1000 ∧
      |numerical32 (getB32 fwdH i) - numerical32 (getB32 s5.mem.dyn.hCur i)| ≤
        (43 / 100) * initGateUpper i + 1 / 100000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        s0Sign a0 hit1 wMem0 i * (numerical32 (getB32 fwdH i) -
          numerical32 (getB32 s5.mem.dyn.hCur i)) ≤ (13 / 1000) * initGateUpper i + 1 / 100000)) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    (∑ k ∈ Finset.range 8,
        numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdH (2 * k))) -
      (∑ k ∈ Finset.range 8,
        numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 s5.mem.dyn.hCur (2 * k))) ≤ 7 / 1000 := by
  dsimp only
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  rw [← Finset.sum_sub_distrib]
  calc ∑ k ∈ Finset.range 8,
        (numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdH (2 * k)) -
         numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 s5.mem.dyn.hCur (2 * k)))
      ≤ ∑ k ∈ Finset.range 8,
          ((43 / 10000 + (49 / 10000) * (205 / 1000)) * initGateUpper (2 * k) +
           1 / 10000) := Finset.sum_le_sum fun k hk => by
        have hk8 := Finset.mem_range.mp hk
        have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
        have hFk := hF (2 * k) (by omega) (by omega)
        have hDW := hSt5.wMemA2 (2 * k) (by omega) (by omega)
        have hId : numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwdH (2 * k)) -
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s5.mem.dyn.hCur (2 * k)) =
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
              (numerical32 (getB32 fwdH (2 * k)) -
               numerical32 (getB32 s5.mem.dyn.hCur (2 * k))) +
            (numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) -
             numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
              numerical32 (getB32 fwdH (2 * k)) := by ring
        rw [hId]
        have hIU := initGateUpper_nonneg (2 * k) (by omega)
        have hP2 : |(numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) -
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
            numerical32 (getB32 fwdH (2 * k))| ≤
            ((49 / 10000) * initGateUpper (2 * k) + 2 / 100000) * (205 / 1000) := by
          rw [abs_mul]; exact mul_le_mul hDW hFk.1 (abs_nonneg _) (by linarith only [hIU])
        have hP1 : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            (numerical32 (getB32 fwdH (2 * k)) -
             numerical32 (getB32 s5.mem.dyn.hCur (2 * k))) ≤
            (43 / 10000) * initGateUpper (2 * k) + 5 / 100000 := by
          by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
          · have hDM := hFk.2.2 hBig
            have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
            have hProd : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                (numerical32 (getB32 fwdH (2 * k)) -
                 numerical32 (getB32 s5.mem.dyn.hCur (2 * k))) =
                (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 + 2 *
                  k))) *
                (s0Sign a0 hit1 wMem0 (2 * k) * (numerical32 (getB32 fwdH (2 * k)) -
                 numerical32 (getB32 s5.mem.dyn.hCur (2 * k)))) := by
              calc _ = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                    (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                     (numerical32 (getB32 fwdH (2 * k)) -
                      numerical32 (getB32 s5.mem.dyn.hCur (2 * k)))) := by rw [hS2, one_mul]
                _ = _ := by ring
            rw [hProd]
            have hWLo := hW.2.2.2.2.2.2.1
            have hWA2 : s0Sign a0 hit1 wMem0 (2 * k) *
                numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) ≤ 885 / 10000 := by
              have hB : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
                cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
                · exact hW.2.2.2.1
                · exact hW.2.2.1
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                (rw [hSC]; have hB' := abs_le.mp hB; simp only [one_mul, neg_mul]
                 linarith only [hB'.1, hB'.2])
            dsimp only [a2] at hWLo hWA2 ⊢
            nlinarith only [hDM, hWLo, hWA2, hBig, hIU]
          · have hWLe : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 1 / 100 +
                1 / 100000 := by
              have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
              have hAbsNn : 0 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| := abs_nonneg _
              have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                lt_of_not_ge hBig
              dsimp only [a2] at h1 h2 ⊢
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                (rw [hSC] at h1 h2; simp only [one_mul, neg_mul] at h1 h2
                 rw [abs_le]; constructor <;> linarith only [h1, h2, hLt, hAbsNn])
            have hP := mul_le_mul hWLe hFk.2.1 (abs_nonneg _) (by norm_num)
            rw [← abs_mul] at hP
            have hIULe := initGateUpper_le_half (2 * k) (by omega)
            linarith only [(abs_le.mp hP).2, hIU, hIULe]
        linarith only [(abs_le.mp hP2).2, hP1]
    _ = (43 / 10000 + (49 / 10000) * (205 / 1000)) * (145 / 128) + 8 * (1 / 10000) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_initGateUpper, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; norm_num
    _ ≤ 7 / 1000 := by norm_num

theorem rs_wbias6_arith (same hit1 : Bool) (wNext wOld t5 eff : ℚ)
    (h1 : |wNext - (wOld + eff * t5)| ≤ 1 / 100000)
    (hEL : 46 / 1000 ≤ eff) (hEU : eff ≤ 801 / 10000)
    (hTT : same = true → -(58 / 1000) ≤ t5 ∧ t5 ≤ 5 / 10)
    (hTF : same = false → -(5 / 10) ≤ t5 ∧ t5 ≤ -(29 / 1000))
    (hWTT : same = true → hit1 = true → 167 / 1000 ≤ wOld ∧ wOld ≤ 225 / 1000)
    (hWTF : same = true → hit1 = false → 104 / 1000 ≤ wOld ∧ wOld ≤ 163 / 1000)
    (hWFT : same = false → hit1 = true → -(96 / 1000) ≤ wOld ∧ wOld ≤ -(46 / 1000))
    (hWFF : same = false → hit1 = false → -(160 / 1000) ≤ wOld ∧ wOld ≤ -(108 / 1000)) :
    (same = true → hit1 = true → 162 / 1000 ≤ wNext ∧ wNext ≤ 266 / 1000) ∧
    (same = true → hit1 = false → 99 / 1000 ≤ wNext ∧ wNext ≤ 204 / 1000) ∧
    (same = false → hit1 = true → -(137 / 1000) ≤ wNext ∧ wNext ≤ -(47 / 1000)) ∧
    (same = false → hit1 = false → -(201 / 1000) ≤ wNext ∧ wNext ≤ -(109 / 1000)) := by
  have h1' := abs_le.mp h1
  refine ⟨fun hS hH => ?_, fun hS hH => ?_, fun hS hH => ?_, fun hS hH => ?_⟩
  · have hT := hTT hS; have hW := hWTT hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hW.1, hW.2]
  · have hT := hTT hS; have hW := hWTF hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hW.1, hW.2]
  · have hT := hTF hS; have hW := hWFT hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hW.1, hW.2]
  · have hT := hTF hS; have hW := hWFF hS hH
    constructor <;> nlinarith only [h1'.1, h1'.2, hEL, hEU, hT.1, hT.2, hW.1, hW.2]

theorem cslu_rs_step5_fwd {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s5 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr5 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt5 : RsCsluState5 seed a0 hit1 same s5 pr5) (obs5 : Array Binary32)
    (hObsZ : ∀ j, getB32 obs5 j = .zero) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let fwd5 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s5.cfg s5.mem obs5).val
    ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd5.1 i).Finite ∧
      g0Val i / (118 / 100) - 1 / 100000 ≤ numerical32 (getB32 fwd5.1 i) ∧
      0 ≤ numerical32 (getB32 fwd5.1 i) ∧
      numerical32 (getB32 fwd5.1 i) ≤ (118 / 100) * initGateUpper i + 1 / 100000 ∧
      numerical32 (getB32 fwd5.1 i) ≤ 1 ∧
      (getB32 fwd5.2.1 i).Finite ∧ |numerical32 (getB32 fwd5.2.1 i)| ≤ 201 / 1000 ∧
      (getB32 fwd5.2.2 i).Finite ∧
      |numerical32 (getB32 fwd5.2.2 i)| ≤ (570 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd5.2.2 i)| ≤ 205 / 1000 ∧
      |numerical32 (getB32 fwd5.2.2 i) - numerical32 (getB32 s5.mem.dyn.hCur i)| ≤
        (43 / 100) * initGateUpper i + 1 / 100000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true → -(84 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.2 i)) ∧
        (same = false →
          s0Sign a0 hit1 wMem0 i * (numerical32 (getB32 fwd5.2.2 i) -
            numerical32 (getB32 s5.mem.dyn.hCur i)) ≤ (13 / 1000) * initGateUpper i + 1 / 100000 ∧
          min (-(822 / 100000)) (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) -
            3 / 100000) ≤
            s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.2 i) ∧
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.2 i) ≤
            (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) +
              221 / 100000)) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hRec5 := recForward_zeroObs s5.cfg s5.mem obs5 (by rw [hSt5.inv.cfg_eq]; rfl) hObsZ
    hSt5.inv.bv_odd_zero hSt5.inv.hCur_odd_zero
  set fwd5 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s5.cfg s5.mem obs5).val
  intro i hi hEv
  have hR := hRec5.1 i hi
  change getB32 fwd5.1 i = _ ∧ getB32 fwd5.2.1 i = _ ∧ getB32 fwd5.2.2 i = _ at hR
  obtain ⟨hg, hv, hh⟩ := hR
  have hG0 := g0Val_bounds i hi hEv
  have hGP := unitAct32_props (admit32 (getB32 s5.mem.params.bg i))
  have hGS := sigmoid_shift_bounds i hi (getB32 s5.mem.params.bg i) (hSt5.bg i hi).1
    (d := 1506 / 10000) (s :=
      118 / 100) (by norm_num) (by norm_num) exp_bound_1506 (hSt5.bg i hi).2
  have hVUp := unitAct32_value_sign_upper 1 (Or.inl rfl) (getB32 s5.mem.params.bv i)
    (hSt5.bv i hi).1 (B := 2008 / 10000) (by norm_num)
    (by rw [one_mul]; exact (abs_le.mp (hSt5.bv i hi).2).2)
  have hVDn := unitAct32_value_sign_upper (-1) (Or.inr rfl) (getB32 s5.mem.params.bv i)
    (hSt5.bv i hi).1 (B := 2008 / 10000) (by norm_num)
    (by linarith only [(abs_le.mp (hSt5.bv i hi).2).1])
  have hVB : |numerical32 (getB32 fwd5.2.1 i)| ≤ 201 / 1000 := by
    rw [hv, admit32_of_finite _ (hSt5.bv i hi).1, abs_le]
    constructor <;> linarith only [hVUp, hVDn]
  have hGF : (getB32 fwd5.1 i).Finite := by rw [hg]; exact hGP.1
  have hGLo : g0Val i / (118 / 100) - 1 / 100000 ≤ numerical32 (getB32 fwd5.1 i) := by
    rw [hg]; exact hGS.1
  have hG0L : 0 ≤ numerical32 (getB32 fwd5.1 i) := by rw [hg]; exact hGP.2.1
  have hG1U : numerical32 (getB32 fwd5.1 i) ≤ 1 := by rw [hg]; exact hGP.2.2.1
  have hGHi : numerical32 (getB32 fwd5.1 i) ≤ (118 / 100) * initGateUpper i + 1 / 100000 := by
    rw [hg]; linarith only [hGS.2, hG0.2.1]
  have hVF : (getB32 fwd5.2.1 i).Finite := by rw [hv]; exact (unitAct32_props _).2.2.2.1
  have hHC := hSt5.hCur i hi hEv
  have hStp := (csluStep32_props (getB32 s5.mem.dyn.hCur i) (getB32 fwd5.1 i)
    (getB32 fwd5.2.1 i)).2.1 hHC.1 hGF hVF
    (by linarith only [(abs_le.mp hHC.2.2).1]) (by linarith only [(abs_le.mp hHC.2.2).2])
    hG0L hG1U (by linarith only [(abs_le.mp hVB).1]) (by linarith only [(abs_le.mp hVB).2])
  rw [← hg, ← hv] at hh
  have hE := abs_le.mp hStp.2.2; rw [← hh] at hE
  have hHA1 : |numerical32 (getB32 fwd5.2.2 i)| ≤ (570 / 1000) * initGateUpper i := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp (cast_abs_le_real hHC.2.1); push_cast at h1
    have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
    have h3 : (numerical32 (getB32 fwd5.1 i) : ℝ) ≤ (118 / 100) * (initGateUpper i : ℝ) +
        1 / 100000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
    have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd5.1 i) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
    have h5 : (numerical32 (getB32 fwd5.1 i) : ℝ) ≤ 1 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
    have hIU : (1 / 128 : ℝ) ≤ (initGateUpper i : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr (initGateUpper_ge i hi); push_cast at h; exact h
    rw [abs_le]
    constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3, h4, h5, hIU]
  have hHA2 : |numerical32 (getB32 fwd5.2.2 i)| ≤ 205 / 1000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp (cast_abs_le_real hHC.2.2); push_cast at h1
    have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
    have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd5.1 i) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
    have h5 : (numerical32 (getB32 fwd5.1 i) : ℝ) ≤ 1 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
    rw [abs_le]
    constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h4, h5]
  have hHDiff : |numerical32 (getB32 fwd5.2.2 i) - numerical32 (getB32 s5.mem.dyn.hCur i)| ≤
      (43 / 100) * initGateUpper i + 1 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp (cast_abs_le_real hHC.2.2); push_cast at h1
    have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
    have h3 : (numerical32 (getB32 fwd5.1 i) : ℝ) ≤ (118 / 100) * (initGateUpper i : ℝ) +
        1 / 100000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
    have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd5.1 i) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
    rw [abs_le]
    constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3, h4]
  refine ⟨hGF, hGLo, hG0L, hGHi, hG1U, hVF, hVB, hRec5.2.1 i, hHA1, hHA2, hHDiff, fun hWBig => ?_⟩
  obtain ⟨hB5T, hB5F⟩ := hSt5.bigW0 i hi hEv hWBig
  constructor
  · intro hS
    have hVLo : -(81 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) := by
      rw [hv, admit32_of_finite _ (hSt5.bv i hi).1]
      have hNeg := unitAct32_value_sign_upper (-s0Sign a0 hit1 wMem0 i)
        (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
        (getB32 s5.mem.params.bv i) (hSt5.bv i hi).1 (B := 8 / 1000) (by norm_num)
        (by have hT := (hB5T hS).2; dsimp only [wMem0, s0]; linarith only [hT])
      linarith only [hNeg]
    have hUp := csluStep32_signed_upper (-s0Sign a0 hit1 wMem0 i)
      (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
      (getB32 s5.mem.dyn.hCur i) (getB32 fwd5.1 i) (getB32 fwd5.2.1 i) hHC.1 hGF hVF
      (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num)) (H := 83 / 10000)
      (V := 83 / 10000) (by have hT := (hB5T hS).1; dsimp only [wMem0, s0]; linarith only [hT])
      (by linarith only [hVLo])
    rw [← hh] at hUp; linarith only [hUp]
  · intro hS
    obtain ⟨hBv5Hi, hH4Min, hH4Hi⟩ := hB5F hS
    have hVHi : s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) ≤ 21 / 10000 := by
      rw [hv, admit32_of_finite _ (hSt5.bv i hi).1]
      exact (unitAct32_value_sign_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
        (getB32 s5.mem.params.bv i) (hSt5.bv i hi).1 (B := 2 / 1000) (by norm_num) hBv5Hi).trans
          (by norm_num)
    have hDM := csluStep32_diff_monotone (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
      (getB32 s5.mem.dyn.hCur i) (getB32 fwd5.1 i) (getB32 fwd5.2.1 i) hHC.1 hGF hVF
      (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num))
      (eps := 83 / 10000) (δ := 21 / 10000)
      (by
        rw [hv]
        exact (min_le_min (by norm_num) (by dsimp only [wMem0, s0]; linarith only [])).trans hH4Min)
      hVHi (by norm_num)
    rw [← hh] at hDM
    refine ⟨by nlinarith only [hDM, hGHi, hG0L], ?_, ?_⟩
    · set m := min (-(821 / 100000 : ℚ))
        (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) - 2 / 100000)
      have hML : m ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s5.mem.dyn.hCur i) := by
        dsimp only [m, wMem0, s0]
        rw [hv]
        exact hH4Min
      have hMR : m ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) := by
        have h1 : m ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) - 2 / 100000 :=
          min_le_right _ _
        linarith only [h1]
      have hUp := csluStep32_signed_upper (-s0Sign a0 hit1 wMem0 i)
        (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
        (getB32 s5.mem.dyn.hCur i) (getB32 fwd5.1 i) (getB32 fwd5.2.1 i) hHC.1 hGF hVF
        (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num)) (H := -m) (V := -m)
        (by linarith only [hML]) (by linarith only [hMR])
      rw [← hh] at hUp
      have hM1 : min (-(822 / 100000 : ℚ))
          (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) - 3 / 100000) ≤
          m - 1 / 1000000 := by
        dsimp only [m]
        rcases le_total (-(821 / 100000 : ℚ))
            (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) - 2 / 100000) with hL | hL
        · rw [min_eq_left hL]
          exact (min_le_left _ _).trans (by norm_num)
        · rw [min_eq_right hL]
          have hR := min_le_right (-(822 / 100000 : ℚ))
            (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) - 3 / 100000)
          linarith only [hR]
      linarith only [hUp, hM1]
    · have hUp := csluStep32_signed_upper (s0Sign a0 hit1 wMem0 i) (s0Sign_cases a0 hit1 wMem0 i)
        (getB32 s5.mem.dyn.hCur i) (getB32 fwd5.1 i) (getB32 fwd5.2.1 i) hHC.1 hGF hVF
        (hHC.2.2.trans (by norm_num)) hG0L hG1U (hVB.trans (by norm_num))
        (H := (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
          22 / 10000)
        (V := 21 / 10000) hH4Hi hVHi
      rw [← hh] at hUp
      have hIU : 0 ≤ initGateUpper i := by linarith only [hG0.1, hG0.2.1]
      have hOmNn : 0 ≤ 1 - (g0Val i / (118 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
      have h1 : 1 - numerical32 (getB32 fwd5.1 i) ≤ 1 - (g0Val i / (118 / 100) - 1 / 100000) :=
        by linarith only [hGLo]
      have h2 : 1 - (g0Val i / (112 / 100) - 1 / 100000) ≤ 1 - (g0Val i / (118 / 100) -
        1 / 100000) := by linarith only [hG0.1]
      have h3 : 0 ≤ 1 - (g0Val i / (112 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
      have hProd1 : (1 - numerical32 (getB32 fwd5.1 i)) *
          ((1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i)) ≤
          (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) := by
        rw [sq]
        have hM := mul_le_mul h1 h2 h3 hOmNn
        nlinarith only [hM, hIU]
      nlinarith only [hUp, hProd1, hG0L, hG1U]

end AcornVerif.V2.CsluRegimeShift
