module

public import AcornVerif.V2.CsluZeroObsAdv
public import AcornVerif.V2.CsluStreamRegimeShiftPart1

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
open AcornVerif.V2.CsluStream

theorem rs_stream_step6_traces {a0 : Fin 2} {hit1 same : Bool}
    {s6 s7 : Acorn.Cslu.CsluState rsW} {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 0 a0 hit1 same s6 pr6)
    (obs6 : Array Binary32) (fwd6 : Array Binary32 × Array Binary32 × Array Binary32)
    (td6 : Binary32)
    (hObs6 : ∀ j, getB32 obs6 j = .zero)
    (hFwd6Eq : fwd6 = (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      s6.cfg s6.mem obs6).val)
    (hWMem6All1 : ∀ idx, |numerical32 (getB32 s6.memHead.wMem idx)| ≤ 1 / 10)
    (hTd6F : td6.Finite) (hTd6Abs : |numerical32 td6| ≤ 45 / 100)
    (hRecL :
      let recL6 := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire rsW) s6.mem
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire rsW) s6.memHead.wMem s6.head.wNl s6.cross.gateWMem
          pr6.base.pPre pr6.base.qPre pr6.base.action.val).val td6).val
      s7.mem.traces.vBv = recL6.traces.vBv ∧
      s7.mem.traces.eBg = (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire rsW) recL6 obs6 fwd6.1 fwd6.2.1 fwd6.2.2).val.traces.eBg ∧
      s7.mem.traces.eBv = (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire rsW) recL6 obs6 fwd6.1 fwd6.2.1 fwd6.2.2).val.traces.eBv ∧
      recL6.traces.eBg = s6.mem.traces.eBg ∧
      recL6.traces.eBv = s6.mem.traces.eBv ∧
      recL6.dyn = s6.mem.dyn) :
    same = false → ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s7.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s7.mem.traces.eBg i)| ≤ 2 ∧
      (getB32 s7.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s7.mem.traces.eBv i) ∧
      numerical32 (getB32 s7.mem.traces.eBv i) ≤ 4 ∧
      (getB32 s7.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s7.mem.traces.vBv i) ∧
      numerical32 (getB32 s7.mem.traces.vBv i) ≤ 1024 := by
  intro _ i hi hEv
  dsimp only at hRecL
  have hJP6 := computeJPrev_zeroObs_exact rsW s6.memHead.wMem s6.head.wNl
    s6.cross.gateWMem pr6.base.pPre pr6.base.qPre pr6.base.action.val
    hSt6.inv.wMem_finite (fun idx => (hWMem6All1 idx).trans (by norm_num))
    hSt6.inv.wNl_finite hSt6.inv.gateWMem_finite (hSt6.inv.prev_inv pr6 hSt6.prev).2.2.1
  have hRL6 := recLearn_zeroObs_step_detail rsW s6.mem _ td6
    hSt6.inv.bv_size hSt6.inv.bg_size hSt6.inv.vBg_size hSt6.inv.vBv_size
    hSt6.inv.vWg_size hSt6.inv.vWv_size hSt6.inv.eWg_zero hSt6.inv.eWv_zero
    hSt6.inv.vWg_zero hSt6.inv.vWv_zero
    (fun j hj hO => ⟨(hJP6 j hj).1,
      by rw [(hJP6 j hj).2]; exact (hSt6.inv.wMem_odd_zero _ _ hj hO).2⟩)
    (fun j hj _ => ⟨(hJP6 j hj).1, by rw [(hJP6 j hj).2]; exact hWMem6All1 _⟩)
    hSt6.eBg hSt6.eBv hSt6.vBv
    (fun j hj => ⟨(hSt6.bv j hj).1, (hSt6.bv j hj).2.trans (by norm_num)⟩)
    (fun j hj => ⟨(hSt6.bg j hj).1,
      by have := abs_le.mp (hSt6.bg j hj).2; linarith [(initBgForUnit_finite_bounds j hj).2.1],
      by have := abs_le.mp (hSt6.bg j hj).2; linarith [(initBgForUnit_finite_bounds j hj).2.2]⟩)
    hTd6F (hTd6Abs.trans (by norm_num))
  set recL6 := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire rsW) s6.mem
    (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire rsW) s6.memHead.wMem s6.head.wNl s6.cross.gateWMem
      pr6.base.pPre pr6.base.qPre pr6.base.action.val).val td6).val
  have hRec6 := recForward_zeroObs s6.cfg s6.mem obs6 (by rw [hSt6.inv.cfg_eq]; rfl) hObs6
    hSt6.inv.bv_odd_zero hSt6.inv.hCur_odd_zero
  have hR6i := hRec6.1 i hi
  rw [← hFwd6Eq, admit32_of_finite _ (hSt6.bg i hi).1, admit32_of_finite _ (hSt6.bv i hi).1] at hR6i
  have hG6i := sigmoid_shift_bounds i hi (getB32 s6.mem.params.bg i) (hSt6.bg i hi).1
    (by norm_num) (by norm_num) rs_exp_2008 (hSt6.bg i hi).2
  rw [admit32_of_finite _ (hSt6.bg i hi).1] at hG6i
  have hGP6 := unitAct32_props (getB32 s6.mem.params.bg i)
  have hG0i := g0Val_bounds i hi hEv
  have hV6i := unitAct32_props (getB32 s6.mem.params.bv i)
  have hV6Abs : |numerical32 (getB32 fwd6.2.1 i)| ≤ 1 / 2 := by
    rw [hR6i.2.1]
    have hP := unitAct32_value_sign_upper 1 (Or.inl rfl) _ (hSt6.bv i hi).1
      (B := 2510 / 10000) (by norm_num) (by rw [one_mul]; exact (abs_le.mp (hSt6.bv i hi).2).2)
    have hN := unitAct32_value_sign_upper (-1) (Or.inr rfl) _ (hSt6.bv i hi).1
      (B := 2510 / 10000) (by norm_num)
      (by rw [neg_one_mul]; linarith [(abs_le.mp (hSt6.bv i hi).2).1])
    rw [abs_le]; constructor <;> linarith only [hP, hN]
  have hTr6 := recAdvance_zeroObs_trace_step_le4 rsW recL6 obs6 fwd6.1 fwd6.2.1 fwd6.2.2
    hObs6 (by rw [hRecL.2.2.2.1]; exact hSt6.eBgSz)
    (by rw [hRecL.2.2.2.2.1]; exact hSt6.eBvSz) i hi
    (by rw [hR6i.1]; exact hGP6.1) (by rw [hR6i.1]; exact hGP6.2.1)
    (by rw [hR6i.1]; exact hGP6.2.2.1)
    (by rw [hR6i.2.1]; exact hV6i.2.2.2.1) (hV6Abs.trans (by norm_num))
    (by rw [hRecL.2.2.2.2.2]; exact (hSt6.hCur i hi hEv).1)
    (by rw [hRecL.2.2.2.2.2]; exact (hSt6.hCur i hi hEv).2.2.trans (by norm_num))
    (by rw [hRecL.2.2.2.1]; exact (hSt6.eBg i hi hEv).1)
    (by rw [hRecL.2.2.2.1]; exact (hSt6.eBg i hi hEv).2)
    (by rw [hRecL.2.2.2.2.1]; exact (hSt6.eBv i hi hEv).1)
    (by rw [hRecL.2.2.2.2.1]; exact (hSt6.eBv i hi hEv).2.1)
    (by rw [hRecL.2.2.2.2.1]; exact (hSt6.eBv i hi hEv).2.2)
  have hGLo : 5 / 1000 ≤ numerical32 (getB32 fwd6.1 i) := by
    rw [hR6i.1]; linarith [hG6i.1, hG0i.1]
  have hRLi := hRL6 i hi hEv
  have hTrBvA := abs_le.mp hTr6.2.2.2.2.2.2
  have hV6Sq : 0 ≤ numerical32 (getB32 fwd6.2.1 i) * numerical32 (getB32 fwd6.2.1 i) :=
    mul_self_nonneg _
  rw [hRecL.2.2.2.1, hRecL.2.2.2.2.1, hRecL.2.2.2.2.2] at hTr6
  rw [hRecL.2.2.2.2.1] at hTrBvA
  rw [hRecL.2.1, hRecL.2.2.1, hRecL.1]
  refine ⟨hTr6.2.2.1, ?_, hTr6.2.2.2.2.1, hTr6.2.2.2.2.2.1, ?_,
    hRLi.2.2.2.2.1, hRLi.2.2.2.2.2.1, hRLi.2.2.2.2.2.2.1⟩
  · have hG1 : numerical32 (getB32 fwd6.1 i) ≤ 1 := by rw [hR6i.1]; exact hGP6.2.2.1
    nlinarith only [hTr6.2.2.2.1, (hSt6.eBg i hi hEv).2, hV6Abs, (hSt6.hCur i hi hEv).2.2,
      hGLo, hG1]
  · have hG1 : numerical32 (getB32 fwd6.1 i) ≤ 1 := by rw [hR6i.1]; exact hGP6.2.2.1
    nlinarith only [hTrBvA.2, (hSt6.eBv i hi hEv).2.2, hV6Sq, hGLo, hG1]

theorem rs_stream_step6_bigW0 {a0 : Fin 2} {hit1 same : Bool}
    {s6 s7 : Acorn.Cslu.CsluState rsW} {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 0 a0 hit1 same s6 pr6)
    (obs6 : Array Binary32) (hObs6 : ∀ j, getB32 obs6 j = .zero)
    (hHCur7 : s7.mem.dyn.hCur =
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs6).val.2.2)
    (hBvStep : ∀ i, i < 16 → (getB32 s7.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s7.mem.params.bv i) - numerical32 (getB32 s6.mem.params.bv i)| ≤
        502 / 10000) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true →
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s7.mem.dyn.hCur i) ≤ rsH7Pos i ∧
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s7.mem.params.bv i) ≤ 1092 / 10000) ∧
      (same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.dyn.hCur i) ≤ rsH6Upper i ∧
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.params.bv i) ≤ 522 / 10000) := by
  intro wMem0 i hi hEv hWBig
  obtain ⟨hB6T, hB6F⟩ := hSt6.bigW0 i hi hEv hWBig
  have hBvD := abs_le.mp (hBvStep i hi).2
  have hSC := s0Sign_cases a0 hit1 wMem0 i
  refine ⟨fun hS => ⟨?_, ?_⟩, fun hS => ⟨?_, ?_⟩⟩
  · rw [hHCur7]
    have hNegSC : -(s0Sign a0 hit1 wMem0 i) = 1 ∨ -(s0Sign a0 hit1 wMem0 i) = -1 := by
      rcases hSC with h | h <;> [exact Or.inr (by rw [h]); exact Or.inl (by rw [h]; norm_num)]
    exact (rs_fwd_signed_step s6 obs6 hSt6.inv hObs6 hNegSC (by norm_num) (by norm_num)
      rs_exp_2008 (by norm_num) (by norm_num) i hi hEv (hSt6.bg i hi) (hSt6.bv i hi).1
      (by linarith [(hB6T hS).2]) ⟨(hSt6.hCur i hi hEv).1,
        (hSt6.hCur i hi hEv).2.2.trans (by norm_num)⟩
      (by linarith [(hB6T hS).1]) (rs_signed_table_step_check i hi).2.2.2.1).2
  · rcases hSC with h | h <;> (have hP := (hB6T hS).2; rw [h] at hP ⊢; linarith)
  · rw [hHCur7]
    have hRec6 := recForward_zeroObs s6.cfg s6.mem obs6 (by rw [hSt6.inv.cfg_eq]; rfl) hObs6
      hSt6.inv.bv_odd_zero hSt6.inv.hCur_odd_zero
    have hR6i := hRec6.1 i hi
    rw [admit32_of_finite _ (hSt6.bg i hi).1, admit32_of_finite _ (hSt6.bv i hi).1] at hR6i
    have hG6i := sigmoid_shift_bounds i hi (getB32 s6.mem.params.bg i) (hSt6.bg i hi).1
      (by norm_num) (by norm_num) rs_exp_2008 (hSt6.bg i hi).2
    rw [admit32_of_finite _ (hSt6.bg i hi).1] at hG6i
    have hGP6 := unitAct32_props (getB32 s6.mem.params.bg i)
    have hG0i := g0Val_bounds i hi hEv
    have hV6i := unitAct32_props (getB32 s6.mem.params.bv i)
    have hV6Abs : |numerical32 (Acorn.Cslu.unitAct32 .value (getB32 s6.mem.params.bv i))| ≤ 1 :=
      abs_le.mpr ⟨hV6i.2.2.2.2.1, hV6i.2.2.2.2.2.1⟩
    have hSV := unitAct32_value_sign_upper _ hSC (getB32 s6.mem.params.bv i) (hSt6.bv i hi).1
      (by norm_num) (hB6F hS).1
    have hSU := csluStep32_signed_upper _ hSC (getB32 s6.mem.dyn.hCur i)
      (Acorn.Cslu.unitAct32 .gate (getB32 s6.mem.params.bg i))
      (Acorn.Cslu.unitAct32 .value (getB32 s6.mem.params.bv i))
      (hSt6.hCur i hi hEv).1 hGP6.1 hV6i.2.2.2.1
      ((hSt6.hCur i hi hEv).2.2.trans (by norm_num)) hGP6.2.1 hGP6.2.2.1 hV6Abs
      (hB6F hS).2.2 hSV
    rw [hR6i.2.2]
    have h1mLe : 1 - numerical32 (Acorn.Cslu.unitAct32 .gate (getB32 s6.mem.params.bg i)) ≤
        1 - (g0Val i / (124 / 100) - 1 / 100000) := by linarith [hG6i.1]
    have hSqLe : (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 ≤
        (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 := by
      have hA : 0 ≤ 1 - (g0Val i / (118 / 100) - 1 / 100000) := by linarith [hG0i.2.2]
      have hB : 1 - (g0Val i / (118 / 100) - 1 / 100000) ≤
          1 - (g0Val i / (124 / 100) - 1 / 100000) := by linarith [hG0i.1]
      exact pow_le_pow_left₀ hA hB 2
    have hCube := rs_h6Upper_from_cube (i / 2) (by omega)
    rw [show 2 * (i / 2) = i by omega] at hCube
    have hIU0 : 0 ≤ (160 / 1000) * initGateUpper i := by
      have := (g0Val_bounds i hi hEv); linarith [this.1, this.2.1]
    have hTerm0 : 0 ≤ (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 *
        ((160 / 1000) * initGateUpper i) := mul_nonneg (sq_nonneg _) hIU0
    have hProd : (1 - numerical32 (Acorn.Cslu.unitAct32 .gate (getB32 s6.mem.params.bg i))) *
        ((1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i)) ≤
        (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 3 *
          ((160 / 1000) * initGateUpper i) := by
      have h1 : (1 - numerical32 (Acorn.Cslu.unitAct32 .gate (getB32 s6.mem.params.bg i))) *
          ((1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i)) ≤
          (1 - numerical32 (Acorn.Cslu.unitAct32 .gate (getB32 s6.mem.params.bg i))) *
          ((1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSqLe hIU0) (by linarith [hGP6.2.2.1])
      have h2 : (1 - numerical32 (Acorn.Cslu.unitAct32 .gate (getB32 s6.mem.params.bg i))) *
          ((1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i)) ≤
          (1 - (g0Val i / (124 / 100) - 1 / 100000)) *
          ((1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i)) :=
        mul_le_mul_of_nonneg_right h1mLe hTerm0
      have h3 : (1 - (g0Val i / (124 / 100) - 1 / 100000)) *
          ((1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i)) =
          (1 - (g0Val i / (124 / 100) - 1 / 100000)) ^ 3 *
            ((160 / 1000) * initGateUpper i) := by ring
      linarith
    nlinarith [hSU, hProd, hCube, hGP6.2.1, hGP6.2.2.1]
  · rcases hSC with h | h <;> (have hP := (hB6F hS).1; rw [h] at hP ⊢; linarith)


theorem rs_stream_step7_bigW0 {a0 : Fin 2} {hit1 same : Bool}
    {s7 s8 : Acorn.Cslu.CsluState rsW}
    {pr7 : Acorn.Cslu.CsluPrevRecord rsW.iface.maxActions.word.toNat}
    (hSt7 : RsStreamSt7 a0 hit1 same s7 pr7)
    (obs7 : Array Binary32) (td7 : Binary32)
    (hObs7 : ∀ j, getB32 obs7 j = .zero)
    (hWMem7All : ∀ idx, |numerical32 (getB32 s7.memHead.wMem idx)| ≤ 1 / 10)
    (hTd7F : td7.Finite) (hTd7Pos : 0 ≤ numerical32 td7) (hTd7Abs : |numerical32 td7| ≤ 12 / 10)
    (hHCur8 : s8.mem.dyn.hCur =
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s7.cfg s7.mem obs7).val.2.2)
    (hBvStep : ∀ i, i < 16 → (getB32 s8.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s8.mem.params.bv i) - numerical32 (getB32 s7.mem.params.bv i)| ≤
        502 / 10000)
    (hP8 : s8.mem.params = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire rsW) s7.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire rsW) s7.memHead.wMem s7.head.wNl s7.cross.gateWMem
        pr7.base.pPre pr7.base.qPre pr7.base.action.val).val td7).val.params) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true →
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s8.mem.dyn.hCur i) ≤ rsH8Pos i ∧
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s8.mem.params.bv i) ≤ 1594 / 10000) ∧
      (same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s8.mem.dyn.hCur i) ≤ rsH8Neg i ∧
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s8.mem.params.bv i) ≤ 522 / 10000) := by
  intro wMem0 i hi hEv hWBig
  have hInitW := csluInit_wMem_act2 rsW rfl 0
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  obtain ⟨hB7T, hB7F⟩ := hSt7.bigW0 i hi hEv hWBig
  have hBvD := abs_le.mp (hBvStep i hi).2
  have hSC := s0Sign_cases a0 hit1 wMem0 i
  refine ⟨fun hS => ⟨?_, ?_⟩, fun hS => ⟨?_, ?_⟩⟩
  · rw [hHCur8]
    have hNegSC : -(s0Sign a0 hit1 wMem0 i) = 1 ∨ -(s0Sign a0 hit1 wMem0 i) = -1 := by
      rcases hSC with h | h <;> [exact Or.inr (by rw [h]); exact Or.inl (by rw [h]; norm_num)]
    exact (rs_fwd_signed_step s7 obs7 hSt7.inv hObs7 hNegSC (by norm_num) (by norm_num)
      rs_exp_2510 (by norm_num) (rs_signed_table_step_check i hi).2.2.2.2.1.1 i hi hEv
      (hSt7.bg i hi) (hSt7.bv i hi).1 (hB7T hS).2
      ⟨(hSt7.hCur i hi hEv).1, (hSt7.hCur i hi hEv).2.trans
        ((rs_hAbs_le_half i hi).1.trans (by norm_num))⟩
      (hB7T hS).1 (rs_signed_table_step_check i hi).2.2.2.2.1.2).2
  · rcases hSC with h | h <;> (have hP := (hB7T hS).2; rw [h] at hP ⊢; linarith)
  · rw [hHCur8]
    exact (rs_fwd_signed_step s7 obs7 hSt7.inv hObs7 hSC (by norm_num) (by norm_num)
      rs_exp_2510 (by norm_num) (rs_signed_table_step_check i hi).1.1 i hi hEv
      (hSt7.bg i hi) (hSt7.bv i hi).1 (hB7F hS).2
      ⟨(hSt7.hCur i hi hEv).1, (hSt7.hCur i hi hEv).2.trans
        ((rs_hAbs_le_half i hi).1.trans (by norm_num))⟩
      (hB7F hS).1 (rs_signed_table_step_check i hi).1.2).2
  · have hTr7 := hSt7.traces hS
    have hJP7 := computeJPrev_zeroObs_exact rsW s7.memHead.wMem s7.head.wNl
      s7.cross.gateWMem pr7.base.pPre pr7.base.qPre pr7.base.action.val
      hSt7.inv.wMem_finite (fun idx => (hWMem7All idx).trans (by norm_num))
      hSt7.inv.wNl_finite hSt7.inv.gateWMem_finite (hSt7.inv.prev_inv pr7 hSt7.prev).2.2.1
    have hRL7 := recLearn_zeroObs_step_detail rsW s7.mem _ td7
      hSt7.inv.bv_size hSt7.inv.bg_size hSt7.inv.vBg_size hSt7.inv.vBv_size
      hSt7.inv.vWg_size hSt7.inv.vWv_size hSt7.inv.eWg_zero hSt7.inv.eWv_zero
      hSt7.inv.vWg_zero hSt7.inv.vWv_zero
      (fun j hj hO => ⟨(hJP7 j hj).1,
        by rw [(hJP7 j hj).2]; exact (hSt7.inv.wMem_odd_zero _ _ hj hO).2⟩)
      (fun j hj _ => ⟨(hJP7 j hj).1, by rw [(hJP7 j hj).2]; exact hWMem7All _⟩)
      (fun j hj hJEv => ⟨(hTr7 j hj hJEv).1, (hTr7 j hj hJEv).2.1⟩)
      (fun j hj hJEv => ⟨(hTr7 j hj hJEv).2.2.1, (hTr7 j hj hJEv).2.2.2.1,
        (hTr7 j hj hJEv).2.2.2.2.1⟩)
      (fun j hj hJEv => ⟨(hTr7 j hj hJEv).2.2.2.2.2.1, (hTr7 j hj hJEv).2.2.2.2.2.2.1,
        (hTr7 j hj hJEv).2.2.2.2.2.2.2⟩)
      (fun j hj => ⟨(hSt7.bv j hj).1, (hSt7.bv j hj).2.trans (by norm_num)⟩)
      (fun j hj => ⟨(hSt7.bg j hj).1,
        by have h := abs_le.mp (hSt7.bg j hj).2
           linarith [(initBgForUnit_finite_bounds j hj).2.1],
        by have h := abs_le.mp (hSt7.bg j hj).2
           linarith [(initBgForUnit_finite_bounds j hj).2.2]⟩)
      hTd7F (hTd7Abs.trans (by norm_num))
    set jPrev7 := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire rsW) s7.memHead.wMem s7.head.wNl s7.cross.gateWMem
        pr7.base.pPre pr7.base.qPre pr7.base.action.val).val
    have hJPEq : numerical32 (getB32 jPrev7 i) =
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i)) := by
      rw [(hJP7 i hi).2, hSt7.prAct, hS]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hSt7.wMemOth i hi
    have hW0S := s0Sign_wMem0 a0 hit1 wMem0 hInitW i hi hEv
    have hSignJP : s0Sign a0 hit1 wMem0 i *
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i)) ≤ 0 := by
      linarith [hW0S.2.2.2.2.2.2.2.2.2, hWBig]
    have hMono := (hRL7 i hi hEv).2.2.2.2.2.2.2
    rw [hP8]
    rcases hSC with h | h
    · have hNegJ : numerical32 (getB32 jPrev7 i) ≤ 0 := by
        rw [hJPEq]; rw [h] at hSignJP; linarith
      have hLe := hMono.2.1 (mul_nonpos_of_nonneg_of_nonpos hTd7Pos hNegJ)
      have hP := (hB7F hS).2; rw [h] at hP ⊢; linarith
    · have hPosJ : 0 ≤ numerical32 (getB32 jPrev7 i) := by
        rw [hJPEq]; rw [h] at hSignJP; linarith
      have hGe := hMono.1 (mul_nonneg hTd7Pos hPosJ)
      have hP := (hB7F hS).2; rw [h] at hP ⊢; linarith

end AcornVerif.V2.CsluStreamRegimeShift
