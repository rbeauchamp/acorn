module

public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluZeroObsAdv
public import AcornVerif.V2.CsluRegimeShiftPart4a1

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

theorem cslu_rs_step4_mem {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s4 s5 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr4 : Acorn.Cslu.CsluPrevRecord 2}
    {obs4 : Array Binary32}
    {fwd4 : Array Binary32 × Array Binary32 × Array Binary32}
    {td4 : Binary32}
    (hSt4 : RsCsluState4 seed a0 hit1 same s4 pr4)
    (hObsZ : ∀ j, getB32 obs4 j = .zero)
    (hTd4F : td4.Finite)
    (hTd4Bnd : (same = true → 98 / 100 ≤ numerical32 td4 ∧ numerical32 td4 ≤ 116 / 100) ∧
      (same = false → -(113 / 100) ≤ numerical32 td4 ∧ numerical32 td4 ≤ -(10225 / 10000)))
    (hS4MemL : CsluStepMemLink s4 s5 pr4 obs4 fwd4 td4)
    (hS4HCur : s5.mem.dyn.hCur = fwd4.2.2)
    (hBvLearn : ∀ i, i < 16 → (getB32 s5.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s5.mem.params.bv i) - numerical32 (getB32 s4.mem.params.bv i)| ≤
        502 / 10000)
    (hRec4V : ∀ i, i < 16 →
      getB32 fwd4.2.1 i = unitAct32 .value (admit32 (getB32 s4.mem.params.bv i)))
    (hWMem4B : ∀ idx, |numerical32 (getB32 s4.memHead.wMem idx)| ≤ 892 / 10000)
    (hFwd4 : ∀ i, i < 16 → i % 2 = 0 →
      let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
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
              22 / 10000))) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (∀ i, i < 16 →
      numerical32 (getB32 s5.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i))) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
        (49 / 10000) * initGateUpper i + 2 / 100000) ∧
    (∀ a : Fin 2, ∀ i, i < 16 →
      (getB32 s5.memHead.betaMem (a.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s5.memHead.betaMem (a.val * 16 + i)) ∧
      numerical32 (getB32 s5.memHead.betaMem (a.val * 16 + i)) ≤ -436 / 100) ∧
    (∀ i, i < 16 → (getB32 s5.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s5.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        1506 / 10000) ∧
    (∀ i, i < 16 → (getB32 s5.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s5.mem.params.bv i)| ≤ 2008 / 10000) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s5.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s5.mem.traces.eBg i)| ≤ 2) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s5.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s5.mem.traces.eBv i) ∧
      numerical32 (getB32 s5.mem.traces.eBv i) ≤ 3) ∧
    s5.mem.traces.eBg.size = 16 ∧
    s5.mem.traces.eBv.size = 16 ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s5.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s5.mem.traces.vBv i) ∧
      numerical32 (getB32 s5.mem.traces.vBv i) ≤ 1024) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
      let s := s0Sign a0 hit1 wMem0 i
      1 / 100 ≤ |w0| →
      (same = true →
        -(83 / 10000) ≤ s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
        -(8 / 1000) ≤ s * numerical32 (getB32 s5.mem.params.bv i)) ∧
      (same = false →
        s * numerical32 (getB32 s5.mem.params.bv i) ≤ 2 / 1000 ∧
        min (-(821 / 100000))
          (s * numerical32 (unitAct32 .value (admit32 (getB32 s5.mem.params.bv i))) - 2 / 100000) ≤
          s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
        s * numerical32 (getB32 s5.mem.dyn.hCur i) ≤
          (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
            22 / 10000)) := by
  dsimp only [CsluStepMemLink] at hS4MemL ⊢
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  have hTd4Abs : |numerical32 td4| ≤ 116 / 100 := by
    cases hS : same
    · have h1 := hTd4Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd4Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  have hUpdM4 := updateMemHead_zeroObs_detail binaryProbeWireInterface s4.head s4.memHead pr4 td4
    hSt4.inv.betaMem_size hSt4.inv.wMem_size hTd4F (hTd4Abs.trans (by norm_num))
    (fun i hi => by
      rw [hSt4.prPrevH]
      by_cases hEv : i % 2 = 0
      · exact ⟨(hSt4.hCur i hi hEv).1, (hSt4.hCur i hi hEv).2.2.trans (by norm_num)⟩
      · exact ⟨(hSt4.inv.hCur_odd_zero i (by omega)).1,
          by rw [(hSt4.inv.hCur_odd_zero i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hO => by rw [hSt4.prPrevH]; exact hSt4.inv.hCur_odd_zero i hO)
    (fun i hi => ⟨(hSt4.betaMem pr4.base.action i hi).1,
      by linarith [(hSt4.betaMem pr4.base.action i hi).2.1],
      by linarith [(hSt4.betaMem pr4.base.action i hi).2.2]⟩)
    (fun i _ => ⟨hSt4.inv.wMem_finite _, (hWMem4B _).trans (by norm_num)⟩)
  have hJP4 := computeJPrev_zeroObs_exact binaryProbeWireInterface s4.memHead.wMem s4.head.wNl
    s4.cross.gateWMem pr4.base.pPre pr4.base.qPre pr4.base.action.val
    hSt4.inv.wMem_finite (fun idx => (hWMem4B idx).trans (by norm_num))
    hSt4.inv.wNl_finite hSt4.inv.gateWMem_finite (hSt4.inv.prev_inv pr4 hSt4.prev).2.2.1
  have hRL4 := recLearn_zeroObs_step_detail binaryProbeWireInterface s4.mem _ td4
    hSt4.inv.bv_size hSt4.inv.bg_size hSt4.inv.vBg_size hSt4.inv.vBv_size
    hSt4.inv.vWg_size hSt4.inv.vWv_size hSt4.inv.eWg_zero hSt4.inv.eWv_zero
    hSt4.inv.vWg_zero hSt4.inv.vWv_zero
    (fun i hi hO => ⟨(hJP4 i hi).1,
      by rw [(hJP4 i hi).2]; exact (hSt4.inv.wMem_odd_zero _ _ hi hO).2⟩)
    (fun i hi _ => ⟨(hJP4 i hi).1, by rw [(hJP4 i hi).2]; exact (hWMem4B _).trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hSt4.eBg i hi hEv).1, (hSt4.eBg i hi hEv).2.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hSt4.eBv i hi hEv).1, (hSt4.eBv i hi hEv).2.1,
      (hSt4.eBv i hi hEv).2.2.trans (by norm_num)⟩)
    hSt4.vBv
    (fun i hi => ⟨(hSt4.bv i hi).1, (hSt4.bv i hi).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt4.bg i hi).1,
      by have := abs_le.mp (hSt4.bg i hi).2; linarith [(initBgForUnit_finite_bounds i hi).2.1],
      by have := abs_le.mp (hSt4.bg i hi).2; linarith [(initBgForUnit_finite_bounds i hi).2.2]⟩)
    hTd4F (hTd4Abs.trans (by norm_num))
  have hBig5 := cslu_rs_step4_big5 hSt4 hTd4Bnd hS4HCur
    (fun i hi => (hBvLearn i hi).1) hRec4V (fun i hi => (hJP4 i hi).2)
    (fun i hi hEv => ⟨fun h => by rw [hS4MemL.2.1]; exact (hRL4 i hi hEv).2.2.2.2.2.2.2.1 h,
      fun h => by rw [hS4MemL.2.1]; exact (hRL4 i hi hEv).2.2.2.2.2.2.2.2.1 h⟩)
    (fun i hi hEv hWBig => (hFwd4 i hi hEv).2.2.2.2.2.2.2.2.2.2 hWBig)
  have hBg5 : ∀ i, i < 16 → (getB32 s5.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s5.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        1506 / 10000 := fun i hi => by
    by_cases hEv : i % 2 = 0
    · have h1 := hRL4 i hi hEv; rw [hS4MemL.2.1]
      have hA := abs_le.mp h1.2.1; have hB := abs_le.mp (hSt4.bg i hi).2
      exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩
    · have hOdd : i % 2 = 1 := by omega
      have hBgKeep : numerical32 (getB32 s5.mem.params.bg i) =
          numerical32 (getB32 s4.mem.params.bg i) := by
        rw [hS4MemL.2.1]
        exact recLearn_zeroObs_odd_bg_eq binaryProbeWireInterface s4.mem _ td4
          hSt4.inv.bg_size hSt4.inv.vBg_size
          (fun j hj hO => ⟨(hJP4 j hj).1,
            by rw [(hJP4 j hj).2]; exact (hSt4.inv.wMem_odd_zero _ _ hj hO).2⟩)
          (fun j hj _ => ⟨(hJP4 j hj).1,
            by rw [(hJP4 j hj).2]; exact (hWMem4B _).trans (by norm_num)⟩)
          (fun j hj hJEv => ⟨(hSt4.eBg j hj hJEv).1, (hSt4.eBg j hj hJEv).2.trans (by norm_num)⟩)
          (fun j hj => ⟨(hSt4.bg j hj).1,
            by have := abs_le.mp (hSt4.bg j hj).2; have := initBgForUnit_finite_bounds j hj
               linarith,
            by have := abs_le.mp (hSt4.bg j hj).2; have := initBgForUnit_finite_bounds j hj
               linarith⟩)
          i hi hOdd (hSt4.inv.vBg_odd_zero i hOdd)
      exact ⟨by rw [hS4MemL.2.1]; exact recLearn_bg_finite s4.mem _ td4 i (hSt4.bg i hi).1,
        by rw [hBgKeep]; exact (hSt4.bg i hi).2.trans (by norm_num)⟩
  have hVBv5 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s5.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s5.mem.traces.vBv i) ∧
      numerical32 (getB32 s5.mem.traces.vBv i) ≤ 1024 := fun i hi hEv => by
    have h1 := hRL4 i hi hEv; rw [hS4MemL.2.2.2.1]
    exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩
  have hTrEq := hS4MemL.2.2.2.2
  generalize (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s4.mem
    (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s4.memHead.wMem s4.head.wNl s4.cross.gateWMem
      pr4.base.pPre pr4.base.qPre pr4.base.action.val).val td4).val = recL at hTrEq
  have hTr5 : ∀ i, i < 16 → i % 2 = 0 →
      ((getB32 s5.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s5.mem.traces.eBg i)| ≤ 2) ∧
      ((getB32 s5.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s5.mem.traces.eBv i) ∧
        numerical32 (getB32 s5.mem.traces.eBv i) ≤ 3) := by
    intro i hi hEv
    have hF := hFwd4 i hi hEv
    have hT := recAdvance_zeroObs_trace_step binaryProbeWireInterface recL obs4
      fwd4.1 fwd4.2.1 fwd4.2.2
      hObsZ (by rw [hTrEq.2.2.1]; exact hSt4.eBgSz)
      (by rw [hTrEq.2.2.2.1]; exact hSt4.eBvSz) i hi
      hF.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1 (hF.2.2.2.2.2.2.1.trans (by norm_num))
      (by rw [hTrEq.2.2.2.2]; exact (hSt4.hCur i hi hEv).1)
      (by rw [hTrEq.2.2.2.2]; exact (hSt4.hCur i hi hEv).2.2.trans (by norm_num))
      (by rw [hTrEq.2.2.1]; exact (hSt4.eBg i hi hEv).1)
      (by rw [hTrEq.2.2.1]; exact (hSt4.eBg i hi hEv).2.trans (by norm_num))
      (by rw [hTrEq.2.2.2.1]; exact (hSt4.eBv i hi hEv).1)
      (by rw [hTrEq.2.2.2.1]; exact (hSt4.eBv i hi hEv).2.1)
      (by rw [hTrEq.2.2.2.1]; exact (hSt4.eBv i hi hEv).2.2)
    refine ⟨?_, ?_⟩
    · rw [hTrEq.1]
      have hB := hT.2.2.2.1; rw [hTrEq.2.2.1, hTrEq.2.2.2.2] at hB
      exact ⟨hT.2.2.1, by nlinarith [hB, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1,
        (hSt4.hCur i hi hEv).2.2, (hSt4.eBg i hi hEv).2]⟩
    · rw [hTrEq.2.1]
      have hE := (abs_le.mp hT.2.2.2.2.2.2).2; rw [hTrEq.2.2.2.1] at hE
      have hV2 : 0 ≤ numerical32 (getB32 fwd4.2.1 i) * numerical32 (getB32 fwd4.2.1 i) :=
        mul_self_nonneg _
      exact ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.1,
        by nlinarith [hE, hF.2.1, (g0Val_bounds i hi hEv).1, hF.2.2.1, hF.2.2.2.2.1,
          (hSt4.eBv i hi hEv).2.1, (hSt4.eBv i hi hEv).2.2, hV2]⟩
  refine ⟨fun i hi => by
      rw [hS4MemL.1]
      have hEq := (hUpdM4.1 (otherFin2 a2) (by rw [hSt4.prAct]; exact otherFin2_ne a2) i hi).1
      exact (congrArg numerical32 hEq).trans (hSt4.wMemOth i hi),
    fun i hi hEv => by
      rw [hS4MemL.1]
      have h1 := (hUpdM4.2 i hi).2.2.2.2
      rw [hSt4.prAct, hSt4.prPrevH] at h1
      have hHC := (hSt4.hCur i hi hEv).2.1
      have hIU : 0 ≤ initGateUpper i := by
        linarith [(g0Val_bounds i hi hEv).1, (g0Val_bounds i hi hEv).2.1]
      have hProd : 2 / 100 * |numerical32 td4| * |numerical32 (getB32 s4.mem.dyn.hCur i)| ≤
          2 / 100 * ((116 / 100) * (160 / 1000 * initGateUpper i)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hTd4Abs hHC (abs_nonneg _) (by norm_num)) (by norm_num)
      have hArith : ∀ (x y z p g : ℚ), |x - y| ≤ p + 1 / 100000 →
          |y - z| ≤ 11 / 10000 * g + 1 / 100000 →
          p ≤ 2 / 100 * ((116 / 100) * (160 / 1000 * g)) → 0 ≤ g →
          |x - z| ≤ 49 / 10000 * g + 2 / 100000 := by
        intro x y z p g hxy hyz hp hg
        have h1' := abs_le.mp hxy; have h2' := abs_le.mp hyz
        rw [abs_le]; constructor <;> linarith
      exact hArith _ _ _ _ _ h1 (hSt4.wMemA2 i hi hEv) hProd hIU,
    fun a i hi => by
      rw [hS4MemL.1]
      by_cases hA : a = pr4.base.action
      · subst hA; have h1 := hUpdM4.2 i hi
        exact ⟨h1.1, h1.2.1,
          h1.2.2.1.trans (by linarith [(hSt4.betaMem ⟨pr4.base.action.val,
            pr4.base.action.isLt⟩ i hi).2.2])⟩
      · have hEq : getB32 (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
            (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s4.head s4.memHead pr4
            td4).val.2.betaMem (a.val * 16 + i) = getB32 s4.memHead.betaMem (a.val * 16 + i) :=
          (hUpdM4.1 a hA i hi).2
        rw [hEq]
        exact ⟨(hSt4.betaMem a i hi).1, (hSt4.betaMem a i hi).2.1,
          by linarith [(hSt4.betaMem a i hi).2.2]⟩,
    hBg5,
    fun i hi => by
      have h1 := hBvLearn i hi
      have h2 := abs_le.mp h1.2; have h3 := abs_le.mp (hSt4.bv i hi).2
      exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩,
    fun i hi hEv => (hTr5 i hi hEv).1, fun i hi hEv => (hTr5 i hi hEv).2,
    (by rw [hTrEq.1]
        exact (recAdvance_eSizes _ _ _ _ _).1.trans (by rw [hTrEq.2.2.1]; exact hSt4.eBgSz)),
    (by rw [hTrEq.2.1]
        exact (recAdvance_eSizes _ _ _ _ _).2.trans (by rw [hTrEq.2.2.2.1]; exact hSt4.eBvSz)),
    hVBv5, hBig5⟩

theorem cslu_rs_step4_qMemHiSF {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s4 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr4 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt4 : RsCsluState4 seed a0 hit1 same s4 pr4) (fwdH : Array Binary32)
    (hFwdH : ∀ i, i < 16 → i % 2 = 0 →
      let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
      |numerical32 (getB32 fwdH i)| ≤ (330 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwdH i)| ≤ 155 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwdH i) ≤
          (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
            22 / 10000))
    (hSF : same = false) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    ∑ k ∈ Finset.range 8,
      numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 fwdH (2 * k)) ≤ 21 / 1000 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  calc ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdH (2 * k))
      ≤ ∑ k ∈ Finset.range 8,
          ((885 / 10000) * ((160 / 1000) * initGateUpper (2 * k) + 22 / 10000) +
           ((11 / 10000) * initGateUpper (2 * k) + 1 / 100000) * (155 / 1000)) :=
        Finset.sum_le_sum fun k hk => by
          have hk8 := Finset.mem_range.mp hk
          have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
          have hF := hFwdH (2 * k) (by omega) (by omega)
          have hDiffP : |(numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) -
              numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
              numerical32 (getB32 fwdH (2 * k))| ≤
              ((11 / 10000) * initGateUpper (2 * k) + 1 / 100000) * (155 / 1000) := by
            rw [abs_mul]
            exact mul_le_mul (hSt4.wMemA2 (2 * k) (by omega) (by omega)) hF.2.1
              (abs_nonneg _)
              (by have hIU := initGateUpper_nonneg (2 * k) (by omega); linarith only [hIU])
          have hBaseP : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwdH (2 * k)) ≤
              (885 / 10000) * ((160 / 1000) * initGateUpper (2 * k) + 22 / 10000) := by
            by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
            · have hHHi := hF.2.2 hBig hSF
              have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
                rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
              have hProd : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 fwdH (2 * k)) =
                  (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 + 2 *
                    k))) *
                  (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwdH (2 * k))) := by
                calc numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                      numerical32 (getB32 fwdH (2 * k))
                    = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                      (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                       numerical32 (getB32 fwdH (2 * k))) := by rw [hS2, one_mul]
                  _ = _ := by ring
              rw [hProd]
              have hWLo := hW.2.2.2.2.2.2.1
              have hWA2 : s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 +
                2 * k)) ≤
                  885 / 10000 := by
                have hB : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
                  cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
                  · exact hW.2.2.2.1
                  · exact hW.2.2.1
                rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hS | hS <;>
                  (rw [hS]; have hB' := abs_le.mp hB; simp only [one_mul, neg_mul]
                   linarith only [hB'.1, hB'.2])
              have hG0 := g0Val_bounds (2 * k) (by omega) (by omega)
              have hSub1 : (1 - (g0Val (2 * k) / (112 / 100) - 1 / 100000)) *
                  ((160 / 1000) * initGateUpper (2 * k)) + 22 / 10000 ≤
                  (160 / 1000) * initGateUpper (2 * k) + 22 / 10000 := by
                nlinarith only [hG0.1, hG0.2.1]
              have hIU := initGateUpper_nonneg (2 * k) (by omega)
              dsimp only [a2] at hWLo hWA2 ⊢
              nlinarith only [hHHi, hSub1, hWLo, hWA2, hBig, hIU]
            · have hWLe : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤
                  1 / 100 + 1 / 100000 := by
                have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
                have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                  lt_of_not_ge hBig
                have hAbsNn : 0 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| :=
                  abs_nonneg _
                dsimp only [a2] at h1 h2 ⊢
                rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hS | hS <;>
                  (rw [hS] at h1 h2; simp only [one_mul, neg_mul] at h1 h2
                   rw [abs_le]; constructor <;> linarith only [h1, h2, hLt, hAbsNn])
              have hP : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 fwdH (2 * k))| ≤
                  (1 / 100 + 1 / 100000) * ((330 / 1000) * initGateUpper (2 * k)) := by
                rw [abs_mul]
                exact mul_le_mul hWLe hF.1 (abs_nonneg _) (by norm_num)
              have hIU := initGateUpper_nonneg (2 * k) (by omega)
              linarith only [(abs_le.mp hP).2, hIU]
          linarith only [(abs_le.mp hDiffP).2, hBaseP]
    _ = (885 / 10000) * (160 / 1000) * (145 / 128) + 8 * ((885 / 10000) * (22 / 10000)) +
        (11 / 10000) * (155 / 1000) * (145 / 128) + 8 * ((1 / 100000) * (155 / 1000)) := by
        have hSplit : ∀ k, (885 / 10000 : ℚ) * ((160 / 1000) * initGateUpper (2 * k) +
          22 / 10000) +
            ((11 / 10000) * initGateUpper (2 * k) + 1 / 100000) * (155 / 1000) =
            ((885 / 10000) * (160 / 1000) + (11 / 10000) * (155 / 1000)) * initGateUpper (2 * k) +
            ((885 / 10000) * (22 / 10000) + (1 / 100000) * (155 / 1000)) := fun _ => by ring
        simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_initGateUpper,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ 21 / 1000 := by norm_num

end AcornVerif.V2.CsluRegimeShift
