module

public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluRegimeShiftPart3a1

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

theorem cslu_rs_step3_mem {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s3 s4 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr3 : Acorn.Cslu.CsluPrevRecord 2}
    {obs3 : Array Binary32}
    {fwd3 : Array Binary32 × Array Binary32 × Array Binary32}
    {td3 : Binary32}
    (hSt3 : RsCsluState3 seed a0 hit1 s3 pr3)
    (hObsZ : ∀ j, getB32 obs3 j = .zero)
    (hTd3F : td3.Finite)
    (hTd3Bnd : (same = true → 97 / 100 ≤ numerical32 td3 ∧ numerical32 td3 ≤ 103 / 100) ∧
      (same = false → -(103 / 100) ≤ numerical32 td3 ∧ numerical32 td3 ≤ -(975 / 1000)))
    (hS3MemL : CsluStepMemLink s3 s4 pr3 obs3 fwd3 td3)
    (hS3HCur : s4.mem.dyn.hCur = fwd3.2.2)
    (hBvLearn : ∀ i, i < 16 → (getB32 s4.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s4.mem.params.bv i) - numerical32 (getB32 s3.mem.params.bv i)| ≤
        502 / 10000)
    (hFwd3 : ∀ i, i < 16 → i % 2 = 0 →
      let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
      (getB32 fwd3.1 i).Finite ∧
      0 ≤ numerical32 (getB32 fwd3.1 i) ∧
      numerical32 (getB32 fwd3.1 i) ≤ (106 / 100) * initGateUpper i + 1 / 100000 ∧
      numerical32 (getB32 fwd3.1 i) ≤ 1 ∧
      (getB32 fwd3.2.1 i).Finite ∧ |numerical32 (getB32 fwd3.2.1 i)| ≤ 101 / 1000 ∧
      (getB32 fwd3.2.2 i).Finite ∧
      |numerical32 (getB32 fwd3.2.2 i)| ≤ (160 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd3.2.2 i)| ≤ 105 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        -(82 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd3.2.2 i))) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (∀ i, i < 16 →
      numerical32 (getB32 s4.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i))) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
        (11 / 10000) * initGateUpper i + 1 / 100000) ∧
    (∀ a : Fin 2, ∀ i, i < 16 →
      (getB32 s4.memHead.betaMem (a.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s4.memHead.betaMem (a.val * 16 + i)) ∧
      numerical32 (getB32 s4.memHead.betaMem (a.val * 16 + i)) ≤ -447 / 100) ∧
    (∀ i, i < 16 → (getB32 s4.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s4.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        1004 / 10000) ∧
    (∀ i, i < 16 → (getB32 s4.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s4.mem.params.bv i)| ≤ 1506 / 10000) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s4.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s4.mem.traces.eBg i)| ≤ 1) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s4.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s4.mem.traces.eBv i) ∧
      numerical32 (getB32 s4.mem.traces.eBv i) ≤ 3) ∧
    s4.mem.traces.eBg.size = 16 ∧
    s4.mem.traces.eBv.size = 16 ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s4.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s4.mem.traces.vBv i) ∧
      numerical32 (getB32 s4.mem.traces.vBv i) ≤ 1024) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
      let s := s0Sign a0 hit1 wMem0 i
      1 / 100 ≤ |w0| →
      -(82 / 10000) ≤ s * numerical32 (getB32 s4.mem.dyn.hCur i) ∧
      (same = true → -(8 / 1000) ≤ s * numerical32 (getB32 s4.mem.params.bv i)) ∧
      (same = false → s * numerical32 (getB32 s4.mem.params.bv i) ≤ 2 / 1000)) := by
  dsimp only [CsluStepMemLink] at hS3MemL ⊢
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hInv0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTd3Abs : |numerical32 td3| ≤ 103 / 100 := by
    cases hS : same
    · have h1 := hTd3Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd3Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  have hUpdM3 := updateMemHead_zeroObs_detail binaryProbeWireInterface s3.head s3.memHead pr3 td3
    hSt3.inv.betaMem_size hSt3.inv.wMem_size hTd3F (hTd3Abs.trans (by norm_num))
    (fun i hi => by
      rw [hSt3.prPrevH]
      by_cases hEv : i % 2 = 0
      · have hIU : initGateUpper i ≤ 1 / 2 := by
          have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
              i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
          unfold initGateUpper; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
        exact ⟨(hSt3.hCur i hi hEv).1, by nlinarith [(hSt3.hCur i hi hEv).2.1]⟩
      · exact ⟨(hSt3.inv.hCur_odd_zero i (by omega)).1,
          by rw [(hSt3.inv.hCur_odd_zero i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hO => by rw [hSt3.prPrevH]; exact hSt3.inv.hCur_odd_zero i hO)
    (fun i hi => ⟨(hSt3.betaMem pr3.base.action i hi).1,
      by linarith [(hSt3.betaMem pr3.base.action i hi).2.1],
      by linarith [(hSt3.betaMem pr3.base.action i hi).2.2]⟩)
    (fun i _ => ⟨hSt3.inv.wMem_finite _, by
      rw [hSt3.wMemEq]; exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).2.trans (by norm_num)⟩)
  have hJP3 := computeJPrev_zeroObs_exact binaryProbeWireInterface s3.memHead.wMem s3.head.wNl
    s3.cross.gateWMem pr3.base.pPre pr3.base.qPre pr3.base.action.val
    hSt3.inv.wMem_finite (fun idx => by
      rw [hSt3.wMemEq]; exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).2.trans (by norm_num))
    hSt3.inv.wNl_finite hSt3.inv.gateWMem_finite (hSt3.inv.prev_inv pr3 hSt3.prev).2.2.1
  have hRL3 := recLearn_zeroObs_step_detail binaryProbeWireInterface s3.mem _ td3
    hSt3.inv.bv_size hSt3.inv.bg_size hSt3.inv.vBg_size hSt3.inv.vBv_size
    hSt3.inv.vWg_size hSt3.inv.vWv_size hSt3.inv.eWg_zero hSt3.inv.eWv_zero
    hSt3.inv.vWg_zero hSt3.inv.vWv_zero
    (fun i hi hO => ⟨(hJP3 i hi).1,
      by rw [(hJP3 i hi).2, hSt3.wMemEq]; exact (hInv0.wMem_odd_zero _ _ hi hO).2⟩)
    (fun i hi hEv => ⟨(hJP3 i hi).1, by
      rw [(hJP3 i hi).2, hSt3.wMemEq, hSt3.prAct]
      have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW i hi hEv
      cases hit1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hW.2.2.2.1.trans (by norm_num)
      · exact hW.2.2.1.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hSt3.eBg i hi hEv).1, (hSt3.eBg i hi hEv).2.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hSt3.eBv i hi hEv).1, (hSt3.eBv i hi hEv).2.1,
      by linarith [(hSt3.eBv i hi hEv).2.2.2, (g0Val_bounds i hi hEv).2.2]⟩)
    hSt3.vBv
    (fun i hi => ⟨(hSt3.bv i hi).1, (hSt3.bv i hi).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt3.bg i hi).1,
      by have := abs_le.mp (hSt3.bg i hi).2; linarith [(initBgForUnit_finite_bounds i hi).2.1],
      by have := abs_le.mp (hSt3.bg i hi).2; linarith [(initBgForUnit_finite_bounds i hi).2.2]⟩)
    hTd3F (hTd3Abs.trans (by norm_num))
  have hBig4 := cslu_rs_step3_big4 hSt3 hTd3Bnd hS3HCur
    (congrArg Acorn.Cslu.RecParams.bv hS3MemL.2.1) hS3MemL.2.2.2.1 (fun i hi => (hJP3 i hi).2)
    (fun i hi hEv =>
      let hL := hRL3 i hi hEv
      ⟨hL.2.2.2.2.1, hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1,
        fun h1 h2 => let h3 := hL.2.2.2.2.2.2.2.2.2 h1 h2; ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.2⟩⟩)
    (fun i hi hEv hWBig => (hFwd3 i hi hEv).2.2.2.2.2.2.2.2.2 hWBig)
  have hBg4 : ∀ i, i < 16 → (getB32 s4.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s4.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        1004 / 10000 := fun i hi => by
    by_cases hEv : i % 2 = 0
    · have h1 := hRL3 i hi hEv; rw [hS3MemL.2.1]
      have hA := abs_le.mp h1.2.1; have hB := abs_le.mp (hSt3.bg i hi).2
      exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩
    · have hOdd : i % 2 = 1 := by omega
      have hBgKeep : numerical32 (getB32 s4.mem.params.bg i) =
          numerical32 (getB32 s3.mem.params.bg i) := by
        rw [hS3MemL.2.1]
        exact recLearn_zeroObs_odd_bg_eq binaryProbeWireInterface s3.mem _ td3
          hSt3.inv.bg_size hSt3.inv.vBg_size
          (fun j hj hO => ⟨(hJP3 j hj).1,
            by rw [(hJP3 j hj).2, hSt3.wMemEq]; exact (hInv0.wMem_odd_zero _ _ hj hO).2⟩)
          (fun j hj hJEv => ⟨(hJP3 j hj).1, by
            rw [(hJP3 j hj).2, hSt3.wMemEq, hSt3.prAct]
            have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW j hj hJEv
            cases hit1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact hW.2.2.2.1.trans (by norm_num)
            · exact hW.2.2.1.trans (by norm_num)⟩)
          (fun j hj hJEv => ⟨(hSt3.eBg j hj hJEv).1, (hSt3.eBg j hj hJEv).2.trans (by norm_num)⟩)
          (fun j hj => ⟨(hSt3.bg j hj).1,
            by have := abs_le.mp (hSt3.bg j hj).2; have := initBgForUnit_finite_bounds j hj
               linarith,
            by have := abs_le.mp (hSt3.bg j hj).2; have := initBgForUnit_finite_bounds j hj
               linarith⟩)
          i hi hOdd (hSt3.inv.vBg_odd_zero i hOdd)
      exact ⟨by rw [hS3MemL.2.1]; exact recLearn_bg_finite s3.mem _ td3 i (hSt3.bg i hi).1,
        by rw [hBgKeep]; exact (hSt3.bg i hi).2.trans (by norm_num)⟩
  have hVBv4 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s4.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s4.mem.traces.vBv i) ∧
      numerical32 (getB32 s4.mem.traces.vBv i) ≤ 1024 := fun i hi hEv => by
    have h1 := hRL3 i hi hEv; rw [hS3MemL.2.2.2.1]
    exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩
  have hTrEq := hS3MemL.2.2.2.2
  generalize (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s3.mem
    (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s3.memHead.wMem s3.head.wNl s3.cross.gateWMem
      pr3.base.pPre pr3.base.qPre pr3.base.action.val).val td3).val = recL at hTrEq
  have hTr4 : ∀ i, i < 16 → i % 2 = 0 →
      ((getB32 s4.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s4.mem.traces.eBg i)| ≤ 1) ∧
      ((getB32 s4.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s4.mem.traces.eBv i) ∧
        numerical32 (getB32 s4.mem.traces.eBv i) ≤ 3) := by
    intro i hi hEv
    have hF := hFwd3 i hi hEv
    have hIU : initGateUpper i ≤ 1 / 2 := by
      have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
          i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
      unfold initGateUpper; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
    have hT := recAdvance_zeroObs_trace_step binaryProbeWireInterface recL obs3
      fwd3.1 fwd3.2.1 fwd3.2.2
      hObsZ (by rw [hTrEq.2.2.1]; exact hSt3.eBgSz)
      (by rw [hTrEq.2.2.2.1]; exact hSt3.eBvSz) i hi
      hF.1 hF.2.1 hF.2.2.2.1 hF.2.2.2.2.1 (hF.2.2.2.2.2.1.trans (by norm_num))
      (by rw [hTrEq.2.2.2.2]; exact (hSt3.hCur i hi hEv).1)
      (by rw [hTrEq.2.2.2.2]; nlinarith [(hSt3.hCur i hi hEv).2.1])
      (by rw [hTrEq.2.2.1]; exact (hSt3.eBg i hi hEv).1)
      (by rw [hTrEq.2.2.1]; exact (hSt3.eBg i hi hEv).2.trans (by norm_num))
      (by rw [hTrEq.2.2.2.1]; exact (hSt3.eBv i hi hEv).1)
      (by rw [hTrEq.2.2.2.1]; exact (hSt3.eBv i hi hEv).2.1)
      (by rw [hTrEq.2.2.2.1]; linarith [(hSt3.eBv i hi hEv).2.2.2, (g0Val_bounds i hi hEv).2.2])
    refine ⟨?_, ?_⟩
    · rw [hTrEq.1]
      have hB := hT.2.2.2.1; rw [hTrEq.2.2.1, hTrEq.2.2.2.2] at hB
      exact ⟨hT.2.2.1, by nlinarith [hB, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.2.1,
        (hSt3.hCur i hi hEv).2.1, (hSt3.eBg i hi hEv).2]⟩
    · rw [hTrEq.2.1]
      have hE := (abs_le.mp hT.2.2.2.2.2.2).2; rw [hTrEq.2.2.2.1] at hE
      have hV2 : 0 ≤ numerical32 (getB32 fwd3.2.1 i) * numerical32 (getB32 fwd3.2.1 i) :=
        mul_self_nonneg _
      exact ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.1,
        by nlinarith [hE, hF.2.1, hF.2.2.2.1, (hSt3.eBv i hi hEv).2.1, (hSt3.eBv i hi hEv).2.2.2,
          (g0Val_bounds i hi hEv).2.2, hV2]⟩
  refine ⟨fun i hi => by
      rw [hS3MemL.1]
      have hEq := (hUpdM3.1 (otherFin2 a2) (by rw [hSt3.prAct]; exact otherFin2_ne a2) i hi).1
      exact (congrArg numerical32 hEq).trans (hSt3.wMemEq _),
    fun i hi hEv => by
      rw [hS3MemL.1]
      have h1 := (hUpdM3.2 i hi).2.2.2.2
      rw [hSt3.prAct, hSt3.prPrevH] at h1
      have hHC := (hSt3.hCur i hi hEv).2.1
      have hIU : 0 ≤ initGateUpper i := by
        linarith [(g0Val_bounds i hi hEv).1, (g0Val_bounds i hi hEv).2.1]
      have hProd : 2 / 100 * |numerical32 td3| * |numerical32 (getB32 s3.mem.dyn.hCur i)| ≤
          2 / 100 * ((103 / 100) * (51 / 1000 * initGateUpper i)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hTd3Abs hHC (abs_nonneg _) (by norm_num)) (by norm_num)
      have hArith : ∀ (x y z p g : ℚ), |x - y| ≤ p + 1 / 100000 → y = z →
          p ≤ 2 / 100 * ((103 / 100) * (51 / 1000 * g)) → 0 ≤ g →
          |x - z| ≤ 11 / 10000 * g + 1 / 100000 := by
        intro x y z p g hxy hyz hp hg; subst hyz; linarith
      exact hArith _ _ _ _ _ h1 (hSt3.wMemEq _) hProd hIU,
    fun a i hi => by
      rw [hS3MemL.1]
      by_cases hA : a = pr3.base.action
      · subst hA; have h1 := hUpdM3.2 i hi
        exact ⟨h1.1, h1.2.1,
          h1.2.2.1.trans (by linarith [(hSt3.betaMem ⟨pr3.base.action.val,
            pr3.base.action.isLt⟩ i hi).2.2])⟩
      · have hEq : getB32 (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
            (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s3.head s3.memHead pr3
            td3).val.2.betaMem (a.val * 16 + i) = getB32 s3.memHead.betaMem (a.val * 16 + i) :=
          (hUpdM3.1 a hA i hi).2
        rw [hEq]
        exact ⟨(hSt3.betaMem a i hi).1, (hSt3.betaMem a i hi).2.1,
          by linarith [(hSt3.betaMem a i hi).2.2]⟩,
    hBg4,
    fun i hi => by
      have h1 := hBvLearn i hi
      have h2 := abs_le.mp h1.2; have h3 := abs_le.mp (hSt3.bv i hi).2
      exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩,
    fun i hi hEv => (hTr4 i hi hEv).1, fun i hi hEv => (hTr4 i hi hEv).2,
    (by rw [hTrEq.1]
        exact (recAdvance_eSizes _ _ _ _ _).1.trans (by rw [hTrEq.2.2.1]; exact hSt3.eBgSz)),
    (by rw [hTrEq.2.1]
        exact (recAdvance_eSizes _ _ _ _ _).2.trans (by rw [hTrEq.2.2.2.1]; exact hSt3.eBvSz)),
    hVBv4, hBig4⟩

theorem cslu_rs_step3_qMemB {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s3 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr3 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt3 : RsCsluState3 seed a0 hit1 s3 pr3) (fwdH : Array Binary32)
    (hFwdH : ∀ i, i < 16 → i % 2 = 0 →
      let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
      |numerical32 (getB32 fwdH i)| ≤ (160 / 1000) * initGateUpper i ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        -(82 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwdH i))) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (-(89 / 10000) ≤
      ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdH (2 * k))) ∧
      ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdH (2 * k)) ≤ 165 / 10000 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  constructor
  · have hSum : ∑ k ∈ Finset.range 8,
        (-(885 / 10000) * (82 / 10000) - (1 / 100 + 1 / 100000) * ((160 / 1000) *
          initGateUpper (2 * k))) ≤
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwdH (2 * k)) := Finset.sum_le_sum fun k hk => by
      have hk8 := Finset.mem_range.mp hk
      have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
      have hF := hFwdH (2 * k) (by omega) (by omega)
      rw [hSt3.wMemEq]
      by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
      · have hHLo := hF.2 hBig
        have hWLo := hW.2.2.2.2.2.2.1
        have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
          rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
        have hProd : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwdH (2 * k)) =
            (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
            (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwdH (2 * k))) := by
          calc numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                numerical32 (getB32 fwdH (2 * k))
              = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                 numerical32 (getB32 fwdH (2 * k))) := by rw [hS2, one_mul]
            _ = _ := by ring
        rw [show (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem =
            wMem0 from rfl, hProd]
        have hWA2 : s0Sign a0 hit1 wMem0 (2 * k) *
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) ≤ 885 / 10000 := by
          have hB : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
            cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
            · exact hW.2.2.2.1
            · exact hW.2.2.1
          rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
            (rw [hSC]; have hB' := abs_le.mp hB; simp only [one_mul, neg_mul]
             linarith only [hB'.1, hB'.2])
        have hGPos := initGateUpper_nonneg (2 * k) (by omega)
        dsimp only [a2] at hWLo hWA2 ⊢
        nlinarith only [hW.2.2.1, hWLo, hWA2, hHLo, hBig, hGPos]
      · have hWLe : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤
            1 / 100 + 1 / 100000 := by
          have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
          have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
            lt_of_not_ge hBig
          have hAbsNn : 0 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| := abs_nonneg _
          dsimp only [a2] at h1 h2 ⊢
          rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hS | hS <;>
            (rw [hS] at h1 h2; simp only [one_mul, neg_mul] at h1 h2
             rw [abs_le]; constructor <;> linarith only [h1, h2, hLt, hAbsNn])
        have hP : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwdH (2 * k))| ≤
            (1 / 100 + 1 / 100000) * ((160 / 1000) * initGateUpper (2 * k)) := by
          rw [abs_mul]; exact mul_le_mul hWLe hF.1 (abs_nonneg _) (by norm_num)
        rw [show (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem =
            wMem0 from rfl]
        linarith only [(abs_le.mp hP).1]
    have hCalc : ∑ k ∈ Finset.range 8,
        (-(885 / 10000 : ℚ) * (82 / 10000) - (1 / 100 + 1 / 100000) * ((160 / 1000) *
          initGateUpper (2 * k))) =
        8 * (-(885 / 10000) * (82 / 10000)) -
          (1 / 100 + 1 / 100000) * (160 / 1000) * (145 / 128) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : ∀ k, (1 / 100 + 1 / 100000 : ℚ) * ((160 / 1000) * initGateUpper (2 * k)) =
          ((1 / 100 + 1 / 100000) * (160 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, sum_initGateUpper]
      ring
    linarith only [hSum, hCalc]
  · have hSum : ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdH (2 * k)) ≤
        ∑ k ∈ Finset.range 8, (885 / 10000) * ((160 / 1000) * initGateUpper (2 * k)) :=
      Finset.sum_le_sum fun k hk => by
        have hk8 := Finset.mem_range.mp hk
        have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
        have hF := hFwdH (2 * k) (by omega) (by omega)
        rw [hSt3.wMemEq]
        have hWA2 : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
          cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
          · exact hW.2.2.2.1
          · exact hW.2.2.1
        have hP : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwdH (2 * k))| ≤
            (885 / 10000) * ((160 / 1000) * initGateUpper (2 * k)) := by
          rw [abs_mul]; exact mul_le_mul hWA2 hF.1 (abs_nonneg _) (by norm_num)
        exact (abs_le.mp hP).2
    have hCalc : ∑ k ∈ Finset.range 8, (885 / 10000 : ℚ) * ((160 / 1000) * initGateUpper (2 *
      k)) =
        (885 / 10000) * (160 / 1000) * (145 / 128) := by
      have : ∀ k, (885 / 10000 : ℚ) * ((160 / 1000) * initGateUpper (2 * k)) =
          ((885 / 10000) * (160 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, sum_initGateUpper]
    linarith only [hSum, hCalc]

end AcornVerif.V2.CsluRegimeShift
