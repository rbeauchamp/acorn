module

public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluRegimeShiftPart2a1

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

theorem cslu_rs_step2_mem {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s2 s3 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr2 : Acorn.Cslu.CsluPrevRecord 2}
    {obs2 : Array Binary32}
    {fwd2 : Array Binary32 × Array Binary32 × Array Binary32}
    {td2 : Binary32}
    (hSt2 : RsCsluState2 seed a0 hit1 s2 pr2)
    (hObsZ : ∀ j, getB32 obs2 j = .zero)
    (hTd2F : td2.Finite)
    (hTd2Bnd : (hit1 = true → 54 / 1000 ≤ numerical32 td2 ∧ numerical32 td2 ≤ 65 / 1000) ∧
      (hit1 = false → |numerical32 td2| ≤ 52 / 10000))
    (hS2MemL : CsluStepMemLink s2 s3 pr2 obs2 fwd2 td2)
    (hBvLearn : ∀ i, i < 16 → (getB32 s3.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s3.mem.params.bv i) - numerical32 (getB32 s2.mem.params.bv i)| ≤
        502 / 10000)
    (hFwd2 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd2.1 i).Finite ∧
      numerical32 (getB32 fwd2.1 i) = g0Val i ∧
      (getB32 fwd2.2.1 i).Finite ∧
      |numerical32 (getB32 fwd2.2.1 i)| ≤ 505 / 10000 ∧
      -(1 / 1000000) ≤ s0Sign a0 hit1
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem i *
          numerical32 (getB32 fwd2.2.1 i) ∧
      (getB32 fwd2.2.2 i).Finite ∧
      |numerical32 (getB32 fwd2.2.2 i)| ≤ (51 / 1000) * initGateUpper i ∧
      -(1 / 100000) ≤ s0Sign a0 hit1
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem i *
          numerical32 (getB32 fwd2.2.2 i)) :
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    (∀ a : Fin binaryProbeWireInterface.iface.maxActions.word.toNat, ∀ i, i < 16 →
      (getB32 s3.memHead.betaMem (a.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s3.memHead.betaMem (a.val * 16 + i)) ∧
      numerical32 (getB32 s3.memHead.betaMem (a.val * 16 + i)) ≤ -458 / 100) ∧
    (∀ i, i < 16 → (getB32 s3.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s3.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        502 / 10000) ∧
    (∀ i, i < 16 → (getB32 s3.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s3.mem.params.bv i)| ≤ 1004 / 10000) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s3.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s3.mem.traces.eBg i)| ≤ 3 / 100) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s3.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s3.mem.traces.eBv i) ∧
      (174 / 100) * g0Val i - 5 / 100000 ≤ numerical32 (getB32 s3.mem.traces.eBv i) ∧
      numerical32 (getB32 s3.mem.traces.eBv i) ≤ 3 * g0Val i + 5 / 100000) ∧
    s3.mem.traces.eBg.size = 16 ∧
    s3.mem.traces.eBv.size = 16 ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s3.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s3.mem.traces.vBv i) ∧
      numerical32 (getB32 s3.mem.traces.vBv i) ≤ 1024) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      let w0 := numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))
      let s := s0Sign a0 hit1 s0.memHead.wMem i
      1 / 100 ≤ |w0| →
      ∃ gp1 v2 : Binary32,
        gp1.Finite ∧ v2.Finite ∧ 0 ≤ s * numerical32 gp1 ∧
        |numerical32 gp1 - (if hit1 then (1 : ℚ) else -1) * w0 * g0Val i| ≤ 3 / 1000000 ∧
        numerical32 v2 = |numerical32 gp1| ∧
        numerical32 (getB32 s3.mem.traces.vBv i) ≤ |numerical32 gp1| ∧
        -(8 / 1000) ≤ s * numerical32 (getB32 s3.mem.params.bv i) ∧
        (hit1 = true → s * numerical32 (getB32 s3.mem.params.bv i) ≤
          s * numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
            binaryProbeWireInterface) gp1 v2) + 2 / 100000) ∧
        (hit1 = false → s * numerical32 (getB32 s3.mem.params.bv i) ≤
          s * numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
            binaryProbeWireInterface) gp1 v2) + 13 / 10000)) := by
  dsimp only [CsluStepMemLink] at hS2MemL ⊢
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hInv0 : CsluZeroObsInv binaryProbeWireInterface s0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTd2Abs : |numerical32 td2| ≤ 2 := by
    cases hH : hit1
    · exact (hTd2Bnd.2 hH).trans (by norm_num)
    · have h1 := hTd2Bnd.1 hH; rw [abs_le]; constructor <;> linarith
  have hBMem3 : ∀ a : Fin binaryProbeWireInterface.iface.maxActions.word.toNat, ∀ i, i < 16 →
      (getB32 s3.memHead.betaMem (a.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s3.memHead.betaMem (a.val * 16 + i)) ∧
      numerical32 (getB32 s3.memHead.betaMem (a.val * 16 + i)) ≤ -458 / 100 := by
    have hUpd := updateMemHead_zeroObs_detail binaryProbeWireInterface s2.head s2.memHead pr2 td2
      hSt2.inv.betaMem_size hSt2.inv.wMem_size hTd2F hTd2Abs
      (fun i hi => by
        rw [hSt2.prPrevH]
        exact ⟨(hSt2.hCurZ i hi).1, by rw [(hSt2.hCurZ i hi).2, abs_zero]; norm_num⟩)
      (fun i hi _ => by rw [hSt2.prPrevH]; exact hSt2.hCurZ i hi)
      (fun i hi => ⟨(hSt2.betaMem pr2.base.action i hi).1,
        by linarith [(hSt2.betaMem pr2.base.action i hi).2.1],
        by linarith [(hSt2.betaMem pr2.base.action i hi).2.2]⟩)
      (fun i _ => ⟨hSt2.inv.wMem_finite _,
        by rw [hSt2.wMemEq]
           exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).2.trans (by norm_num)⟩)
    intro a i hi
    rw [hS2MemL.1]
    by_cases hA : a = pr2.base.action
    · subst hA
      have h1 := hUpd.2 i hi
      exact ⟨h1.1, h1.2.1,
        h1.2.2.1.trans (by linarith [(hSt2.betaMem ⟨pr2.base.action.val,
          pr2.base.action.isLt⟩ i hi).2.2])⟩
    · have hEq : getB32 (@Acorn.Cslu.updateReadoutCsluCosted 2 Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s2.head s2.memHead pr2
          td2).val.2.betaMem (a.val * 16 + i) = getB32 s2.memHead.betaMem (a.val * 16 + i) :=
        (hUpd.1 a hA i hi).2
      rw [hEq]
      exact ⟨(hSt2.betaMem a i hi).1, (hSt2.betaMem a i hi).2.1,
        by linarith [(hSt2.betaMem a i hi).2.2]⟩
  have hJP2 := computeJPrev_zeroObs_exact binaryProbeWireInterface s2.memHead.wMem s2.head.wNl
    s2.cross.gateWMem pr2.base.pPre pr2.base.qPre pr2.base.action.val
    hSt2.inv.wMem_finite (fun idx => by
      rw [hSt2.wMemEq idx]
      exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).2.trans (by norm_num))
    hSt2.inv.wNl_finite hSt2.inv.gateWMem_finite (hSt2.inv.prev_inv pr2 hSt2.prev).2.2.1
  have hRL2 := recLearn_zeroObs_step_detail binaryProbeWireInterface s2.mem _ td2
    hSt2.inv.bv_size hSt2.inv.bg_size hSt2.inv.vBg_size hSt2.inv.vBv_size hSt2.inv.vWg_size
    hSt2.inv.vWv_size hSt2.inv.eWg_zero hSt2.inv.eWv_zero hSt2.inv.vWg_zero hSt2.inv.vWv_zero
    (fun i hi hO => ⟨(hJP2 i hi).1, by
      rw [(hJP2 i hi).2, hSt2.wMemEq]
      exact (hInv0.wMem_odd_zero _ _ hi hO).2⟩)
    (fun i hi hEv => ⟨(hJP2 i hi).1, by
      rw [(hJP2 i hi).2, hSt2.wMemEq, hSt2.prAct]
      exact (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW i hi hEv).2.2.2.1.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hSt2.eBg i hi hEv).1, (hSt2.eBg i hi hEv).2.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hSt2.eBv i hi hEv).1, (hSt2.eBv i hi hEv).2.1, by
      have h1 := (abs_le.mp (hSt2.eBv i hi hEv).2.2).2
      have hG := g0Val_bounds i hi hEv; nlinarith⟩)
    hSt2.vBv
    (fun i hi => ⟨(hSt2.bvB i hi).1, (hSt2.bvB i hi).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt2.bgEq i hi).1,
      by rw [(hSt2.bgEq i hi).2]; linarith [(initBgForUnit_finite_bounds i hi).2.1],
      by rw [(hSt2.bgEq i hi).2]; linarith [(initBgForUnit_finite_bounds i hi).2.2]⟩)
    hTd2F hTd2Abs
  have hBg3 : ∀ i, i < 16 → (getB32 s3.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s3.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        502 / 10000 := by
    intro i hi
    by_cases hEv : i % 2 = 0
    · have h1 := hRL2 i hi hEv; rw [hS2MemL.2.1, ← (hSt2.bgEq i hi).2]
      exact ⟨h1.1, h1.2.1⟩
    · have hOdd : i % 2 = 1 := by omega
      have hBg2O := hSt2.bgEq i hi
      have h2 : (getB32 s3.mem.params.bg i).Finite := by
        rw [hS2MemL.2.1]; exact recLearn_bg_finite s2.mem _ td2 i hBg2O.1
      have hBgU : numerical32 (getB32 s3.mem.params.bg i) =
          numerical32 (getB32 s2.mem.params.bg i) := by
        rw [hS2MemL.2.1]
        exact recLearn_zeroObs_odd_bg_eq binaryProbeWireInterface s2.mem _ td2
          hSt2.inv.bg_size hSt2.inv.vBg_size
          (fun j hj hO => ⟨(hJP2 j hj).1,
            by rw [(hJP2 j hj).2, hSt2.wMemEq]; exact (hInv0.wMem_odd_zero _ _ hj hO).2⟩)
          (fun j hj hJEv => ⟨(hJP2 j hj).1, by
            rw [(hJP2 j hj).2, hSt2.wMemEq, hSt2.prAct]
            exact (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW j hj hJEv).2.2.2.1.trans
              (by norm_num)⟩)
          (fun j hj hJEv => ⟨(hSt2.eBg j hj hJEv).1, (hSt2.eBg j hj hJEv).2.trans (by norm_num)⟩)
          (fun j hj => ⟨(hSt2.bgEq j hj).1,
            by rw [(hSt2.bgEq j hj).2]; linarith [(initBgForUnit_finite_bounds j hj).2.1],
            by rw [(hSt2.bgEq j hj).2]; linarith [(initBgForUnit_finite_bounds j hj).2.2]⟩)
          i hi hOdd (hSt2.inv.vBg_odd_zero i hOdd)
      rw [hBgU, hBg2O.2, sub_self, abs_zero]; exact ⟨h2, by norm_num⟩
  have hBv3 : ∀ i, i < 16 → (getB32 s3.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s3.mem.params.bv i)| ≤ 1004 / 10000 := fun i hi => by
    have h1 := hBvLearn i hi
    have h2 := abs_le.mp h1.2; have h3 := abs_le.mp (hSt2.bvB i hi).2
    exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩
  have hBig3 := cslu_rs_step2_big3 hSt2 hTd2F hTd2Bnd
    (congrArg Acorn.Cslu.RecParams.bv hS2MemL.2.1) hS2MemL.2.2.2.1 (fun i hi => (hJP2 i hi).2)
    (fun i hi hEv =>
      let hL := hRL2 i hi hEv
      ⟨hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1,
        fun h1 h2 => let h3 := hL.2.2.2.2.2.2.2.2.2 h1 h2; ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩⟩)
  have hVBv3 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s3.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s3.mem.traces.vBv i) ∧
      numerical32 (getB32 s3.mem.traces.vBv i) ≤ 1024 := fun i hi hEv => by
    have h1 := hRL2 i hi hEv; rw [hS2MemL.2.2.2.1]
    exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩
  have hTrEq := hS2MemL.2.2.2.2
  generalize (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s2.mem
    (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
      pr2.base.pPre pr2.base.qPre pr2.base.action.val).val td2).val = recL at hTrEq
  have hTr3 : ∀ i, i < 16 → i % 2 = 0 →
      ((getB32 s3.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s3.mem.traces.eBg i)| ≤ 3 / 100) ∧
      ((getB32 s3.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s3.mem.traces.eBv i) ∧
        (174 / 100) * g0Val i - 5 / 100000 ≤ numerical32 (getB32 s3.mem.traces.eBv i) ∧
        numerical32 (getB32 s3.mem.traces.eBv i) ≤ 3 * g0Val i + 5 / 100000) := by
    intro i hi hEv
    have hF := hFwd2 i hi hEv
    have hT := recAdvance_zeroObs_trace_step binaryProbeWireInterface recL obs2
      fwd2.1 fwd2.2.1 fwd2.2.2
      hObsZ (by rw [hTrEq.2.2.1]; exact hSt2.eBgSz)
      (by rw [hTrEq.2.2.2.1]; exact hSt2.eBvSz) i hi
      hF.1 (by rw [hF.2.1]; linarith [(g0Val_bounds i hi hEv).1])
      (by rw [hF.2.1]; linarith [(g0Val_bounds i hi hEv).2.2])
      hF.2.2.1 (hF.2.2.2.1.trans (by norm_num))
      (by rw [hTrEq.2.2.2.2]; exact (hSt2.hCurZ i hi).1)
      (by rw [hTrEq.2.2.2.2, (hSt2.hCurZ i hi).2, abs_zero]; norm_num)
      (by rw [hTrEq.2.2.1]; exact (hSt2.eBg i hi hEv).1)
      (by rw [hTrEq.2.2.1]; exact (hSt2.eBg i hi hEv).2.trans (by norm_num))
      (by rw [hTrEq.2.2.2.1]; exact (hSt2.eBv i hi hEv).1)
      (by rw [hTrEq.2.2.2.1]; exact (hSt2.eBv i hi hEv).2.1)
      (by rw [hTrEq.2.2.2.1]; have h1 := (abs_le.mp (hSt2.eBv i hi hEv).2.2).2
          have hG := g0Val_bounds i hi hEv; nlinarith)
    have hG := g0Val_bounds i hi hEv
    refine ⟨?_, ?_⟩
    · rw [hTrEq.1]
      have hB := hT.2.2.2.1
      rw [hTrEq.2.2.1, hTrEq.2.2.2.2, hF.2.1, (hSt2.hCurZ i hi).2, abs_zero, add_zero] at hB
      exact ⟨hT.2.2.1, by nlinarith [hF.2.2.2.1, hG.1, hG.2.2, (hSt2.eBg i hi hEv).2]⟩
    · rw [hTrEq.2.1]
      have hE := abs_le.mp hT.2.2.2.2.2.2
      rw [hTrEq.2.2.2.1, hF.2.1] at hE
      have hE2 := abs_le.mp (hSt2.eBv i hi hEv).2.2
      have hV2 : numerical32 (getB32 fwd2.2.1 i) * numerical32 (getB32 fwd2.2.1 i) ≤ 3 / 1000 := by
        have h1 := abs_le.mp hF.2.2.2.1; nlinarith
      have hV2Nn : 0 ≤ numerical32 (getB32 fwd2.2.1 i) * numerical32 (getB32 fwd2.2.1 i) :=
        mul_self_nonneg _
      have hPoly : (174 / 100 : ℚ) ≤ (1 - g0Val i) * (2 - g0Val i) + (1 - 3 / 1000) := by
        nlinarith [hG.1, hG.2.2]
      have hPolyU : (1 - g0Val i) * (2 - g0Val i) + 1 ≤ 3 - 2 * g0Val i := by
        nlinarith [hG.1, hG.2.2]
      exact ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.1,
        by nlinarith only [hE.1, hE2.1, hG.1, hG.2.2, hV2, hPoly],
        by nlinarith only [hE.2, hE2.2, hG.1, hG.2.2, hV2Nn, hPolyU]⟩
  exact ⟨hBMem3, hBg3, hBv3, fun i hi hEv => (hTr3 i hi hEv).1,
    fun i hi hEv => (hTr3 i hi hEv).2,
    (by rw [hTrEq.1]
        exact (recAdvance_eSizes _ _ _ _ _).1.trans (by rw [hTrEq.2.2.1]; exact hSt2.eBgSz)),
    (by rw [hTrEq.2.1]
        exact (recAdvance_eSizes _ _ _ _ _).2.trans (by rw [hTrEq.2.2.2.1]; exact hSt2.eBvSz)),
    hVBv3, hBig3⟩


end AcornVerif.V2.CsluRegimeShift
