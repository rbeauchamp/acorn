module

public import AcornVerif.V2.CsluZeroObsPart3a
public import AcornVerif.V2.CsluZeroObsPart3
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

theorem cslu_rs_step5_big6 {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s5 s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr5 : Acorn.Cslu.CsluPrevRecord 2} {td5 : Binary32}
    {fwd5 : Array Binary32 × Array Binary32 × Array Binary32}
    (hSt5 : RsCsluState5 seed a0 hit1 same s5 pr5)
    (hTd5Bnd : (same = true → -(58 / 1000) ≤ numerical32 td5 ∧ numerical32 td5 ≤ 5 / 10) ∧
      (same = false → -(5 / 10) ≤ numerical32 td5 ∧ numerical32 td5 ≤ -(29 / 1000)))
    (hS5HCur : s6.mem.dyn.hCur = fwd5.2.2)
    (hS6BvDiff : ∀ i, i < 16 → (getB32 s6.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s6.mem.params.bv i) - numerical32 (getB32 s5.mem.params.bv i)| ≤
        502 / 10000)
    (hV5Eq : ∀ i, i < 16 → getB32 fwd5.2.1 i =
      Acorn.Cslu.unitAct32 .value (admit32 (getB32 s5.mem.params.bv i)))
    (hJP5Val : ∀ i, i < 16 → numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
      Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s5.memHead.wMem s5.head.wNl s5.cross.gateWMem pr5.base.pPre pr5.base.qPre
      pr5.base.action.val).val i) = numerical32 (getB32 s5.memHead.wMem (pr5.base.action.val * 16 +
        i)))
    (hMono : ∀ i, i < 16 → i % 2 = 0 →
      (0 ≤ numerical32 td5 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s5.memHead.wMem s5.head.wNl s5.cross.gateWMem pr5.base.pPre pr5.base.qPre
          pr5.base.action.val).val i) →
        numerical32 (getB32 s5.mem.params.bv i) ≤ numerical32 (getB32 s6.mem.params.bv i)) ∧
      (numerical32 td5 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s5.memHead.wMem s5.head.wNl s5.cross.gateWMem pr5.base.pPre pr5.base.qPre
          pr5.base.action.val).val i) ≤ 0 →
        numerical32 (getB32 s6.mem.params.bv i) ≤ numerical32 (getB32 s5.mem.params.bv i)))
    (hFwd5Big : ∀ i, i < 16 → i % 2 = 0 →
      let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
      let wMem0 := s0.memHead.wMem
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true → -(84 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.2 i)) ∧
      (same = false →
        min (-(822 / 100000)) (s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.1 i) -
          3 / 100000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.2 i) ∧
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd5.2.2 i) ≤
          (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) +
            221 / 100000)) :
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let wMem0 := s0.memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
      let s := s0Sign a0 hit1 wMem0 i
      1 / 100 ≤ |w0| →
      (same = true →
        -(84 / 10000) ≤ s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
        -(59 / 1000) ≤ s * numerical32 (getB32 s6.mem.params.bv i)) ∧
      (same = false →
        s * numerical32 (getB32 s6.mem.params.bv i) ≤ 2 / 1000 ∧
        min (-(822 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
          (admit32 (getB32 s6.mem.params.bv i))) - 4 / 100000) ≤
          s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
        s * numerical32 (getB32 s6.mem.dyn.hCur i) ≤
          (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) +
            221 / 100000) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  intro i hi hEv hWBig
  let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
  let s := s0Sign a0 hit1 wMem0 i
  have hM := hMono i hi hEv
  have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW i hi hEv
  have hDW := abs_le.mp (hSt5.wMemA2 i hi hEv)
  have hIU : initGateUpper i ≤ 1 / 2 := by
    have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
        i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
    unfold initGateUpper; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have hSJPos : 0 ≤ s * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
      Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s5.memHead.wMem s5.head.wNl s5.cross.gateWMem pr5.base.pPre pr5.base.qPre
      pr5.base.action.val).val i) := by
    rw [hJP5Val i hi, hSt5.prAct]
    dsimp only [s]
    rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
      (have h1 := hW.2.2.2.2.2.2.1; rw [hSC] at h1 ⊢; simp only [one_mul,
        neg_mul] at h1 ⊢; linarith)
  have hF5 := hFwd5Big i hi hEv hWBig
  obtain ⟨hB5T, hB5F⟩ := hSt5.bigW0 i hi hEv hWBig
  constructor
  · intro hS
    refine ⟨by rw [hS5HCur]; exact hF5.1 hS, ?_⟩
    have hDiff := abs_le.mp (hS6BvDiff i hi).2
    rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
      (have hPrev := (hB5T hS).2; rw [hSC] at hPrev ⊢; simp only [one_mul,
        neg_mul] at hPrev ⊢; linarith)
  · intro hS
    have hTdNeg : numerical32 td5 ≤ -(29 / 1000) := (hTd5Bnd.2 hS).2
    have hBvMono : s * numerical32 (getB32 s6.mem.params.bv i) ≤
        s * numerical32 (getB32 s5.mem.params.bv i) := by
      dsimp only [s] at hSJPos ⊢
      rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
        (rw [hSC] at hSJPos ⊢; simp only [one_mul, neg_mul] at hSJPos ⊢)
      · exact hM.2 (by nlinarith)
      · linarith [hM.1 (by nlinarith)]
    have hBv6Le : s * numerical32 (getB32 s6.mem.params.bv i) ≤ 2 / 1000 :=
      hBvMono.trans (hB5F hS).1
    have hV6LeV5 : s *
      numerical32 (Acorn.Cslu.unitAct32 .value (admit32 (getB32 s6.mem.params.bv i))) ≤
        s * numerical32 (getB32 fwd5.2.1 i) + 1 / 1000000 := by
      rw [hV5Eq i hi, admit32_of_finite _ (hSt5.bv i hi).1, admit32_of_finite _ (hS6BvDiff i hi).1]
      dsimp only [s] at hBvMono ⊢
      rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
        (rw [hSC] at hBvMono ⊢; simp only [one_mul, neg_mul] at hBvMono ⊢)
      · exact unitAct32_value_mono (hS6BvDiff i hi).1 (hSt5.bv i hi).1 hBvMono
      · have hM' := unitAct32_value_mono (hSt5.bv i hi).1 (hS6BvDiff i hi).1 (by linarith)
        linarith
    have hMinLe : min (-(822 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
          (admit32 (getB32 s6.mem.params.bv i))) - 4 / 100000) ≤
        min (-(822 / 100000)) (s * numerical32 (getB32 fwd5.2.1 i) - 3 / 100000) :=
      min_le_min_left _ (by linarith)
    rw [hS5HCur]
    exact ⟨hBv6Le, hMinLe.trans (hF5.2 hS).1, (hF5.2 hS).2⟩

theorem cslu_rs_step5_mem {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s5 s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr5 : Acorn.Cslu.CsluPrevRecord 2}
    {obs5 : Array Binary32}
    {fwd5 : Array Binary32 × Array Binary32 × Array Binary32}
    {td5 : Binary32}
    (hSt5 : RsCsluState5 seed a0 hit1 same s5 pr5)
    (hObsZ : ∀ j, getB32 obs5 j = .zero)
    (hTd5F : td5.Finite)
    (hTd5Bnd : (same = true → -(58 / 1000) ≤ numerical32 td5 ∧ numerical32 td5 ≤ 5 / 10) ∧
      (same = false → -(5 / 10) ≤ numerical32 td5 ∧ numerical32 td5 ≤ -(29 / 1000)))
    (hS5MemL : CsluStepMemLink s5 s6 pr5 obs5 fwd5 td5)
    (hS5HCur : s6.mem.dyn.hCur = fwd5.2.2)
    (hBvLearn : ∀ i, i < 16 → (getB32 s6.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s6.mem.params.bv i) - numerical32 (getB32 s5.mem.params.bv i)| ≤
        502 / 10000)
    (hRec5V : ∀ i, i < 16 →
      getB32 fwd5.2.1 i = unitAct32 .value (admit32 (getB32 s5.mem.params.bv i)))
    (hWMem5B : ∀ idx, |numerical32 (getB32 s5.memHead.wMem idx)| ≤ 915 / 10000)
    (hFwd5 : ∀ i, i < 16 → i % 2 = 0 →
      let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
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
              221 / 100000))) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (∀ i, i < 16 →
      numerical32 (getB32 s6.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i))) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
        (82 / 10000) * initGateUpper i + 3 / 100000) ∧
    (∀ a : Fin 2, ∀ i, i < 16 →
      (getB32 s6.memHead.betaMem (a.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s6.memHead.betaMem (a.val * 16 + i)) ∧
      numerical32 (getB32 s6.memHead.betaMem (a.val * 16 + i)) ≤ -425 / 100) ∧
    (∀ i, i < 16 → (getB32 s6.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s6.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        2008 / 10000) ∧
    (∀ i, i < 16 → (getB32 s6.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s6.mem.params.bv i)| ≤ 2510 / 10000) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s6.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s6.mem.traces.eBg i)| ≤ 2) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s6.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s6.mem.traces.eBv i) ∧
      numerical32 (getB32 s6.mem.traces.eBv i) ≤ 4) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s6.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s6.mem.traces.vBv i) ∧
      numerical32 (getB32 s6.mem.traces.vBv i) ≤ 1024) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
      let s := s0Sign a0 hit1 wMem0 i
      1 / 100 ≤ |w0| →
      (same = true →
        -(84 / 10000) ≤ s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
        -(59 / 1000) ≤ s * numerical32 (getB32 s6.mem.params.bv i)) ∧
      (same = false →
        s * numerical32 (getB32 s6.mem.params.bv i) ≤ 2 / 1000 ∧
        min (-(822 / 100000))
          (s * numerical32 (unitAct32 .value (admit32 (getB32 s6.mem.params.bv i))) - 4 / 100000) ≤
          s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
        s * numerical32 (getB32 s6.mem.dyn.hCur i) ≤
          (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) +
            221 / 100000)) := by
  dsimp only [CsluStepMemLink] at hS5MemL ⊢
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  have hTd5Abs : |numerical32 td5| ≤ 5 / 10 := by
    cases hS : same
    · have h1 := hTd5Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd5Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  have hUpdM5 := updateMemHead_zeroObs_detail binaryProbeWireInterface s5.head s5.memHead pr5 td5
    hSt5.inv.betaMem_size hSt5.inv.wMem_size hTd5F (hTd5Abs.trans (by norm_num))
    (fun i hi => by
      rw [hSt5.prPrevH]
      by_cases hEv : i % 2 = 0
      · exact ⟨(hSt5.hCur i hi hEv).1, (hSt5.hCur i hi hEv).2.2.trans (by norm_num)⟩
      · exact ⟨(hSt5.inv.hCur_odd_zero i (by omega)).1,
          by rw [(hSt5.inv.hCur_odd_zero i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hO => by rw [hSt5.prPrevH]; exact hSt5.inv.hCur_odd_zero i hO)
    (fun i hi => ⟨(hSt5.betaMem pr5.base.action i hi).1,
      by linarith [(hSt5.betaMem pr5.base.action i hi).2.1],
      by linarith [(hSt5.betaMem pr5.base.action i hi).2.2]⟩)
    (fun i _ => ⟨hSt5.inv.wMem_finite _, (hWMem5B _).trans (by norm_num)⟩)
  have hJP5 := computeJPrev_zeroObs_exact binaryProbeWireInterface s5.memHead.wMem s5.head.wNl
    s5.cross.gateWMem pr5.base.pPre pr5.base.qPre pr5.base.action.val
    hSt5.inv.wMem_finite (fun idx => (hWMem5B idx).trans (by norm_num))
    hSt5.inv.wNl_finite hSt5.inv.gateWMem_finite (hSt5.inv.prev_inv pr5 hSt5.prev).2.2.1
  have hRL5 := recLearn_zeroObs_step_detail binaryProbeWireInterface s5.mem _ td5
    hSt5.inv.bv_size hSt5.inv.bg_size hSt5.inv.vBg_size hSt5.inv.vBv_size
    hSt5.inv.vWg_size hSt5.inv.vWv_size hSt5.inv.eWg_zero hSt5.inv.eWv_zero
    hSt5.inv.vWg_zero hSt5.inv.vWv_zero
    (fun i hi hO => ⟨(hJP5 i hi).1,
      by rw [(hJP5 i hi).2]; exact (hSt5.inv.wMem_odd_zero _ _ hi hO).2⟩)
    (fun i hi _ => ⟨(hJP5 i hi).1, by rw [(hJP5 i hi).2]; exact (hWMem5B _).trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hSt5.eBg i hi hEv).1, (hSt5.eBg i hi hEv).2⟩)
    (fun i hi hEv => ⟨(hSt5.eBv i hi hEv).1, (hSt5.eBv i hi hEv).2.1,
      (hSt5.eBv i hi hEv).2.2.trans (by norm_num)⟩)
    hSt5.vBv
    (fun i hi => ⟨(hSt5.bv i hi).1, (hSt5.bv i hi).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt5.bg i hi).1,
      by have := abs_le.mp (hSt5.bg i hi).2; linarith [(initBgForUnit_finite_bounds i hi).2.1],
      by have := abs_le.mp (hSt5.bg i hi).2; linarith [(initBgForUnit_finite_bounds i hi).2.2]⟩)
    hTd5F (hTd5Abs.trans (by norm_num))
  have hBig6 := cslu_rs_step5_big6 hSt5 hTd5Bnd hS5HCur
    hBvLearn hRec5V (fun i hi => (hJP5 i hi).2)
    (fun i hi hEv => ⟨fun h => by rw [hS5MemL.2.1]; exact (hRL5 i hi hEv).2.2.2.2.2.2.2.1 h,
      fun h => by rw [hS5MemL.2.1]; exact (hRL5 i hi hEv).2.2.2.2.2.2.2.2.1 h⟩)
    (fun i hi hEv hWBig =>
      let h := (hFwd5 i hi hEv).2.2.2.2.2.2.2.2.2.2.2 hWBig
      ⟨h.1, fun hS => ⟨(h.2 hS).2.1, (h.2 hS).2.2⟩⟩)
  have hBg6 : ∀ i, i < 16 → (getB32 s6.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s6.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        2008 / 10000 := fun i hi => by
    by_cases hEv : i % 2 = 0
    · have h1 := hRL5 i hi hEv; rw [hS5MemL.2.1]
      have hA := abs_le.mp h1.2.1; have hB := abs_le.mp (hSt5.bg i hi).2
      exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩
    · have hOdd : i % 2 = 1 := by omega
      have hBgKeep : numerical32 (getB32 s6.mem.params.bg i) =
          numerical32 (getB32 s5.mem.params.bg i) := by
        rw [hS5MemL.2.1]
        exact recLearn_zeroObs_odd_bg_eq binaryProbeWireInterface s5.mem _ td5
          hSt5.inv.bg_size hSt5.inv.vBg_size
          (fun j hj hO => ⟨(hJP5 j hj).1,
            by rw [(hJP5 j hj).2]; exact (hSt5.inv.wMem_odd_zero _ _ hj hO).2⟩)
          (fun j hj _ => ⟨(hJP5 j hj).1,
            by rw [(hJP5 j hj).2]; exact (hWMem5B _).trans (by norm_num)⟩)
          (fun j hj hJEv => ⟨(hSt5.eBg j hj hJEv).1, (hSt5.eBg j hj hJEv).2⟩)
          (fun j hj => ⟨(hSt5.bg j hj).1,
            by have := abs_le.mp (hSt5.bg j hj).2; have := initBgForUnit_finite_bounds j hj
               linarith,
            by have := abs_le.mp (hSt5.bg j hj).2; have := initBgForUnit_finite_bounds j hj
               linarith⟩)
          i hi hOdd (hSt5.inv.vBg_odd_zero i hOdd)
      exact ⟨by rw [hS5MemL.2.1]; exact recLearn_bg_finite s5.mem _ td5 i (hSt5.bg i hi).1,
        by rw [hBgKeep]; exact (hSt5.bg i hi).2.trans (by norm_num)⟩
  have hVBv6 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s6.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s6.mem.traces.vBv i) ∧
      numerical32 (getB32 s6.mem.traces.vBv i) ≤ 1024 := fun i hi hEv => by
    have h1 := hRL5 i hi hEv; rw [hS5MemL.2.2.2.1]
    exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩
  have hTrEq := hS5MemL.2.2.2.2
  generalize (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s5.mem
    (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s5.memHead.wMem s5.head.wNl s5.cross.gateWMem
      pr5.base.pPre pr5.base.qPre pr5.base.action.val).val td5).val = recL at hTrEq
  have hTr6 : ∀ i, i < 16 → i % 2 = 0 →
      ((getB32 s6.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s6.mem.traces.eBg i)| ≤ 2) ∧
      ((getB32 s6.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s6.mem.traces.eBv i) ∧
        numerical32 (getB32 s6.mem.traces.eBv i) ≤ 4) := by
    intro i hi hEv
    have hF := hFwd5 i hi hEv
    have hT := recAdvance_zeroObs_trace_step binaryProbeWireInterface recL obs5
      fwd5.1 fwd5.2.1 fwd5.2.2
      hObsZ (by rw [hTrEq.2.2.1]; exact hSt5.eBgSz)
      (by rw [hTrEq.2.2.2.1]; exact hSt5.eBvSz) i hi
      hF.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1 (hF.2.2.2.2.2.2.1.trans (by norm_num))
      (by rw [hTrEq.2.2.2.2]; exact (hSt5.hCur i hi hEv).1)
      (by rw [hTrEq.2.2.2.2]; exact (hSt5.hCur i hi hEv).2.2.trans (by norm_num))
      (by rw [hTrEq.2.2.1]; exact (hSt5.eBg i hi hEv).1)
      (by rw [hTrEq.2.2.1]; exact (hSt5.eBg i hi hEv).2)
      (by rw [hTrEq.2.2.2.1]; exact (hSt5.eBv i hi hEv).1)
      (by rw [hTrEq.2.2.2.1]; exact (hSt5.eBv i hi hEv).2.1)
      (by rw [hTrEq.2.2.2.1]; exact (hSt5.eBv i hi hEv).2.2)
    refine ⟨?_, ?_⟩
    · rw [hTrEq.1]
      have hB := hT.2.2.2.1; rw [hTrEq.2.2.1, hTrEq.2.2.2.2] at hB
      exact ⟨hT.2.2.1, by nlinarith [hB, hF.2.1, (g0Val_bounds i hi hEv).1, hF.2.2.1,
        hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, (hSt5.hCur i hi hEv).2.2, (hSt5.eBg i hi hEv).2]⟩
    · rw [hTrEq.2.1]
      have hE := (abs_le.mp hT.2.2.2.2.2.2).2; rw [hTrEq.2.2.2.1] at hE
      have hV2 : 0 ≤ numerical32 (getB32 fwd5.2.1 i) * numerical32 (getB32 fwd5.2.1 i) :=
        mul_self_nonneg _
      exact ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.1,
        by nlinarith [hE, hF.2.2.1, hF.2.2.2.2.1, (hSt5.eBv i hi hEv).2.1,
          (hSt5.eBv i hi hEv).2.2, hV2]⟩
  refine ⟨fun i hi => by
      rw [hS5MemL.1]
      have hEq := (hUpdM5.1 (otherFin2 a2) (by rw [hSt5.prAct]; exact otherFin2_ne a2) i hi).1
      exact (congrArg numerical32 hEq).trans (hSt5.wMemOth i hi),
    fun i hi hEv => by
      rw [hS5MemL.1]
      have h1 := (hUpdM5.2 i hi).2.2.2.2
      rw [hSt5.prAct, hSt5.prPrevH] at h1
      have hHC := (hSt5.hCur i hi hEv).2.1
      have hIU : 0 ≤ initGateUpper i := by
        linarith [(g0Val_bounds i hi hEv).1, (g0Val_bounds i hi hEv).2.1]
      have hProd : 2 / 100 * |numerical32 td5| * |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤
          2 / 100 * ((5 / 10) * (330 / 1000 * initGateUpper i)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hTd5Abs hHC (abs_nonneg _) (by norm_num)) (by norm_num)
      have hArith : ∀ (x y z p g : ℚ), |x - y| ≤ p + 1 / 100000 →
          |y - z| ≤ 49 / 10000 * g + 2 / 100000 →
          p ≤ 2 / 100 * ((5 / 10) * (330 / 1000 * g)) → 0 ≤ g →
          |x - z| ≤ 82 / 10000 * g + 3 / 100000 := by
        intro x y z p g hxy hyz hp hg
        have h1' := abs_le.mp hxy; have h2' := abs_le.mp hyz
        rw [abs_le]; constructor <;> linarith
      exact hArith _ _ _ _ _ h1 (hSt5.wMemA2 i hi hEv) hProd hIU,
    fun a i hi => by
      rw [hS5MemL.1]
      by_cases hA : a = pr5.base.action
      · subst hA; have h1 := hUpdM5.2 i hi
        exact ⟨h1.1, h1.2.1,
          h1.2.2.1.trans (by linarith [(hSt5.betaMem ⟨pr5.base.action.val,
            pr5.base.action.isLt⟩ i hi).2.2])⟩
      · have hEq : getB32 (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
            (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s5.head s5.memHead pr5
            td5).val.2.betaMem (a.val * 16 + i) = getB32 s5.memHead.betaMem (a.val * 16 + i) :=
          (hUpdM5.1 a hA i hi).2
        rw [hEq]
        exact ⟨(hSt5.betaMem a i hi).1, (hSt5.betaMem a i hi).2.1,
          by linarith [(hSt5.betaMem a i hi).2.2]⟩,
    hBg6,
    fun i hi => by
      have h1 := hBvLearn i hi
      have h2 := abs_le.mp h1.2; have h3 := abs_le.mp (hSt5.bv i hi).2
      exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩,
    fun i hi hEv => (hTr6 i hi hEv).1, fun i hi hEv => (hTr6 i hi hEv).2, hVBv6, hBig6⟩

end AcornVerif.V2.CsluRegimeShift
