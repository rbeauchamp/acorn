module

public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluRegimeShiftPart5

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

theorem cslu_rs_step6_pad_head {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 same s6 pr6) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let p6 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 p6
    let s7 := r7.2
    let obs6 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
      s6.cfg.baseCfg p6.obs).val
    let fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs6).val
    let fwdB6 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwd6.2.2).val
    let td6 := (admit32 (Binary32.zero.add ((defaultGamma.mul
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1
        fwd6.2.2).val a2.val)).sub pr6.base.qVal))).project ⟨0x43800000⟩
    r7.1 = a2 ∧
    CsluZeroObsInv binaryProbeWireInterface s7 ∧
    s7.actRng = Rng.advance 2 s6.actRng ∧
    s7.stepCount = s6.stepCount + 1 ∧
    s7.mem.dyn.hCur = fwd6.2.2 ∧
    (∀ i, i < 16 → (getB32 s7.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s7.mem.params.bv i) -
        numerical32 (getB32 s6.mem.params.bv i)| ≤ 502 / 10000) ∧
    s7.memHead =
      (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s6.head s6.memHead pr6 td6).val.2 ∧
    s7.mem.params =
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s6.mem
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s6.memHead.wMem s6.head.wNl s6.cross.gateWMem
          pr6.base.pPre pr6.base.qPre pr6.base.action.val).val td6).val.params ∧
    td6.Finite ∧
    |numerical32 td6| ≤ 7 / 10 ∧
    ((same = true → 143 / 1000 ≤ numerical32 (getB32 s7.head.wBias a2.val) -
        numerical32 (getB32 s7.head.wBias (otherFin2 a2).val)) ∧
     (same = false → 435 / 10000 ≤ numerical32 (getB32 s7.head.wBias (otherFin2 a2).val) -
        numerical32 (getB32 s7.head.wBias a2.val))) ∧
    (∀ a : Fin 2, (getB32 s7.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s7.head.wBias a.val)| ≤ 10) ∧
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
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.2 i) ≤ rsH6Upper i))) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let p6 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
  set r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 p6
  have hR7Eq : r7 = Acorn.Cslu.csluStep binaryProbeWireInterface s6 p6 :=
    csluWireFactory_step_eq binaryProbeWireInterface s6 p6
  set s7 := r7.2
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
  have hS6Step := csluStep_zeroObs_inv binaryProbeWireInterface s6 p6 hSt6.inv
    (by rw [hSt6.stepCnt]; decide) (binaryProbePercept_empty_obs p6).1
    (binaryProbePercept_empty_obs p6).2
    (fun a => ⟨(hBias6All a).1, (hBias6All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt6.bv i hi).1, (hSt6.bv i hi).2.trans (by norm_num)⟩)
  have hS6Mem := csluStep_zeroObs_mem_eq binaryProbeWireInterface s6 p6 hSt6.inv
    (by rw [hSt6.stepCnt]; decide) (binaryProbePercept_empty_obs p6).1
    (binaryProbePercept_empty_obs p6).2
  rw [← hR7Eq] at hS6Step hS6Mem
  have hAct6 : r7.1 = a2 :=
    hS6Step.1.trans (select_singleton2_bin s6.cfg.baseCfg _ a2 s6.actRng)
  have hSel6 : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps
      s6.cfg.baseCfg _ p6.available s6.actRng).val.1 = a2 := hS6Step.1.symm.trans hAct6
  have hF6 := cslu_rs_step6_fwd hSt6 p6 (binaryProbePercept_empty_obs p6).1
    (binaryProbePercept_empty_obs p6).2
  dsimp only at hF6
  set obs6 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
    s6.cfg.baseCfg p6.obs).val
  set fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs6).val
  set fwdB6 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwd6.2.2).val
  have hS6Learn := hS6Step.2.2.2.2.2.2.2 pr6 hSt6.prev
  have hS6MemL := hS6Mem.2.2 pr6 hSt6.prev
  have hBias6B := r2a2BiasScalarStep_from_one_bounds binaryProbeWireInterface
    (getB32 s6.head.wBias a2.val) (getB32 s6.head.betaBias a2.val)
    (getB32 s6.head.hBias a2.val) (getB32 s6.head.vBias a2.val) .zero
    (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1
      fwd6.2.2).val a2.val)
    pr6.base.qVal (hBias6All a2).1 (hBias6All a2).2
    hSt6.bBiasA2F (by linarith [hSt6.bBiasA2B.1, bBias_init_val]) hSt6.bBiasA2B.2 (Or.inl rfl)
    (hF6.2.1 a2).1 ((hF6.2.1 a2).2.trans (by norm_num))
    hSt6.prQValF (by
      cases hS : same
      · exact (hSt6.prQDiff.2 hS).2.trans (by norm_num)
      · have h1 := hSt6.prQDiff.1 hS
        have hWB : numerical32 (getB32 s6.head.wBias a2.val) ≤ 3 / 10 := by
          cases hH : hit1
          · linarith [(hSt6.wBiasA2B.2.1 hS hH).2]
          · linarith [(hSt6.wBiasA2B.1 hS hH).2]
        rw [abs_le]; constructor <;> linarith)
    (dLo := -(273 / 1000)) (dHi := 3 / 10) (by norm_num) (by norm_num)
    (by linarith [hSt6.bBiasA2B.1]) (by
      have hM : numerical32 r2a2BetaBiasMaxConst ≤ -25 / 10 := by
        have h1 : r2a2BetaBiasMaxConst.less ⟨0xc0200000⟩ = true := by decide
        have hV : numerical32 (⟨0xc0200000⟩ : Binary32) = -5 / 2 := by
          change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-22 : Int) = -5 / 2; norm_num
        rw [numerical32_less _ _ (by decide) (by decide), hV, decide_eq_true_eq] at h1; linarith
      linarith [hSt6.bBiasA2B.2, bBias_init_val, hM])
  set td6 := (admit32 (Binary32.zero.add ((defaultGamma.mul
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1
        fwd6.2.2).val a2.val)).sub pr6.base.qVal))).project ⟨0x43800000⟩
  have hRn6 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
      s6.cfg.baseCfg s6.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p6.reward) =
      (Binary32.one, .zero) := by
    rw [hSt6.inv.cfg_eq, hSt6.sigmaR]
    exact applyRewNorm_from_one binaryProbeWireInterface .zero (Or.inl rfl)
  set td6Raw := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg) s6.cfg.baseCfg
        s6.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p6.reward)).2.add
      ((s6.cfg.baseCfg.gamma.mul (getB32 (Acorn.Cslu.evalQValuesCsluCosted
          Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1 fwd6.2.2).val
          (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s6.cfg.baseCfg
            (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1
              fwd6.2.2).val p6.available s6.actRng).val.1.val)).sub pr6.base.qVal))).project
    Acorn.Cslu.defaultTdClip
  have hTd6RawEq : td6Raw = td6 := by
    have hActIdx : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s6.cfg.baseCfg
        (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1 fwd6.2.2).val
        p6.available s6.actRng).val.1.val = a2.val := congrArg Fin.val hSel6
    have hG6 : s6.cfg.baseCfg.gamma = defaultGamma := by rw [hSt6.inv.cfg_eq]; rfl
    dsimp only [td6Raw, td6]; rw [hRn6, hActIdx, hG6]; rfl
  have hS6MemWMem : s7.memHead =
      (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s6.head s6.memHead pr6 td6).val.2 := by
    have h1 := hS6MemL.1
    change s7.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps s6.cfg
      s6.head s6.memHead pr6 td6Raw).val.2 at h1
    rw [hTd6RawEq, hSt6.inv.cfg_eq] at h1
    exact h1
  have hS6MemParams : s7.mem.params =
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s6.mem
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s6.memHead.wMem s6.head.wNl s6.cross.gateWMem
          pr6.base.pPre pr6.base.qPre pr6.base.action.val).val td6).val.params := by
    have h1 := hS6MemL.2.1
    change s7.mem.params = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.memHead.wMem s6.head.wNl
        s6.cross.gateWMem pr6.base.pPre pr6.base.qPre pr6.base.action.val).val td6Raw).val.params
      at h1
    rw [hTd6RawEq, hSt6.inv.cfg_eq] at h1
    exact h1
  have hS6W7Eq : getB32 s7.head.wBias a2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s6.head.wBias a2.val)
        (getB32 s6.head.betaBias a2.val) (getB32 s6.head.hBias a2.val)
        (getB32 s6.head.vBias a2.val) .zero
        (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1
          fwd6.2.2).val a2.val) pr6.base.qVal).2.1 := by
    have h1 := hS6Learn.2.1
    have hActIdx : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s6.cfg.baseCfg
        (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1 fwd6.2.2).val
        p6.available s6.actRng).val.1 = a2 := hSel6
    dsimp only [obs6, fwd6, fwdB6] at hActIdx
    rw [hSt6.sigmaR, hActIdx, show p6.reward = .zero from rfl] at h1
    have hPA : (pr6.base.action : Fin binaryProbeWireInterface.iface.maxActions.word.toNat) = a2 :=
      hSt6.prAct
    rw [hPA] at h1
    exact h1
  have hTd6F : td6.Finite := hBias6B.2.1
  have hTd6Bnd : (same = true → -(17 / 100) ≤ numerical32 td6 ∧ numerical32 td6 ≤ 5 / 10) ∧
      (same = false → -(7 / 10) ≤ numerical32 td6 ∧ numerical32 td6 ≤ 36 / 1000) := by
    set q6v := numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6
      obs6 fwdB6.1 fwd6.2.2).val a2.val)
    set w6v := numerical32 (getB32 s6.head.wBias a2.val)
    set t6v := numerical32 td6
    set p6v := numerical32 pr6.base.qVal
    have h1 : -(1 / 100000) ≤ t6v - (15938355 / 16777216 * q6v - p6v) ∧
        t6v - (15938355 / 16777216 * q6v - p6v) ≤ 1 / 100000 := by
      have h := abs_le.mp hBias6B.2.2.1; rwa [zero32_val, zero_add] at h
    have hQAbs : -(4 / 10) ≤ q6v ∧ q6v ≤ 4 / 10 := abs_le.mp (hF6.2.1 a2).2
    constructor
    · intro hS
      have hPr : 0 ≤ p6v ∧ p6v ≤ w6v + 65 / 1000 := hSt6.prQDiff.1 hS
      have hQGe : w6v - 96 / 1000 ≤ q6v := hF6.2.2.2.1 hS
      have hWB : 99 / 1000 ≤ w6v ∧ w6v ≤ 266 / 1000 := by
        rcases Bool.eq_false_or_eq_true hit1 with hH | hH
        · have := hSt6.wBiasA2B.1 hS hH; constructor <;> linarith
        · have := hSt6.wBiasA2B.2.1 hS hH; constructor <;> linarith
      constructor <;> linarith only [h1.1, h1.2, hPr.1, hPr.2, hQGe, hQAbs.1, hQAbs.2,
        hWB.1, hWB.2]
    · intro hS
      have hDiff : q6v - p6v ≤ 15 / 1000 := hF6.2.2.2.2 hS
      have hPrA : -(3 / 10) ≤ p6v ∧ p6v ≤ 3 / 10 := abs_le.mp (hSt6.prQDiff.2 hS).2
      constructor <;> linarith only [h1.1, h1.2, hDiff, hQAbs.1, hQAbs.2, hPrA.1, hPrA.2]
  have hTd6Abs : |numerical32 td6| ≤ 7 / 10 := by
    cases hS : same
    · have h1 := hTd6Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd6Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  obtain ⟨effA6, _, _, hEU6, hWE6⟩ := hBias6B.2.2.2.2.2.2.2.2.2.2
  have hEU6C : effA6 ≤ 801 / 10000 := hEU6.trans (min_le_left _ _)
  have hEL6C : (0 : ℚ) ≤ effA6 := by
    have h1 := hBias6B.2.2.2.2.2.2.2.2.2.2; obtain ⟨_, hL, _, _, _⟩ := h1
    have hC : (0 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (-(273 / 1000) - 91 / 1000) / 4) ^ 4 - 1 / 100000)
        (799 / 10000) := by norm_num
    linarith [hC]
  have hOth6 := hS6Learn.2.2.2.2.2.1 (otherFin2 a2) (by rw [hSt6.prAct]; exact otherFin2_ne a2)
  have hWBias7Gap : (same = true → 143 / 1000 ≤ numerical32 (getB32 s7.head.wBias a2.val) -
      numerical32 (getB32 s7.head.wBias (otherFin2 a2).val)) ∧
      (same = false → 435 / 10000 ≤ numerical32 (getB32 s7.head.wBias (otherFin2 a2).val) -
      numerical32 (getB32 s7.head.wBias a2.val)) := by
    rw [hOth6.1, hS6W7Eq]
    have hW := abs_le.mp hWE6
    constructor
    · intro hS; have hT := hTd6Bnd.1 hS
      cases hH : hit1
      · have h1 := hSt6.wBiasA2B.2.1 hS hH; have h2 := abs_le.mp (hSt6.wBiasOthB.2 hH); nlinarith
      · have h1 := hSt6.wBiasA2B.1 hS hH; have h2 := hSt6.wBiasOthB.1 hH; nlinarith
    · intro hS; have hT := hTd6Bnd.2 hS
      cases hH : hit1
      · have h1 := hSt6.wBiasA2B.2.2.2 hS hH; have h2 := abs_le.mp (hSt6.wBiasOthB.2 hH); nlinarith
      · have h1 := hSt6.wBiasA2B.2.2.1 hS hH; have h2 := hSt6.wBiasOthB.1 hH; nlinarith
  have hBias7All : ∀ a : Fin 2, (getB32 s7.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s7.head.wBias a.val)| ≤ 10 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · rw [hS6W7Eq]
      refine ⟨hBias6B.2.2.2.1, ?_⟩
      have h1 := abs_le.mp hWE6
      have hW6 : |numerical32 (getB32 s6.head.wBias a2.val)| ≤ 1 := by
        cases hS : same <;> cases hH : hit1
        · have hB := hSt6.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt6.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt6.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt6.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
      have h2 := abs_le.mp hW6
      have hT := abs_le.mp hTd6Abs
      rw [abs_le]
      constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hT.1, hT.2, hEL6C, hEU6C]
    · rw [hOth6.1]; exact hBias6All (otherFin2 a2)
  exact ⟨hAct6, hS6Step.2.1, hS6Step.2.2.1, hS6Step.2.2.2.1, hS6Step.2.2.2.2.1,
    hS6Learn.2.2.2.2.2.2.2.1, hS6MemWMem, hS6MemParams, hTd6F, hTd6Abs, hWBias7Gap, hBias7All,
    hF6.1⟩

end AcornVerif.V2.CsluRegimeShift
