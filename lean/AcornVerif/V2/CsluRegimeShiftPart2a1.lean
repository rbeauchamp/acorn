module

public import AcornVerif.V2.CsluZeroObsPart1b1
public import AcornVerif.V2.CsluZeroObsPart3a
public import AcornVerif.V2.CsluZeroObsAdv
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

theorem cslu_rs_step2_v3_negzero {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s2 s3 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr2 : Acorn.Cslu.CsluPrevRecord 2} {td2 gp1 : Binary32}
    (hSt2 : RsCsluState2 seed a0 hit1 s2 pr2)
    (hTd2F : td2.Finite) (hTd2Z : numerical32 td2 = 0)
    (hZ2 : (td2 == .zero) ≠ true)
    (hS2VBv : s3.mem.traces.vBv = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s2.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
        binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
        pr2.base.pPre pr2.base.qPre pr2.base.action.val).val td2).val.traces.vBv)
    {i : Nat} (hi : i < 16) (hV2F : (getB32 s2.mem.traces.vBv i).Finite)
    (hV2Eq : numerical32 (getB32 s2.mem.traces.vBv i) = |numerical32 gp1|)
    (hGp1Hi : |numerical32 gp1| ≤ 1) :
    numerical32 (getB32 s3.mem.traces.vBv i) ≤ |numerical32 gp1| := by
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hInv0 : CsluZeroObsInv binaryProbeWireInterface s0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hJP2 := computeJPrev_zeroObs_exact binaryProbeWireInterface s2.memHead.wMem s2.head.wNl
    s2.cross.gateWMem pr2.base.pPre pr2.base.qPre pr2.base.action.val
    hSt2.inv.wMem_finite (fun idx => by
      rw [hSt2.wMemEq idx]; exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).2.trans (by norm_num))
    hSt2.inv.wNl_finite hSt2.inv.gateWMem_finite (hSt2.inv.prev_inv pr2 hSt2.prev).2.2.1
  rw [hS2VBv]
  unfold Acorn.Cslu.recLearnCosted; rw [CostedWith.ite_val, ite_eq_right hZ2,
    costedBind_val, CostedWith.ite_val]
  split
  · rw [AcornVerif.V2.CsluBridge.recLearnCoreCosted_val]; dsimp only
    have hBgD := recLearnBiasVec_detail binaryProbeWireInterface td2 _ s2.mem.traces.eBg
      s2.mem.traces.vBg hSt2.inv.vBg_size PortableTrig.zero64 zero64_finite (M := 0) le_rfl
      (by rw [zero64_val, abs_zero])
      (fun j hj hO => ⟨(hJP2 j hj).1, by
        rw [(hJP2 j hj).2, hSt2.wMemEq]
        exact (hInv0.wMem_odd_zero _ _ hj hO).2⟩)
      (J := 1 / 10) (E := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun j hj hJEv => ⟨(hJP2 j hj).1, by
        rw [(hJP2 j hj).2, hSt2.wMemEq, hSt2.prAct]
        exact (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW j hj hJEv).2.2.2.1.trans (by norm_num)⟩)
      (fun j hj hJEv => ⟨(hSt2.eBg j hj hJEv).1, (hSt2.eBg j hj hJEv).2.trans (by norm_num)⟩)
      (by norm_num)
    have hBvD := recLearnBiasVec_detail binaryProbeWireInterface td2 _ s2.mem.traces.eBv
      s2.mem.traces.vBv hSt2.inv.vBv_size _ hBgD.2.1 (M := 1) (by norm_num)
      (hBgD.2.2.1.trans (by norm_num))
      (fun j hj hO => ⟨(hJP2 j hj).1, by
        rw [(hJP2 j hj).2, hSt2.wMemEq]
        exact (hInv0.wMem_odd_zero _ _ hj hO).2⟩)
      (J := 1 / 10) (E := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun j hj hJEv => ⟨(hJP2 j hj).1, by
        rw [(hJP2 j hj).2, hSt2.wMemEq, hSt2.prAct]
        exact (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW j hj hJEv).2.2.2.1.trans (by norm_num)⟩)
      (fun j hj hJEv => ⟨(hSt2.eBv j hj hJEv).1, by
        rw [abs_of_nonneg (hSt2.eBv j hj hJEv).2.1]
        have h1 := (abs_le.mp (hSt2.eBv j hj hJEv).2.2).2; have hG := g0Val_bounds j hj hJEv
        nlinarith only [h1, hG.1, hG.2.2]⟩)
      (by norm_num)
    rw [(hBvD.2.2.2 i hi).1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
    split
    · rw [hV2Eq]
    · set ph0 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32
          (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
            binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
            pr2.base.pPre pr2.base.qPre pr2.base.action.val).val i))).mul
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 s2.mem.traces.eBv i)))))
      have hPh0F : ph0.Finite := admit32_finite _
      clear_value ph0
      set gp0 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td2)).mul
          (Conversion.widen ph0)))
      have hGp0 : IsZero32 gp0 :=
        narrow_of_isZero64 (mul64_zero_left
          (widen_of_isZero32 (isZero32_admit32 ⟨hTd2F, hTd2Z⟩))
          (Conversion.widen_finite ph0 hPh0F))
      clear_value gp0
      have hAbs0 := abs32_finite_and_val gp0 hGp0.1
      have hP := slotScaleUpdate32_props (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s2.mem.traces.vBv i) (abs32 gp0)
      change numerical32 (Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s2.mem.traces.vBv i) (abs32 gp0))) ≤ |numerical32 gp1|
      rw [(admitNonneg32_props _).2.2.2 hP.1 hP.2.1]
      have hU := slotScaleUpdate32_universal (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s2.mem.traces.vBv i) (abs32 gp0)
        (by change defaultLambdaV.Finite; decide)
        (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
        (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
        (by change defaultEpsSlot.Finite; decide)
        (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
        (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
        hV2F (by rw [hV2Eq]; exact abs_nonneg _) (by rw [hV2Eq]; exact hGp1Hi.trans (by norm_num))
        hAbs0.1 (by rw [hAbs0.2, hGp0.2, abs_zero])
        (by rw [hAbs0.2, hGp0.2, abs_zero]; norm_num)
      rw [hV2Eq, hAbs0.2, hGp0.2, abs_zero, max_eq_left (abs_nonneg _)] at hU
      exact hU.2.1
  · rw [CostedWith.op_val, hV2Eq]

theorem cslu_rs_step2_big3 {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s2 s3 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr2 : Acorn.Cslu.CsluPrevRecord 2} {td2 : Binary32}
    (hSt2 : RsCsluState2 seed a0 hit1 s2 pr2)
    (hTd2F : td2.Finite)
    (hTd2Bnd : (hit1 = true → 54 / 1000 ≤ numerical32 td2 ∧ numerical32 td2 ≤ 65 / 1000) ∧
      (hit1 = false → |numerical32 td2| ≤ 52 / 10000))
    (hS2Bv : s3.mem.params.bv = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s2.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
        binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
        pr2.base.pPre pr2.base.qPre pr2.base.action.val).val td2).val.params.bv)
    (hS2VBv : s3.mem.traces.vBv = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s2.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
        binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
        pr2.base.pPre pr2.base.qPre pr2.base.action.val).val td2).val.traces.vBv)
    (hJP2Val : ∀ i, i < 16 → numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
      Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s2.memHead.wMem s2.head.wNl s2.cross.gateWMem pr2.base.pPre pr2.base.qPre
      pr2.base.action.val).val i) = numerical32 (getB32 s2.memHead.wMem (pr2.base.action.val * 16 +
        i)))
    (hRL2Out : ∀ i, i < 16 → i % 2 = 0 →
      let out := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s2.mem
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
          pr2.base.pPre pr2.base.qPre pr2.base.action.val).val td2).val
      (getB32 out.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 out.traces.vBv i) ∧
      numerical32 (getB32 out.traces.vBv i) ≤ 1024 ∧
      (0 ≤ numerical32 td2 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s2.memHead.wMem s2.head.wNl s2.cross.gateWMem pr2.base.pPre pr2.base.qPre
          pr2.base.action.val).val i) →
        numerical32 (getB32 s2.mem.params.bv i) ≤ numerical32 (getB32 out.params.bv i)) ∧
      (numerical32 td2 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s2.memHead.wMem s2.head.wNl s2.cross.gateWMem pr2.base.pPre pr2.base.qPre
          pr2.base.action.val).val i) ≤ 0 →
        numerical32 (getB32 out.params.bv i) ≤ numerical32 (getB32 s2.mem.params.bv i)) ∧
      (numerical32 td2 ≠ 0 →
        1 / 1000000 ≤ |numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s2.memHead.wMem s2.head.wNl s2.cross.gateWMem pr2.base.pPre pr2.base.qPre
          pr2.base.action.val).val i) * numerical32 (getB32 s2.mem.traces.eBv i)| →
        let gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen td2).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
            Acorn.Cslu.defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32
              (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
                binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
                pr2.base.pPre pr2.base.qPre pr2.base.action.val).val i)).mul
              (Conversion.widen (getB32 s2.mem.traces.eBv i))))))))
        gp.Finite ∧
        |numerical32 gp - numerical32 td2 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
            Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
            s2.memHead.wMem s2.head.wNl s2.cross.gateWMem pr2.base.pPre pr2.base.qPre
            pr2.base.action.val).val i) * numerical32 (getB32 s2.mem.traces.eBv i)| ≤ 1 / 1000000 ∧
        getB32 out.traces.vBv i = Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
          (Acorn.Cslu.Config.forWire binaryProbeWireInterface) (getB32 s2.mem.traces.vBv i)
          (abs32 gp)) ∧
        |numerical32 (getB32 out.params.bv i) - numerical32 (getB32 s2.mem.params.bv i)| ≤
          |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
            binaryProbeWireInterface) gp (getB32 out.traces.vBv i))| + 1 / 100000)) :
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    ∀ i, i < 16 → i % 2 = 0 →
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
            binaryProbeWireInterface) gp1 v2) + 13 / 10000) := by
  intro s0 i hi hEv w0 s hWBig
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  obtain ⟨gp1, hGp1F, hGp1Sgn, hGp1Close, hV2Eq, hBv2Close⟩ := hSt2.big1 i hi hEv hWBig
  have hV2F : (getB32 s2.mem.traces.vBv i).Finite := (hSt2.vBv i hi hEv).1
  have hL2 := hRL2Out i hi hEv
  have hW := s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW i hi hEv
  have hG0 := g0Val_bounds i hi hEv
  have hE2 := hSt2.eBv i hi hEv
  have hJ2 : numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl
      s2.cross.gateWMem pr2.base.pPre pr2.base.qPre pr2.base.action.val).val i) =
      numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i)) := by
    rw [hJP2Val i hi, hSt2.wMemEq, hSt2.prAct]
  have hGp1Mag : |w0| * g0Val i - 3 / 1000000 ≤ |numerical32 gp1| := by
    have h1 := abs_le.mp hGp1Close
    have hEq : s * ((if hit1 then (1 : ℚ) else -1) * w0 * g0Val i) = |w0| * g0Val i := by
      calc s * ((if hit1 then (1 : ℚ) else -1) * w0 * g0Val i)
          = (s * ((if hit1 then (1 : ℚ) else -1) * w0)) * g0Val i := by ring
        _ = |w0| * g0Val i := by rw [hW.2.2.2.2.2.1]
    have hGp1S : 0 ≤ s * numerical32 gp1 := hGp1Sgn
    dsimp only [s] at hEq hGp1S
    rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
      (rw [hS] at hEq hGp1S; simp only [one_mul, neg_mul] at hEq hGp1S)
    · rw [abs_of_nonneg (a := numerical32 gp1) hGp1S]; linarith only [h1.1, h1.2, hEq]
    · rw [abs_of_nonpos (a := numerical32 gp1) (by linarith only [hGp1S])]
      linarith only [h1.1, h1.2, hEq]
  have hGp1Lo : 1 / 1000000 ≤ |numerical32 gp1| := by nlinarith only [hGp1Mag, hWBig, hG0.1]
  have hGp1Hi : |numerical32 gp1| ≤ 1 := by
    have h1 := abs_le.mp hGp1Close
    have hR1 : |(if hit1 then (1 : ℚ) else -1)| = 1 := by cases hit1 <;> norm_num
    have hP : |(if hit1 then (1 : ℚ) else -1) * w0 * g0Val i| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, hR1, one_mul, abs_of_nonneg (by linarith only [hG0.1] : 0 ≤ g0Val i)]
      nlinarith only [hW.2.2.1, hG0.1, hG0.2.2, abs_nonneg w0]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  refine ⟨gp1, getB32 s2.mem.traces.vBv i, hGp1F, hV2F, hGp1Sgn, hGp1Close, hV2Eq, ?_⟩
  by_cases hTd2Z : numerical32 td2 = 0
  · by_cases hZ2 : (td2 == .zero) = true
    · have hEqS : s3.mem.params.bv = s2.mem.params.bv ∧
          s3.mem.traces.vBv = s2.mem.traces.vBv := by
        rw [hS2Bv, hS2VBv]
        unfold Acorn.Cslu.recLearnCosted
        rw [CostedWith.ite_val, ite_eq_left hZ2, CostedWith.op_val]; exact ⟨rfl, rfl⟩
      rw [hEqS.1, hEqS.2, hV2Eq]
      have hB2 := abs_le.mp hBv2Close
      refine ⟨le_rfl, by linarith only [hSt2.bvSign i hi hEv], ?_, ?_⟩ <;> intro _ <;>
        (dsimp only [s]; rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
          (rw [hS]; simp only [one_mul, neg_mul]; linarith only [hB2.1, hB2.2]))
    · have hBvEqN : numerical32 (getB32 s3.mem.params.bv i) =
          numerical32 (getB32 s2.mem.params.bv i) := by
        rw [hS2Bv]
        exact le_antisymm (hL2.2.2.2.2.1 (by rw [hTd2Z, zero_mul]))
          (hL2.2.2.2.1 (by rw [hTd2Z, zero_mul]))
      have hV3Le := cslu_rs_step2_v3_negzero hSt2 hTd2F hTd2Z hZ2 hS2VBv hi hV2F hV2Eq hGp1Hi
      rw [hBvEqN]
      have hB2 := abs_le.mp hBv2Close
      refine ⟨hV3Le, by linarith only [hSt2.bvSign i hi hEv], ?_, ?_⟩ <;> intro _ <;>
        (dsimp only [s]; rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
          (rw [hS]; simp only [one_mul, neg_mul]; linarith only [hB2.1, hB2.2]))
  · have hPh2Big : 1 / 1000000 ≤ |numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
        Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        s2.memHead.wMem s2.head.wNl s2.cross.gateWMem pr2.base.pPre pr2.base.qPre
        pr2.base.action.val).val i) * numerical32 (getB32 s2.mem.traces.eBv i)| := by
      rw [hJ2, abs_mul, abs_of_nonneg hE2.2.1]
      have hW1Ge : |w0| - 1 / 100000 ≤ |numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val *
        16 + i))| := by
        have hTri := abs_add_le
          (w0 + numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i)))
          (-numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i)))
        rw [add_neg_cancel_right, abs_neg] at hTri; linarith only [hTri, hW.2.2.2.2.1]
      have hE2Lo : (3 / 2) * g0Val i - 5 / 100000 ≤ numerical32 (getB32 s2.mem.traces.eBv i) := by
        have h1 := (abs_le.mp hE2.2.2).1; nlinarith only [h1, hG0.1, hG0.2.2]
      nlinarith only [hW1Ge, hE2Lo, hWBig, hG0.1]
    obtain ⟨hGp2F, hGp2E, hV3Eq, hBv3Step⟩ := hL2.2.2.2.2.2 hTd2Z hPh2Big
    set gp2 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen td2).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
        Acorn.Cslu.defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
          pr2.base.pPre pr2.base.qPre pr2.base.action.val).val i)).mul
        (Conversion.widen (getB32 s2.mem.traces.eBv i))))))))
    clear_value gp2
    rw [hJ2] at hGp2E
    have hW1Le : |numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i))| ≤
        |w0| + 1 / 100000 := by
      have hTri := abs_add_le
        (w0 + numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i))) (-w0)
      rw [add_comm w0 _, add_neg_cancel_right, abs_neg] at hTri
      have hWsum := hW.2.2.2.2.1; rw [add_comm] at hWsum; linarith only [hTri, hWsum]
    have hE2Hi : numerical32 (getB32 s2.mem.traces.eBv i) ≤ 2 * g0Val i + 5 / 100000 := by
      have h1 := (abs_le.mp hE2.2.2).2; nlinarith only [h1, hG0.1]
    have hGp2LeGp1 : |numerical32 gp2| ≤ |numerical32 gp1| := by
      have hTdLe : |numerical32 td2| ≤ 65 / 1000 := by
        cases hH : hit1
        · exact (hTd2Bnd.2 hH).trans (by norm_num)
        · have h1 := hTd2Bnd.1 hH; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2]
      have h1 := abs_le.mp hGp2E
      have hP : |numerical32 td2 *
          numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i)) *
          numerical32 (getB32 s2.mem.traces.eBv i)| ≤
          (65 / 1000) * (|w0| + 1 / 100000) * (2 * g0Val i + 5 / 100000) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hE2.2.1]
        exact mul_le_mul (mul_le_mul hTdLe hW1Le (abs_nonneg _) (by norm_num)) hE2Hi hE2.2.1
          (by positivity)
      have hP' := abs_le.mp hP
      have hG2B : |numerical32 gp2| ≤ (65 / 1000) * (|w0| + 1 / 100000) * (2 * g0Val i +
        5 / 100000) +
          1 / 1000000 := by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
      nlinarith only [hG2B, hGp1Mag, hWBig, hG0.1, hW.2.2.1, hG0.2.2]
    have hV3Le : numerical32 (getB32 s3.mem.traces.vBv i) ≤ |numerical32 gp1| := by
      rw [hS2VBv, hV3Eq]
      have hP := slotScaleUpdate32_props (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s2.mem.traces.vBv i) (abs32 gp2)
      rw [(admitNonneg32_props _).2.2.2 hP.1 hP.2.1]
      have hU := slotScaleUpdate32_universal (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s2.mem.traces.vBv i) (abs32 gp2)
        (by change defaultLambdaV.Finite; decide)
        (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
        (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
        (by change defaultEpsSlot.Finite; decide)
        (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
        (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
        hV2F (by rw [hV2Eq]; exact abs_nonneg _) (by rw [hV2Eq]; exact hGp1Hi.trans (by norm_num))
        (abs32_finite_and_val gp2 hGp2F).1
        (by rw [(abs32_finite_and_val gp2 hGp2F).2]; exact abs_nonneg _)
        (by
          rw [(abs32_finite_and_val gp2 hGp2F).2]
          exact (hGp2LeGp1.trans hGp1Hi).trans (by norm_num))
      rw [hV2Eq, (abs32_finite_and_val gp2 hGp2F).2, max_eq_left hGp2LeGp1] at hU
      exact hU.2.1
    have hV3Ge : (97 / 100) * |numerical32 gp1| ≤ numerical32 (getB32 s3.mem.traces.vBv i) := by
      rw [hS2VBv, hV3Eq]
      have hP := slotScaleUpdate32_props (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s2.mem.traces.vBv i) (abs32 gp2)
      rw [(admitNonneg32_props _).2.2.2 hP.1 hP.2.1, ← hV2Eq]
      exact slotScaleUpdate32_ge_decay binaryProbeWireInterface (getB32 s2.mem.traces.vBv i)
        (abs32 gp2) hV2F (by rw [hV2Eq]; exact hGp1Lo)
        (by rw [hV2Eq]; exact hGp1Hi.trans (by norm_num))
        (abs32_finite_and_val gp2 hGp2F).1
        (by rw [(abs32_finite_and_val gp2 hGp2F).2]; exact abs_nonneg _)
        (by
          rw [(abs32_finite_and_val gp2 hGp2F).2]
          exact (hGp2LeGp1.trans hGp1Hi).trans (by norm_num))
    have hV3P : (getB32 s3.mem.traces.vBv i).Finite ∧
        0 ≤ numerical32 (getB32 s3.mem.traces.vBv i) ∧
        numerical32 (getB32 s3.mem.traces.vBv i) ≤ 1024 := by
      rw [hS2VBv]; exact ⟨hL2.1, hL2.2.1, hL2.2.2.1⟩
    have hGp2B1 : |numerical32 gp2| ≤ 1 := hGp2LeGp1.trans hGp1Hi
    have hBv3Diff : |numerical32 (getB32 s3.mem.params.bv i) -
        numerical32 (getB32 s2.mem.params.bv i)| ≤
        |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) gp2 (getB32 s3.mem.traces.vBv i))| + 1 / 100000 := by
      rw [hS2Bv, hS2VBv]; exact hBv3Step
    have hB2 := abs_le.mp hBv2Close
    refine ⟨hV3Le, ?_, ?_, ?_⟩
    · have hStepLe : |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) gp2 (getB32 s3.mem.traces.vBv i))| ≤
          (501 / 10000) * (15 / 100) + 2 / 100000 := by
        refine (slotNormStep32_cancel_and_small binaryProbeWireInterface).2 gp2
          (getB32 s3.mem.traces.vBv i) (15 / 100) hGp2F hGp2B1 hV3P.1 hV3P.2.1 hV3P.2.2
          (by norm_num) (by norm_num) ?_
        have hTdLe : |numerical32 td2| ≤ 65 / 1000 := by
          cases hH : hit1
          · exact (hTd2Bnd.2 hH).trans (by norm_num)
          · have h1 := hTd2Bnd.1 hH; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2]
        have h1 := abs_le.mp hGp2E
        have hP : |numerical32 td2 *
            numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i)) *
            numerical32 (getB32 s2.mem.traces.eBv i)| ≤
            (65 / 1000) * (|w0| + 1 / 100000) * (2 * g0Val i + 5 / 100000) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hE2.2.1]
          exact mul_le_mul (mul_le_mul hTdLe hW1Le (abs_nonneg _) (by norm_num)) hE2Hi hE2.2.1
            (by positivity)
        have hP' := abs_le.mp hP
        have hGp2B : |numerical32 gp2| ≤
            (65 / 1000) * (|w0| + 1 / 100000) * (2 * g0Val i + 5 / 100000) + 1 / 1000000 := by
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
        have hRhs : (65 / 1000) * (|w0| + 1 / 100000) * (2 * g0Val i + 5 / 100000) + 1 / 1000000 ≤
            (15 / 100) * ((97 / 100) * (|w0| * g0Val i - 3 / 1000000) + 9 / 100000) := by
          nlinarith only [hWBig, hG0.1, hW.2.2.1, hG0.2.2]
        have hGp2Le : |numerical32 gp2| ≤
            (15 / 100) * (numerical32 (getB32 s3.mem.traces.vBv i) + 9 / 100000) :=
          hGp2B.trans (hRhs.trans (by nlinarith only [hGp1Mag, hV3Ge]))
        exact hGp2Le
      have hD := abs_le.mp hBv3Diff
      dsimp only [s]
      rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
        (have hSign2 := hSt2.bvSign i hi hEv; rw [hS] at hSign2 ⊢; simp only [one_mul,
          neg_mul] at hSign2 ⊢; linarith only [hSign2, hD.1, hD.2, hStepLe])
    · intro hH
      have hTdPos : 54 / 1000 ≤ numerical32 td2 := (hTd2Bnd.1 hH).1
      have hW1Neg : s * numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i)) ≤ 0 :=
        by
        have h1 := hW.2.2.2.2.2.2.2.2.2
        dsimp only [s, w0] at h1 hWBig ⊢
        simp only [hH, ↓reduceIte] at h1 ⊢; linarith only [h1, hWBig]
      have hMono : s * numerical32 (getB32 s3.mem.params.bv i) ≤
          s * numerical32 (getB32 s2.mem.params.bv i) := by
        rw [hS2Bv]
        dsimp only [s] at hW1Neg ⊢
        rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
          (rw [hS] at hW1Neg ⊢; simp only [one_mul, neg_mul] at hW1Neg ⊢)
        · exact hL2.2.2.2.2.1 (by rw [hJ2]; nlinarith only [hTdPos, hW1Neg])
        · have hM := hL2.2.2.2.1 (by rw [hJ2]; nlinarith only [hTdPos, hW1Neg])
          linarith only [hM]
      dsimp only [s] at hMono ⊢
      rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
        (rw [hS] at hMono ⊢; simp only [one_mul, neg_mul] at hMono ⊢
         linarith only [hMono, hB2.1, hB2.2])
    · intro hH
      have hTdSm := hTd2Bnd.2 hH
      have hStepLe : |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) gp2 (getB32 s3.mem.traces.vBv i))| ≤
          (501 / 10000) * (2 / 100) + 2 / 100000 := by
        refine (slotNormStep32_cancel_and_small binaryProbeWireInterface).2 gp2
          (getB32 s3.mem.traces.vBv i) (2 / 100) hGp2F hGp2B1 hV3P.1 hV3P.2.1 hV3P.2.2
          (by norm_num) (by norm_num) ?_
        have h1 := abs_le.mp hGp2E
        have hP : |numerical32 td2 *
            numerical32 (getB32 s0.memHead.wMem ((otherFin2 a0).val * 16 + i)) *
            numerical32 (getB32 s2.mem.traces.eBv i)| ≤
            (52 / 10000) * (|w0| + 1 / 100000) * (2 * g0Val i + 5 / 100000) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hE2.2.1]
          exact mul_le_mul (mul_le_mul hTdSm hW1Le (abs_nonneg _) (by norm_num)) hE2Hi hE2.2.1
            (by positivity)
        have hP' := abs_le.mp hP
        have hGp2B : |numerical32 gp2| ≤
            (52 / 10000) * (|w0| + 1 / 100000) * (2 * g0Val i + 5 / 100000) + 1 / 1000000 := by
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
        have hRhs : (52 / 10000) * (|w0| + 1 / 100000) * (2 * g0Val i + 5 / 100000) + 1 / 1000000 ≤
            (2 / 100) * ((97 / 100) * (|w0| * g0Val i - 3 / 1000000) + 9 / 100000) := by
          nlinarith only [hWBig, hG0.1, hW.2.2.1, hG0.2.2]
        have hGp2Le : |numerical32 gp2| ≤
            (2 / 100) * (numerical32 (getB32 s3.mem.traces.vBv i) + 9 / 100000) :=
          hGp2B.trans (hRhs.trans (by nlinarith only [hGp1Mag, hV3Ge]))
        exact hGp2Le
      have hD := abs_le.mp hBv3Diff
      dsimp only [s]
      rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
        (rw [hS]; simp only [one_mul, neg_mul]; linarith only [hB2.1, hB2.2, hD.1, hD.2, hStepLe])

end AcornVerif.V2.CsluRegimeShift
