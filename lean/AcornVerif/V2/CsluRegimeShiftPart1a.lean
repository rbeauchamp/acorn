module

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

theorem cslu_rs_step_0_to_1 (seed : UInt64) :
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
    let a0 : Fin 2 := r1.1
    let s1 := r1.2
    CsluZeroObsInv binaryProbeWireInterface s1 ∧
    s1.actRng = Rng.advance 2 (csluSeedToRng seed) ∧
    s1.stepCount = 1 ∧
    s1.sigmaR = s0.sigmaR ∧
    s1.head = s0.head ∧
    s1.memHead = s0.memHead ∧
    s1.mem.params = s0.mem.params ∧
    s1.mem.traces.vBg = s0.mem.traces.vBg ∧
    s1.mem.traces.vBv = s0.mem.traces.vBv ∧
    (∀ i, i < 16 → IsZero32 (getB32 s1.mem.dyn.hCur i)) ∧
    (∀ i, i < 16 → IsZero32 (getB32 s1.mem.traces.eBg i)) ∧
    s1.mem.traces.eBg.size = 16 ∧
    s1.mem.traces.eBv.size = 16 ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 s1.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s1.mem.traces.eBv i) ∧
      |numerical32 (getB32 s1.mem.traces.eBv i) - g0Val i| ≤ 2 / 100000) ∧
    (∃ pr1, s1.prev = some pr1 ∧ pr1.base.action = a0 ∧
      IsZero32 pr1.base.qVal ∧ pr1.prevH = s1.mem.dyn.hCur) := by
  dsimp only
  let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hEx0 := csluInit_mem_extra binaryProbeWireInterface seed
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hInv0 : CsluZeroObsInv binaryProbeWireInterface s0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hS0Step := csluStep_zeroObs_inv binaryProbeWireInterface s0 pAll0 hInv0
    (by rw [hF0.2.1]; decide) (binaryProbePercept_empty_obs pAll0).1
    (binaryProbePercept_empty_obs pAll0).2
    (fun a => ⟨by rw [hF0.2.2.2.2.2.2.2.1]; exact zero32_finite,
      by rw [hF0.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩)
    (fun i _ => ⟨by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.1]; exact zero32_finite,
      by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩)
  have hS0Mem := csluStep_zeroObs_mem_eq binaryProbeWireInterface s0 pAll0 hInv0
    (by rw [hF0.2.1]; decide) (binaryProbePercept_empty_obs pAll0).1
    (binaryProbePercept_empty_obs pAll0).2
  set r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
  have hR1Eq : r1 = Acorn.Cslu.csluStep binaryProbeWireInterface s0 pAll0 :=
    csluWireFactory_step_eq binaryProbeWireInterface s0 pAll0
  set a0 : Fin 2 := r1.1
  set s1 := r1.2
  rw [← hR1Eq] at hS0Step hS0Mem
  have hInv1 : CsluZeroObsInv binaryProbeWireInterface s1 := hS0Step.2.1
  have hRng1 : s1.actRng = Rng.advance 2 (csluSeedToRng seed) := by
    rw [hS0Step.2.2.1, csluInit_actRng]; rfl
  have hCnt1 : s1.stepCount = 1 := by rw [hS0Step.2.2.2.1, hF0.2.1]
  have hNoL0 := hS0Step.2.2.2.2.2.2.1 hF0.2.2.2.2.1
  have hNoM0 := hS0Mem.2.1 hF0.2.2.2.2.1
  have hRec0 := recForward_zeroObs s0.cfg s0.mem _ (by rw [hF0.1]; rfl) hS0Mem.1
    hInv0.bv_odd_zero hInv0.hCur_odd_zero
  have hFwd0 : ∀ i, i < 16 →
      getB32 (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s0.cfg s0.mem
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s0.cfg)
          s0.cfg.baseCfg pAll0.obs).val).val.1 i =
        Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      IsZero32 (getB32 (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s0.cfg s0.mem
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s0.cfg)
          s0.cfg.baseCfg pAll0.obs).val).val.2.1 i) ∧
      IsZero32 (getB32 (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s0.cfg s0.mem
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s0.cfg)
          s0.cfg.baseCfg pAll0.obs).val).val.2.2 i) := by
    intro i hi
    obtain ⟨hg, hv, hh⟩ := hRec0.1 i hi
    rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi,
      admit32_of_finite _ (initBgForUnit_finite_bounds i hi).1] at hg hh
    rw [hF0.2.2.2.2.2.2.2.2.2.2.2.1 i] at hv hh
    rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i] at hh
    have hV0 : Acorn.Cslu.unitAct32 .value (admit32 .zero) = .zero := by decide
    have hH0 : IsZero32 (Acorn.Cslu.csluStep32 .zero
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) .zero) := by
      have hP := (csluStep32_props .zero
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) .zero)
      have hG := unitAct32_props (Acorn.Cslu.initBgForUnit i)
      have hE := hP.2.1 zero32_finite hG.1 zero32_finite
        (by rw [zero32_val]; norm_num) (by rw [zero32_val]; norm_num) hG.2.1 hG.2.2.1
        (by rw [zero32_val]; norm_num) (by rw [zero32_val]; norm_num)
      refine ⟨hP.1, ?_⟩
      unfold Acorn.Cslu.csluStep32; dsimp only
      rw [admit32_of_finite .zero zero32_finite, admit32_of_finite _ hG.1]
      have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
      rw [hW0]
      have hOm := (binary64_sub_finite_error PortableTrig.one64
        (Conversion.widen (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)))
        one64_finite (Conversion.widen_finite _ hG.1) (by
          rw [one64_val, numerical_widen_exact _ hG.1, abs_le]
          constructor <;> linarith [hG.2.1, hG.2.2.1])).1
      have hM1 := mul64_zero_right hOm isZero64_zero
      have hM2 := mul64_zero_right (Conversion.widen_finite _ hG.1) isZero64_zero
      have hAdd := add64_zero_right hM1.1 hM2 (by rw [hM1.2, abs_zero]; norm_num)
      exact (narrow_of_isZero64 ⟨hAdd.1, hAdd.2.trans hM1.2⟩).2
    rw [hV0] at hv hh
    exact ⟨hg, hv.symm ▸ isZero32_zero, hh.symm ▸ hH0⟩
  have hHCur1Z : ∀ i, i < 16 → IsZero32 (getB32 s1.mem.dyn.hCur i) := fun i hi => by
    rw [hS0Step.2.2.2.2.1]; exact (hFwd0 i hi).2.2
  have hEBg1Z : ∀ i, i < 16 → IsZero32 (getB32 s1.mem.traces.eBg i) :=
    hNoL0.2.2.2.2.2 (fun i hi => ⟨(hFwd0 i hi).2.1,
      by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact isZero32_zero,
      by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact isZero32_zero⟩)
  have hEBgSz0 : s0.mem.traces.eBg.size = 16 :=
    (csluInit_rec_eSizes binaryProbeWireInterface seed).1
  have hEBvSz0 : s0.mem.traces.eBv.size = 16 :=
    (csluInit_rec_eSizes binaryProbeWireInterface seed).2
  have hEBgSz1 : s1.mem.traces.eBg.size = 16 := by
    rw [hNoM0.2.2.2.2.1, hF0.1]; exact (recAdvance_eSizes _ _ _ _ _).1.trans hEBgSz0
  have hEBvSz1 : s1.mem.traces.eBv.size = 16 := by
    rw [hNoM0.2.2.2.2.2, hF0.1]; exact (recAdvance_eSizes _ _ _ _ _).2.trans hEBvSz0
  have hEBv1 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s1.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s1.mem.traces.eBv i) ∧
      |numerical32 (getB32 s1.mem.traces.eBv i) - g0Val i| ≤ 2 / 100000 := by
    intro i hi hEv
    have hObs0' := hS0Mem.1
    have hFwd0' := hFwd0 i hi
    have hNoM0Bv := hNoM0.2.2.2.2.2
    obtain ⟨obs0, hObs0Def⟩ : ∃ x,
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s0.cfg)
          s0.cfg.baseCfg pAll0.obs).val = x := ⟨_, rfl⟩
    obtain ⟨fwd0, hFwd0Def⟩ : ∃ x,
        (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s0.cfg s0.mem obs0).val = x :=
      ⟨_, rfl⟩
    rw [hObs0Def] at hObs0' hFwd0' hNoM0Bv
    rw [hFwd0Def] at hFwd0' hNoM0Bv
    have hT := recAdvance_zeroObs_trace_step binaryProbeWireInterface s0.mem
      obs0 fwd0.1 fwd0.2.1 fwd0.2.2
      hObs0' hEBgSz0 hEBvSz0 i hi
      (by rw [hFwd0'.1]; exact (unitAct32_props _).1)
      (by rw [hFwd0'.1]; exact (unitAct32_props _).2.1)
      (by rw [hFwd0'.1]; exact (unitAct32_props _).2.2.1)
      hFwd0'.2.1.1 (by rw [hFwd0'.2.1.2, abs_zero]; norm_num)
      (by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact zero32_finite)
      (by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num)
      (by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact zero32_finite)
      (by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num)
      (by rw [hEx0.1]; exact zero32_finite)
      (by rw [hEx0.1, zero32_val])
      (by rw [hEx0.1, zero32_val]; norm_num)
    rw [hNoM0Bv, hF0.1]
    have hZ1 := hEx0.1 i; have hZ2 := hFwd0'.2.1.2; have hG := hFwd0'.1
    have hE := hT.2.2.2.2.2.2
    rw [hZ1, zero32_val, mul_zero, zero_add, hZ2, mul_zero, sub_zero, mul_one, hG] at hE
    exact ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.1, hE⟩
  obtain ⟨pr1, hPr1Eq, hPr1Act, hPr1Q, hPr1H⟩ := hS0Step.2.2.2.2.2.1
  have hPr1A : pr1.base.action = a0 := hPr1Act.trans hS0Step.1.symm
  have hPr1Q0 : IsZero32 pr1.base.qVal := by
    have hObs0' := hS0Mem.1
    have hRec0' := hRec0
    have hFwd0' := hFwd0
    obtain ⟨obs0, hObs0Def⟩ : ∃ x,
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s0.cfg)
          s0.cfg.baseCfg pAll0.obs).val = x := ⟨_, rfl⟩
    obtain ⟨fwd0, hFwd0Def⟩ : ∃ x,
        (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s0.cfg s0.mem obs0).val = x :=
      ⟨_, rfl⟩
    obtain ⟨fwdB0, hFwdB0Def⟩ : ∃ x,
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s0 obs0 fwd0.2.2).val = x :=
      ⟨_, rfl⟩
    obtain ⟨qVals0, hQVals0Def⟩ : ∃ x,
        (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s0 obs0 fwdB0.1
          fwd0.2.2).val = x := ⟨_, rfl⟩
    obtain ⟨act0, hAct0Def⟩ : ∃ x,
        (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s0.cfg.baseCfg
          qVals0 pAll0.available s0.actRng).val.1 = x := ⟨_, rfl⟩
    rw [hObs0Def] at hObs0' hRec0' hFwd0' hPr1Q
    rw [hFwd0Def] at hRec0' hFwd0' hPr1Q
    rw [hFwdB0Def] at hPr1Q
    rw [hQVals0Def] at hPr1Q
    rw [hAct0Def] at hPr1Q
    have hObs0Z : ∀ j, IsZero32 (getB32 obs0 j) := fun j => (hObs0' j) ▸ isZero32_zero
    have hE := evalQValuesCslu_zeroObs2_approx s0 obs0 fwdB0.1 fwd0.2.2 hInv0 hObs0Z
      (hFwdB0Def ▸ (forwardBankCslu_zeroObs s0 obs0 fwd0.2.2 hInv0 hObs0' hRec0'.2.1
        hRec0'.2.2).1)
      (fun b => ⟨by rw [hF0.2.2.2.2.2.2.2.1]; exact zero32_finite,
        by rw [hF0.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩)
      (fun idx => (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).2.trans (by norm_num))
      (fun i hi => ⟨(hFwd0' i hi).2.2.1, by rw [(hFwd0' i hi).2.2.2, abs_zero]; norm_num⟩)
      (fun i hi _ => (hFwd0' i hi).2.2) act0
    rw [hQVals0Def] at hE
    rw [hPr1Q]
    have hQ0 : numerical32 (getB32 qVals0 act0.val) = 0 := by
      have hEv := evalQValuesCslu_zeroObs s0 obs0 fwdB0.1 fwd0.2.2 hInv0 hObs0Z
        (hFwdB0Def ▸ (forwardBankCslu_zeroObs s0 obs0 fwd0.2.2 hInv0 hObs0' hRec0'.2.1
          hRec0'.2.2).1)
        (fun b => ⟨by rw [hF0.2.2.2.2.2.2.2.1]; exact zero32_finite,
          by rw [hF0.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩) act0
      rw [hQVals0Def] at hEv
      rw [hEv.1]
      have hCfgM : s0.cfg.memUnits = 16 := by rw [hF0.1]; rfl
      rw [hCfgM]
      set q2 := (Acorn.Cslu.dotWideCosted s0.head.wNl fwdB0.1 s0.cfg.baseCfg.bankSize
        (act0.val * s0.cfg.baseCfg.bankSize)
        (Acorn.Cslu.dotWideCosted s0.head.wLin obs0 s0.cfg.baseCfg.obsDim
          (act0.val * s0.cfg.baseCfg.obsDim)
          (Conversion.widen (admit32 (getB32 s0.head.wBias act0.val)))).val).val
      have hZero64 : IsZero64 (Acorn.Cslu.dotWideCosted s0.memHead.wMem fwd0.2.2 16
          (act0.val * 16) q2).val := by
        have hLoop0 : ∀ rem start (acc : Binary64), start + rem = 16 → IsZero64 acc →
            IsZero64 (foldNatRecCosted rem start acc fun acc k =>
              let wv := getB32 s0.memHead.wMem (act0.val * 16 + k)
              let xv := getB32 fwd0.2.2 k
              CostedWith.op .readoutDot (if wv == .zero || xv == .zero then acc
                else acc.add ((Conversion.widen wv).mul (Conversion.widen xv)))).val := by
          intro rem; induction rem with
          | zero => intro _ _ _ hZ; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hZ
          | succ rem ih =>
            intro start acc hSum hZ; unfold foldNatRecCosted
            rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
            split
            · exact ih (start + 1) acc (by omega) hZ
            · have hM := mul64_zero_right
                (Conversion.widen_finite (getB32 s0.memHead.wMem (act0.val * 16 + start))
                  (hInv0.wMem_finite (act0.val * 16 + start)))
                (widen_of_isZero32 (hFwd0' start (by omega)).2.2)
              have hA := add64_zero_right hZ.1 hM (by rw [hZ.2, abs_zero]; norm_num)
              exact ih (start + 1) _ (by omega) ⟨hA.1, hA.2.trans hZ.2⟩
        unfold Acorn.Cslu.dotWideCosted foldNatCosted
        have hW0 : IsZero64 q2 :=
          ⟨hEv.2.1, hEv.2.2.trans (by rw [hF0.2.2.2.2.2.2.2.1, zero32_val])⟩
        exact hLoop0 16 0 q2 rfl hW0
      exact (narrow_of_isZero64 hZero64).2
    exact ⟨hE.1, hQ0⟩
  exact ⟨hInv1, hRng1, hCnt1, hNoL0.1, hNoL0.2.1, hNoL0.2.2.1, hNoL0.2.2.2.1,
    hNoL0.2.2.2.2.1, hNoM0.2.2.2.1, hHCur1Z, hEBg1Z, hEBgSz1, hEBvSz1, hEBv1,
    pr1, hPr1Eq, hPr1A, hPr1Q0, hPr1H.trans hS0Step.2.2.2.2.1.symm⟩

end AcornVerif.V2.CsluRegimeShift
