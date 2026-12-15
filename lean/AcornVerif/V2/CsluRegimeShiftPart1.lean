module

public import AcornVerif.V2.CsluZeroObsPart3a
public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluRegimeShiftPart1a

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

private theorem rs_td_zero_q (hit1 : Bool) (qAct qPrev : Binary32)
    (hq : IsZero32 qAct) (hp : IsZero32 qPrev) :
    (admit32 ((if hit1 then Binary32.one else Binary32.one.negate).add
      ((defaultGamma.mul qAct).sub qPrev))).project ⟨0x43800000⟩ =
      if hit1 then Binary32.one else Binary32.one.negate := by
  rcases isZero32_cases hq with rfl | rfl <;>
    rcases isZero32_cases hp with rfl | rfl <;>
    cases hit1 <;> decide

private theorem rs_rew1_cases (hit1 : Bool) :
    (if hit1 then Binary32.one else Binary32.one.negate) = Binary32.one ∨
    (if hit1 then Binary32.one else Binary32.one.negate) = Binary32.one.negate := by
  cases hit1 <;> simp

private theorem rs_rew1_val (hit1 : Bool) :
    numerical32 (if hit1 then Binary32.one else Binary32.one.negate) =
      if hit1 then (1 : ℚ) else -1 := by
  cases hit1 <;> [exact negOne32_val; exact one32_val]

private theorem rs_sign_abs (hit1 : Bool) : |(if hit1 then (1 : ℚ) else -1)| = 1 := by
  cases hit1 <;> norm_num

private theorem rs_sign_ne_zero (hit1 : Bool) (td : ℚ)
    (h : |td - (if hit1 then (1 : ℚ) else -1)| ≤ 1 / 100000) : td ≠ 0 := by
  have h1 := abs_le.mp h
  cases hit1 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h1; intro h0; linarith)

private theorem rs_wBias_close (hit1 : Bool) (w effA : ℚ)
    (hE0 : 1 / 16 - 1 / 100000 ≤ effA ∧ effA ≤ 1 / 16 + 1 / 100000)
    (hW : |w - effA * (if hit1 then (1 : ℚ) else -1)| ≤ 1 / 100000) :
    |w - (if hit1 then (1 / 16 : ℚ) else -(1 / 16))| ≤ 2 / 100000 := by
  have h1 := abs_le.mp hW
  cases hit1 <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
     rw [abs_le]; constructor <;> linarith only [hE0.1, hE0.2, h1.1, h1.2])

private theorem rs_td_sgn_nonneg (hit1 : Bool) (s td w : ℚ)
    (hTd : |td - (if hit1 then (1 : ℚ) else -1)| ≤ 1 / 100000)
    (hW : s * ((if hit1 then (1 : ℚ) else -1) * w) = |w|) :
    s * (td * w) ≥ 0 := by
  have h1 := abs_le.mp hTd
  cases hit1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 hW
  · have hEq : s * (td * w) = (-td) * |w| := by rw [← hW]; ring
    rw [hEq]; exact mul_nonneg (by linarith) (abs_nonneg _)
  · have hEq : s * (td * w) = td * |w| := by rw [← hW]; ring
    rw [hEq]; exact mul_nonneg (by linarith) (abs_nonneg _)

theorem cslu_rs_step_0_to_2 (seed : UInt64) (hit1 : Bool) :
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
    let a0 : Fin 2 := r1.1
    let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
    let p1 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
    let r2 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r1.2 p1
    r2.1 = otherFin2 a0 ∧ ∃ pr2, RsCsluState2 seed a0 hit1 r2.2 pr2 := by
  dsimp only
  let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hEx0 := csluInit_mem_extra binaryProbeWireInterface seed
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hInv0 : CsluZeroObsInv binaryProbeWireInterface s0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  set r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
  set a0 : Fin 2 := r1.1
  set s1 := r1.2
  obtain ⟨hInv1, hRng1, hCnt1, hSig1Eq, hHead1Eq, hMemHead1Eq, hParams1Eq, hVBg1Eq, hVBv1Eq,
    hHCur1Z, hEBg1Z, hEBgSz1, hEBvSz1, hEBv1, pr1, hPr1Eq, hPr1A, hPr1Q0, hPr1H⟩ :=
    cslu_rs_step_0_to_1 seed
  change pr1.base.action = a0 at hPr1A
  let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
  have hRew1 : rew1 = Binary32.one ∨ rew1 = Binary32.one.negate := rs_rew1_cases hit1
  let p1 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
  obtain ⟨r2, hR2Def⟩ :
      ∃ x, Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s1 p1 = x := ⟨_, rfl⟩
  rw [hR2Def]
  have hR2Eq : r2 = Acorn.Cslu.csluStep binaryProbeWireInterface s1 p1 :=
    hR2Def.symm.trans (csluWireFactory_step_eq binaryProbeWireInterface s1 p1)
  obtain ⟨s2, hS2Def⟩ : ∃ x, r2.2 = x := ⟨_, rfl⟩
  rw [hS2Def]
  have hS1Step := csluStep_zeroObs_inv binaryProbeWireInterface s1 p1 hInv1
    (by rw [hCnt1]; decide) (binaryProbePercept_empty_obs p1).1
    (binaryProbePercept_empty_obs p1).2
    (fun a => ⟨by rw [hHead1Eq, hF0.2.2.2.2.2.2.2.1]; exact zero32_finite,
      by rw [hHead1Eq, hF0.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩)
    (fun i _ => ⟨by rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1]; exact zero32_finite,
      by rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩)
  have hS1Mem := csluStep_zeroObs_mem_eq binaryProbeWireInterface s1 p1 hInv1
    (by rw [hCnt1]; decide) (binaryProbePercept_empty_obs p1).1
    (binaryProbePercept_empty_obs p1).2
  dsimp only at hS1Step hS1Mem
  rw [← hR2Eq, hS2Def] at hS1Step hS1Mem
  have hAct1 : r2.1 = otherFin2 a0 :=
    hS1Step.1.trans (select_singleton2_bin s1.cfg.baseCfg _ (otherFin2 a0) s1.actRng)
  have hInv2 : CsluZeroObsInv binaryProbeWireInterface s2 := hS1Step.2.1
  have hRng2 : s2.actRng = Rng.advance 4 (csluSeedToRng seed) := by
    rw [hS1Step.2.2.1, hRng1, ← Rng.advance_add]
  have hCnt2 : s2.stepCount = 2 := by rw [hS1Step.2.2.2.1, hCnt1]
  obtain ⟨obs1, hObs1Def⟩ : ∃ x,
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg)
        s1.cfg.baseCfg p1.obs).val = x := ⟨_, rfl⟩
  obtain ⟨fwd1, hFwd1Def⟩ : ∃ x,
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s1.cfg s1.mem obs1).val = x :=
    ⟨_, rfl⟩
  obtain ⟨fwdB1, hFwdB1Def⟩ : ∃ x,
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s1 obs1 fwd1.2.2).val = x :=
    ⟨_, rfl⟩
  obtain ⟨qVals1, hQVals1Def⟩ : ∃ x,
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s1 obs1 fwdB1.1 fwd1.2.2).val =
        x := ⟨_, rfl⟩
  obtain ⟨act1, hAct1Def⟩ : ∃ x,
      (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s1.cfg.baseCfg
        qVals1 p1.available s1.actRng).val.1 = x := ⟨_, rfl⟩
  rw [hObs1Def] at hS1Step hS1Mem
  rw [hFwd1Def] at hS1Step hS1Mem
  rw [hFwdB1Def] at hS1Step hS1Mem
  rw [hQVals1Def] at hS1Step hS1Mem
  rw [hAct1Def] at hS1Step hS1Mem
  have hRec1 := recForward_zeroObs s1.cfg s1.mem obs1 (by rw [hInv1.cfg_eq]; rfl) hS1Mem.1
    hInv1.bv_odd_zero hInv1.hCur_odd_zero
  rw [hFwd1Def] at hRec1
  have hFwd1 : ∀ i, i < 16 →
      getB32 fwd1.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      IsZero32 (getB32 fwd1.2.1 i) ∧ IsZero32 (getB32 fwd1.2.2 i) := by
    intro i hi
    obtain ⟨hg, hv, hh⟩ := hRec1.1 i hi
    rw [hParams1Eq] at hg hv hh
    rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi,
      admit32_of_finite _ (initBgForUnit_finite_bounds i hi).1] at hg hh
    rw [hF0.2.2.2.2.2.2.2.2.2.2.2.1 i] at hv hh
    have hV0 : Acorn.Cslu.unitAct32 .value (admit32 .zero) = .zero := by decide
    rw [hV0] at hv hh
    have hH0 : IsZero32 (Acorn.Cslu.csluStep32 (getB32 s1.mem.dyn.hCur i)
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) .zero) := by
      have hG := unitAct32_props (Acorn.Cslu.initBgForUnit i)
      unfold Acorn.Cslu.csluStep32; dsimp only
      rw [admit32_of_finite _ (hHCur1Z i hi).1, admit32_of_finite _ hG.1,
        admit32_of_finite .zero zero32_finite]
      have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
      rw [hW0]
      have hOm := (binary64_sub_finite_error PortableTrig.one64
        (Conversion.widen (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)))
        one64_finite (Conversion.widen_finite _ hG.1) (by
          rw [one64_val, numerical_widen_exact _ hG.1, abs_le]
          constructor <;> linarith [hG.2.1, hG.2.2.1])).1
      have hM1 := mul64_zero_right hOm (widen_of_isZero32 (hHCur1Z i hi))
      have hM2 := mul64_zero_right (Conversion.widen_finite _ hG.1) isZero64_zero
      have hAdd := add64_zero_right hM1.1 hM2 (by rw [hM1.2, abs_zero]; norm_num)
      exact narrow_of_isZero64 ⟨hAdd.1, hAdd.2.trans hM1.2⟩
    exact ⟨hg, hv.symm ▸ isZero32_zero, hh.symm ▸ hH0⟩
  have hQ1Z : ∀ a : Fin 2, IsZero32 (getB32 qVals1 a.val) := by
    intro a
    have hEv := evalQValuesCslu_zeroObs s1 obs1 fwdB1.1 fwd1.2.2 hInv1
      (fun j => by rw [hS1Mem.1 j]; exact isZero32_zero)
      (hFwdB1Def ▸ (forwardBankCslu_zeroObs s1 obs1 fwd1.2.2 hInv1 hS1Mem.1 hRec1.2.1
        hRec1.2.2).1)
      (fun b => ⟨by rw [hHead1Eq, hF0.2.2.2.2.2.2.2.1]; exact zero32_finite,
        by rw [hHead1Eq, hF0.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩) a
    rw [hQVals1Def] at hEv
    rw [hEv.1, show s1.cfg.memUnits = 16 by rw [hInv1.cfg_eq]; rfl]
    set q2 := (Acorn.Cslu.dotWideCosted s1.head.wNl fwdB1.1 s1.cfg.baseCfg.bankSize
      (a.val * s1.cfg.baseCfg.bankSize)
      (Acorn.Cslu.dotWideCosted s1.head.wLin obs1 s1.cfg.baseCfg.obsDim
        (a.val * s1.cfg.baseCfg.obsDim)
        (Conversion.widen (admit32 (getB32 s1.head.wBias a.val)))).val).val
    have hLoop0 : ∀ rem start (acc : Binary64), start + rem = 16 → IsZero64 acc →
        IsZero64 (foldNatRecCosted rem start acc fun acc k =>
          let wv := getB32 s1.memHead.wMem (a.val * 16 + k)
          let xv := getB32 fwd1.2.2 k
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
            (Conversion.widen_finite (getB32 s1.memHead.wMem (a.val * 16 + start))
              (hInv1.wMem_finite (a.val * 16 + start)))
            (widen_of_isZero32 (hFwd1 start (by omega)).2.2)
          have hA := add64_zero_right hZ.1 hM (by rw [hZ.2, abs_zero]; norm_num)
          exact ih (start + 1) _ (by omega) ⟨hA.1, hA.2.trans hZ.2⟩
    unfold Acorn.Cslu.dotWideCosted foldNatCosted
    exact narrow_of_isZero64 (hLoop0 16 0 q2 rfl
      ⟨hEv.2.1, by rw [hEv.2.2, hHead1Eq, hF0.2.2.2.2.2.2.2.1, zero32_val]⟩)
  have hS1Learn := hS1Step.2.2.2.2.2.2.2 pr1 hPr1Eq
  have hSig1 : s1.sigmaR = .zero := hSig1Eq.trans hF0.2.2.2.1
  have hB1Eq : r2a2BiasScalarStep s1.sigmaR (getB32 s1.head.wBias pr1.base.action.val)
      (getB32 s1.head.betaBias pr1.base.action.val) (getB32 s1.head.hBias pr1.base.action.val)
      (getB32 s1.head.vBias pr1.base.action.val) p1.reward
      (getB32 qVals1 act1.val) pr1.base.qVal =
      r2a2BiasScalarStep Binary32.one .zero r2a2BetaBiasInitConst .zero .zero rew1
        (getB32 qVals1 act1.val) pr1.base.qVal := by
    rw [hSig1, hHead1Eq, hF0.2.2.2.2.2.2.2.1, hF0.2.2.2.2.2.2.2.2.2.2.1 _ pr1.base.action.isLt,
      hF0.2.2.2.2.2.2.2.2.1, hF0.2.2.2.2.2.2.2.2.2.1]
    exact r2a2BiasScalarStep_zero_eq_one _ _ _ _ rew1 _ _ hRew1
  have hBias1B := r2a2BiasScalarStep_from_one_bounds binaryProbeWireInterface
    .zero r2a2BetaBiasInitConst .zero .zero rew1
    (getB32 qVals1 act1.val) pr1.base.qVal zero32_finite
    (by rw [zero32_val, abs_zero]; norm_num)
    (by decide) (by rw [bBias_init_val]; norm_num) bBias_init_le_max (Or.inr hRew1)
    (hQ1Z act1).1 (by rw [(hQ1Z act1).2, abs_zero]; norm_num)
    hPr1Q0.1 (by rw [hPr1Q0.2, abs_zero]; norm_num)
    (dLo := 0) (dHi := 0) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hSig2 : s2.sigmaR = Binary32.one := by rw [hS1Learn.1, hB1Eq]; exact hBias1B.1
  obtain ⟨td1, hTd1Def⟩ : ∃ x,
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg) s1.cfg.baseCfg
            s1.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p1.reward)).2.add
          ((s1.cfg.baseCfg.gamma.mul (getB32 qVals1 act1.val)).sub pr1.base.qVal))).project
        Acorn.Cslu.defaultTdClip = x := ⟨_, rfl⟩
  have hTd1Val : td1 =
      (admit32 (rew1.add ((defaultGamma.mul (getB32 qVals1 act1.val)).sub
        pr1.base.qVal))).project ⟨0x43800000⟩ := by
    rw [← hTd1Def]
    have hRn1 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg)
        s1.cfg.baseCfg s1.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p1.reward) =
        (Binary32.one, rew1) := by
      rw [hInv1.cfg_eq, hSig1]; exact applyRewNorm_from_zero binaryProbeWireInterface rew1 hRew1
    have hG1 : s1.cfg.baseCfg.gamma = defaultGamma := by rw [hInv1.cfg_eq]; rfl
    rw [hRn1, hG1]; rfl
  have hS1MemL := csluStep_zeroObs_mem_cfg s1 p1 hInv1 (by rw [hCnt1]; decide)
    (binaryProbePercept_empty_obs p1).1 (binaryProbePercept_empty_obs p1).2 pr1 hPr1Eq
    s2 obs1 fwd1 td1 ((congrArg Prod.snd hR2Def).trans hS2Def)
    hObs1Def hFwd1Def
    (by rw [hFwdB1Def, hQVals1Def, hAct1Def, hTd1Def])
  have hTd1F : td1.Finite := by rw [hTd1Val]; exact hBias1B.2.1
  have hTd1Exact : td1 = rew1 := by
    rw [hTd1Val]
    exact rs_td_zero_q hit1 _ _ (hQ1Z act1) hPr1Q0
  have hTd1Num : numerical32 td1 = if hit1 then (1 : ℚ) else -1 := by
    rw [hTd1Exact]; exact rs_rew1_val hit1
  have hTd1E : |numerical32 td1 - (if hit1 then (1 : ℚ) else -1)| ≤ 1 / 100000 := by
    rw [hTd1Num, sub_self, abs_zero]; norm_num
  have hTd1B : |numerical32 td1| ≤ 2 := by
    rw [hTd1Num, rs_sign_abs hit1]; norm_num
  have hWBias2A0 : (getB32 s2.head.wBias a0.val).Finite ∧
      |numerical32 (getB32 s2.head.wBias a0.val) - (if hit1 then 1 / 16 else -(1 / 16))| ≤
        2 / 100000 := by
    rw [← hPr1A, hS1Learn.2.1, hB1Eq]
    obtain ⟨effA, _, hEff0, _, hWE⟩ := hBias1B.2.2.2.2.2.2.2.2.2.2
    have hE0 := hEff0 rfl (by rw [bBias_init_val]; norm_num)
    simp only [zero_div, add_zero, sub_zero, inv_one, one_pow, mul_one] at hE0
    rw [zero32_val, zero_add] at hWE
    refine ⟨hBias1B.2.2.2.1, ?_⟩
    rw [← hTd1Val, hTd1Num] at hWE
    exact rs_wBias_close hit1 _ effA hE0 hWE
  have hBBias2A0 : (getB32 s2.head.betaBias a0.val).Finite ∧
      numerical32 (getB32 s2.head.betaBias a0.val) = numerical32 r2a2BetaBiasInitConst := by
    rw [← hPr1A, hS1Learn.2.2.1, hB1Eq]
    exact ⟨hBias1B.2.2.2.2.1, hBias1B.2.2.2.2.2.2.2.2.1 rfl (by rw [bBias_init_val]; norm_num)⟩
  have hOth1 := hS1Learn.2.2.2.2.2.1 (otherFin2 a0) (by rw [hPr1A]; exact otherFin2_ne a0)
  have hWBias2A1 : getB32 s2.head.wBias (otherFin2 a0).val = .zero := by
    rw [hOth1.1, hHead1Eq, hF0.2.2.2.2.2.2.2.1]
  have hBBias2A1 : getB32 s2.head.betaBias (otherFin2 a0).val = r2a2BetaBiasInitConst := by
    rw [hOth1.2.1, hHead1Eq, hF0.2.2.2.2.2.2.2.2.2.2.1 _ (otherFin2 a0).isLt]
  have hHBias2A1 : getB32 s2.head.hBias (otherFin2 a0).val = .zero := by
    rw [hOth1.2.2.1, hHead1Eq, hF0.2.2.2.2.2.2.2.2.1]
  have hWMem2Eq : ∀ idx, numerical32 (getB32 s2.memHead.wMem idx) =
      numerical32 (getB32 s0.memHead.wMem idx) := fun idx => by
    have h1 := hS1Learn.2.2.2.2.2.2.1 (fun i hi => by
      rw [hPr1H]
      exact hHCur1Z i hi) idx
    rw [hMemHead1Eq] at h1; exact h1.2
  have hBMem2 : ∀ a : Fin binaryProbeWireInterface.iface.maxActions.word.toNat, ∀ i, i < 16 →
      (getB32 s2.memHead.betaMem (a.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s2.memHead.betaMem (a.val * 16 + i)) ∧
      numerical32 (getB32 s2.memHead.betaMem (a.val * 16 + i)) ≤ -469 / 100 := by
    have hUpd := updateMemHead_zeroObs_detail binaryProbeWireInterface s1.head s1.memHead pr1 td1
      hInv1.betaMem_size hInv1.wMem_size hTd1F hTd1B
      (fun i hi => by
        rw [hPr1H]
        exact ⟨(hHCur1Z i hi).1, by rw [(hHCur1Z i hi).2, abs_zero]; norm_num⟩)
      (fun i hi _ => by rw [hPr1H]; exact hHCur1Z i hi)
      (fun i hi => by
        rw [hMemHead1Eq, hEx0.2.2 _ (by have := pr1.base.action.isLt; omega)]
        exact ⟨csluBetaMemInitConst_spec.1, by linarith [csluBetaMemInitConst_spec.2.1],
          by linarith [csluBetaMemInitConst_spec.2.2]⟩)
      (fun i _ => ⟨hInv1.wMem_finite _,
        by rw [hMemHead1Eq]; exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).2.trans (by norm_num)⟩)
    intro a i hi
    rw [hS1MemL.1]
    by_cases hA : a = pr1.base.action
    · subst hA
      have h1 := hUpd.2 i hi
      have hB0 : numerical32 (getB32 s1.memHead.betaMem (pr1.base.action.val * 16 + i)) =
          numerical32 csluBetaMemInitConst := by
        rw [hMemHead1Eq, hEx0.2.2 _ (by have := pr1.base.action.isLt; omega)]
      rw [hB0] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2.1.trans (by linarith [csluBetaMemInitConst_spec.2.2])⟩
    · have hEq : getB32 (@Acorn.Cslu.updateReadoutCsluCosted 2 Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s1.head s1.memHead pr1
          td1).val.2.betaMem (a.val * 16 + i) = getB32 s1.memHead.betaMem (a.val * 16 + i) :=
        (hUpd.1 a hA i hi).2
      have hEq1 : getB32 s1.memHead.betaMem (a.val * 16 + i) = csluBetaMemInitConst := by
        rw [hMemHead1Eq, hEx0.2.2 _ (by have := a.isLt; omega)]
      have hTot := hEq.trans hEq1
      exact ⟨by rw [hTot]; exact csluBetaMemInitConst_spec.1,
        by rw [hTot]; linarith [csluBetaMemInitConst_spec.2.1],
        by rw [hTot]; linarith [csluBetaMemInitConst_spec.2.2]⟩
  have hBg2Eq : ∀ i, i < 16 → (getB32 s2.mem.params.bg i).Finite ∧
      numerical32 (getB32 s2.mem.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i) := by
    have h1 := hS1Learn.2.2.2.2.2.2.2.2 (fun i hi => ⟨hEBg1Z i hi,
      by rw [hVBg1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact isZero32_zero,
      by rw [hParams1Eq,
        hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi]; exact (initBgForUnit_finite_bounds i hi).1,
      by rw [hParams1Eq,
        hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi]; exact (initBgForUnit_finite_bounds i hi).2.1,
      by rw [hParams1Eq,
        hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi]; linarith [(initBgForUnit_finite_bounds i hi).2.2]⟩)
    intro i hi
    have hi1 := h1 i hi
    rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi] at hi1; exact hi1
  have hJP1 := computeJPrev_zeroObs_exact binaryProbeWireInterface s1.memHead.wMem s1.head.wNl
    s1.cross.gateWMem pr1.base.pPre pr1.base.qPre pr1.base.action.val
    hInv1.wMem_finite (fun idx => by
      rw [hMemHead1Eq]; exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).2.trans (by norm_num))
    hInv1.wNl_finite hInv1.gateWMem_finite (hInv1.prev_inv pr1 hPr1Eq).2.2.1
  have hRL1 := recLearn_zeroObs_step_detail binaryProbeWireInterface s1.mem _ td1
    hInv1.bv_size hInv1.bg_size hInv1.vBg_size hInv1.vBv_size hInv1.vWg_size hInv1.vWv_size
    hInv1.eWg_zero hInv1.eWv_zero hInv1.vWg_zero hInv1.vWv_zero
    (fun i hi hO => ⟨(hJP1 i hi).1, by
      rw [(hJP1 i hi).2, hMemHead1Eq]
      exact (hInv0.wMem_odd_zero _ _ hi hO).2⟩)
    (fun i hi hEv => ⟨(hJP1 i hi).1, by
      rw [(hJP1 i hi).2, hMemHead1Eq, hPr1A]
      exact (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW i hi hEv).2.2.1.trans (by norm_num)⟩)
    (fun i hi _ => ⟨(hEBg1Z i hi).1, by rw [(hEBg1Z i hi).2, abs_zero]; norm_num⟩)
    (fun i hi hEv => ⟨(hEBv1 i hi hEv).1, (hEBv1 i hi hEv).2.1, by
      have h1 := (abs_le.mp (hEBv1 i hi hEv).2.2).2
      linarith [(g0Val_bounds i hi hEv).2.2]⟩)
    (fun i _ _ => ⟨by rw [hVBv1Eq, hEx0.2.1]; exact zero32_finite,
      by rw [hVBv1Eq, hEx0.2.1, zero32_val],
      by rw [hVBv1Eq, hEx0.2.1, zero32_val]; norm_num⟩)
    (fun i _ => ⟨by rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1]; exact zero32_finite,
      by rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val, abs_zero]; norm_num⟩)
    (fun i hi => ⟨by rw [hParams1Eq,
      hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi]; exact (initBgForUnit_finite_bounds i hi).1,
      by rw [hParams1Eq,
        hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi]; linarith [(initBgForUnit_finite_bounds i hi).2.1],
      by rw [hParams1Eq,
        hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi]; linarith [(initBgForUnit_finite_bounds i hi).2.2]⟩)
    hTd1F hTd1B
  have hBv2B : ∀ i, i < 16 → (getB32 s2.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s2.mem.params.bv i)| ≤ 502 / 10000 := fun i hi => by
    have h1 := hS1Learn.2.2.2.2.2.2.2.1 i hi
    rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val, sub_zero] at h1; exact h1
  have hBv2Sign : ∀ i, i < 16 → i % 2 = 0 →
      0 ≤ s0Sign a0 hit1 s0.memHead.wMem i * numerical32 (getB32 s2.mem.params.bv i) := by
    intro i hi hEv
    have hL := hRL1 i hi hEv
    rw [hS1MemL.2.1]
    have hW := (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW i hi hEv).2.2.2.2.2.1
    have hJ : numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s1.memHead.wMem s1.head.wNl
        s1.cross.gateWMem pr1.base.pPre pr1.base.qPre pr1.base.action.val).val i) =
        numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) := by
      rw [(hJP1 i hi).2, hMemHead1Eq, hPr1A]
    have hTdSgn : s0Sign a0 hit1 s0.memHead.wMem i * (numerical32 td1 *
        numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))) ≥ 0 :=
      rs_td_sgn_nonneg hit1 _ _ _ hTd1E hW
    rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;> rw [hS] at hTdSgn ⊢
    · simp only [one_mul] at hTdSgn ⊢
      have h2 := hL.2.2.2.2.2.2.2.1 (by rw [hJ]; exact hTdSgn)
      rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val] at h2; exact h2
    · simp only [neg_mul, one_mul, neg_nonneg] at hTdSgn ⊢
      have h2 := hL.2.2.2.2.2.2.2.2.1 (by rw [hJ]; linarith)
      rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val] at h2; exact h2
  have hBig1 : ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))| →
      ∃ gp1 : Binary32, gp1.Finite ∧
        0 ≤ s0Sign a0 hit1 s0.memHead.wMem i * numerical32 gp1 ∧
        |numerical32 gp1 - (if hit1 then (1 : ℚ) else -1) *
          numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) * g0Val i| ≤ 3 / 1000000 ∧
        numerical32 (getB32 s2.mem.traces.vBv i) = |numerical32 gp1| ∧
        |numerical32 (getB32 s2.mem.params.bv i) -
          numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
            binaryProbeWireInterface) gp1 (getB32 s2.mem.traces.vBv i))| ≤ 1 / 100000 := by
    intro i hi hEv hWBig
    have hL := hRL1 i hi hEv
    have hJ : numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s1.memHead.wMem s1.head.wNl
        s1.cross.gateWMem pr1.base.pPre pr1.base.qPre pr1.base.action.val).val i) =
        numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) := by
      rw [(hJP1 i hi).2, hMemHead1Eq, hPr1A]
    have hG0 := g0Val_bounds i hi hEv
    have hE1 := hEBv1 i hi hEv
    have hTdNe0 : numerical32 td1 ≠ 0 := rs_sign_ne_zero hit1 _ hTd1E
    have hPhBig : 1 / 1000000 ≤ |numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
        Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        s1.memHead.wMem s1.head.wNl s1.cross.gateWMem pr1.base.pPre pr1.base.qPre
        pr1.base.action.val).val i) * numerical32 (getB32 s1.mem.traces.eBv i)| := by
      rw [hJ, abs_mul, abs_of_nonneg hE1.2.1]
      have h1 := (abs_le.mp hE1.2.2).1; nlinarith
    obtain ⟨hGpF, hGpE, hVBvEq, _, hBv1⟩ := hL.2.2.2.2.2.2.2.2.2 hTdNe0 hPhBig
    set gp1 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen td1).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
        Acorn.Cslu.defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) s1.memHead.wMem s1.head.wNl s1.cross.gateWMem
          pr1.base.pPre pr1.base.qPre pr1.base.action.val).val i)).mul
        (Conversion.widen (getB32 s1.mem.traces.eBv i))))))))
    have hGpClose : |numerical32 gp1 - (if hit1 then (1 : ℚ) else -1) *
        numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) * g0Val i| ≤ 3 / 1000000 := by
      rw [hJ, hTd1Num] at hGpE
      have h1 := abs_le.mp hGpE; have h3 := abs_le.mp hE1.2.2
      have hWLe := (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW i hi hEv).2.2.1
      have hD2 : |((if hit1 then (1 : ℚ) else -1) *
          numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))) *
          (numerical32 (getB32 s1.mem.traces.eBv i) - g0Val i)| ≤ 18 / 10000000 := by
        rw [abs_mul, abs_mul]
        have hR1 : |(if hit1 then (1 : ℚ) else -1)| = 1 := rs_sign_abs hit1
        rw [hR1, one_mul]
        exact (mul_le_mul hWLe hE1.2.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hSplit : ((if hit1 then (1 : ℚ) else -1) *
            numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) *
            numerical32 (getB32 s1.mem.traces.eBv i)) -
          ((if hit1 then (1 : ℚ) else -1) *
            numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) * g0Val i) =
          ((if hit1 then (1 : ℚ) else -1) *
            numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))) *
          (numerical32 (getB32 s1.mem.traces.eBv i) - g0Val i) := by ring
      have hD2' := abs_le.mp hD2; rw [← hSplit] at hD2'
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hD2'.1, hD2'.2]
    have hGpSgn : 0 ≤ s0Sign a0 hit1 s0.memHead.wMem i * numerical32 gp1 := by
      have hW := (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW i hi hEv).2.2.2.2.2.1
      have h1 := abs_le.mp hGpClose
      rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;> rw [hS] at hW ⊢
      · simp only [one_mul] at hW ⊢
        have hEqP : (if hit1 then (1 : ℚ) else -1) *
            numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) * g0Val i =
            |numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))| * g0Val i := by
          rw [← hW]
        nlinarith only [h1.1, hEqP, hWBig, hG0.1]
      · simp only [neg_mul, one_mul] at hW ⊢
        have hEqP : (if hit1 then (1 : ℚ) else -1) *
            numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) * g0Val i =
            -|numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))| * g0Val i := by
          rw [← hW]; ring
        nlinarith only [h1.2, hEqP, hWBig, hG0.1]
    have hGpB1 : |numerical32 gp1| ≤ 1 := by
      have h1 := abs_le.mp hGpClose
      have hWLe := (s0Sign_wMem0 a0 hit1 s0.memHead.wMem hInitW i hi hEv).2.2.1
      have hP : |(if hit1 then (1 : ℚ) else -1) *
          numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i)) * g0Val i| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hG0.1] : 0 ≤ g0Val i)]
        have hR1 : |(if hit1 then (1 : ℚ) else -1)| = 1 := rs_sign_abs hit1
        rw [hR1, one_mul]; nlinarith [hG0.2.2]
      have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
    have hV2Eq : numerical32 (getB32 s2.mem.traces.vBv i) = |numerical32 gp1| := by
      rw [hS1MemL.2.2.2.1, hVBvEq]
      have hP := slotScaleUpdate32_props (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s1.mem.traces.vBv i) (abs32 gp1)
      rw [(admitNonneg32_props _).2.2.2 hP.1 hP.2.1]
      have hU := slotScaleUpdate32_universal (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s1.mem.traces.vBv i) (abs32 gp1)
        (by change defaultLambdaV.Finite; decide)
        (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
        (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
        (by change defaultEpsSlot.Finite; decide)
        (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
        (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
        (by rw [hVBv1Eq, hEx0.2.1]; exact zero32_finite)
        (by rw [hVBv1Eq, hEx0.2.1, zero32_val])
        (by rw [hVBv1Eq, hEx0.2.1, zero32_val]; norm_num)
        (abs32_finite_and_val gp1 hGpF).1
        (by rw [(abs32_finite_and_val gp1 hGpF).2]; exact abs_nonneg _)
        (by rw [(abs32_finite_and_val gp1 hGpF).2]; exact hGpB1.trans (by norm_num))
      rw [hVBv1Eq, hEx0.2.1]
      rw [hVBv1Eq, hEx0.2.1, zero32_val, (abs32_finite_and_val gp1 hGpF).2] at hU
      rw [max_eq_right (abs_nonneg _)] at hU
      exact le_antisymm hU.2.1 hU.1
    have hBvClose := hBv1 ⟨by rw [hTd1Num, rs_sign_abs hit1]; norm_num
      , fun j hj _ => by rw [(hEBg1Z j hj).2, abs_zero]; norm_num
      , fun j hj hJEv => by linarith [(abs_le.mp (hEBv1 j hj hJEv).2.2).2,
        (g0Val_bounds j hj hJEv).2.2]⟩
    rw [hParams1Eq, hF0.2.2.2.2.2.2.2.2.2.2.2.1, zero32_val, zero_add] at hBvClose
    rw [hS1MemL.2.1, hS1MemL.2.2.2.1]
    exact ⟨gp1, hGpF, hGpSgn, hGpClose, by rw [← hS1MemL.2.2.2.1]; exact hV2Eq,
      hBvClose⟩
  have hEBgSz2 : s2.mem.traces.eBg.size = 16 := by
    rw [hS1MemL.2.2.2.2.1]
    exact (recAdvance_eSizes _ _ _ _ _).1.trans (by rw [hS1MemL.2.2.2.2.2.2.1]; exact hEBgSz1)
  have hEBvSz2 : s2.mem.traces.eBv.size = 16 := by
    rw [hS1MemL.2.2.2.2.2.1]
    exact (recAdvance_eSizes _ _ _ _ _).2.trans (by rw [hS1MemL.2.2.2.2.2.2.2.1]; exact hEBvSz1)
  have hEBg2 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s2.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s2.mem.traces.eBg i)| ≤
        2 / 100000 := by
    intro i hi hEv
    rw [hS1MemL.2.2.2.2.1]
    have hT := recAdvance_zeroObs_trace_step binaryProbeWireInterface _ obs1
      fwd1.1 fwd1.2.1 fwd1.2.2
      hS1Mem.1 (by rw [hS1MemL.2.2.2.2.2.2.1]; exact hEBgSz1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; exact hEBvSz1) i hi
      (by rw [(hFwd1 i hi).1]; exact (unitAct32_props _).1)
      (by rw [(hFwd1 i hi).1]; exact (unitAct32_props _).2.1)
      (by rw [(hFwd1 i hi).1]; exact (unitAct32_props _).2.2.1)
      (hFwd1 i hi).2.1.1 (by rw [(hFwd1 i hi).2.1.2, abs_zero]; norm_num)
      (by rw [hS1MemL.2.2.2.2.2.2.2.2]; exact (hHCur1Z i hi).1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.2, (hHCur1Z i hi).2, abs_zero]; norm_num)
      (by rw [hS1MemL.2.2.2.2.2.2.1]; exact (hEBg1Z i hi).1)
      (by rw [hS1MemL.2.2.2.2.2.2.1, (hEBg1Z i hi).2, abs_zero]; norm_num)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; exact (hEBv1 i hi hEv).1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; exact (hEBv1 i hi hEv).2.1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; linarith [(abs_le.mp (hEBv1 i hi hEv).2.2).2,
        (g0Val_bounds i hi hEv).2.2])
    have hB := hT.2.2.2.1
    rw [hS1MemL.2.2.2.2.2.2.1, hS1MemL.2.2.2.2.2.2.2.2, (hEBg1Z i hi).2, (hFwd1 i hi).2.1.2,
      (hHCur1Z i hi).2] at hB
    simp only [abs_zero, zero_add, add_zero, mul_zero] at hB
    exact ⟨hT.2.2.1, hB⟩
  have hEBv2 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s2.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s2.mem.traces.eBv i) ∧
      |numerical32 (getB32 s2.mem.traces.eBv i) - (2 - g0Val i) * g0Val i| ≤ 5 / 100000 := by
    intro i hi hEv
    rw [hS1MemL.2.2.2.2.2.1]
    have hT := recAdvance_zeroObs_trace_step binaryProbeWireInterface _ obs1
      fwd1.1 fwd1.2.1 fwd1.2.2
      hS1Mem.1 (by rw [hS1MemL.2.2.2.2.2.2.1]; exact hEBgSz1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; exact hEBvSz1) i hi
      (by rw [(hFwd1 i hi).1]; exact (unitAct32_props _).1)
      (by rw [(hFwd1 i hi).1]; exact (unitAct32_props _).2.1)
      (by rw [(hFwd1 i hi).1]; exact (unitAct32_props _).2.2.1)
      (hFwd1 i hi).2.1.1 (by rw [(hFwd1 i hi).2.1.2, abs_zero]; norm_num)
      (by rw [hS1MemL.2.2.2.2.2.2.2.2]; exact (hHCur1Z i hi).1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.2, (hHCur1Z i hi).2, abs_zero]; norm_num)
      (by rw [hS1MemL.2.2.2.2.2.2.1]; exact (hEBg1Z i hi).1)
      (by rw [hS1MemL.2.2.2.2.2.2.1, (hEBg1Z i hi).2, abs_zero]; norm_num)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; exact (hEBv1 i hi hEv).1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; exact (hEBv1 i hi hEv).2.1)
      (by rw [hS1MemL.2.2.2.2.2.2.2.1]; linarith [(abs_le.mp (hEBv1 i hi hEv).2.2).2,
        (g0Val_bounds i hi hEv).2.2])
    have hE := hT.2.2.2.2.2.2
    rw [hS1MemL.2.2.2.2.2.2.2.1, (hFwd1 i hi).1, (hFwd1 i hi).2.1.2, mul_zero, sub_zero,
      mul_one] at hE
    refine ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.1, ?_⟩
    have h1 := abs_le.mp hE; have h2 := abs_le.mp (hEBv1 i hi hEv).2.2
    have hG0 := g0Val_bounds i hi hEv
    dsimp only [g0Val] at h2 hG0 ⊢
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨pr2, hPr2Eq, hPr2Act, hPr2Q, hPr2H⟩ := hS1Step.2.2.2.2.2.1
  have hPr2A : pr2.base.action = otherFin2 a0 := hPr2Act.trans (hS1Step.1.symm.trans hAct1)
  have hPr2Q0 : IsZero32 pr2.base.qVal := by rw [hPr2Q]; exact hQ1Z _
  have hHCur2Z : ∀ i, i < 16 → IsZero32 (getB32 s2.mem.dyn.hCur i) := fun i hi => by
    rw [hS1Step.2.2.2.2.1]; exact (hFwd1 i hi).2.2
  exact ⟨hAct1, pr2,
    { inv := hInv2, stepCnt := hCnt2, rng := hRng2, sigmaR := hSig2, prev := hPr2Eq,
      prAct := hPr2A, prQ0 := hPr2Q0, prPrevH := hPr2H.trans hS1Step.2.2.2.2.1.symm,
      wBiasA0 := hWBias2A0, wBiasA1 := hWBias2A1,
      bBiasA0 := hBBias2A0, bBiasA1 := hBBias2A1, hBiasA1 := hHBias2A1, wMemEq := hWMem2Eq,
      betaMem := hBMem2, bgEq := hBg2Eq, bvB := hBv2B, bvSign := hBv2Sign, hCurZ := hHCur2Z,
      eBgSz := hEBgSz2, eBvSz := hEBvSz2, eBg := hEBg2, eBv := hEBv2,
      vBv := fun i hi hEv => by
        have h1 := hRL1 i hi hEv; rw [hS1MemL.2.2.2.1]
        exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩,
      big1 := hBig1 }⟩

end AcornVerif.V2.CsluRegimeShift
