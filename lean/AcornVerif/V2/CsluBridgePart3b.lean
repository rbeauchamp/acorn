module

public import AcornVerif.V2.CsluBridgePart3a

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.CurrentDivision AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

set_option maxRecDepth 16384 in
theorem r2a2BiasScalarStep_pos1 :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      Binary32.one .zero .zero).2.1 = r2a2BiasPos1Const := by decide

set_option maxRecDepth 16384 in
theorem r2a2BiasScalarStep_neg1 :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      Binary32.one.negate .zero .zero).2.1 = r2a2BiasNeg1Const := by decide

set_option maxRecDepth 16384 in
private theorem unitAct32_gate_negZero :
    Acorn.Cslu.unitAct32 .gate ⟨0x80000000⟩ = ⟨0x3f000000⟩ := by decide

private theorem encodeObsCosted_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    {maxT maxS : Nat} (obs : StructuredObs maxT maxS) :
    encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg obs =
      encodeObsCosted defaultR2A2CapOps bcfg obs := rfl

private theorem r2a2BiasScalarStep_probe2_hit (hit : Bool) (q1 q2 : Binary32)
    (hq1 : IsZero32 q1) (hq2 : IsZero32 q2) :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      (if hit then Binary32.one else Binary32.one.negate) q1 q2).2.1 =
      if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const := by
  have hStepZ : ∀ (q1 q2 : Binary32), (q1 = .zero ∨ q1 = ⟨0x80000000⟩) →
      (q2 = .zero ∨ q2 = ⟨0x80000000⟩) →
      (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
        (if hit then Binary32.one else Binary32.one.negate) q1 q2).2.1 =
      (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
        (if hit then Binary32.one else Binary32.one.negate) .zero .zero).2.1 := by
    intro q1 q2 hq1 hq2
    have hSub : (defaultGamma.mul q1).sub q2 = .zero ∨
        (defaultGamma.mul q1).sub q2 = ⟨0x80000000⟩ := by
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> decide
    have hRn : ∀ (r : Binary32), (r = Binary32.one ∨ r = Binary32.one.negate) →
        ∀ z, (z = .zero ∨ z = ⟨0x80000000⟩) →
        (maxEmaNorm defaultR2A2CapOps defaultNormMin (admit32 r)
          (maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero
            (abs32 (admit32 r)))).add z =
        (maxEmaNorm defaultR2A2CapOps defaultNormMin (admit32 r)
          (maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero
            (abs32 (admit32 r)))).add ((defaultGamma.mul .zero).sub .zero) := by
      intro r hr z hz; rcases hr with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
    unfold r2a2BiasScalarStep
    cases hit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [show (abs32 (admit32 Binary32.one.negate) == .zero) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hRn Binary32.one.negate (Or.inr rfl) _ hSub]
    · rw [show (abs32 (admit32 Binary32.one) == .zero) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hRn Binary32.one (Or.inl rfl) _ hSub]
  rw [hStepZ q1 q2 (isZero32_cases hq1) (isZero32_cases hq2)]
  cases hit
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact r2a2BiasScalarStep_neg1
  · simp only [↓reduceIte]; exact r2a2BiasScalarStep_pos1

private theorem probe2_bias_fin_bound (hit : Bool) :
    (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const).Finite ∧
    |numerical32 (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const)| ≤ 1 := by
  cases hit
  · refine ⟨by decide, ?_⟩
    have hN : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
    simp only [Bool.false_eq_true, ↓reduceIte, hN]; norm_num
  · refine ⟨by decide, ?_⟩
    have hN : numerical32 r2a2BiasPos1Const = 1 / 16 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
    simp only [↓reduceIte, hN]; norm_num

theorem cslu_probe2_sep (w : WireInterface) (seed : UInt64) (p0 p1 : PolyPercept w.iface)
    (hit : Bool)
    (hTok0 : p0.obs.tokens = [])
    (hMask0 : ∀ i : Fin w.iface.maxScalars, p0.obs.scalarMask.get i = false)
    (hTok1 : p1.obs.tokens = [])
    (hMask1 : ∀ i : Fin w.iface.maxScalars, p1.obs.scalarMask.get i = false)
    (hRew1 : p1.reward = if hit then Binary32.one else Binary32.one.negate) :
    let r0 := Acorn.Cslu.csluWireFactory.init w seed
    let step0 := Acorn.Cslu.csluWireFactory.step w r0 p0
    let step1 := Acorn.Cslu.csluWireFactory.step w step0.2 p1
    let obs2 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps step1.2.cfg)
      step1.2.cfg.baseCfg p0.obs).val
    let fwdRec2 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps step1.2.cfg
      step1.2.mem obs2).val
    let fwdB2 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps step1.2 obs2
      fwdRec2.2.2).val
    let qVals2 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps step1.2 obs2
      fwdB2.1 fwdRec2.2.2).val
    CsluZeroObsInv w step1.2 ∧
    step1.2.actRng = Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)) ∧
    step1.2.stepCount = 2 ∧
    getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    (∀ b : Fin w.iface.maxActions.word.toNat, b ≠ step0.1 →
      getB32 step1.2.head.wBias b.val = .zero) ∧
    (∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 qVals2 a.val).Finite ∧
      |numerical32 (getB32 qVals2 a.val) -
        numerical32 (getB32 step1.2.head.wBias a.val)| ≤ 11 / 1000) ∧
    (Acorn.Cslu.csluWireFactory.step w step1.2 p0).1 =
      (selectActionRawCosted defaultR2A2CapOps (Config.forWire w) qVals2 p0.available
        (Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)))).val.1 := by
  dsimp only
  obtain ⟨r0, hR0Def⟩ : ∃ x, Acorn.Cslu.csluWireFactory.init w seed = x := ⟨_, rfl⟩
  rw [hR0Def]
  obtain ⟨step0, hStep0Def⟩ : ∃ x, Acorn.Cslu.csluWireFactory.step w r0 p0 = x := ⟨_, rfl⟩
  rw [hStep0Def]
  obtain ⟨step1, hStep1Def⟩ : ∃ x, Acorn.Cslu.csluWireFactory.step w step0.2 p1 = x := ⟨_, rfl⟩
  rw [hStep1Def]
  have hF0 := csluInit_fields w seed
  dsimp only at hF0
  rw [hR0Def] at hF0
  rcases hF0 with ⟨h0Cfg, h0Cnt, h0Rng, h0Sig, h0Prev, _, _, h0WB, h0HB, h0VB, h0BB, h0Bv, h0Bg,
    h0HCur, h0EBg, h0VBg, h0WMem, hInv0⟩
  have h0BiasB : ∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 r0.head.wBias a.val).Finite ∧ |numerical32 (getB32 r0.head.wBias a.val)| ≤ 512 :=
    fun a => by
      rw [h0WB]
      exact ⟨by decide, by
        rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩
  have h0BvB : ∀ i, i < 16 → (getB32 r0.mem.params.bv i).Finite ∧
      |numerical32 (getB32 r0.mem.params.bv i)| ≤ 3 :=
    fun i _ => by
      rw [h0Bv]
      exact ⟨by decide, by
        rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩
  have hStep0 := csluStep_zeroObs_inv w r0 p0 hInv0 (by rw [h0Cnt]; decide)
    hTok0 hMask0 h0BiasB h0BvB
  have hStep0Eq : step0 = Acorn.Cslu.csluStep w r0 p0 :=
    hStep0Def.symm.trans (Acorn.Cslu.csluWireFactory_step_eq w r0 p0)
  have h1Obs0 : ∀ j, getB32 (encodeObsCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r0.cfg)
      r0.cfg.baseCfg p0.obs).val j = .zero := fun j => by
    rw [encodeObsCosted_r2a2OpsFor_eq]; exact encodeObs_allZero r0.cfg.baseCfg p0.obs hTok0 hMask0 j
  have hRec0 := recForward_zeroObs r0.cfg r0.mem _ (by rw [h0Cfg]; rfl) h1Obs0
    hInv0.bv_odd_zero hInv0.hCur_odd_zero
  have hFwdV0 : ∀ i, i < 16 → IsZero32 (getB32 (Acorn.Cslu.recForwardCosted
      Acorn.Cslu.defaultCsluOps r0.cfg r0.mem _).val.2.1 i) := fun i hi => by
    rw [(hRec0.1 i hi).2.1, h0Bv i]
    exact ⟨by decide, by decide⟩
  have hFwdH0 : ∀ i, i < 16 → IsZero32 (getB32 (Acorn.Cslu.recForwardCosted
      Acorn.Cslu.defaultCsluOps r0.cfg r0.mem _).val.2.2 i) := fun i hi => by
    rw [(hRec0.1 i hi).2.2, h0HCur i, h0Bv i]
    have hV0 : Acorn.Cslu.unitAct32 .value (admit32 .zero) = .zero := by decide
    rw [hV0]
    have hG := AcornVerif.Intent.CsluImplementation.unitAct32_props
      (admit32 (getB32 r0.mem.params.bg i))
    have hAdG := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hG.1
    unfold Acorn.Cslu.csluStep32; dsimp only
    rw [show admit32 .zero = .zero by decide, hAdG]
    have hOmF := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
      AcornVerif.Intent.CsluImplementation.Internal.one64_finite
      (Conversion.widen_finite _ hG.1) (by
        rw [AcornVerif.Intent.CsluImplementation.Internal.one64_val,
          numerical_widen_exact _ hG.1, abs_le]
        constructor <;> linarith [hG.2.1, hG.2.2.1])).1
    have hM1 := mul64_zero_right hOmF (widen_of_isZero32 isZero32_zero)
    have hM2 := mul64_zero_right (Conversion.widen_finite _ hG.1) (widen_of_isZero32 isZero32_zero)
    have hA := add64_zero_right hM1.1 hM2 (by rw [hM1.2, abs_zero]; norm_num)
    exact narrow_of_isZero64 ⟨hA.1, hA.2.trans hM1.2⟩
  have hNone0 := hStep0.2.2.2.2.2.2.1 h0Prev
  have hInv1 : CsluZeroObsInv w step0.2 := hStep0Eq.symm ▸ hStep0.2.1
  have hCnt1 : step0.2.stepCount = 1 := by rw [hStep0Eq, hStep0.2.2.2.1, h0Cnt]
  have hRng1 : step0.2.actRng =
      Rng.advance 2 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)) := by
    rw [hStep0Eq, hStep0.2.2.1, h0Rng]
  have h1Head : step0.2.head = r0.head := by rw [hStep0Eq]; exact hNone0.2.1
  have h1MemHead : step0.2.memHead = r0.memHead := by rw [hStep0Eq]; exact hNone0.2.2.1
  have h1Params : step0.2.mem.params = r0.mem.params := by rw [hStep0Eq]; exact hNone0.2.2.2.1
  have h1Sig : step0.2.sigmaR = .zero := by rw [hStep0Eq, hNone0.1, h0Sig]
  have h1VBg : step0.2.mem.traces.vBg = r0.mem.traces.vBg := by
    rw [hStep0Eq]; exact hNone0.2.2.2.2.1
  have h1EBg : ∀ i, i < 16 → IsZero32 (getB32 step0.2.mem.traces.eBg i) := fun i hi => by
    rw [hStep0Eq]
    exact hNone0.2.2.2.2.2 (fun j hj => ⟨hFwdV0 j hj,
      by rw [h0HCur j]; exact isZero32_zero, by rw [h0EBg j]; exact isZero32_zero⟩) i hi
  have h1HCur0 : ∀ i, i < 16 → IsZero32 (getB32 step0.2.mem.dyn.hCur i) := fun i hi => by
    rw [hStep0Eq, hStep0.2.2.2.2.1]; exact hFwdH0 i hi
  obtain ⟨pr1, hPr1Eq, hPr1Act, hPr1Q, hPr1H⟩ := hStep0.2.2.2.2.2.1
  have hPr1' : step0.2.prev = some pr1 := by rw [hStep0Eq]; exact hPr1Eq
  have hPrAct : pr1.base.action = step0.1 :=
    hPr1Act.trans (hStep0.1.symm.trans (congrArg Prod.fst hStep0Eq.symm))
  have hPr1Q0 : IsZero32 pr1.base.qVal := by
    rw [hPr1Q]
    set obs0 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r0.cfg)
      r0.cfg.baseCfg p0.obs).val
    set fwdRec0 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps r0.cfg r0.mem obs0).val
    set fwdB0 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps r0 obs0
      fwdRec0.2.2).val
    set qVals0 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps r0 obs0
      fwdB0.1 fwdRec0.2.2).val
    set a0 := (selectActionRawCosted defaultR2A2CapOps r0.cfg.baseCfg qVals0
      p0.available r0.actRng).val.1
    have hFB0 := forwardBankCslu_zeroObs r0 obs0 fwdRec0.2.2 hInv0 h1Obs0 hRec0.2.1 hRec0.2.2
    have hEv := evalQValuesCslu_zeroObs r0 obs0 fwdB0.1 fwdRec0.2.2 hInv0
      (fun j => by rw [h1Obs0 j]; exact isZero32_zero) hFB0.1 h0BiasB a0
    rw [hEv.1]
    have hDot := dotWide_preserves_of_zero_xs r0.memHead.wMem fwdRec0.2.2 r0.cfg.memUnits
      (a0.val * r0.cfg.memUnits) _ hEv.2.1
      (by rw [hEv.2.2, h0WB, AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]
          norm_num)
      (fun i _ => hInv0.wMem_finite _) (fun i hi => hFwdH0 i (by rw [h0Cfg] at hi; exact hi))
    exact narrow_of_isZero64 ⟨hDot.1, hDot.2.trans (hEv.2.2.trans (by rw [h0WB]; decide))⟩
  have hStep1 := csluStep_zeroObs_inv w step0.2 p1 hInv1 (by rw [hCnt1]; decide) hTok1 hMask1
    (fun a => by rw [h1Head]; exact h0BiasB a) (fun i hi => by rw [h1Params]; exact h0BvB i hi)
  have hStep1Eq : step1 = Acorn.Cslu.csluStep w step0.2 p1 :=
    hStep1Def.symm.trans (Acorn.Cslu.csluWireFactory_step_eq _ _ _)
  have h1Obs1 : ∀ j, getB32 (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
      step0.2.cfg) step0.2.cfg.baseCfg p1.obs).val j = .zero := fun j => by
    rw [encodeObsCosted_r2a2OpsFor_eq]
    exact encodeObs_allZero step0.2.cfg.baseCfg p1.obs hTok1 hMask1 j
  have hRec1 := recForward_zeroObs step0.2.cfg step0.2.mem _ (by rw [hInv1.cfg_eq]; rfl) h1Obs1
    hInv1.bv_odd_zero hInv1.hCur_odd_zero
  have hFwdH1 : ∀ i, i < 16 → IsZero32 (getB32 (Acorn.Cslu.recForwardCosted
      Acorn.Cslu.defaultCsluOps step0.2.cfg step0.2.mem _).val.2.2 i) := fun i hi => by
    rw [(hRec1.1 i hi).2.2, h1Params, h0Bv i]
    have hV0 : Acorn.Cslu.unitAct32 .value (admit32 .zero) = .zero := by decide
    rw [hV0]
    have hG := AcornVerif.Intent.CsluImplementation.unitAct32_props
      (admit32 (getB32 r0.mem.params.bg i))
    have hH0 := h1HCur0 i hi
    have hAdH := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hH0.1
    have hAdG := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hG.1
    unfold Acorn.Cslu.csluStep32; dsimp only
    rw [hAdH, hAdG, show admit32 .zero = .zero by decide]
    have hOmF := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
      AcornVerif.Intent.CsluImplementation.Internal.one64_finite
      (Conversion.widen_finite _ hG.1) (by
        rw [AcornVerif.Intent.CsluImplementation.Internal.one64_val,
          numerical_widen_exact _ hG.1, abs_le]
        constructor <;> linarith [hG.2.1, hG.2.2.1])).1
    have hM1 := mul64_zero_right hOmF (widen_of_isZero32 hH0)
    have hM2 := mul64_zero_right (Conversion.widen_finite _ hG.1) (widen_of_isZero32 isZero32_zero)
    have hA := add64_zero_right hM1.1 hM2 (by rw [hM1.2, abs_zero]; norm_num)
    exact narrow_of_isZero64 ⟨hA.1, hA.2.trans hM1.2⟩
  set obs1 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps step0.2.cfg)
    step0.2.cfg.baseCfg p1.obs).val
  set fwdRec1 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps step0.2.cfg
    step0.2.mem obs1).val
  set fwdB1 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps step0.2 obs1
    fwdRec1.2.2).val
  set qVals1 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps step0.2 obs1
    fwdB1.1 fwdRec1.2.2).val
  set a1 := (selectActionRawCosted defaultR2A2CapOps step0.2.cfg.baseCfg qVals1
    p1.available step0.2.actRng).val.1
  have hQ1Act0 : IsZero32 (getB32 qVals1 a1.val) := by
    have hFB1 := forwardBankCslu_zeroObs step0.2 obs1 fwdRec1.2.2 hInv1 h1Obs1 hRec1.2.1 hRec1.2.2
    have hEv := evalQValuesCslu_zeroObs step0.2 obs1 fwdB1.1 fwdRec1.2.2 hInv1
      (fun j => by rw [h1Obs1 j]; exact isZero32_zero) hFB1.1
      (fun a => by rw [h1Head]; exact h0BiasB a) a1
    rw [hEv.1]
    have hDot := dotWide_preserves_of_zero_xs step0.2.memHead.wMem fwdRec1.2.2
      step0.2.cfg.memUnits (a1.val * step0.2.cfg.memUnits) _ hEv.2.1
      (by rw [hEv.2.2, h1Head, h0WB, AcornVerif.Intent.CsluImplementation.Internal.zero32_val,
            abs_zero]; norm_num)
      (fun i _ => hInv1.wMem_finite _)
      (fun i hi => hFwdH1 i (by rw [hInv1.cfg_eq] at hi; exact hi))
    exact narrow_of_isZero64 ⟨hDot.1, hDot.2.trans (hEv.2.2.trans (by rw [h1Head, h0WB]; decide))⟩
  have hUpd1 := hStep1.2.2.2.2.2.2.2 pr1 hPr1'
  have hInv2 : CsluZeroObsInv w step1.2 := hStep1Eq.symm ▸ hStep1.2.1
  have hRng2 : step1.2.actRng =
      Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)) := by
    rw [hStep1Eq, hStep1.2.2.1, hRng1, ← Rng.advance_add]
  have hCnt2 : step1.2.stepCount = 2 := by rw [hStep1Eq, hStep1.2.2.2.1, hCnt1]
  have hWBA0 : getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
    rw [← hPrAct, hStep1Eq, hUpd1.2.1, h1Sig, h1Head, h0WB, h0HB, h0VB,
      h0BB _ pr1.base.action.isLt, hRew1]
    exact r2a2BiasScalarStep_probe2_hit hit _ _ hQ1Act0 hPr1Q0
  have hWBOther : ∀ b : Fin w.iface.maxActions.word.toNat, b ≠ step0.1 →
      getB32 step1.2.head.wBias b.val = .zero := fun b hb => by
    have hNe : b ≠ pr1.base.action := by rw [hPrAct]; exact hb
    rw [hStep1Eq, (hUpd1.2.2.2.2.2.1 b hNe).1, h1Head, h0WB]
  have h2BiasB : ∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 step1.2.head.wBias a.val).Finite ∧
      |numerical32 (getB32 step1.2.head.wBias a.val)| ≤ 1 := fun a => by
    by_cases hE : a = step0.1
    · subst hE; rw [hWBA0]; exact probe2_bias_fin_bound hit
    · rw [hWBOther a hE]
      exact ⟨by decide, by
        rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩
  have h2BvB : ∀ i, i < 16 → (getB32 step1.2.mem.params.bv i).Finite ∧
      |numerical32 (getB32 step1.2.mem.params.bv i)| ≤ 502 / 10000 := fun i hi => by
    rw [hStep1Eq]
    have h := hUpd1.2.2.2.2.2.2.2.1 i hi
    rw [h1Params, h0Bv i, AcornVerif.Intent.CsluImplementation.Internal.zero32_val, sub_zero] at h
    exact h
  have h2BgEq : ∀ i, i < 16 → (getB32 step1.2.mem.params.bg i).Finite ∧
      numerical32 (getB32 step1.2.mem.params.bg i) =
        numerical32 (Acorn.Cslu.initBgForUnit i) := fun i hi => by
    rw [hStep1Eq]
    have hBgInitB : ∀ j, j < 16 → (Acorn.Cslu.initBgForUnit j).Finite ∧
        -5 ≤ numerical32 (Acorn.Cslu.initBgForUnit j) ∧
        numerical32 (Acorn.Cslu.initBgForUnit j) ≤ 4 := by
      intro j hj
      have hjC : j / 2 = 0 ∨ j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3 ∨
          j / 2 = 4 ∨ j / 2 = 5 ∨ j / 2 = 6 ∨ j / 2 = 7 := by omega
      unfold Acorn.Cslu.initBgForUnit
      rcases hjC with h | h | h | h | h | h | h | h <;> rw [h]
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ numerical32 .zero
          rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val]; norm_num
        · change numerical32 .zero ≤ 4
          rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val]; norm_num
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ (-1 : ℚ) * 16177909 * (2 : ℚ) ^ (-24 : Int); norm_num
        · change (-1 : ℚ) * 16177909 * (2 : ℚ) ^ (-24 : Int) ≤ 4; norm_num
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ (-1 : ℚ) * 14395527 * (2 : ℚ) ^ (-23 : Int); norm_num
        · change (-1 : ℚ) * 14395527 * (2 : ℚ) ^ (-23 : Int) ≤ 4; norm_num
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ (-1 : ℚ) * 10014560 * (2 : ℚ) ^ (-22 : Int); norm_num
        · change (-1 : ℚ) * 10014560 * (2 : ℚ) ^ (-22 : Int) ≤ 4; norm_num
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ (-1 : ℚ) * 12675613 * (2 : ℚ) ^ (-22 : Int); norm_num
        · change (-1 : ℚ) * 12675613 * (2 : ℚ) ^ (-22 : Int) ≤ 4; norm_num
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ (-1 : ℚ) * 15258073 * (2 : ℚ) ^ (-22 : Int); norm_num
        · change (-1 : ℚ) * 15258073 * (2 : ℚ) ^ (-22 : Int) ≤ 4; norm_num
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ (-1 : ℚ) * 8899581 * (2 : ℚ) ^ (-21 : Int); norm_num
        · change (-1 : ℚ) * 8899581 * (2 : ℚ) ^ (-21 : Int) ≤ 4; norm_num
      · refine ⟨by decide, ?_, ?_⟩
        · change -5 ≤ (-1 : ℚ) * 10158997 * (2 : ℚ) ^ (-21 : Int); norm_num
        · change (-1 : ℚ) * 10158997 * (2 : ℚ) ^ (-21 : Int) ≤ 4; norm_num
    have h := hUpd1.2.2.2.2.2.2.2.2 (fun j hj => ⟨h1EBg j hj,
      by rw [h1VBg, h0VBg j]; exact isZero32_zero,
      by rw [h1Params, h0Bg j hj]; exact (hBgInitB j hj).1,
      by rw [h1Params, h0Bg j hj]; exact (hBgInitB j hj).2.1,
      by rw [h1Params, h0Bg j hj]; exact (hBgInitB j hj).2.2⟩) i hi
    rw [h1Params, h0Bg i hi] at h; exact h
  have h2WMemB : ∀ idx, (getB32 step1.2.memHead.wMem idx).Finite ∧
      |numerical32 (getB32 step1.2.memHead.wMem idx)| ≤ 18 / 100 := fun idx => by
    rw [hStep1Eq]
    have h := hUpd1.2.2.2.2.2.2.1 (fun i hi => by rw [hPr1H]; exact hFwdH0 i hi) idx
    rw [h1MemHead] at h
    exact ⟨h.1, by rw [h.2]; exact (h0WMem idx).2⟩
  have h2HCur0 : ∀ i, i < 16 → IsZero32 (getB32 step1.2.mem.dyn.hCur i) := fun i hi => by
    rw [hStep1Eq, hStep1.2.2.2.2.1]; exact hFwdH1 i hi
  obtain ⟨obs2, hObs2Def⟩ : ∃ x,
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps step1.2.cfg)
        step1.2.cfg.baseCfg p0.obs).val = x := ⟨_, rfl⟩
  rw [hObs2Def]
  have h2Obs0 : ∀ j, getB32 obs2 j = .zero := fun j => by
    rw [← hObs2Def, encodeObsCosted_r2a2OpsFor_eq]
    exact encodeObs_allZero step1.2.cfg.baseCfg p0.obs hTok0 hMask0 j
  obtain ⟨fwdRec2, hFwdRec2Def⟩ : ∃ x,
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps step1.2.cfg
        step1.2.mem obs2).val = x := ⟨_, rfl⟩
  rw [hFwdRec2Def]
  have hRec2 := recForward_zeroObs step1.2.cfg step1.2.mem obs2 (by rw [hInv2.cfg_eq]; rfl) h2Obs0
    hInv2.bv_odd_zero hInv2.hCur_odd_zero
  rw [hFwdRec2Def] at hRec2
  obtain ⟨fwdB2, hFwdB2Def⟩ : ∃ x,
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps step1.2 obs2
        fwdRec2.2.2).val = x := ⟨_, rfl⟩
  rw [hFwdB2Def]
  have hFB2 := forwardBankCslu_zeroObs step1.2 obs2 fwdRec2.2.2 hInv2 h2Obs0 hRec2.2.1 hRec2.2.2
  rw [hFwdB2Def] at hFB2
  obtain ⟨qVals2, hQVals2Def⟩ : ∃ x,
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps step1.2 obs2
        fwdB2.1 fwdRec2.2.2).val = x := ⟨_, rfl⟩
  rw [hQVals2Def]
  have hHNext2B : ∀ i, i < 16 →
      let h := getB32 fwdRec2.2.2 i
      h.Finite ∧ |numerical32 h| ≤ if i % 2 = 0 then initGateUpper i * (53 / 1000) + 1 / 1000000
        else 0 := by
    intro i hi
    by_cases hEv : i % 2 = 0
    · rw [ite_eq_left hEv, (hRec2.1 i hi).2.2]
      have hG0 := AcornVerif.Intent.CsluImplementation.unitAct32_props
        (admit32 (getB32 step1.2.mem.params.bg i))
      have hV0 := AcornVerif.Intent.CsluImplementation.unitAct32_props
        (admit32 (getB32 step1.2.mem.params.bv i))
      have hAdBg : admit32 (getB32 step1.2.mem.params.bg i) = getB32 step1.2.mem.params.bg i :=
        AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ (h2BgEq i hi).1
      have hAdBv : admit32 (getB32 step1.2.mem.params.bv i) = getB32 step1.2.mem.params.bv i :=
        AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ (h2BvB i hi).1
      have hVSmall : |numerical32 (Acorn.Cslu.unitAct32 .value
          (admit32 (getB32 step1.2.mem.params.bv i)))| ≤ 53 / 1000 := by
        rw [hAdBv]; exact unitAct32_value_abs_le_small _ (h2BvB i hi).1 (h2BvB i hi).2
      have hGLe : numerical32 (Acorn.Cslu.unitAct32 .gate
          (admit32 (getB32 step1.2.mem.params.bg i))) ≤ initGateUpper i := by
        have hEqBg : admit32 (getB32 step1.2.mem.params.bg i) = Acorn.Cslu.initBgForUnit i ∨
            (admit32 (getB32 step1.2.mem.params.bg i) = ⟨0x80000000⟩ ∧
              Acorn.Cslu.initBgForUnit i = .zero) := by
          rw [hAdBg]
          by_cases hZ : numerical32 (Acorn.Cslu.initBgForUnit i) = 0
          · have hZeroI : i / 2 = 0 := by
              by_contra hNe
              have hjC : i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
                  i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
              unfold Acorn.Cslu.initBgForUnit at hZ
              rcases hjC with h | h | h | h | h | h | h <;> rw [h] at hZ
              · change (-1 : ℚ) * 16177909 * (2 : ℚ) ^ (-24 : Int) = 0 at hZ; norm_num at hZ
              · change (-1 : ℚ) * 14395527 * (2 : ℚ) ^ (-23 : Int) = 0 at hZ; norm_num at hZ
              · change (-1 : ℚ) * 10014560 * (2 : ℚ) ^ (-22 : Int) = 0 at hZ; norm_num at hZ
              · change (-1 : ℚ) * 12675613 * (2 : ℚ) ^ (-22 : Int) = 0 at hZ; norm_num at hZ
              · change (-1 : ℚ) * 15258073 * (2 : ℚ) ^ (-22 : Int) = 0 at hZ; norm_num at hZ
              · change (-1 : ℚ) * 8899581 * (2 : ℚ) ^ (-21 : Int) = 0 at hZ; norm_num at hZ
              · change (-1 : ℚ) * 10158997 * (2 : ℚ) ^ (-21 : Int) = 0 at hZ; norm_num at hZ
            have hInitZ : Acorn.Cslu.initBgForUnit i = .zero := by
              unfold Acorn.Cslu.initBgForUnit; rw [hZeroI]; rfl
            rcases isZero32_cases ⟨(h2BgEq i hi).1, (h2BgEq i hi).2.trans hZ⟩ with h | h
            · left; rw [h, hInitZ]
            · right; exact ⟨h, hInitZ⟩
          · left
            have hKey : (getB32 step1.2.mem.params.bg i).key =
                (Acorn.Cslu.initBgForUnit i).key := by
              have hF2 : (Acorn.Cslu.initBgForUnit i).Finite := by
                have hjC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
                    i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
                unfold Acorn.Cslu.initBgForUnit
                rcases hjC with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
              exact le_antisymm
                ((numerical32_order _ _ (h2BgEq i hi).1 hF2).mp (le_of_eq (h2BgEq i hi).2))
                ((numerical32_order _ _ hF2 (h2BgEq i hi).1).mp (le_of_eq (h2BgEq i hi).2.symm))
            have hNe0 : (getB32 step1.2.mem.params.bg i).magnitude ≠ 0 := by
              intro hM0
              have hZero' : numerical32 (getB32 step1.2.mem.params.bg i) = 0 := by
                have hBits : (getB32 step1.2.mem.params.bg i).bits.toNat % 2 ^ 31 = 0 := by
                  unfold Binary32.magnitude at hM0
                  rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
                    Nat.and_two_pow_sub_one_eq_mod] at hM0; exact hM0
                have hLt := (getB32 step1.2.mem.params.bg i).bits.toNat_lt
                rcases (by omega : (getB32 step1.2.mem.params.bg i).bits.toNat = 0 ∨
                    (getB32 step1.2.mem.params.bg i).bits.toNat = 2 ^ 31) with h0 | h1
                · have hEq0 : getB32 step1.2.mem.params.bg i = .zero := by
                    cases hE : getB32 step1.2.mem.params.bg i with | mk b =>
                      rw [hE] at h0; exact congrArg Binary32.mk (UInt32.toNat_inj.mp h0)
                  rw [hEq0]; decide
                · have hEq1 : getB32 step1.2.mem.params.bg i = ⟨0x80000000⟩ := by
                    cases hE : getB32 step1.2.mem.params.bg i with | mk b =>
                      rw [hE] at h1
                      exact congrArg Binary32.mk (UInt32.toNat_inj.mp (h1.trans (by decide)))
                  rw [hEq1]; decide
              exact hZ ((h2BgEq i hi).2.symm.trans hZero')
            rw [Binary32.key_eq_negative, Binary32.key_eq_negative] at hKey
            cases hN1 : (getB32 step1.2.mem.params.bg i).negative <;>
            cases hN2 : (Acorn.Cslu.initBgForUnit i).negative <;>
            rw [hN1, hN2] at hKey <;> simp only [↓reduceIte, Bool.false_eq_true] at hKey
            · have hMagEq : (getB32 step1.2.mem.params.bg i).magnitude =
                  (Acorn.Cslu.initBgForUnit i).magnitude := Int.ofNat.inj hKey
              cases hA : getB32 step1.2.mem.params.bg i with | mk b1 =>
              cases hB : Acorn.Cslu.initBgForUnit i with | mk b2 =>
              rw [hA] at hN1 hMagEq; rw [hB] at hN2 hMagEq
              apply congrArg Binary32.mk; apply UInt32.toNat_inj.mp
              unfold Binary32.magnitude at hMagEq
              rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod] at hMagEq
              rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod] at hMagEq
              have hLt1 : b1.toNat < 2 ^ 32 := b1.toNat_lt
              have hLt2 : b2.toNat < 2 ^ 32 := b2.toNat_lt
              have h1 : b1.toNat < 2 ^ 31 := by
                by_contra hGe
                have hT := (Binary32.negative_iff (Binary32.mk b1)).mpr (Nat.not_lt.mp hGe)
                rw [hN1] at hT; cases hT
              have h2 : b2.toNat < 2 ^ 31 := by
                by_contra hGe
                have hT := (Binary32.negative_iff (Binary32.mk b2)).mpr (Nat.not_lt.mp hGe)
                rw [hN2] at hT; cases hT
              dsimp only at hMagEq; omega
            · omega
            · omega
            · have hMagEq : (getB32 step1.2.mem.params.bg i).magnitude =
                  (Acorn.Cslu.initBgForUnit i).magnitude := by omega
              cases hA : getB32 step1.2.mem.params.bg i with | mk b1 =>
              cases hB : Acorn.Cslu.initBgForUnit i with | mk b2 =>
              rw [hA] at hN1 hMagEq; rw [hB] at hN2 hMagEq
              apply congrArg Binary32.mk; apply UInt32.toNat_inj.mp
              unfold Binary32.magnitude at hMagEq
              rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod] at hMagEq
              rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod] at hMagEq
              have hLt1 : b1.toNat < 2 ^ 32 := b1.toNat_lt
              have hLt2 : b2.toNat < 2 ^ 32 := b2.toNat_lt
              have h1 : 2 ^ 31 ≤ b1.toNat := (Binary32.negative_iff (Binary32.mk b1)).mp hN1
              have h2 : 2 ^ 31 ≤ b2.toNat := (Binary32.negative_iff (Binary32.mk b2)).mp hN2
              dsimp only at hMagEq; omega
        have hI2 : i = 2 * (i / 2) := by omega
        rcases hEqBg with hEq | ⟨hNegZ, hInitZ⟩
        · rw [hEq, hI2]; exact initBgForUnit_gate_le (i / 2) (by omega)
        · rw [hNegZ, hI2]
          have hZeroI : i / 2 = 0 := by
            by_contra hNe
            have hjC : i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
                i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
            unfold Acorn.Cslu.initBgForUnit at hInitZ
            rcases hjC with h | h | h | h | h | h | h <;> rw [h] at hInitZ <;>
              exact absurd hInitZ (by decide)
          rw [hZeroI]; change numerical32 (Acorn.Cslu.unitAct32 .gate ⟨0x80000000⟩) ≤ 64 / 128
          rw [unitAct32_gate_negZero]
          change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) ≤ 64 / 128; norm_num
      have hStep := AcornVerif.Intent.CsluImplementation.csluStep32_props
        (getB32 step1.2.mem.dyn.hCur i)
        (Acorn.Cslu.unitAct32 .gate (admit32 (getB32 step1.2.mem.params.bg i)))
        (Acorn.Cslu.unitAct32 .value (admit32 (getB32 step1.2.mem.params.bv i)))
      have hH0 := h2HCur0 i hi
      have hSub := hStep.2.1 hH0.1 hG0.1 hV0.2.2.2.1
        (by rw [hH0.2]; norm_num) (by rw [hH0.2]; norm_num)
        hG0.2.1 hG0.2.2.1 hV0.2.2.2.2.1 hV0.2.2.2.2.2.1
      refine ⟨hStep.1, ?_⟩
      apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_abs]
      have hErr := abs_le.mp hSub.2.2
      rw [hH0.2, Rat.cast_zero, mul_zero, zero_add] at hErr
      have hGPos : (0 : ℝ) ≤ numerical32 (Acorn.Cslu.unitAct32 .gate
          (admit32 (getB32 step1.2.mem.params.bg i))) := Rat.cast_nonneg.mpr hG0.2.1
      have hGHi : (numerical32 (Acorn.Cslu.unitAct32 .gate
          (admit32 (getB32 step1.2.mem.params.bg i))) : ℝ) ≤ (initGateUpper i : ℝ) :=
        Rat.cast_le.mpr hGLe
      have hVHi : |(numerical32 (Acorn.Cslu.unitAct32 .value
          (admit32 (getB32 step1.2.mem.params.bv i))) : ℝ)| ≤ (53 / 1000 : ℝ) := by
        have hC := Rat.cast_le (K := ℝ).mpr hVSmall; simpa using hC
      have hProdB : |(numerical32 (Acorn.Cslu.unitAct32 .gate
          (admit32 (getB32 step1.2.mem.params.bg i))) : ℝ) *
          (numerical32 (Acorn.Cslu.unitAct32 .value
          (admit32 (getB32 step1.2.mem.params.bv i))) : ℝ)| ≤
            (initGateUpper i : ℝ) * (53 / 1000) := by
        rw [abs_mul, abs_of_nonneg hGPos]
        exact mul_le_mul hGHi hVHi (abs_nonneg _) (le_trans hGPos hGHi)
      have hPB := abs_le.mp hProdB
      push_cast; rw [abs_le]; constructor <;> linarith
    · rw [ite_eq_right hEv]
      have hZ := hRec2.2.2 i (by omega)
      exact ⟨hZ.1, by rw [hZ.2, abs_zero]⟩
  have hQ2Sep : ∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 qVals2 a.val).Finite ∧
      |numerical32 (getB32 qVals2 a.val) -
        numerical32 (getB32 step1.2.head.wBias a.val)| ≤ 11 / 1000 := by
    intro a
    have hEv := evalQValuesCslu_zeroObs step1.2 obs2 fwdB2.1 fwdRec2.2.2 hInv2
      (fun j => by rw [h2Obs0 j]; exact isZero32_zero) hFB2.1
      (fun k => ⟨(h2BiasB k).1, (h2BiasB k).2.trans (by norm_num)⟩) a
    rw [hQVals2Def] at hEv
    have hMem16 : step1.2.cfg.memUnits = 16 := by rw [hInv2.cfg_eq]; rfl
    rw [hEv.1, hMem16]
    set q2 := (Acorn.Cslu.dotWideCosted step1.2.head.wNl fwdB2.1
      step1.2.cfg.baseCfg.bankSize (a.val * step1.2.cfg.baseCfg.bankSize)
      (Acorn.Cslu.dotWideCosted step1.2.head.wLin obs2 step1.2.cfg.baseCfg.obsDim
        (a.val * step1.2.cfg.baseCfg.obsDim)
        (Conversion.widen (admit32 (getB32 step1.2.head.wBias a.val)))).val).val
    let bnd : Nat → ℚ := fun i =>
      if i % 2 = 0 then (18 / 100) * (initGateUpper i * (53 / 1000) + 1 / 1000000) else 0
    have hSumBnd : ((List.range 16).map bnd).sum ≤ 109 / 10000 := by
      norm_num [List.range_succ, bnd, initGateUpper]
    have hDot := dotWide_bound_sum step1.2.memHead.wMem fwdRec2.2.2 16 (a.val * 16) q2 bnd
      hEv.2.1 (by rw [hEv.2.2]; exact (h2BiasB a).2.trans (by norm_num))
      (fun i _ => ⟨(h2WMemB _).1, (h2WMemB _).2.trans (by norm_num)⟩)
      (fun i hi => ⟨(hHNext2B i hi).1, (hHNext2B i hi).2.trans (by
        split
        · have hGLe1 : initGateUpper i ≤ 1 := by
            unfold initGateUpper; split <;> norm_num
          linarith
        · norm_num)⟩)
      (fun i hi => by
        rw [abs_mul]
        have hW := (h2WMemB (a.val * 16 + i)).2
        have hX := (hHNext2B i hi).2
        dsimp only [bnd]
        by_cases hEv' : i % 2 = 0
        · rw [ite_eq_left hEv'] at hX ⊢
          exact mul_le_mul hW hX (abs_nonneg _) (by norm_num)
        · rw [ite_eq_right hEv'] at hX ⊢
          have hX0 : |numerical32 (getB32 fwdRec2.2.2 i)| = 0 := le_antisymm hX (abs_nonneg _)
          rw [hX0, mul_zero])
      (hSumBnd.trans (by norm_num)) (by decide)
    have hQ3Abs : |numerical64 (Acorn.Cslu.dotWideCosted step1.2.memHead.wMem fwdRec2.2.2 16
        (a.val * 16) q2).val| ≤ 2 := by
      have hT := abs_sub_abs_le_abs_sub
        (numerical64 (Acorn.Cslu.dotWideCosted step1.2.memHead.wMem fwdRec2.2.2 16
          (a.val * 16) q2).val)
        (numerical64 q2)
      rw [hEv.2.2] at hT hDot
      linarith [hDot.2, hSumBnd, (h2BiasB a).2]
    have hNar := narrow_finite_err_of_le _ hDot.1 2 (1 / 1000000) (by decide) (by decide)
      (by norm_num) (hQ3Abs.trans (by norm_num))
    rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1]
    refine ⟨hNar.1, ?_⟩
    have hDotD : |numerical64 (Acorn.Cslu.dotWideCosted step1.2.memHead.wMem fwdRec2.2.2 16
        (a.val * 16) q2).val - numerical32 (getB32 step1.2.head.wBias a.val)| ≤ 1091 / 100000 := by
      rw [← hEv.2.2]; exact hDot.2.trans (by linarith [hSumBnd])
    have hNE := abs_le.mp hNar.2
    have hDE := abs_le.mp hDotD
    rw [abs_le]; constructor <;> linarith [hNE.1, hNE.2, hDE.1, hDE.2]
  have hStep2 := csluStep_zeroObs_inv w step1.2 p0 hInv2 (by rw [hCnt2]; decide) hTok0 hMask0
    (fun a => ⟨(h2BiasB a).1, (h2BiasB a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(h2BvB i hi).1, (h2BvB i hi).2.trans (by norm_num)⟩)
  refine ⟨hInv2, hRng2, hCnt2, hWBA0, hWBOther, hQ2Sep, ?_⟩
  rw [Acorn.Cslu.csluWireFactory_step_eq, hStep2.1, hObs2Def, hFwdRec2Def, hFwdB2Def, hQVals2Def,
    hRng2]
  exact congrArg (fun c =>
    (selectActionRawCosted defaultR2A2CapOps c qVals2 p0.available _).val.1)
    (congrArg Acorn.Cslu.Config.baseCfg hInv2.cfg_eq)

end AcornVerif.V2.CsluBridge
