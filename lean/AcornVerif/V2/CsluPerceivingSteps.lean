module

public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluPerceivingStepsPart7a
public import AcornVerif.V2.CsluPerceivingStepsPart7b
public import AcornVerif.V2.CsluPerceivingStepsPart7c
public import AcornVerif.V2.CsluPerceivingDynPart5
public import AcornVerif.V2.CsluPerceivingSelectPart2b
public import AcornVerif.V2.CsluPerceivingSelect
public import AcornVerif.V2.CsluZeroObs

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluZeroObs

theorem perc_step3 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s3 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h3 : PercInv3 seed a0 rPos s3) :
    let w := perceivingProbeWireInterface
    let p3 := perceivingProbePercept perceivingEmptyObs (singletonMask2 a0) Binary32.zero
    let out := Acorn.Cslu.csluWireFactory.step w s3 p3
    out.1 = a0 ∧ PercInv4 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let cfg := Acorn.Cslu.Config.forWire w
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s3.cfg
  let a1 := otherFin2 a0
  let p3 : PolyPercept w.iface :=
    perceivingProbePercept perceivingEmptyObs (singletonMask2 a0) Binary32.zero
  have hI := cslu_init_perc_props seed
  have hSz := h3.sizes
  have hA1Ne : a1 ≠ a0 := otherFin2_ne a0
  set obs3 := (encodeObsCosted rOps s3.cfg.baseCfg p3.obs).val
  have hObs3 : ∀ i, getB32 obs3 i = .zero :=
    encodeObs_allZero s3.cfg.baseCfg p3.obs rfl (fun j => by
      simp [p3, perceivingProbePercept, perceivingEmptyObs, Vector.get])
  have hFQ := perc_step3_rec_fwd_and_q seed a0 rPos s3 h3 obs3 hObs3
  obtain ⟨hRecP, hBankP, hQ3F, hQ3Lo, hQ3Hi⟩ := hFQ
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s3.cfg s3.mem obs3).val
  have hFwdRecEq : fwdRec = (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg
      s3.mem obs3).val := by dsimp only [fwdRec, cfg]; rw [h3.cfg_eq]
  rw [← hFwdRecEq] at hRecP hBankP hQ3F hQ3Lo hQ3Hi
  set fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
    fwdRec.2.2).val
  set qVals3 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwdBank.1
    fwdRec.2.2).val
  set sel3 := (@selectActionRawCosted w rOps s3.cfg.baseCfg qVals3 p3.available s3.actRng).val
  have hSel3Eq : sel3 = (@selectActionRawCosted w defaultR2A2CapOps s3.cfg.baseCfg qVals3
      p3.available s3.actRng).val :=
    selectActionRawCosted_r2a2OpsFor_eq s3.cfg qVals3 p3.available s3.actRng
  have hSel3A : sel3.1 = a0 := by
    rw [hSel3Eq]
    exact select_singleton2_cslu w rfl s3.cfg.baseCfg qVals3 a0 s3.actRng
      (singletonMask2 a0) (perc_singleton_allowed a0)
  have hSel3R : sel3.2 = Rng.advance 8 (csluSeedToRng seed) := by
    rw [hSel3Eq, selectActionRaw_rng, h3.actRng_eq]
    exact (Rng.advance_add 6 2 _).symm
  have hAllow3 : p3.available.allowed[sel3.1] = true := by
    have hA := (perc_singleton_allowed a0 a0).mpr rfl
    change (singletonMask2 a0).allowed[sel3.1] = true
    rw [hSel3A]; exact hA
  have hAct3 : (if p3.available.allowed[sel3.1] = true then sel3.1 else p3.available.firstLegal) =
      a0 := by rw [ite_eq_left hAllow3, hSel3A]
  obtain ⟨pr, hPrSome, hPrAct, hPrQF, hPrQLo, hPrQHi, hPrObs, hPrFeats, hPrP, hPrQ, hPrH⟩ :=
    h3.prev_eq
  have hRewAd : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hRN : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg
      Binary32.one .zero = (Binary32.one, .zero) := by
    unfold applyRewNorm; dsimp only
    rw [ite_eq_left (by decide)]
  have hRn3 : applyRewNorm rOps s3.cfg.baseCfg s3.sigmaR
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p3.reward) = (Binary32.one, .zero) := by
    dsimp only [rOps]; rw [h3.cfg_eq, h3.sigmaR_one]
    change applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg
      Binary32.one (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps .zero) = (Binary32.one, .zero)
    rw [hRewAd]; exact hRN
  have hWB1OldB : |numerical32 (getB32 s3.head.wBias a1.val)| ≤ 10 := by
    have h1 : |rSign rPos * numerical32 (getB32 s3.head.wBias a1.val)| =
        |numerical32 (getB32 s3.head.wBias a1.val)| := by rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_le]; constructor <;> linarith only [h3.wBias_a1.2.1, h3.wBias_a1.2.2]
  have hBias := r2a2BiasScalarStep_from_one_bounds w
    (getB32 s3.head.wBias a1.val) (getB32 s3.head.betaBias a1.val)
    (getB32 s3.head.hBias a1.val) (getB32 s3.head.vBias a1.val)
    .zero (getB32 qVals3 a0.val) pr.base.qVal
    h3.wBias_a1.1 hWB1OldB h3.betaBias_a1.1
    (by rw [h3.betaBias_a1.2]; exact r2a2BetaBiasInit_bounds_s.1)
    (by rw [h3.betaBias_a1.2]; exact r2a2BetaBiasInit_bounds_s.2.1)
    (Or.inl rfl) hQ3F (by
      have h1 : |rSign rPos * numerical32 (getB32 qVals3 a0.val)| =
          |numerical32 (getB32 qVals3 a0.val)| := by rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [hQ3Lo, hQ3Hi])
    hPrQF (by
      have h1 : |rSign rPos * numerical32 pr.base.qVal| = |numerical32 pr.base.qVal| := by
        rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [hPrQLo, hPrQHi])
    (dLo := 0) (dHi := 0) (by norm_num) (by norm_num)
    (by rw [h3.betaBias_a1.2]; linarith) (by rw [h3.betaBias_a1.2]; linarith)
  dsimp only at hBias
  obtain ⟨_, hTd3F, hTd3E, hWB1F, _, _, _, _, _, _, effA, hEffALo, _, hEffAHi, hWB1A⟩ := hBias
  set td3 := (admit32 (Binary32.zero.add
    ((defaultGamma.mul (getB32 qVals3 a0.val)).sub pr.base.qVal))).project ⟨0x43800000⟩
  have hTd3Bounds : 587 / 10000 ≤ rSign rPos * numerical32 td3 ∧
      rSign rPos * numerical32 td3 ≤ 683 / 10000 := by
    have h1 : |rSign rPos * numerical32 td3 -
        ((15938355 / 16777216) * (rSign rPos * numerical32 (getB32 qVals3 a0.val)) -
          rSign rPos * numerical32 pr.base.qVal)| ≤ 1 / 100000 := by
      have hId : rSign rPos * (numerical32 Binary32.zero + (15938355 / 16777216) *
          numerical32 (getB32 qVals3 a0.val) - numerical32 pr.base.qVal) =
          (15938355 / 16777216) * (rSign rPos * numerical32 (getB32 qVals3 a0.val)) -
            rSign rPos * numerical32 pr.base.qVal := by rw [b32_zero_num, zero_add]; ring
      rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact hTd3E
    have h1' := abs_le.mp h1
    constructor <;> linarith only [h1'.1, h1'.2, hQ3Lo, hQ3Hi, hPrQLo, hPrQHi]
  have hTd3Abs : |numerical32 td3| ≤ 683 / 10000 := by
    have h1 : |rSign rPos * numerical32 td3| = |numerical32 td3| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_of_nonneg (by linarith only [hTd3Bounds.1])]; exact hTd3Bounds.2
  have hInIdx := cslu_step_noGt_perc_inIdx s3 p3 h3.cfg_eq (by rw [h3.stepCount_eq]; omega)
    h3.gtAccrualP0_zero h3.gtAccrualP1_zero
  obtain ⟨ro3, hRo3Def⟩ : ∃ x,
      (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s3.head s3.memHead pr td3).val =
        x := ⟨_, rfl⟩
  obtain ⟨st3Bk, hBk3Def⟩ : ∃ x,
      (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s3.sparse s3.cross s3.head.wNl
        pr td3).val = x := ⟨_, rfl⟩
  obtain ⟨jPrev3, hJP3Def⟩ : ∃ x,
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s3.memHead.wMem s3.head.wNl
        s3.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val = x := ⟨_, rfl⟩
  obtain ⟨rec1, hRec1Def⟩ : ∃ x,
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s3.mem jPrev3 td3).val = x :=
    ⟨_, rfl⟩
  obtain ⟨rec3, hRec3Def⟩ : ∃ x,
      (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec1 obs3
        fwdRec.1 fwdRec.2.1 fwdRec.2.2).val = x := ⟨_, rfl⟩
  have hTd3S : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.zero.add ((cfg.baseCfg.gamma.mul (getB32 qVals3 a0.val)).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip = td3 := rfl
  have hStep' : let res := Acorn.Cslu.csluWireFactory.step w s3 p3
      res.1 = a0 ∧ res.2.cfg = s3.cfg ∧ res.2.actRng = sel3.2 ∧
      res.2.stepCount = s3.stepCount + 1 ∧ res.2.gtAccrualP0 = .zero ∧
      res.2.gtAccrualP1 = .zero ∧ res.2.sigmaR = Binary32.one ∧
      res.2.head = ro3.1 ∧ res.2.memHead = ro3.2 ∧
      res.2.sparse = st3Bk.1 ∧ res.2.cross = st3Bk.2 ∧
      res.2.mem.params = rec3.params ∧ res.2.mem.traces = rec3.traces ∧
      res.2.mem.dyn.hCur = fwdRec.2.2 ∧
      res.2.prev = some { base := { obs := obs3, feats := fwdBank.1, pPre := fwdBank.2.1,
                                    qPre := fwdBank.2.2, action := a0,
                                    qVal := getB32 qVals3 a0.val }, prevH := fwdRec.2.2 } := by
    set st2 := (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps
      { s3 with actRng := sel3.2, sigmaR := Binary32.one } pr .zero (getB32 qVals3 a0.val)).val
    set rc3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      st2.cfg st2.mem obs3 fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
    have hStep0 := cslu_step_noGt_perc_some s3 p3 h3.cfg_eq (by rw [h3.stepCount_eq]; omega)
      h3.gtAccrualP0_zero h3.gtAccrualP1_zero obs3 fwdRec fwdBank qVals3 sel3 a0 pr
      (Binary32.one, .zero) st2 rc3 rfl rfl rfl rfl rfl hAct3 hPrSome hRn3 rfl rfl
    dsimp only at hStep0 ⊢
    have hSt2Fields : st2.cfg = cfg ∧ st2.sigmaR = Binary32.one ∧ st2.head = ro3.1 ∧
        st2.memHead = ro3.2 ∧ st2.sparse = st3Bk.1 ∧ st2.cross = st3Bk.2 ∧ st2.mem = rec1 := by
      have hF := learnFromPrevCslu_fields
        { s3 with actRng := sel3.2, sigmaR := Binary32.one } pr .zero
        (getB32 qVals3 a0.val) td3 jPrev3 ro3 st3Bk rec1
        (by dsimp only; rw [h3.cfg_eq]; exact hTd3S)
        (by dsimp only; rw [h3.cfg_eq]; exact hRo3Def)
        (by dsimp only; rw [h3.cfg_eq]; exact hBk3Def)
        (by dsimp only; rw [h3.cfg_eq]; exact hJP3Def)
        (by dsimp only; rw [h3.cfg_eq]; exact hRec1Def)
      exact ⟨hF.1.trans h3.cfg_eq, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
        hF.2.2.2.2.2.2⟩
    have hRc3Eq : rc3 = rec3 := by
      dsimp only [rc3]; rw [hSt2Fields.1, hSt2Fields.2.2.2.2.2.2]; exact hRec3Def
    exact ⟨hStep0.1, hStep0.2.1, hStep0.2.2.1, hStep0.2.2.2.1, hStep0.2.2.2.2.1,
      hStep0.2.2.2.2.2.1, hStep0.2.2.2.2.2.2.1.trans hSt2Fields.2.1,
      hStep0.2.2.2.2.2.2.2.1.trans hSt2Fields.2.2.1,
      hStep0.2.2.2.2.2.2.2.2.1.trans hSt2Fields.2.2.2.1,
      hStep0.2.2.2.2.2.2.2.2.2.1.trans hSt2Fields.2.2.2.2.1,
      hStep0.2.2.2.2.2.2.2.2.2.2.1.trans hSt2Fields.2.2.2.2.2.1,
      hStep0.2.2.2.2.2.2.2.2.2.2.2.1.trans (congrArg Acorn.Cslu.RecState.params hRc3Eq),
      hStep0.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (congrArg Acorn.Cslu.RecState.traces hRc3Eq),
      hStep0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hStep0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hHead := updateReadout_perc_head_fields s3.head s3.memHead pr Binary32.one .zero
    (getB32 qVals3 a0.val) hSz.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
  dsimp only at hHead
  rw [hRewAd, hRN, hTd3S, hRo3Def, hPrAct] at hHead
  have hA1Bound : a1.val * 64 + 64 ≤ 128 := by have := a1.isLt; omega
  have hLinU := updateBlockBetas_signedZero_xs (Config.forWire perceivingProbeWireInterface)
    .linear 64 (a1.val * 64) 128 td3 pr.base.obs s3.head.betaLin s3.head.hLin s3.head.vLin
    hA1Bound (fun i _ => Or.inl (hPrObs i)) h3.betaLin_init h3.vLin_zero
    (cfgForWire_betaMin w) (cfgForWire_betaMaxLin w) (Or.inl (cfgForWire_etaLin w))
  have hWLinAll : ∀ i,
      (getB32 s3.head.wLin i).Finite ∧ |numerical32 (getB32 s3.head.wLin i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [h3.wLin_a0 k hk]; split
        · exact perc3_wStep_fin_bound rPos
        · split
          · exact perc3_wStep_fin_bound rPos
          · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
      · have hW := h3.wLin_a1 k hk
        refine ⟨hW.1, ?_⟩
        by_cases h32 : 32 ≤ k ∧ k < 36
        · have h1 := abs_le.mp (hW.2.1 h32); have hC := cPos32_bounds_s
          have hP : |-rSign rPos * numerical32 cPos32 / 512| ≤ 1 / 2 := by
            rw [abs_div, abs_mul, abs_neg, rSign_abs, one_mul,
              abs_of_nonneg (by linarith only [hC.1]), abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
            linarith only [hC.2]
          have hP' := abs_le.mp hP
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
        · by_cases h48 : 48 ≤ k ∧ k < 52
          · have h1 := abs_le.mp (hW.2.2.1 h48); have hC := cPos32_bounds_s
            have hP : |rSign rPos * numerical32 cPos32 / 512| ≤ 1 / 2 := by
              rw [abs_div, abs_mul, rSign_abs, one_mul,
                abs_of_nonneg (by linarith only [hC.1]),
                abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
              linarith only [hC.2]
            have hP' := abs_le.mp hP
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
          · rw [hW.2.2.2 h32 h48, abs_zero]; norm_num
    · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hWLin := updateWeightSlice_zero_xs_preserves td3 (a1.val * 64) pr.base.obs s3.head.wLin
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .linear 64 (a1.val * 64) td3 pr.base.obs s3.head.betaLin s3.head.hLin s3.head.vLin).val.1
    s3.head.hLin hA1Bound hSz.2.2.2.2.1 hTd3F (hTd3Abs.trans (by norm_num))
    (fun i _ => Or.inl (hPrObs i)) hWLinAll hLinU.1
  have hNlU := updateBlockBetas_signedZero_xs (Config.forWire perceivingProbeWireInterface)
    .nonlinear 64 (a1.val * 64) 128 td3 pr.base.feats s3.head.betaNl s3.head.hNl s3.head.vNl
    hA1Bound hPrFeats h3.betaNl_init h3.vNl_zero
    (cfgForWire_betaMin w) (cfgForWire_betaMaxNl w) (Or.inr (cfgForWire_etaNl w))
  have hWNlAll : ∀ i, (getB32 s3.head.wNl i).Finite ∧ |numerical32 (getB32 s3.head.wNl i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · by_cases h32 : k < 32
        · exact ⟨(h3.wNl_p0_a0 k h32).1,
            (h3.wNl_p0_a0 k h32).2.1.trans (by linarith only [percB0_le_one hk])⟩
        · have hW := h3.wNl_p1 a0 k (by omega) hk
          refine ⟨hW.1, ?_⟩; rw [hW.2]; unfold percWNl0
          rcases (by have := a0.isLt; omega : a0.val = 0 ∨ a0.val = 1) with h0 | h1
          · rw [h0, Nat.zero_mul, Nat.zero_add]
            exact (hI.wNlP1 k (by omega) hk).2.2.1.trans (by norm_num)
          · rw [h1, Nat.one_mul]; exact (hI.wNlP1 k (by omega) hk).2.2.2.1.trans (by norm_num)
      · by_cases h32 : k < 32
        · exact ⟨(h3.wNl_p0_a1 k h32).1,
            (h3.wNl_p0_a1 k h32).2.1.trans (by linarith only [percB0_le_one hk])⟩
        · have hW := h3.wNl_p1 a1 k (by omega) hk
          refine ⟨hW.1, ?_⟩; rw [hW.2]; unfold percWNl0
          rcases (by have := a1.isLt; omega : a1.val = 0 ∨ a1.val = 1) with h0 | h1
          · rw [h0, Nat.zero_mul, Nat.zero_add]
            exact (hI.wNlP1 k (by omega) hk).2.2.1.trans (by norm_num)
          · rw [h1, Nat.one_mul]; exact (hI.wNlP1 k (by omega) hk).2.2.2.1.trans (by norm_num)
    · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hWNl := updateWeightSlice_zero_xs_preserves td3 (a1.val * 64) pr.base.feats s3.head.wNl
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .nonlinear 64 (a1.val * 64) td3 pr.base.feats s3.head.betaNl s3.head.hNl s3.head.vNl).val.1
    s3.head.hNl hA1Bound hSz.2.2.2.2.2.1 hTd3F (hTd3Abs.trans (by norm_num))
    hPrFeats hWNlAll hNlU.1
  have hMH := updateMemHead_perc_detail s3.head s3.memHead pr td3
    hSz.2.2.2.2.2.2.2.1 hSz.2.2.2.2.2.2.1 hTd3F (hTd3Abs.trans (by norm_num))
    (fun i hi => by
      rw [hPrH]
      exact ⟨(h3.hCur_props i hi).1, by
        have hG := (g0Val_all_bounds i hi).2.2; linarith only [(h3.hCur_props i hi).2.1, hG]⟩)
    (fun i hi => ⟨(h3.betaMem_bound pr.base.action i hi).1,
      (h3.betaMem_bound pr.base.action i hi).2.1,
      (h3.betaMem_bound pr.base.action i hi).2.2.trans (by norm_num)⟩)
    (fun i hi => ⟨(h3.wMem_eq pr.base.action i hi).1, by
      rw [(h3.wMem_eq pr.base.action i hi).2.1]
      exact (percW0_abs_le seed pr.base.action i hi).trans (by norm_num)⟩)
  dsimp only at hMH
  rw [hRo3Def] at hMH
  have hBk := updateBankBackpropCslu_zeroObs_detail s3.sparse s3.cross s3.head.wNl pr td3 0
    le_rfl (by norm_num) hTd3F (hTd3Abs.trans (by norm_num))
    (fun u hu => hWNlAll (pr.base.action.val * 64 + u))
    hPrObs (fun i hi => by rw [hPrH]; exact (h3.hCur_props i hi).1)
    (fun u _ => ⟨by rw [hPrP u]; exact b32_zero_fin,
      fun _ _ => hPrP u, fun _ => hPrP u⟩)
    (fun u hu => ⟨(hPrQ u hu).1, fun h32 _ => (hPrQ u hu).2 h32⟩)
    ⟨hSz.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.1,
      hSz.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun k => ⟨(h3.valW_eq k).1,
      fun h256 => by rw [(h3.valW_eq k).2.1]; exact (hI.valWP0 k h256).2,
      fun _ => by rw [(h3.valW_eq k).2.1]; exact (hI.valWAll k).2.trans (by norm_num),
      (h3.valW_eq k).2.2⟩)
    (fun k => ⟨(h3.gateW_eq k).1, by rw [(h3.gateW_eq k).2]; exact (hI.gateW k).2⟩)
    (fun u _ => ⟨by rw [h3.valB_zero u]; exact b32_zero_fin,
      fun _ _ => h3.valB_zero u, fun _ => by rw [h3.valB_zero u, b32_zero_num, abs_zero],
      fun _ => h3.valB_zero u⟩)
    (fun u hu => ⟨(h3.gateB_props u hu).1,
      fun h32 _ => (h3.gateB_props u hu).2.2.1 h32,
      fun h32 => by rw [(h3.gateB_props u hu).2.2.1 h32, b32_zero_num, abs_zero],
      fun _ => (h3.gateB_props u hu).2.1.trans (by norm_num)⟩)
    h3.vSp_bound
    (fun k => by
      by_cases hk : k < 512
      · have hEq : (k / 16) * 16 + k % 16 = k := by omega
        rw [← hEq]
        have hG := h3.gwMem_eq (k / 16) (k % 16) (by omega) (by omega)
        exact ⟨hG.1, by rw [hG.2]
                        exact (hI.gateWMem (k / 16) (k % 16) (by omega) (by omega)).2.2.trans
                          (by norm_num)⟩
      · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)]
        exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
  dsimp only at hBk
  rw [hBk3Def] at hBk
  have hJP3 := computeJPrev_zeroObs_exact w s3.memHead.wMem s3.head.wNl s3.cross.gateWMem
    pr.base.pPre pr.base.qPre pr.base.action.val
    (fun idx => by
      by_cases h32 : idx < 32
      · have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
        rw [← hEq]; exact (h3.wMem_eq ⟨idx / 16, by omega⟩ (idx % 16) (by omega)).1
      · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.1]; omega)]; exact b32_zero_fin)
    (fun idx => by
      by_cases h32 : idx < 32
      · have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
        rw [← hEq, (h3.wMem_eq ⟨idx / 16, by omega⟩ (idx % 16) (by omega)).2.1]
        exact (percW0_abs_le seed ⟨idx / 16, by omega⟩ (idx % 16) (by omega)).trans (by norm_num)
      · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.1]; omega)]
        rw [b32_zero_num, abs_zero]; norm_num)
    (fun i => (hWNlAll i).1)
    (fun k => by
      by_cases hk : k < 512
      · have hEq : (k / 16) * 16 + k % 16 = k := by omega
        rw [← hEq]; exact (h3.gwMem_eq (k / 16) (k % 16) (by omega) (by omega)).1
      · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)]
        exact b32_zero_fin)
    (fun u => ⟨by rw [hPrP u]; exact b32_zero_fin, by rw [hPrP u, b32_zero_num]⟩)
  dsimp only at hJP3
  rw [hJP3Def] at hJP3
  have hRL3 := perc_step3_rec_learn seed a0 rPos s3 h3 jPrev3 td3
    (fun i hi => by
      have hJ := hJP3 i hi
      refine ⟨hJ.1, hJ.2.trans (by rw [hPrAct]; exact (h3.wMem_eq a1 i hi).2.1), fun hOdd =>
        ⟨hJ.1, hJ.2.trans (by rw [hPrAct, (h3.wMem_eq a1 i hi).2.2 hOdd, b32_zero_num])⟩⟩)
    hTd3F hTd3Bounds.1 hTd3Bounds.2
  dsimp only at hRL3
  rw [hRec1Def] at hRL3
  obtain ⟨hR1Sz, hR1Eq, hRBg, hRWg, hRVWg, hRVBg, hRBvE, hRBvO, hRWv0, hRWvE, hRWvO⟩ := hRL3
  have hRT3 := perc_step3_rec_traces seed a0 rPos s3 h3 rec1 obs3 fwdRec.1 fwdRec.2.1 fwdRec.2.2
    hR1Eq hObs3 (fun i hi => (hRecP i hi).1) (fun i hi => ⟨(hRecP i hi).2.1, (hRecP i hi).2.2.1⟩)
    rec3 hRec3Def.symm
  obtain ⟨hR3ESz, hR3Eq, hREBg, hREWg, hREBv, hREWv⟩ := hRT3
  obtain ⟨hOut1, hOutCfg, hOutRng, hOutSC, hOutGt0, hOutGt1, hOutSR, hOutHead, hOutMH, hOutSp,
    hOutCr, hOutMP, hOutMT, hOutHC, hOutPrev⟩ := hStep'
  have hEffAB : 56989 / 1000000 ≤ effA ∧ effA ≤ 6854 / 100000 := by
    constructor
    · exact le_trans (by norm_num) hEffALo
    · exact hEffAHi.trans (by norm_num)
  have hHeadWB : getB32 ro3.1.wBias a1.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s3.head.wBias a1.val)
        (getB32 s3.head.betaBias a1.val) (getB32 s3.head.hBias a1.val)
        (getB32 s3.head.vBias a1.val) .zero (getB32 qVals3 a0.val) pr.base.qVal).2.1 :=
    hHead.2.2.2.2.2.1
  have hWB1Range : 655 / 10000 ≤ rSign rPos * numerical32 (getB32 ro3.1.wBias a1.val) ∧
      rSign rPos * numerical32 (getB32 ro3.1.wBias a1.val) ≤ 673 / 10000 := by
    rw [hHeadWB]
    set wb1 := (r2a2BiasScalarStep Binary32.one (getB32 s3.head.wBias a1.val)
      (getB32 s3.head.betaBias a1.val) (getB32 s3.head.hBias a1.val)
      (getB32 s3.head.vBias a1.val) .zero (getB32 qVals3 a0.val) pr.base.qVal).2.1
    have h1 : |rSign rPos * numerical32 wb1 -
        (rSign rPos * numerical32 (getB32 s3.head.wBias a1.val) +
          effA * (rSign rPos * numerical32 td3))| ≤ 1 / 100000 := by
      have hId : rSign rPos * (numerical32 (getB32 s3.head.wBias a1.val) +
          effA * numerical32 td3) =
          rSign rPos * numerical32 (getB32 s3.head.wBias a1.val) +
          effA * (rSign rPos * numerical32 td3) := by ring
      rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact hWB1A
    have h1' := abs_le.mp h1
    constructor <;>
      nlinarith only [h1'.1, h1'.2, hEffAB.1, hEffAB.2, hTd3Bounds.1, hTd3Bounds.2,
        h3.wBias_a1.2.1, h3.wBias_a1.2.2]
  refine ⟨hOut1,
    { cfg_eq := hOutCfg.trans h3.cfg_eq
      stepCount_eq := by rw [hOutSC, h3.stepCount_eq]
      actRng_eq := hOutRng.trans hSel3R
      sigmaR_one := hOutSR
      gtAccrualP0_zero := hOutGt0
      gtAccrualP1_zero := hOutGt1
      sizes := by
        rw [hOutHead, hOutMH, hOutSp, hOutCr, hOutMP, hOutMT, hR3Eq.1, hR3Eq.2.1, hR3Eq.2.2.1,
          hR3Eq.2.2.2.1, hR3Eq.2.2.2.2.1,
          hHead.2.2.2.2.2.2.2.2.2.2.1, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hLinU.2.2.1, hNlU.2.2.1]
        exact ⟨hHead.2.1, hHead.2.2.1, hHead.2.2.2.1, hHead.2.2.2.2.1, hWLin.1, hWNl.1,
          hMH.1, hMH.2.1, hBk.1, hBk.2.1, hBk.2.2.1, hBk.2.2.2.1, hBk.2.2.2.2.1,
          hBk.2.2.2.2.2.2.1,
          hR1Sz.1, hR1Sz.2.1, hR1Sz.2.2.1, hR1Sz.2.2.2.1,
          hR3ESz.1, hR3ESz.2.1, hR3ESz.2.2.1, hR3ESz.2.2.2,
          hR1Sz.2.2.2.2.1, hR1Sz.2.2.2.2.2.1, hR1Sz.2.2.2.2.2.2.1, hR1Sz.2.2.2.2.2.2.2⟩
      mem_inIdx_eq := hInIdx.trans h3.mem_inIdx_eq
      cross_idx_eq := by rw [hOutCr, hBk.2.2.2.2.2.1, h3.cross_idx_eq]
      wBias_a0 := by
        rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a0 hA1Ne.symm).1, h3.wBias_a0]
      wBias_a1 := ⟨by rw [hOutHead, hHeadWB]; exact hWB1F,
        by rw [hOutHead]; exact hWB1Range.1, by rw [hOutHead]; exact hWB1Range.2⟩
      betaBias_a0 := by
        rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a0 hA1Ne.symm).2.1, h3.betaBias_a0]
      betaLin_init := fun i hi => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hLinU.2.1 i hi
      vLin_zero := fun i => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hLinU.2.2.2 i
      betaNl_init := fun i hi => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hNlU.2.1 i hi
      vNl_zero := fun i => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hNlU.2.2.2 i
      wLin_a0 := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1]
        have hEq := hWLin.2.2 (a0.val * 64 + k) (by
          rw [h3.wLin_a0 k hk]; split
          · right; exact perc3_wStep_num_ne_zero rPos
          · split
            · right; exact perc3_wStep_num_ne_zero rPos
            · left; rfl)
        exact hEq.trans (h3.wLin_a0 k hk)
      wLin_a1 := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1]
        have hP := hWLin.2.1 (a1.val * 64 + k)
        exact ⟨hP.1, fun h => by rw [hP.2]; exact (h3.wLin_a1 k hk).2.1 h,
          fun h => by rw [hP.2]; exact (h3.wLin_a1 k hk).2.2.1 h,
          fun h1 h2 => by rw [hP.2]; exact (h3.wLin_a1 k hk).2.2.2 h1 h2⟩
      wNl_p0_a0 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have hP := hWNl.2.1 (a0.val * 64 + u)
        exact ⟨hP.1, by rw [hP.2]; exact (h3.wNl_p0_a0 u hu).2.1,
          by rw [hP.2]; exact (h3.wNl_p0_a0 u hu).2.2⟩
      wNl_p0_a1 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have hP := hWNl.2.1 (a1.val * 64 + u)
        exact ⟨hP.1, by rw [hP.2]; exact (h3.wNl_p0_a1 u hu).2.1,
          by rw [hP.2]; exact (h3.wNl_p0_a1 u hu).2.2⟩
      wNl_p1 := fun a u hu1 hu2 => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have hP := hWNl.2.1 (a.val * 64 + u)
        exact ⟨hP.1, hP.2.trans (h3.wNl_p1 a u hu1 hu2).2⟩
      wMem_a0 := fun i hi => by
        rw [hOutMH, (hMH.2.2.1 a0 (by rw [hPrAct]; exact hA1Ne.symm) i hi).1]
        exact h3.wMem_eq a0 i hi
      wMem_a1 := fun i hi => by
        rw [hOutMH]
        have h := hMH.2.2.2 i hi; rw [hPrAct] at h
        refine ⟨h.2.2.2.1, ?_⟩
        rw [← (h3.wMem_eq a1 i hi).2.1]
        have hHB : |numerical32 (getB32 pr.prevH i)| ≤ 26 / 1000 := by
          rw [hPrH]; have hG := (g0Val_all_bounds i hi).2.2
          linarith only [(h3.hCur_props i hi).2.1, hG]
        have hB : (2 / 100) * |numerical32 td3| * |numerical32 (getB32 pr.prevH i)| +
            1 / 100000 ≤ 1 / 10000 := by
          nlinarith only [hTd3Abs, hHB, abs_nonneg (numerical32 td3),
            abs_nonneg (numerical32 (getB32 pr.prevH i))]
        exact h.2.2.2.2.1.trans hB
      betaMem_bound := fun a i hi => by
        rw [hOutMH]
        by_cases hEq : a = a1
        · rw [hEq]
          have h := hMH.2.2.2 i hi; rw [hPrAct] at h
          have hU : numerical32 (getB32 ro3.2.betaMem (a1.val * 16 + i)) ≤
              numerical32 (getB32 s3.memHead.betaMem (a1.val * 16 + i)) + 11 / 100 := h.2.2.1
          exact ⟨h.1, h.2.1, by linarith only [hU, (h3.betaMem_bound a1 i hi).2.2]⟩
        · have hA : a = a0 := by
            have hNe : a.val ≠ a1.val := fun h => hEq (Fin.ext h)
            apply Fin.ext; dsimp only [a1, otherFin2] at hNe
            have := a.isLt; have := a0.isLt; omega
          rw [hA, (hMH.2.2.1 a0 (by rw [hPrAct]; exact hA1Ne.symm) i hi).2]
          exact ⟨(h3.betaMem_bound a0 i hi).1, (h3.betaMem_bound a0 i hi).2.1,
            (h3.betaMem_bound a0 i hi).2.2.trans (by norm_num)⟩
      valW_eq := fun k => by
        rw [hOutSp]
        exact ⟨(hBk.2.2.2.2.2.2.2.1 k).1,
          (hBk.2.2.2.2.2.2.2.1 k).2.trans (h3.valW_eq k).2.1, hBk.2.2.2.2.2.2.2.2.1⟩
      gateW_eq := fun k => by
        rw [hOutSp]
        exact ⟨(hBk.2.2.2.2.2.2.2.2.2.1 k).1,
          (hBk.2.2.2.2.2.2.2.2.2.1 k).2.trans (h3.gateW_eq k).2⟩
      valB_bound := fun u hu => by
        rw [hOutSp]
        have h := hBk.2.2.2.2.2.2.2.2.2.2.2.1 u hu
        exact ⟨h.1, h.2.1, fun h32 => by linarith only [h.2.2.1 h32], h.2.2.2⟩
      gateB_props := fun u hu => by
        rw [hOutSp]
        have h := hBk.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
        refine ⟨h.1, h.2.1, fun h32 => by linarith only [h.2.2.1 h32],
          fun h32 => by rw [h.2.2.2 h32]; exact (h3.gateB_props u hu).2.1,
          fun h32 hF => by rw [h.2.2.2 h32, (h3.gateB_props u hu).2.2.2.1 h32 hF, b32_zero_num],
          fun hC => by
            rw [h.2.2.2 (by rcases hC with rfl | rfl <;> omega)]
            exact (h3.gateB_props u hu).2.2.2.2.1 hC,
          fun hM => by
            rw [h.2.2.2 (by rcases hM with rfl | rfl <;> omega)]
            exact (h3.gateB_props u hu).2.2.2.2.2 hM⟩
      vSp_bound := fun u hu => by rw [hOutSp]; exact hBk.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu
      gwMem_eq := fun u i hu hi => by
        rw [hOutCr]
        have h := hBk.2.2.2.2.2.2.2.2.2.2.1 (u * 16 + i)
        exact ⟨h.1, h.2.trans (h3.gwMem_eq u i hu hi).2⟩
      bg_props := fun i hi => by rw [hOutMP, hR3Eq.1]; exact hRBg i hi
      wg_zero := fun idx => by rw [hOutMP, hR3Eq.1]; exact hRWg idx
      vWg_zero := fun idx => by rw [hOutMT, hR3Eq.2.2.2.1]; exact hRVWg idx
      vBg_bound := fun i hi => by rw [hOutMT, hR3Eq.2.1]; exact hRVBg i hi
      bv_even := fun i hi hEv => by
        rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.1]; exact hRBvE i hi hEv
      bv_odd := fun i hi hOdd => by
        rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.1]; exact hRBvO i hi hOdd
      wv_inactive := fun u k hu hk hK0 => by
        rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.2.2.1]; exact hRWv0 u k hu hk hK0
      wv_even := fun u k hu hk hEv => by
        rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.2.2.1]; exact hRWvE u k hu hk hEv
      wv_odd := fun u k1 k2 hu hk1 hk2 hOdd hK1 hK2 => by
        rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.2.2.1]; exact hRWvO u k1 k2 hu hk1 hk2 hOdd hK1 hK2
      hCur_props := fun i hi => by
        rw [hOutHC]; exact (hRecP i hi).2.2.2
      eBg_props := fun i hi => by rw [hOutMT]; exact hREBg i hi
      eWg_zero := fun idx => by rw [hOutMT]; exact hREWg idx
      eBv_props := fun i hi => by rw [hOutMT]; exact hREBv i hi
      eWv_props := fun u k hu hk => by rw [hOutMT]; exact hREWv u k hu hk
      prev_eq := ⟨{ base := { obs := obs3, feats := fwdBank.1, pPre := fwdBank.2.1,
                              qPre := fwdBank.2.2, action := a0, qVal := getB32 qVals3 a0.val },
                    prevH := fwdRec.2.2 }, hOutPrev,
        rfl, hQ3F, hQ3Lo, hQ3Hi, hObs3,
        fun u hu => (hBankP u hu).1,
        fun u => by
          by_cases hu : u < 64
          · exact (hBankP u hu).2.1
          · unfold getB32; dsimp only
            have hSzP : fwdBank.2.1.size = 64 :=
              forwardBankCslu_pPre_size s3 obs3 fwdRec.2.2 (by rw [h3.cfg_eq]; rfl)
            rw [dite_eq_right (by omega)],
        fun u hu => ⟨(hBankP u hu).2.2.1, (hBankP u hu).2.2.2⟩,
        hOutHC.symm⟩ }⟩

end AcornVerif.V2.CsluPerceivingSteps
