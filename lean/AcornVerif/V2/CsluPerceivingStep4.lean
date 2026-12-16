module

public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluPerceivingStep4Part1
public import AcornVerif.V2.CsluPerceivingStep4a
public import AcornVerif.V2.CsluPerceivingDynPart5
public import AcornVerif.V2.CsluZeroObs
public import AcornVerif.V2.CsluPerceivingSelectPart2b
public import AcornVerif.V2.CsluPerceivingSelect
public import AcornVerif.V2.CsluPerceivingStepsPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep4

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingSteps

private theorem perc4_biasPosNeg_fin (rPos : Bool) :
    (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).Finite := by
  cases rPos <;> [exact r2a2BiasNeg1_fin; exact r2a2BiasPos1_fin]

private theorem perc4_biasPosNeg_val (rPos : Bool) :
    rSign rPos * numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) = 1 / 16 := by
  cases rPos <;> simp [rSign, r2a2BiasPos1_num, r2a2BiasNeg1_num]

private theorem perc4_wStep_fin_bound (rPos : Bool) :
    (if rPos then wStepP else wStepM).Finite ∧
    |numerical32 (if rPos then wStepP else wStepM)| ≤ 1 := by
  cases rPos
  · exact ⟨wStepM_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
  · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩

private theorem perc4_wStep_num_ne_zero (rPos : Bool) :
    numerical32 (if rPos then wStepP else wStepM) ≠ 0 := by
  cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;> norm_num

theorem perc_step4 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s4 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h4 : PercInv4 seed a0 rPos s4) :
    let w := perceivingProbeWireInterface
    let p4 :=
      perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)) Binary32.zero
    let out := Acorn.Cslu.csluWireFactory.step w s4 p4
    out.1 = otherFin2 a0 ∧ PercInv5 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let a1 := otherFin2 a0
  have hA1Ne : a1 ≠ a0 := otherFin2_ne a0
  have hA0NeVal : a1.val ≠ a0.val := fun h => hA1Ne (Fin.ext h)
  let p4 : PolyPercept w.iface :=
    perceivingProbePercept perceivingEmptyObs (singletonMask2 a1) Binary32.zero
  have hI := cslu_init_perc_props seed
  have hSz := h4.sizes
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s4.cfg
  set obs4 := (encodeObsCosted rOps s4.cfg.baseCfg p4.obs).val
  have hObs4 : ∀ i, getB32 obs4 i = .zero := fun i => by
    change getB32 (encodeObsCosted rOps s4.cfg.baseCfg perceivingEmptyObs).val i = .zero
    rw [encodeObsCosted_r2a2OpsFor_eq, h4.cfg_eq, cslu_perc_cfg_base]
    exact encodeObs_allZero _ perceivingEmptyObs rfl (fun j => by
      simp [perceivingEmptyObs, Vector.get]) i
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s4.cfg s4.mem obs4).val
  have hFwdRecEq : fwdRec =
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s4.mem obs4).val := by
    dsimp only [fwdRec]; rw [h4.cfg_eq]
  set fwdBank :=
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwdRec.2.2).val
  set qVals4 :=
    (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwdBank.1 fwdRec.2.2).val
  have hFQ := perc_step4_rec_fwd_and_q seed a0 rPos s4 h4 obs4 hObs4
  dsimp only at hFQ
  rw [← hFwdRecEq] at hFQ
  obtain ⟨hRecP, hQ4F, hQ4Lo, hQ4Hi⟩ := hFQ
  set sel4 := (@selectActionRawCosted w rOps s4.cfg.baseCfg qVals4 p4.available s4.actRng).val
  have hSel4Eq : sel4 = (@selectActionRawCosted w defaultR2A2CapOps s4.cfg.baseCfg qVals4
      p4.available s4.actRng).val := selectActionRawCosted_r2a2OpsFor_eq s4.cfg qVals4 p4.available
    s4.actRng
  have hSel4A : sel4.1 = a1 := by
    rw [hSel4Eq]; exact select_singleton2_cslu w rfl s4.cfg.baseCfg qVals4 a1 s4.actRng
      (singletonMask2 a1) (perc_singleton_allowed a1)
  have hSel4R : sel4.2 = Rng.advance 10 (csluSeedToRng seed) := by
    rw [hSel4Eq, selectActionRaw_rng, h4.actRng_eq, ← Rng.advance_add]
  have hAllow4 : p4.available.allowed[sel4.1] = true := by
    change (singletonMask2 a1).allowed[sel4.1] = true
    rw [hSel4A]; exact (perc_singleton_allowed a1 a1).mpr rfl
  have hAct4 : (if p4.available.allowed[sel4.1] = true then sel4.1 else p4.available.firstLegal) =
      a1 := by rw [ite_eq_left hAllow4, hSel4A]
  obtain ⟨pr, hPrSome, hPrAct, hPrQF, hPrQLo, hPrQHi, hPrObs, hPrFeats, hPrP, hPrQ, hPrH⟩ :=
    h4.prev_eq
  have hRewAd : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hRN : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg
      Binary32.one .zero = (Binary32.one, .zero) := by
    unfold applyRewNorm; dsimp only
    rw [ite_eq_left (by decide)]
  have hRn4 : applyRewNorm rOps s4.cfg.baseCfg s4.sigmaR
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p4.reward) = (Binary32.one, .zero) := by
    dsimp only [rOps]; rw [h4.cfg_eq, h4.sigmaR_one]
    change applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg
      Binary32.one (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps .zero) = (Binary32.one, .zero)
    rw [hRewAd]; exact hRN
  have hWB0F : (getB32 s4.head.wBias a0.val).Finite := by
    rw [h4.wBias_a0]; exact perc4_biasPosNeg_fin rPos
  have hWB0Old : rSign rPos * numerical32 (getB32 s4.head.wBias a0.val) = 1 / 16 := by
    rw [h4.wBias_a0]; exact perc4_biasPosNeg_val rPos
  have hBias := r2a2BiasScalarStep_from_one_bounds w
    (getB32 s4.head.wBias a0.val) (getB32 s4.head.betaBias a0.val)
    (getB32 s4.head.hBias a0.val) (getB32 s4.head.vBias a0.val)
    .zero (getB32 qVals4 a1.val) pr.base.qVal hWB0F
    (by
      have h1 : |rSign rPos * numerical32 (getB32 s4.head.wBias a0.val)| =
          |numerical32 (getB32 s4.head.wBias a0.val)| := by rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, hWB0Old]; norm_num)
    (by rw [h4.betaBias_a0]; exact r2a2BetaBiasInit_fin)
    (by rw [h4.betaBias_a0]; exact r2a2BetaBiasInit_bounds_s.1)
    (by rw [h4.betaBias_a0]; exact r2a2BetaBiasInit_bounds_s.2.1)
    (Or.inl rfl) hQ4F (by
      have h1 : |rSign rPos * numerical32 (getB32 qVals4 a1.val)| =
          |numerical32 (getB32 qVals4 a1.val)| := by rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [hQ4Lo, hQ4Hi])
    hPrQF (by
      have h1 : |rSign rPos * numerical32 pr.base.qVal| = |numerical32 pr.base.qVal| := by
        rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [hPrQLo, hPrQHi])
    (dLo := 0) (dHi := 0) (by norm_num) (by norm_num)
    (by rw [h4.betaBias_a0]; linarith) (by rw [h4.betaBias_a0]; linarith)
  dsimp only at hBias
  obtain ⟨_, hTd4F, hTd4E, hWB0NewF, _, _, _, _, _, _, effA, hEffALo, _, hEffAHi, hWB0A⟩ := hBias
  set td4 := (admit32 (Binary32.zero.add
    ((defaultGamma.mul (getB32 qVals4 a1.val)).sub pr.base.qVal))).project ⟨0x43800000⟩
  have hTd4Bounds : -(78 / 10000) ≤ rSign rPos * numerical32 td4 ∧
      rSign rPos * numerical32 td4 ≤ 26 / 10000 := by
    have h1 : |rSign rPos * numerical32 td4 -
        ((15938355 / 16777216) * (rSign rPos * numerical32 (getB32 qVals4 a1.val)) -
          rSign rPos * numerical32 pr.base.qVal)| ≤ 1 / 100000 := by
      have hId : rSign rPos * (numerical32 Binary32.zero + (15938355 / 16777216) *
          numerical32 (getB32 qVals4 a1.val) - numerical32 pr.base.qVal) =
          (15938355 / 16777216) * (rSign rPos * numerical32 (getB32 qVals4 a1.val)) -
            rSign rPos * numerical32 pr.base.qVal := by rw [b32_zero_num, zero_add]; ring
      rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact hTd4E
    have h1' := abs_le.mp h1
    constructor <;> linarith only [h1'.1, h1'.2, hQ4Lo, hQ4Hi, hPrQLo, hPrQHi]
  have hTd4AbsTight : |numerical32 td4| ≤ 78 / 10000 := by
    have h1 : |rSign rPos * numerical32 td4| = |numerical32 td4| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_le]; constructor <;> linarith only [hTd4Bounds.1, hTd4Bounds.2]
  have hTd4Abs : |numerical32 td4| ≤ 81 / 10000 := hTd4AbsTight.trans (by norm_num)
  have hInIdx := cslu_step_noGt_perc_inIdx s4 p4 h4.cfg_eq (by rw [h4.stepCount_eq]; omega)
    h4.gtAccrualP0_zero h4.gtAccrualP1_zero
  obtain ⟨ro4, hRo4Def⟩ : ∃ x,
      (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s4.head s4.memHead pr td4).val =
        x := ⟨_, rfl⟩
  obtain ⟨st4Bk, hBk4Def⟩ : ∃ x,
      (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s4.sparse s4.cross s4.head.wNl
        pr td4).val = x := ⟨_, rfl⟩
  obtain ⟨jPrev4, hJP4Def⟩ : ∃ x,
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s4.memHead.wMem s4.head.wNl
        s4.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val = x := ⟨_, rfl⟩
  obtain ⟨rec1, hRec1Def⟩ : ∃ x,
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s4.mem jPrev4 td4).val = x :=
    ⟨_, rfl⟩
  obtain ⟨rec3, hRec3Def⟩ : ∃ x,
      (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec1 obs4
        fwdRec.1 fwdRec.2.1 fwdRec.2.2).val = x := ⟨_, rfl⟩
  have hTd4S : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.zero.add ((cfg.baseCfg.gamma.mul (getB32 qVals4 a1.val)).sub pr.base.qVal))).project
        Acorn.Cslu.defaultTdClip = td4 := by
    dsimp only [td4, cfg]; rw [cslu_perc_cfg_base, cfgForWire_gamma]; rfl
  have hStep' :
      let out := Acorn.Cslu.csluWireFactory.step w s4 p4
      out.1 = a1 ∧ out.2.cfg = s4.cfg ∧ out.2.actRng = sel4.2 ∧
      out.2.stepCount = s4.stepCount + 1 ∧ out.2.gtAccrualP0 = .zero ∧
      out.2.gtAccrualP1 = .zero ∧ out.2.sigmaR = Binary32.one ∧
      out.2.head = ro4.1 ∧ out.2.memHead = ro4.2 ∧ out.2.sparse = st4Bk.1 ∧
      out.2.cross = st4Bk.2 ∧ out.2.mem.params = rec3.params ∧ out.2.mem.dyn.hCur = fwdRec.2.2 := by
    set st2 := (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps
      { s4 with actRng := sel4.2, sigmaR := Binary32.one } pr .zero
      (getB32 qVals4 a1.val)).val
    set rc3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      st2.cfg st2.mem obs4 fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
    have hStep0 := cslu_step_noGt_perc_some s4 p4 h4.cfg_eq (by rw [h4.stepCount_eq]; omega)
      h4.gtAccrualP0_zero h4.gtAccrualP1_zero obs4 fwdRec fwdBank qVals4 sel4 a1 pr
      (Binary32.one, .zero) st2 rc3 rfl rfl rfl rfl rfl hAct4 hPrSome hRn4 rfl rfl
    dsimp only at hStep0 ⊢
    have hSt2Fields : st2.cfg = cfg ∧ st2.sigmaR = Binary32.one ∧ st2.head = ro4.1 ∧
        st2.memHead = ro4.2 ∧ st2.sparse = st4Bk.1 ∧ st2.cross = st4Bk.2 ∧ st2.mem = rec1 := by
      have hF := learnFromPrevCslu_fields
        { s4 with actRng := sel4.2, sigmaR := Binary32.one } pr .zero
        (getB32 qVals4 a1.val) td4 jPrev4 ro4 st4Bk rec1
        (by dsimp only; rw [h4.cfg_eq]; exact hTd4S)
        (by dsimp only; rw [h4.cfg_eq]; exact hRo4Def)
        (by dsimp only; rw [h4.cfg_eq]; exact hBk4Def)
        (by dsimp only; rw [h4.cfg_eq]; exact hJP4Def)
        (by dsimp only; rw [h4.cfg_eq]; exact hRec1Def)
      exact ⟨hF.1.trans h4.cfg_eq, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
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
      hStep0.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hHead := updateReadout_perc_head_fields s4.head s4.memHead pr Binary32.one .zero
    (getB32 qVals4 a1.val) hSz.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
  dsimp only at hHead
  rw [hRewAd, hRN, hTd4S, hRo4Def, hPrAct] at hHead
  have hA0Bound : a0.val * 64 + 64 ≤ 128 := by have := a0.isLt; omega
  have hLinU := updateBlockBetas_signedZero_xs (Config.forWire perceivingProbeWireInterface)
    .linear 64 (a0.val * 64) 128 td4 pr.base.obs s4.head.betaLin s4.head.hLin s4.head.vLin
    hA0Bound (fun i _ => Or.inl (hPrObs i)) h4.betaLin_init h4.vLin_zero
    (cfgForWire_betaMin w) (cfgForWire_betaMaxLin w) (Or.inl (cfgForWire_etaLin w))
  have hWLinAll : ∀ i,
      (getB32 s4.head.wLin i).Finite ∧ |numerical32 (getB32 s4.head.wLin i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [h4.wLin_a0 k hk]; split
        · exact perc4_wStep_fin_bound rPos
        · split
          · exact perc4_wStep_fin_bound rPos
          · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
      · have hW := h4.wLin_a1 k hk; refine ⟨hW.1, ?_⟩
        by_cases h32 : 32 ≤ k ∧ k < 36
        · have h1 := abs_le.mp (hW.2.1 h32); have hC := cPos32_bounds_p
          have hP : |-rSign rPos * numerical32 cPos32 / 512| ≤ 1 / 2 := by
            rw [abs_div, abs_mul, abs_neg, rSign_abs, one_mul,
              abs_of_nonneg (by linarith only [hC.1]), abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
            linarith only [hC.2]
          have hP' := abs_le.mp hP
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
        · by_cases h48 : 48 ≤ k ∧ k < 52
          · have h1 := abs_le.mp (hW.2.2.1 h48); have hC := cPos32_bounds_p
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
  have hWLin := updateWeightSlice_zero_xs_preserves td4 (a0.val * 64) pr.base.obs s4.head.wLin
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .linear 64 (a0.val * 64) td4 pr.base.obs s4.head.betaLin s4.head.hLin s4.head.vLin).val.1
    s4.head.hLin hA0Bound hSz.2.2.2.2.1 hTd4F (hTd4Abs.trans (by norm_num))
    (fun i _ => Or.inl (hPrObs i)) hWLinAll hLinU.1
  have hNlU := updateBlockBetas_signedZero_xs (Config.forWire perceivingProbeWireInterface)
    .nonlinear 64 (a0.val * 64) 128 td4 pr.base.feats s4.head.betaNl s4.head.hNl s4.head.vNl
    hA0Bound hPrFeats h4.betaNl_init h4.vNl_zero
    (cfgForWire_betaMin w) (cfgForWire_betaMaxNl w) (Or.inr (cfgForWire_etaNl w))
  have hWNlAll : ∀ i, (getB32 s4.head.wNl i).Finite ∧ |numerical32 (getB32 s4.head.wNl i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · by_cases h32 : k < 32
        · exact ⟨(h4.wNl_p0_a0 k h32).1,
            (h4.wNl_p0_a0 k h32).2.1.trans (by linarith only [percB0_le_one hk])⟩
        · have hW := h4.wNl_p1 a0 k (by omega) hk; refine ⟨hW.1, ?_⟩
          rw [hW.2]; unfold percWNl0
          rcases (by have := a0.isLt; omega : a0.val = 0 ∨ a0.val = 1) with h0 | h1
          · rw [h0, Nat.zero_mul, Nat.zero_add]
            exact (hI.wNlP1 k (by omega) hk).2.2.1.trans (by norm_num)
          · rw [h1, Nat.one_mul]; exact (hI.wNlP1 k (by omega) hk).2.2.2.1.trans (by norm_num)
      · by_cases h32 : k < 32
        · exact ⟨(h4.wNl_p0_a1 k h32).1,
            (h4.wNl_p0_a1 k h32).2.1.trans (by linarith only [percB0_le_one hk])⟩
        · have hW := h4.wNl_p1 a1 k (by omega) hk; refine ⟨hW.1, ?_⟩
          rw [hW.2]; unfold percWNl0
          rcases (by have := a1.isLt; omega : a1.val = 0 ∨ a1.val = 1) with h0 | h1
          · rw [h0, Nat.zero_mul, Nat.zero_add]
            exact (hI.wNlP1 k (by omega) hk).2.2.1.trans (by norm_num)
          · rw [h1, Nat.one_mul]; exact (hI.wNlP1 k (by omega) hk).2.2.2.1.trans (by norm_num)
    · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hWNl := updateWeightSlice_zero_xs_preserves td4 (a0.val * 64) pr.base.feats s4.head.wNl
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .nonlinear 64 (a0.val * 64) td4 pr.base.feats s4.head.betaNl s4.head.hNl s4.head.vNl).val.1
    s4.head.hNl hA0Bound hSz.2.2.2.2.2.1 hTd4F (hTd4Abs.trans (by norm_num))
    hPrFeats hWNlAll hNlU.1
  have hMH := updateMemHead_perc_detail s4.head s4.memHead pr td4
    hSz.2.2.2.2.2.2.2.1 hSz.2.2.2.2.2.2.1 hTd4F (hTd4Abs.trans (by norm_num))
    (fun i hi => by
      rw [hPrH]; have hG := g0Val_all_bounds i hi
      have hQuad : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
      exact ⟨(h4.hCur_props i hi).1, by linarith only [(h4.hCur_props i hi).2.1, hQuad, hG.2.2]⟩)
    (fun i hi => ⟨(h4.betaMem_bound pr.base.action i hi).1,
      (h4.betaMem_bound pr.base.action i hi).2.1,
      (h4.betaMem_bound pr.base.action i hi).2.2.trans (by norm_num)⟩)
    (fun i hi => by
      rw [hPrAct]
      exact ⟨(h4.wMem_a0 i hi).1, by
        rw [(h4.wMem_a0 i hi).2.1]; exact (percW0_abs_le seed a0 i hi).trans (by norm_num)⟩)
  dsimp only at hMH
  rw [hRo4Def] at hMH
  have hBk := updateBankBackpropCslu_zeroObs_detail s4.sparse s4.cross s4.head.wNl pr td4
    (96 / 10000) (by norm_num) le_rfl hTd4F (hTd4Abs.trans (by norm_num))
    (fun u hu => hWNlAll (pr.base.action.val * 64 + u)) hPrObs
    (fun i hi => by rw [hPrH]; exact (h4.hCur_props i hi).1)
    (fun u _ => ⟨by rw [hPrP u]; exact b32_zero_fin,
      fun _ _ => hPrP u, fun _ => hPrP u⟩)
    (fun u hu => ⟨(hPrQ u hu).1, fun h32 _ => (hPrQ u hu).2 h32⟩)
    ⟨hSz.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun k => ⟨(h4.valW_eq k).1,
      fun hk => by rw [(h4.valW_eq k).2.1]; exact (hI.valWP0 k hk).2,
      fun _ => by rw [(h4.valW_eq k).2.1]; exact (hI.valWAll k).2.trans (by norm_num),
      (h4.valW_eq k).2.2⟩)
    (fun k => ⟨(h4.gateW_eq k).1, by rw [(h4.gateW_eq k).2]; exact (hI.gateW k).2⟩)
    h4.valB_bound
    (fun u hu => ⟨(h4.gateB_props u hu).1, (h4.gateB_props u hu).2.1, (h4.gateB_props u hu).2.2.1,
      fun h32 => ((h4.gateB_props u hu).2.2.2.1 h32).trans (by norm_num)⟩)
    h4.vSp_bound
    (fun k => by
      by_cases hk : k < 512
      · have hEq : (k / 16) * 16 + k % 16 = k := by omega
        rw [← hEq]
        exact ⟨(h4.gwMem_eq (k / 16) (k % 16) (by omega) (by omega)).1, by
          rw [(h4.gwMem_eq (k / 16) (k % 16) (by omega) (by omega)).2]
          exact (hI.gateWMem (k / 16) (k % 16) (by omega) (by omega)).2.2.trans (by norm_num)⟩
      · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)]
        exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
  dsimp only at hBk
  rw [hBk4Def] at hBk
  have hWMemAll : ∀ idx, (getB32 s4.memHead.wMem idx).Finite ∧
      |numerical32 (getB32 s4.memHead.wMem idx)| ≤ 1 := by
    intro idx
    by_cases h32 : idx < 32
    · have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
      let a : Fin 2 := ⟨idx / 16, by omega⟩
      have hAEq : a.val * 16 + idx % 16 = idx := hEq
      rw [← hAEq]
      rcases fin2_eq_or_eq_other a0 a with hAEq0 | hAEq1
      · rw [hAEq0]
        exact ⟨(h4.wMem_a0 (idx % 16) (by omega)).1, by
          rw [(h4.wMem_a0 (idx % 16) (by omega)).2.1]
          exact (percW0_abs_le seed a0 (idx % 16) (by omega)).trans (by norm_num)⟩
      · rw [hAEq1]
        exact ⟨(h4.wMem_a1 (idx % 16) (by omega)).1, by
          have h1 := abs_sub_abs_le_abs_sub
            (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + idx % 16)))
            (percW0 seed a1 (idx % 16))
          linarith only [h1, (h4.wMem_a1 (idx % 16) (by omega)).2,
            percW0_abs_le seed a1 (idx % 16) (by omega)]⟩
    · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hJP4 := computeJPrev_zeroObs_exact w s4.memHead.wMem s4.head.wNl s4.cross.gateWMem
    pr.base.pPre pr.base.qPre pr.base.action.val (fun idx => (hWMemAll idx).1)
    (fun idx => (hWMemAll idx).2.trans (by norm_num)) (fun i => (hWNlAll i).1)
    (fun k => by
      by_cases hk : k < 512
      · have hEq : (k / 16) * 16 + k % 16 = k := by omega
        rw [← hEq]; exact (h4.gwMem_eq (k / 16) (k % 16) (by omega) (by omega)).1
      · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)]
        exact b32_zero_fin)
    (fun u => ⟨by rw [hPrP u]; exact b32_zero_fin, by rw [hPrP u, b32_zero_num]⟩)
  dsimp only at hJP4
  rw [hJP4Def] at hJP4
  have hRL4 := perc_step4_rec_learn seed a0 rPos s4 h4 jPrev4 td4
    (fun i hi => by
      have hJ := hJP4 i hi
      refine ⟨hJ.1, hJ.2.trans (by rw [hPrAct]; exact (h4.wMem_a0 i hi).2.1), fun hOdd =>
        ⟨hJ.1, hJ.2.trans (by rw [hPrAct, (h4.wMem_a0 i hi).2.2 hOdd, b32_zero_num])⟩⟩)
    hTd4F hTd4Abs
  dsimp only at hRL4
  rw [hRec1Def] at hRL4
  obtain ⟨hR1Sz, hRBg, hRWg, hRBvE, hRBvO, hRWv0, hRWvE, hRWvO⟩ := hRL4
  have hAdvP : rec3.params = rec1.params := by
    rw [← hRec3Def]; unfold Acorn.Cslu.recAdvanceTracesCosted
    simp only [costedBind_val, CostedWith.op_val]
  obtain ⟨hOut1, hOutCfg, hOutRng, hOutSC, hOutGt0, hOutGt1, hOutSR, hOutHead, hOutMH, hOutSp,
    hOutCr, hOutMP, hOutHC⟩ := hStep'
  have hEffAB : 56989 / 1000000 ≤ effA ∧ effA ≤ 6854 / 100000 :=
    ⟨le_trans (by norm_num) hEffALo, hEffAHi.trans (by norm_num)⟩
  have hHeadWB : getB32 ro4.1.wBias a0.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s4.head.wBias a0.val)
        (getB32 s4.head.betaBias a0.val) (getB32 s4.head.hBias a0.val)
        (getB32 s4.head.vBias a0.val) .zero (getB32 qVals4 a1.val) pr.base.qVal).2.1 :=
    hHead.2.2.2.2.2.1
  have hWB0Range : 619 / 10000 ≤ rSign rPos * numerical32 (getB32 ro4.1.wBias a0.val) ∧
      rSign rPos * numerical32 (getB32 ro4.1.wBias a0.val) ≤ 627 / 10000 := by
    rw [hHeadWB]
    set wb0 := (r2a2BiasScalarStep Binary32.one (getB32 s4.head.wBias a0.val)
      (getB32 s4.head.betaBias a0.val) (getB32 s4.head.hBias a0.val)
      (getB32 s4.head.vBias a0.val) .zero (getB32 qVals4 a1.val) pr.base.qVal).2.1
    have h1 : |rSign rPos * numerical32 wb0 - (1 / 16 + effA * (rSign rPos * numerical32 td4))| ≤
        1 / 100000 := by
      have hId : rSign rPos * (numerical32 (getB32 s4.head.wBias a0.val) +
          effA * numerical32 td4) = 1 / 16 + effA * (rSign rPos * numerical32 td4) := by
        rw [mul_add, hWB0Old]; ring
      rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact hWB0A
    have h1' := abs_le.mp h1
    constructor <;>
      nlinarith only [h1'.1, h1'.2, hEffAB.1, hEffAB.2, hTd4Bounds.1, hTd4Bounds.2]
  have hWLinExact : ∀ k, k < 64 →
      getB32 ro4.1.wLin (a0.val * 64 + k) = getB32 s4.head.wLin (a0.val * 64 + k) := fun k hk => by
    rw [hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1]
    refine hWLin.2.2 (a0.val * 64 + k) ?_
    rw [h4.wLin_a0 k hk]; split
    · right; exact perc4_wStep_num_ne_zero rPos
    · split
      · right; exact perc4_wStep_num_ne_zero rPos
      · left; rfl
  refine ⟨hOut1,
    { cfg_eq := hOutCfg.trans h4.cfg_eq
      stepCount_eq := by rw [hOutSC, h4.stepCount_eq]
      actRng_eq := hOutRng.trans hSel4R
      sigmaR_one := hOutSR
      gtAccrualP0_zero := hOutGt0
      gtAccrualP1_zero := hOutGt1
      sizes := by
        rw [hOutHead, hOutMH, hOutSp, hOutCr, hOutMP, hAdvP,
          hHead.2.2.2.2.2.2.2.2.2.2.1, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hLinU.2.2.1, hNlU.2.2.1]
        exact ⟨hHead.2.1, hWLin.1, hWNl.1, hMH.1,
          hBk.1, hBk.2.1, hBk.2.2.1, hBk.2.2.2.1, hBk.2.2.2.2.2.2.1,
          hR1Sz.1, hR1Sz.2.1, hR1Sz.2.2.1, hR1Sz.2.2.2⟩
      mem_inIdx_eq := hInIdx.trans h4.mem_inIdx_eq
      cross_idx_eq := by rw [hOutCr, hBk.2.2.2.2.2.1, h4.cross_idx_eq]
      wBias_a0 := ⟨by rw [hOutHead, hHeadWB]; exact hWB0NewF,
        by rw [hOutHead]; exact hWB0Range.1, by rw [hOutHead]; exact hWB0Range.2⟩
      wBias_a1 := by
        rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a1 hA1Ne).1]; exact h4.wBias_a1
      wLin_a0 := fun k hk => by rw [hOutHead, hWLinExact k hk]; exact h4.wLin_a0 k hk
      wLin_a1 := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1]
        have hP := hWLin.2.1 (a1.val * 64 + k)
        have hOld := h4.wLin_a1 k hk; rw [hP.2]
        exact ⟨hP.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2⟩
      wNl_p0_a0 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have hP := hWNl.2.1 (a0.val * 64 + u)
        have hOld := h4.wNl_p0_a0 u hu; rw [hP.2]
        exact ⟨hP.1, hOld.2.1, hOld.2.2⟩
      wNl_p0_a1 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have hP := hWNl.2.1 (a1.val * 64 + u)
        have hOld := h4.wNl_p0_a1 u hu; rw [hP.2]
        exact ⟨hP.1, hOld.2.1, hOld.2.2⟩
      wNl_p1 := fun a u hu1 hu2 => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have hP := hWNl.2.1 (a.val * 64 + u)
        exact ⟨hP.1, hP.2.trans (h4.wNl_p1 a u hu1 hu2).2⟩
      wMem_a0 := fun i hi => by
        rw [hOutMH]
        have h := hMH.2.2.2 i hi; rw [hPrAct] at h
        refine ⟨h.2.2.2.1, ?_⟩
        rw [← (h4.wMem_a0 i hi).2.1]
        have hHB : |numerical32 (getB32 pr.prevH i)| ≤ 64 / 1000 := by
          rw [hPrH]; have hG := g0Val_all_bounds i hi
          have hQuad : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by
            nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
          linarith only [(h4.hCur_props i hi).2.1, hQuad, hG.2.2]
        have hB : (2 / 100) * |numerical32 td4| * |numerical32 (getB32 pr.prevH i)| +
            1 / 100000 ≤ 2 / 100000 := by
          have hMul := mul_le_mul hTd4AbsTight hHB (abs_nonneg _) (by norm_num)
          rw [mul_assoc]; linarith only [hMul]
        exact h.2.2.2.2.1.trans hB
      wMem_a1 := fun i hi => by
        rw [hOutMH, (hMH.2.2.1 a1 (by rw [hPrAct]; exact hA1Ne) i hi).1]
        exact h4.wMem_a1 i hi
      valW_eq := fun k => by
        rw [hOutSp]
        exact ⟨(hBk.2.2.2.2.2.2.2.1 k).1,
          (hBk.2.2.2.2.2.2.2.1 k).2.trans (h4.valW_eq k).2.1, hBk.2.2.2.2.2.2.2.2.1⟩
      gateW_eq := fun k => by
        rw [hOutSp]
        exact ⟨(hBk.2.2.2.2.2.2.2.2.2.1 k).1,
          (hBk.2.2.2.2.2.2.2.2.2.1 k).2.trans (h4.gateW_eq k).2⟩
      valB_bound := fun u hu => by
        rw [hOutSp]
        have h := hBk.2.2.2.2.2.2.2.2.2.2.2.1 u hu
        exact ⟨h.1, h.2.1, fun h32 => by linarith only [h.2.2.1 h32], h.2.2.2⟩
      gateB_props := fun u hu => by
        rw [hOutSp]
        have h := hBk.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
        refine ⟨h.1, h.2.1, fun h32 => by linarith only [h.2.2.1 h32],
          fun h32 => by rw [h.2.2.2 h32]; exact (h4.gateB_props u hu).2.2.2.1 h32,
          fun h32 hF => by rw [h.2.2.2 h32]; exact (h4.gateB_props u hu).2.2.2.2.1 h32 hF,
          fun hC => by
            rw [h.2.2.2 (by rcases hC with rfl | rfl <;> omega)]
            exact (h4.gateB_props u hu).2.2.2.2.2.1 hC,
          fun hM => by
            rw [h.2.2.2 (by rcases hM with rfl | rfl <;> omega)]
            exact (h4.gateB_props u hu).2.2.2.2.2.2 hM⟩
      gwMem_eq := fun u i hu hi => by
        rw [hOutCr]
        exact ⟨(hBk.2.2.2.2.2.2.2.2.2.2.1 (u * 16 + i)).1,
          (hBk.2.2.2.2.2.2.2.2.2.2.1 (u * 16 + i)).2.trans (h4.gwMem_eq u i hu hi).2⟩
      bg_props := fun i hi => by rw [hOutMP, hAdvP]; exact hRBg i hi
      wg_zero := fun idx => by rw [hOutMP, hAdvP]; exact hRWg idx
      bv_even := fun i hi hEv => by rw [hOutMP, hAdvP]; exact hRBvE i hi hEv
      bv_odd := fun i hi hOdd => by rw [hOutMP, hAdvP]; exact hRBvO i hi hOdd
      wv_inactive := fun u k hu hk h0 => by rw [hOutMP, hAdvP]; exact hRWv0 u k hu hk h0
      wv_even := fun u k hu hk hEv => by rw [hOutMP, hAdvP]; exact hRWvE u k hu hk hEv
      wv_odd := fun u k1 k2 hu hk1 hk2 hOdd h1 h2 => by
        rw [hOutMP, hAdvP]; exact hRWvO u k1 k2 hu hk1 hk2 hOdd h1 h2
      hCur_props := fun i hi => by rw [hOutHC]; exact hRecP i hi }⟩

end AcornVerif.V2.CsluPerceivingStep4
