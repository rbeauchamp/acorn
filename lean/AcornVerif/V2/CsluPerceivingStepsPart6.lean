module

public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluPerceivingStepsPart6a
public import AcornVerif.V2.CsluPerceivingStepsPart1
public import AcornVerif.V2.CsluPerceivingStepsPart2
public import AcornVerif.V2.CsluPerceivingStepsPart5b
public import AcornVerif.V2.CsluPerceivingStepsPart5c
public import AcornVerif.V2.CsluPerceivingStepsPart5
public import AcornVerif.V2.CsluPerceivingDynPart5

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

theorem perc_step2 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2) :
    let w := perceivingProbeWireInterface
    let rew := if rPos then Binary32.one else perceivingNegOne32
    let p2 := perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)) rew
    let out := Acorn.Cslu.csluWireFactory.step w s2 p2
    out.1 = otherFin2 a0 ∧ PercInv3 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let cfg := Acorn.Cslu.Config.forWire w
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg
  let a1 := otherFin2 a0
  let rew : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  let p2 : PolyPercept w.iface :=
    perceivingProbePercept perceivingEmptyObs (singletonMask2 a1) rew
  have hI := cslu_init_perc_props seed
  have hSz := h2.sizes
  have hA1Ne : a1 ≠ a0 := otherFin2_ne a0
  have hA0Out64 : ∀ k, k < 64 →
      a0.val * 64 + k < a1.val * 64 ∨ a1.val * 64 + 64 ≤ a0.val * 64 + k := fun k hk => by
    have h1v := a0.isLt; have h2v := a1.isLt
    have hNe : a0.val ≠ a1.val := fun h => hA1Ne.symm (Fin.ext h)
    omega
  set obs2 := (encodeObsCosted rOps s2.cfg.baseCfg p2.obs).val
  have hObs2 : ∀ i, getB32 obs2 i = .zero :=
    encodeObs_allZero s2.cfg.baseCfg p2.obs rfl (fun j => by
      simp [p2, perceivingProbePercept, perceivingEmptyObs, Vector.get])
  have hFQ := perc_step2_rec_fwd_and_q seed a0 rPos s2 h2 obs2 hObs2
  obtain ⟨hRecP, hBankP, hQ2F, hQ2Lo, hQ2Hi⟩ := hFQ
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s2.cfg s2.mem obs2).val
  have hFwdRecEq : fwdRec = (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg
      s2.mem obs2).val := by dsimp only [fwdRec, cfg]; rw [h2.cfg_eq]
  rw [← hFwdRecEq] at hRecP hBankP hQ2F hQ2Lo hQ2Hi
  set fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
    fwdRec.2.2).val
  set qVals2 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwdBank.1
    fwdRec.2.2).val
  set sel2 := (@selectActionRawCosted w rOps s2.cfg.baseCfg qVals2 p2.available s2.actRng).val
  have hSel2Eq : sel2 = (@selectActionRawCosted w defaultR2A2CapOps s2.cfg.baseCfg qVals2
      p2.available s2.actRng).val :=
    selectActionRawCosted_r2a2OpsFor_eq s2.cfg qVals2 p2.available s2.actRng
  have hSel2A : sel2.1 = a1 := by
    rw [hSel2Eq]
    exact select_singleton2_cslu w rfl s2.cfg.baseCfg qVals2 a1 s2.actRng
      (singletonMask2 a1) (perc_singleton_allowed a1)
  have hSel2R : sel2.2 = Rng.advance 6 (csluSeedToRng seed) := by
    rw [hSel2Eq, selectActionRaw_rng, h2.actRng_eq]
    exact (Rng.advance_add 4 2 _).symm
  have hAllow2 : p2.available.allowed[sel2.1] = true := by
    have hA := (perc_singleton_allowed a1 a1).mpr rfl
    change (singletonMask2 a1).allowed[sel2.1] = true
    rw [hSel2A]; exact hA
  have hAct2 : (if p2.available.allowed[sel2.1] = true then sel2.1 else p2.available.firstLegal) =
      a1 := by rw [ite_eq_left hAllow2, hSel2A]
  obtain ⟨pr, hPrSome, hPrAct, hPrQ0, hPrObs, hPrFM, hPrFB, hPrFP1, hPrP1, hPrQ1, hPrH⟩ :=
    h2.prev_eq
  have hRewAd : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew = rew := perc1_rew_admit rPos
  have hRewCases : rew = .zero ∨ rew = Binary32.one ∨ rew = Binary32.one.negate :=
    perc1_rew_cases rPos
  have hRN : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg
      Binary32.one rew = (Binary32.one, rew) := by
    have hOps : ∀ (c : Acorn.Cslu.Config) (bcfg : Config),
        applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c) bcfg
        Binary32.one rew = applyRewNorm defaultR2A2CapOps bcfg Binary32.one rew := by
      intro c bcfg
      unfold applyRewNorm maxEmaUpdate maxEmaNorm admitOp Acorn.Cslu.r2a2OpsFor
        defaultR2A2CapOps Acorn.Cslu.defaultCsluOps
      rfl
    rw [hOps cfg cfg.baseCfg]
    exact perc1_rew_rn rPos cfg.baseCfg rfl rfl rfl
  have hRn2 : applyRewNorm rOps s2.cfg.baseCfg s2.sigmaR
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p2.reward) = (Binary32.one, rew) := by
    dsimp only [rOps]; rw [h2.cfg_eq, h2.sigmaR_one]
    change applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg
      Binary32.one (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew) = (Binary32.one, rew)
    rw [hRewAd]; exact hRN
  have hBias := r2a2BiasScalarStep_from_one_bounds w .zero r2a2BetaBiasInitConst .zero .zero
    rew (getB32 qVals2 a1.val) pr.base.qVal
    b32_zero_fin (by rw [b32_zero_num, abs_zero]; norm_num)
    r2a2BetaBiasInit_fin r2a2BetaBiasInit_bounds_s.1 r2a2BetaBiasInit_bounds_s.2.1
    hRewCases hQ2F (by
      have h1 : |rSign rPos * numerical32 (getB32 qVals2 a1.val)| =
          |numerical32 (getB32 qVals2 a1.val)| := by rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [hQ2Lo, hQ2Hi])
    hPrQ0.1 (by rw [hPrQ0.2, abs_zero]; norm_num)
    (dLo := 0) (dHi := 0) (by norm_num) (by norm_num) (by linarith) (by linarith)
  dsimp only at hBias
  obtain ⟨_, hTd2F, hTd2E, hWB1F, hBB1F, _, _, _, hBB1Eq, _, effA, _, hEffA0, _, hWB1A⟩ :=
    hBias
  set td2 :=
    (admit32 (rew.add ((defaultGamma.mul (getB32 qVals2 a1.val)).sub pr.base.qVal))).project
      ⟨0x43800000⟩
  have hRewNum : numerical32 rew = rSign rPos := perc1_rew_val rPos
  have hTd2Bounds : 99505 / 100000 ≤ rSign rPos * numerical32 td2 ∧
      rSign rPos * numerical32 td2 ≤ 1001 / 1000 := by
    have h1 : |rSign rPos * numerical32 td2 -
        (1 + (15938355 / 16777216) * (rSign rPos * numerical32 (getB32 qVals2 a1.val)))| ≤
        1 / 100000 := by
      have hSq := rSign_sq rPos
      have hId : rSign rPos * (numerical32 rew + (15938355 / 16777216) *
          numerical32 (getB32 qVals2 a1.val) - numerical32 pr.base.qVal) =
          1 + (15938355 / 16777216) * (rSign rPos * numerical32 (getB32 qVals2 a1.val)) := by
        rw [hRewNum, hPrQ0.2, sub_zero, mul_add, hSq]; ring
      rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact hTd2E
    have h1' := abs_le.mp h1
    constructor <;> linarith only [h1'.1, h1'.2, hQ2Lo, hQ2Hi]
  have hTd2Abs : |numerical32 td2| ≤ 101 / 100 := by
    have h1 : |rSign rPos * numerical32 td2| = |numerical32 td2| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_of_nonneg (by linarith only [hTd2Bounds.1])]; linarith only [hTd2Bounds.2]
  have hTd2Diff : |numerical32 td2 - rSign rPos| ≤ 6 / 1000 := by
    have h1 : |rSign rPos * (numerical32 td2 - rSign rPos)| = |numerical32 td2 - rSign rPos| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, mul_sub, rSign_sq, abs_le]
    constructor <;> linarith only [hTd2Bounds.1, hTd2Bounds.2]
  have hInIdx := cslu_step_noGt_perc_inIdx s2 p2 h2.cfg_eq (by rw [h2.stepCount_eq]; omega)
    h2.gtAccrualP0_zero h2.gtAccrualP1_zero
  obtain ⟨ro2, hRo2Def⟩ : ∃ x,
      (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s2.head s2.memHead pr td2).val =
        x := ⟨_, rfl⟩
  obtain ⟨st2Bk, hBk2Def⟩ : ∃ x,
      (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s2.sparse s2.cross s2.head.wNl
        pr td2).val = x := ⟨_, rfl⟩
  obtain ⟨jPrev2, hJP2Def⟩ : ∃ x,
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s2.memHead.wMem s2.head.wNl
        s2.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val = x := ⟨_, rfl⟩
  obtain ⟨rec1, hRec1Def⟩ : ∃ x,
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s2.mem jPrev2 td2).val = x :=
    ⟨_, rfl⟩
  obtain ⟨rec3, hRec3Def⟩ : ∃ x,
      (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec1 obs2
        fwdRec.1 fwdRec.2.1 fwdRec.2.2).val = x := ⟨_, rfl⟩
  have hTd2S : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (rew.add ((cfg.baseCfg.gamma.mul (getB32 qVals2 a1.val)).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip = td2 := rfl
  have hStep' : let res := Acorn.Cslu.csluWireFactory.step w s2 p2
      res.1 = a1 ∧ res.2.cfg = s2.cfg ∧ res.2.actRng = sel2.2 ∧
      res.2.stepCount = s2.stepCount + 1 ∧ res.2.gtAccrualP0 = .zero ∧
      res.2.gtAccrualP1 = .zero ∧ res.2.sigmaR = Binary32.one ∧
      res.2.head = ro2.1 ∧ res.2.memHead = ro2.2 ∧
      res.2.sparse = st2Bk.1 ∧ res.2.cross = st2Bk.2 ∧
      res.2.mem.params = rec3.params ∧ res.2.mem.traces = rec3.traces ∧
      res.2.mem.dyn.hCur = fwdRec.2.2 ∧
      res.2.prev = some { base := { obs := obs2, feats := fwdBank.1, pPre := fwdBank.2.1,
                                    qPre := fwdBank.2.2, action := a1,
                                    qVal := getB32 qVals2 a1.val }, prevH := fwdRec.2.2 } := by
    set st2 := (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps
      { s2 with actRng := sel2.2, sigmaR := Binary32.one } pr rew (getB32 qVals2 a1.val)).val
    set rc3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      st2.cfg st2.mem obs2 fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
    have hStep0 := cslu_step_noGt_perc_some s2 p2 h2.cfg_eq (by rw [h2.stepCount_eq]; omega)
      h2.gtAccrualP0_zero h2.gtAccrualP1_zero obs2 fwdRec fwdBank qVals2 sel2 a1 pr
      (Binary32.one, rew) st2 rc3 rfl rfl rfl rfl rfl hAct2 hPrSome hRn2 rfl rfl
    dsimp only at hStep0 ⊢
    have hSt2Fields : st2.cfg = cfg ∧ st2.sigmaR = Binary32.one ∧ st2.head = ro2.1 ∧
        st2.memHead = ro2.2 ∧ st2.sparse = st2Bk.1 ∧ st2.cross = st2Bk.2 ∧ st2.mem = rec1 := by
      have hF := learnFromPrevCslu_fields
        { s2 with actRng := sel2.2, sigmaR := Binary32.one } pr rew
        (getB32 qVals2 a1.val) td2 jPrev2 ro2 st2Bk rec1
        (by dsimp only; rw [h2.cfg_eq]; exact hTd2S)
        (by dsimp only; rw [h2.cfg_eq]; exact hRo2Def)
        (by dsimp only; rw [h2.cfg_eq]; exact hBk2Def)
        (by dsimp only; rw [h2.cfg_eq]; exact hJP2Def)
        (by dsimp only; rw [h2.cfg_eq]; exact hRec1Def)
      exact ⟨hF.1.trans h2.cfg_eq, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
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
  have hHead := updateReadout_perc_head_fields s2.head s2.memHead pr Binary32.one rew
    (getB32 qVals2 a1.val) hSz.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
  dsimp only at hHead
  rw [hRewAd, hRN, hTd2S, hRo2Def, hPrAct, h2.wBias_a1, h2.betaBias_a1, h2.hBias_a1,
    h2.vBias_a1] at hHead
  have hA1Base : a1.val * 64 = 0 ∨ a1.val * 64 = 64 := by
    have := a1.isLt; rcases (by omega : a1.val = 0 ∨ a1.val = 1) with h | h <;> simp [h]
  have hLinU := updateBlockBetas_zero_hs_unit_xs .linear (a1.val * 64) td2 pr.base.obs
    s2.head.betaLin s2.head.hLin s2.head.vLin (Or.inl rfl) (by have := a1.isLt; omega)
    hTd2F hTd2Abs
    (fun i hi => by
      rw [hPrObs i]; split
      · exact ⟨cNeg32_fin, by rw [cNeg32_num]; norm_num⟩
      · split
        · exact ⟨cPos32_fin, by
            rw [abs_of_nonneg (by linarith [cPos32_bounds_s.1])]
            exact cPos32_bounds_s.2.trans (by norm_num)⟩
        · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
    h2.betaLin_init h2.hLin_a1_zero h2.vLin_zero
  have hWLin := updateWeightSlice_perc_lin_approx td2 (a1.val * 64) pr.base.obs s2.head.wLin
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .linear 64 (a1.val * 64) td2 pr.base.obs s2.head.betaLin s2.head.hLin s2.head.vLin).val.1
    s2.head.hLin hA1Base hSz.2.2.2.2.1 hTd2F hTd2Abs hPrObs h2.wLin_a1 hLinU.1
  have hNlU := updateBlockBetas_zero_hs_unit_xs .nonlinear (a1.val * 64) td2 pr.base.feats
    s2.head.betaNl s2.head.hNl s2.head.vNl (Or.inr rfl) (by have := a1.isLt; omega)
    hTd2F hTd2Abs
    (fun u hu => by
      by_cases h32 : u < 32
      · exact ⟨(hPrFB u h32).1, (hPrFB u h32).2.trans (percB0_le_one (by omega))⟩
      · rcases hPrFP1 u (by omega) hu with h | h <;> rw [h]
        · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
        · exact ⟨by decide, by rw [negZero32_num_s, abs_zero]; norm_num⟩)
    h2.betaNl_init h2.hNl_a1_zero h2.vNl_zero
  have hWNlC := updateWeightSlice_perc_nl_cslu td2 (a1.val * 64) pr.base.feats s2.head.wNl
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .nonlinear 64 (a1.val * 64) td2 pr.base.feats s2.head.betaNl s2.head.hNl s2.head.vNl).val.1
    s2.head.hNl hA1Base hSz.2.2.2.2.2.1 hTd2F hTd2Abs hPrFB hPrFP1 h2.wNl_p0_a1
    (fun u hu1 hu2 => ⟨(h2.wNl_p1 a1 u hu1 hu2).1, by
      rw [(h2.wNl_p1 a1 u hu1 hu2).2.1]; unfold percWNl0
      rcases (by have := a1.isLt; omega : a1.val = 0 ∨ a1.val = 1) with h0 | h1
      · rw [h0, Nat.zero_mul, Nat.zero_add]; exact (hI.wNlP1 u hu1 hu2).2.2.1.trans (by norm_num)
      · rw [h1, Nat.one_mul]; exact (hI.wNlP1 u hu1 hu2).2.2.2.1.trans (by norm_num)⟩) hNlU.1
  have hWNlA := updateWeightSlice_perc_nl_approx td2 (a1.val * 64) pr.base.feats s2.head.wNl
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .nonlinear 64 (a1.val * 64) td2 pr.base.feats s2.head.betaNl s2.head.hNl s2.head.vNl).val.1
    s2.head.hNl hA1Base hSz.2.2.2.2.2.1 hTd2F hTd2Abs
    (fun u hu => ⟨(hPrFB u hu).1, (hPrFB u hu).2.trans (percB0_le_one (by omega))⟩)
    h2.wNl_p0_a1 hNlU.1
  have hMH := updateMemHead_perc_detail s2.head s2.memHead pr td2
    hSz.2.2.2.2.2.2.2.1 hSz.2.2.2.2.2.2.1 hTd2F (hTd2Abs.trans (by norm_num))
    (fun i _ => ⟨by rw [hPrH i]; exact b32_zero_fin,
      by rw [hPrH i, b32_zero_num, abs_zero]; norm_num⟩)
    (fun i hi => by
      have hB := h2.betaMem_bound pr.base.action i hi
      exact ⟨hB.1, hB.2.1, hB.2.2.trans (by norm_num)⟩)
    (fun i hi => ⟨(h2.wMem_eq pr.base.action i hi).1, by
      rw [(h2.wMem_eq pr.base.action i hi).2.1]
      exact (percW0_abs_le seed pr.base.action i hi).trans (by norm_num)⟩)
  dsimp only at hMH
  rw [hRo2Def] at hMH
  have hBk := updateBankBackpropCslu_t12_detail s2.sparse s2.cross s2.head.wNl pr td2
    hTd2F hTd2Abs
    (fun u hu => by rw [hPrAct]; exact h2.wNl_p0_a1 u hu)
    (fun u hu1 hu2 => by
      rw [hPrAct]
      have hW := h2.wNl_p1 a1 u hu1 hu2
      refine ⟨hW.1, ?_⟩; rw [hW.2.1]; unfold percWNl0
      rcases (by have := a1.isLt; omega : a1.val = 0 ∨ a1.val = 1) with h0 | h1
      · rw [h0, Nat.zero_mul, Nat.zero_add]; exact (hI.wNlP1 u hu1 hu2).2.2.1.trans (by norm_num)
      · rw [h1, Nat.one_mul]; exact (hI.wNlP1 u hu1 hu2).2.2.2.1.trans (by norm_num))
    (fun i _ => hPrH i)
    (fun i => by
      rw [hPrObs i]; split
      · exact cNeg32_fin
      · split
        · exact cPos32_fin
        · exact b32_zero_fin)
    hPrQ1
    (fun u hu1 hu2 =>
      ⟨(hPrP1 u hu1 hu2).1, fun hSup => by
        have hSup' := (percPool1Support_iff (u - 32) (by omega)).mp hSup
        have hCases : u = 38 ∨ u = 51 ∨ u = 41 ∨ u = 54 := by omega
        rcases hCases with h | h | h | h
        · exact Or.inr ((hPrP1 u hu1 hu2).2.1 (Or.inl h))
        · exact Or.inr ((hPrP1 u hu1 hu2).2.1 (Or.inr h))
        · exact Or.inl ((hPrP1 u hu1 hu2).2.2 (Or.inl h))
        · exact Or.inl ((hPrP1 u hu1 hu2).2.2 (Or.inr h))⟩)
    ⟨hSz.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.1,
      hSz.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun k => ⟨(h2.valW_eq k).1,
      by rw [(h2.valW_eq k).2.1]; exact (hI.valWAll k).2.trans (by norm_num),
      (h2.valW_eq k).2.2⟩)
    (fun u hu => ⟨(h2.gateB_props u hu).1, (h2.gateB_props u hu).2.1.trans (by norm_num),
      (h2.gateB_props u hu).2.2.1, (h2.gateB_props u hu).2.2.2.1⟩)
    h2.vSp_bound
    (fun k => by
      by_cases hk : k < 512
      · have hEq : (k / 16) * 16 + k % 16 = k := by omega
        rw [← hEq]
        have hG := h2.gwMem_eq (k / 16) (k % 16) (by omega) (by omega)
        exact ⟨hG.1, by rw [hG.2]
                        exact (hI.gateWMem (k / 16) (k % 16) (by omega) (by omega)).2.2.trans
                          (by norm_num)⟩
      · unfold getB32; rw [dite_eq_right (by rw [hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)]
        exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
  dsimp only at hBk
  rw [hBk2Def] at hBk
  have hRL2 := perc_step2_rec_learn seed a0 rPos s2 h2 pr hPrAct hPrP1 hPrQ1 td2 hTd2F
    (by linarith only [hTd2Bounds.1]) hTd2Bounds.2 rec1 (by dsimp only; rw [← hRec1Def, hJP2Def])
  obtain ⟨hR1Sz, hR1Eq, hRBg, hRWg, hRVWg, hRVBg, hRBvE, hRBvO, hRWv0, hRWvE, hRWvO⟩ := hRL2
  have hRT2 := perc_step2_rec_traces seed a0 rPos s2 h2 rec1 obs2 fwdRec.1 fwdRec.2.1 fwdRec.2.2
    hR1Eq hObs2 (fun i hi => (hRecP i hi).1) (fun i hi => ⟨(hRecP i hi).2.1, (hRecP i hi).2.2.1⟩)
    rec3 hRec3Def.symm
  obtain ⟨hR3ESz, hR3Eq, hREBg, hREWg, hREBv, hREWv⟩ := hRT2
  obtain ⟨hOut1, hOutCfg, hOutRng, hOutSC, hOutGt0, hOutGt1, hOutSR, hOutHead, hOutMH, hOutSp,
    hOutCr, hOutMP, hOutMT, hOutHC, hOutPrev⟩ := hStep'
  have hEffAB : 6249 / 100000 ≤ effA ∧ effA ≤ 6251 / 100000 := by
    have hE := hEffA0 rfl r2a2BetaBiasInit_bounds_s.2.2
    constructor <;> linarith only [hE.1, hE.2]
  have hWB1Range : 6217 / 100000 ≤ rSign rPos * numerical32 (getB32 ro2.1.wBias a1.val) ∧
      rSign rPos * numerical32 (getB32 ro2.1.wBias a1.val) ≤ 626 / 10000 := by
    rw [hHead.2.2.2.2.2.1]
    set wb1 := (r2a2BiasScalarStep Binary32.one .zero r2a2BetaBiasInitConst .zero .zero
      rew (getB32 qVals2 a1.val) pr.base.qVal).2.1
    have h1 : |rSign rPos * numerical32 wb1 - effA * (rSign rPos * numerical32 td2)| ≤
        1 / 100000 := by
      have hId : rSign rPos * (numerical32 Binary32.zero + effA * numerical32 td2) =
          effA * (rSign rPos * numerical32 td2) := by rw [b32_zero_num, zero_add]; ring
      rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact hWB1A
    have h1' := abs_le.mp h1
    constructor <;> nlinarith only [h1'.1, h1'.2, hEffAB.1, hEffAB.2, hTd2Bounds.1, hTd2Bounds.2]
  have hActSupp : ∀ u, 32 ≤ u → u < 64 → percPool1Support (u - 32) = true →
      (getB32 st2Bk.1.gateB u).Finite ∧
      |numerical32 (getB32 st2Bk.1.gateB u)| ≤ 2 / 100 ∧
      ((u = 38 ∨ u = 51) →
        -(2 / 100000) ≤ rSign rPos * percWNl0 seed a0 u * numerical32 (getB32 st2Bk.1.gateB u)) ∧
      ((u = 41 ∨ u = 54) → |numerical32 (getB32 st2Bk.1.gateB u)| ≤ 19 / 10000) ∧
      (getB32 st2Bk.1.vSp u).Finite ∧ 0 ≤ numerical32 (getB32 st2Bk.1.vSp u) ∧
      numerical32 (getB32 st2Bk.1.vSp u) ≤ 1024 := by
    intro u hu1 hu2 hSup
    have hSup' := (percPool1Support_iff (u - 32) (by omega)).mp hSup
    have hCases : u = 38 ∨ u = 51 ∨ u = 41 ∨ u = 54 := by omega
    have hG := hBk.2.2.2.2.2.2.2.2.2.2.2.2 u hu1 hu2 hSup
    rw [hPrAct, (h2.wNl_p1 a1 u hu1 hu2).2.2 rfl] at hG
    have hP2Eq : getB32 pr.base.pPre u = if u = 38 ∨ u = 51 then cNeg32 else cPos32 := by
      split
      · exact (hPrP1 u hu1 hu2).2.1 (by assumption)
      · exact (hPrP1 u hu1 hu2).2.2 (by omega)
    rw [hP2Eq] at hG
    have hAct := perc_step2_gateB_active seed a0 rPos u hCases td2
      (getB32 s2.sparse.gateB u) (getB32 s2.sparse.vSp u)
      (getB32 st2Bk.1.gateB u) (getB32 st2Bk.1.vSp u)
      hTd2F (by linarith only [hTd2Bounds.1]) hTd2Bounds.2
      (h2.gateB_props u hu2).1 (h2.gateB_props u hu2).2.1
      (h2.vSp_bound u hu2).1 (h2.vSp_bound u hu2).2.1 (h2.vSp_bound u hu2).2.2
      ((h2.gateB_props u hu2).2.2.2.2 hu1 hSup)
      hG.1 ⟨hG.2.1, hG.2.2⟩
    exact ⟨hG.1, hAct.1, hAct.2.1, hAct.2.2.1, hAct.2.2.2⟩
  refine ⟨hOut1,
    { cfg_eq := hOutCfg.trans h2.cfg_eq
      stepCount_eq := by rw [hOutSC, h2.stepCount_eq]
      actRng_eq := hOutRng.trans hSel2R
      sigmaR_one := hOutSR
      gtAccrualP0_zero := hOutGt0
      gtAccrualP1_zero := hOutGt1
      sizes := by
        rw [hOutHead, hOutMH, hOutSp, hOutCr, hOutMP, hOutMT, hR3Eq.1, hR3Eq.2.1, hR3Eq.2.2.1,
          hR3Eq.2.2.2.1, hR3Eq.2.2.2.2.1,
          hHead.2.2.2.2.2.2.2.2.2.2.1, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hLinU.2.2.1, hNlU.2.2.1]
        exact ⟨hHead.2.1, hHead.2.2.1, hHead.2.2.2.1, hHead.2.2.2.2.1, hWLin.1, hWNlC.1,
          hMH.1, hMH.2.1, hBk.1, by rw [hBk.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.1,
          by rw [hBk.2.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.1,
          hBk.2.2.2.1, hBk.2.2.2.2.1, hBk.2.2.2.2.2.2.1,
          hR1Sz.1, hR1Sz.2.1, hR1Sz.2.2.1, hR1Sz.2.2.2.1,
          hR3ESz.1, hR3ESz.2.1, hR3ESz.2.2.1, hR3ESz.2.2.2,
          hR1Sz.2.2.2.2.1, hR1Sz.2.2.2.2.2.1, hR1Sz.2.2.2.2.2.2.1, hR1Sz.2.2.2.2.2.2.2⟩
      mem_inIdx_eq := hInIdx.trans h2.mem_inIdx_eq
      cross_idx_eq := by rw [hOutCr, hBk.2.2.2.2.2.1, h2.cross_idx_eq]
      wBias_a0 := by
        rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a0 hA1Ne.symm).1, h2.wBias_a0]
      wBias_a1 := ⟨by rw [hOutHead, hHead.2.2.2.2.2.1]; exact hWB1F,
        by rw [hOutHead]; exact hWB1Range.1, by rw [hOutHead]; exact hWB1Range.2⟩
      betaBias_a0 := by
        rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a0 hA1Ne.symm).2.1, h2.betaBias_a0]
      betaBias_a1 := ⟨by rw [hOutHead, hHead.2.2.2.2.2.2.1]; exact hBB1F,
        by rw [hOutHead, hHead.2.2.2.2.2.2.1]
           exact hBB1Eq rfl r2a2BetaBiasInit_bounds_s.2.2⟩
      betaLin_init := fun i hi => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hLinU.2.1 i hi
      vLin_zero := fun i => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hLinU.2.2.2 i
      betaNl_init := fun i hi => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hNlU.2.1 i hi
      vNl_zero := fun i => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hNlU.2.2.2 i
      wLin_a0 := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1,
          hWLin.2.2 _ (hA0Out64 k hk), h2.wLin_a0 k hk]
      wLin_a1 := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1]
        have hW := hWLin.2.1 k hk
        have hC := cPos32_bounds_s
        refine ⟨hW.1, fun h32 => ?_, fun h48 => ?_, hW.2.2.2⟩
        · have h1 := hW.2.1 h32
          have hCN : numerical32 cNeg32 = -numerical32 cPos32 := by
            rw [cNeg32_num, cPos32_num]
          rw [hCN] at h1
          have hC0 : (0 : ℚ) ≤ numerical32 cPos32 := by linarith only [hC.1]
          have hCP0 : (0 : ℚ) ≤ numerical32 cPos32 / 512 := by linarith only [hC.1]
          have h2' : |(numerical32 td2 / 512) * (-numerical32 cPos32) -
              (-rSign rPos * numerical32 cPos32 / 512)| ≤ 10 / 1000000 := by
            rw [show (numerical32 td2 / 512) * (-numerical32 cPos32) -
                (-rSign rPos * numerical32 cPos32 / 512) =
                -(numerical32 td2 - rSign rPos) * (numerical32 cPos32 / 512) by ring,
              abs_mul, abs_neg, abs_div, abs_of_nonneg hC0,
              abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
            have hCP : numerical32 cPos32 / 512 ≤ 77 / 51200 := by linarith only [hC.2]
            exact (mul_le_mul hTd2Diff hCP hCP0 (by norm_num)).trans (by norm_num)
          have h1' := abs_le.mp h1; have h2'' := abs_le.mp h2'
          rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2''.1, h2''.2]
        · have h1 := hW.2.2.1 h48
          have hC0 : (0 : ℚ) ≤ numerical32 cPos32 := by linarith only [hC.1]
          have hCP0 : (0 : ℚ) ≤ numerical32 cPos32 / 512 := by linarith only [hC.1]
          have h2' : |(numerical32 td2 / 512) * numerical32 cPos32 -
              (rSign rPos * numerical32 cPos32 / 512)| ≤ 10 / 1000000 := by
            rw [show (numerical32 td2 / 512) * numerical32 cPos32 -
                (rSign rPos * numerical32 cPos32 / 512) =
                (numerical32 td2 - rSign rPos) * (numerical32 cPos32 / 512) by ring,
              abs_mul, abs_div, abs_of_nonneg hC0,
              abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
            have hCP : numerical32 cPos32 / 512 ≤ 77 / 51200 := by linarith only [hC.2]
            exact (mul_le_mul hTd2Diff hCP hCP0 (by norm_num)).trans (by norm_num)
          have h1' := abs_le.mp h1; have h2'' := abs_le.mp h2'
          rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2''.1, h2''.2]
      wNl_p0_a0 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1,
          hWNlC.2.2.2 _ (hA0Out64 u (by omega))]
        exact h2.wNl_p0_a0 u hu
      wNl_p0_a1 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have h1 := hWNlC.2.1 u hu; have h2' := hWNlA u hu
        rw [hPrFM u hu] at h2'
        have hF1 : |numerical32 (getB32 (percFeats1 seed) u)| ≤ 1 := by
          rw [← hPrFM u hu]; exact (hPrFB u hu).2.trans (percB0_le_one (by omega))
        have hD : |(numerical32 td2 / 512) * numerical32 (getB32 (percFeats1 seed) u) -
            rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats1 seed) u)| ≤ 15 / 1000000 := by
          rw [show (numerical32 td2 / 512) * numerical32 (getB32 (percFeats1 seed) u) -
              rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats1 seed) u) =
              ((numerical32 td2 - rSign rPos) / 512) *
                numerical32 (getB32 (percFeats1 seed) u) by ring,
            abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
          have hT : |numerical32 td2 - rSign rPos| / 512 ≤ 15 / 1000000 := by
            linarith only [hTd2Diff]
          exact (mul_le_mul hT hF1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have hA' := abs_le.mp h2'; have hD' := abs_le.mp hD
        exact ⟨h1.1, h1.2, abs_le.mpr ⟨by linarith only [hA'.1, hD'.1],
          by linarith only [hA'.2, hD'.2]⟩⟩
      wNl_p1 := fun a u hu1 hu2 => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        by_cases hEq : a = a1
        · rw [hEq]
          exact ⟨(hWNlC.2.2.1 u hu1 hu2).1,
            (hWNlC.2.2.1 u hu1 hu2).2.trans (h2.wNl_p1 a1 u hu1 hu2).2.1⟩
        · have hA : a = a0 := by
            have hNe : a.val ≠ a1.val := fun h => hEq (Fin.ext h)
            apply Fin.ext; dsimp only [a1, otherFin2] at hNe
            have := a.isLt; have := a0.isLt; omega
          rw [hA, hWNlC.2.2.2 _ (hA0Out64 u hu2)]
          exact ⟨(h2.wNl_p1 a0 u hu1 hu2).1, (h2.wNl_p1 a0 u hu1 hu2).2.1⟩
      wMem_eq := fun a i hi => by
        rw [hOutMH]
        by_cases hEq : a = a1
        · rw [hEq]
          have h := hMH.2.2.2 i hi; rw [hPrAct] at h
          have hZ := h.2.2.2.2.2 (hPrH i)
          exact ⟨h.2.2.2.1, hZ.1.trans (h2.wMem_eq a1 i hi).2.1,
            fun hO => hZ.2 ((h2.wMem_eq a1 i hi).2.2.1 hO)⟩
        · have hA : a = a0 := by
            have hNe : a.val ≠ a1.val := fun h => hEq (Fin.ext h)
            apply Fin.ext; dsimp only [a1, otherFin2] at hNe
            have := a.isLt; have := a0.isLt; omega
          rw [hA, (hMH.2.2.1 a0 (by rw [hPrAct]; exact hA1Ne.symm) i hi).1]
          exact ⟨(h2.wMem_eq a0 i hi).1, (h2.wMem_eq a0 i hi).2.1, (h2.wMem_eq a0 i hi).2.2.1⟩
      betaMem_bound := fun a i hi => by
        rw [hOutMH]
        by_cases hEq : a = a1
        · rw [hEq]
          have h := hMH.2.2.2 i hi; rw [hPrAct] at h
          have hU : numerical32 (getB32 ro2.2.betaMem (a1.val * 16 + i)) ≤
              numerical32 (getB32 s2.memHead.betaMem (a1.val * 16 + i)) + 11 / 100 := h.2.2.1
          exact ⟨h.1, h.2.1, by linarith only [hU, (h2.betaMem_bound a1 i hi).2.2]⟩
        · have hA : a = a0 := by
            have hNe : a.val ≠ a1.val := fun h => hEq (Fin.ext h)
            apply Fin.ext; dsimp only [a1, otherFin2] at hNe
            have := a.isLt; have := a0.isLt; omega
          rw [hA, (hMH.2.2.1 a0 (by rw [hPrAct]; exact hA1Ne.symm) i hi).2]
          exact ⟨(h2.betaMem_bound a0 i hi).1, (h2.betaMem_bound a0 i hi).2.1,
            (h2.betaMem_bound a0 i hi).2.2.trans (by norm_num)⟩
      valW_eq := fun k => by
        rw [hOutSp]
        refine ⟨?_, ?_, hBk.2.2.2.2.2.2.2.2.1⟩
        · rcases hBk.2.2.2.2.2.2.2.1 k with hEq | hF
          · rw [hEq]; exact (h2.valW_eq k).1
          · exact hF.1
        · rcases hBk.2.2.2.2.2.2.2.1 k with hEq | hF
          · rw [hEq]; exact (h2.valW_eq k).2.1
          · exact hF.2.trans (h2.valW_eq k).2.1
      gateW_eq := fun k => by rw [hOutSp, hBk.2.2.1]; exact h2.gateW_eq k
      valB_zero := fun u => by rw [hOutSp, hBk.2.1]; exact h2.valB_zero u
      gateB_props := fun u hu => by
        rw [hOutSp]
        by_cases h32 : u < 32
        · rw [(hBk.2.2.2.2.2.2.2.2.2.2.1 u h32).1]
          exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num,
            fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · by_cases hSup : percPool1Support (u - 32) = true
          · have hAct := hActSupp u (by omega) hu hSup
            exact ⟨hAct.1, hAct.2.1, fun h => by omega,
              fun _ hF => absurd hSup (by rw [hF]; decide), hAct.2.2.1, hAct.2.2.2.1⟩
          · have hF : percPool1Support (u - 32) = false := Bool.eq_false_iff.mpr hSup
            rw [(hBk.2.2.2.2.2.2.2.2.2.2.2.1 u (by omega) hu hF).1]
            exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num,
              fun h => by omega, fun _ _ => rfl,
              fun h => by
                have hT : percPool1Support (u - 32) = true := by
                  unfold percPool1Support; rcases h with rfl | rfl <;> decide
                exact absurd hT hSup,
              fun h => by
                have hT : percPool1Support (u - 32) = true := by
                  unfold percPool1Support; rcases h with rfl | rfl <;> decide
                exact absurd hT hSup⟩
      vSp_bound := fun u hu => by
        rw [hOutSp]
        by_cases h32 : u < 32
        · rw [(hBk.2.2.2.2.2.2.2.2.2.2.1 u h32).2]
          exact ⟨(h2.vSp_bound u hu).1, (h2.vSp_bound u hu).2.1,
            (h2.vSp_bound u hu).2.2.trans (by norm_num)⟩
        · by_cases hSup : percPool1Support (u - 32) = true
          · exact (hActSupp u (by omega) hu hSup).2.2.2.2
          · have hF : percPool1Support (u - 32) = false := Bool.eq_false_iff.mpr hSup
            have hV := (hBk.2.2.2.2.2.2.2.2.2.2.2.1 u (by omega) hu hF).2
            exact ⟨hV.1, hV.2.1, hV.2.2.trans (by norm_num)⟩
      gwMem_eq := fun u i hu hi => by
        rw [hOutCr]
        have hG := hBk.2.2.2.2.2.2.2.2.2.1 (u * 16 + i)
        exact ⟨hG.1, hG.2.trans (h2.gwMem_eq u i hu hi).2⟩
      bg_eq := fun i hi => by rw [hOutMP, hR3Eq.1]; exact hRBg i hi
      wg_zero := fun idx => by rw [hOutMP, hR3Eq.1]; exact hRWg idx
      vWg_zero := fun idx => by rw [hOutMT, hR3Eq.2.2.2.1]; exact hRVWg idx
      vBg_zero := fun i hi => by rw [hOutMT, hR3Eq.2.1]; exact hRVBg i hi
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
      prev_eq := ⟨{ base := { obs := obs2, feats := fwdBank.1, pPre := fwdBank.2.1,
                              qPre := fwdBank.2.2, action := a1, qVal := getB32 qVals2 a1.val },
                    prevH := fwdRec.2.2 }, hOutPrev,
        rfl, hQ2F, by linarith only [hQ2Lo], hQ2Hi, hObs2,
        fun u hu => (hBankP u hu).1,
        fun u => by
          by_cases hu : u < 64
          · exact (hBankP u hu).2.1
          · unfold getB32; dsimp only
            have hSzP : fwdBank.2.1.size = 64 :=
              forwardBankCslu_pPre_size s2 obs2 fwdRec.2.2 (by rw [h2.cfg_eq]; rfl)
            rw [dite_eq_right (by omega)],
        fun u hu => ⟨(hBankP u hu).2.2.1, (hBankP u hu).2.2.2⟩,
        hOutHC.symm⟩ }⟩


end AcornVerif.V2.CsluPerceivingSteps
