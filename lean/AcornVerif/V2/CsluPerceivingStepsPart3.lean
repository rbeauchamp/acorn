module

public import AcornVerif.V2.CsluPerceivingStepsPart3b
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

theorem perc_step1 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s1 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h1 : PercInv1 seed a0 s1) :
    let w := perceivingProbeWireInterface
    let rew := if rPos then Binary32.one else perceivingNegOne32
    let p1 := perceivingProbePercept perceivingMinusObs (singletonMask2 (otherFin2 a0)) rew
    let out := Acorn.Cslu.csluWireFactory.step w s1 p1
    out.1 = otherFin2 a0 ∧ PercInv2 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let rew : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  let p1 : PolyPercept w.iface :=
    perceivingProbePercept perceivingMinusObs (singletonMask2 (otherFin2 a0)) rew
  have hI := cslu_init_perc_props seed
  have hSz0 := perc_init_sizes seed
  have hInIdx := cslu_step_noGt_perc_inIdx s1 p1 h1.cfg_eq (by rw [h1.stepCount_eq]; omega)
    h1.gtAccrualP0_zero h1.gtAccrualP1_zero
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg
  set obs1 := (encodeObsCosted rOps s1.cfg.baseCfg p1.obs).val
  have hObs1 : ∀ i, getB32 obs1 i =
      if 32 ≤ i ∧ i < 36 then cNeg32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero := by
    intro i
    change getB32 (encodeObsCosted rOps s1.cfg.baseCfg perceivingMinusObs).val i = _
    rw [encodeObsCosted_r2a2OpsFor_eq, h1.cfg_eq, cslu_perc_cfg_base]
    exact encodeObs_perc false i
  have hObs1F : ∀ i, (getB32 obs1 i).Finite := fun i => by
    rw [hObs1 i]; split
    · exact cNeg32_fin
    · split
      · exact cPos32_fin
      · exact b32_zero_fin
  have hObs1P : ∀ i, (getB32 obs1 i).Finite ∧ (percSupport i = false → getB32 obs1 i = .zero) ∧
      |numerical32 (getB32 obs1 i)| ≤ 77 / 100 := fun i => by
    refine ⟨hObs1F i, fun hS => ?_, ?_⟩
    · unfold percSupport at hS
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hS
      have hOut : ¬(32 ≤ i ∧ i < 36) ∧ ¬(48 ≤ i ∧ i < 52) := by omega
      rw [hObs1 i, ite_eq_right hOut.1, ite_eq_right hOut.2]
    · rw [hObs1 i]; split
      · rw [cNeg32_num]; norm_num
      · split
        · rw [cPos32_num]; norm_num
        · rw [b32_zero_num, abs_zero]; norm_num
  have hFwdRec := recForward_perc_zero_params s1.mem obs1
    (fun i hi => by rw [h1.mem_params_eq]; exact hI.bg i hi)
    (fun i _ => by rw [h1.mem_params_eq]; exact hI.bv i)
    (fun idx => by rw [h1.mem_params_eq]; exact hI.wg idx)
    (fun idx => by rw [h1.mem_params_eq]; exact hI.wv idx)
    (fun i _ => h1.hCur_zero i) hObs1F
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s1.cfg s1.mem obs1).val
  have hFwdRecEq : fwdRec = (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s1.mem obs1).val := by
    dsimp only [fwdRec]; rw [h1.cfg_eq]
  have hFR : ∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      getB32 fwdRec.2.1 i = .zero ∧ getB32 fwdRec.2.2 i = .zero := fun i hi => by
    rw [hFwdRecEq]; exact hFwdRec i hi
  have hHNextZ : ∀ i, getB32 fwdRec.2.2 i = .zero := fun i => by
    by_cases hi : i < 16
    · exact (hFR i hi).2.2
    · have hSz : fwdRec.2.2.size = 16 := by
        rw [hFwdRecEq]; exact (recForward_perc_sizes s1.mem obs1).2.2
      unfold getB32; rw [dite_eq_right (by omega)]
  set fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s1 obs1 fwdRec.2.2).val
  have hBankBSz : s1.cfg.baseCfg.bankSize = 64 := by
    rw [h1.cfg_eq, cslu_perc_cfg_base]; exact cfgForWire_bankSize perceivingProbeWireInterface
  have hP0Match : ∀ u, u < 32 → getB32 fwdBank.1 u = getB32 (percFeats1 seed) u := fun u hu => by
    have h1g := forwardBankCslu_get s1 obs1 fwdRec.2.2 hBankBSz u (by omega)
    have hBankBSz0 : (percInit seed).cfg.baseCfg.bankSize = 64 := by
      rw [hI.cfg, cslu_perc_cfg_base]; exact cfgForWire_bankSize perceivingProbeWireInterface
    have h2g := forwardBankCslu_get (percInit seed)
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg perceivingMinusObs).val
      (Array.replicate 16 .zero) hBankBSz0 u (by omega)
    have hOEq : obs1 = (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
        perceivingMinusObs).val := by
      change (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg)
        s1.cfg.baseCfg perceivingMinusObs).val = _
      rw [h1.cfg_eq]
    have hF1 := congrArg Prod.fst h1g; have hF2 := congrArg Prod.fst h2g
    dsimp only at hF1 hF2
    rw [ite_eq_left hu] at hF1 hF2
    rw [hI.cfg] at hF2
    change getB32 fwdBank.1 u = _
    rw [hF1, h1.cfg_eq, h1.sparse_eq, hOEq]; exact hF2.symm
  have hP0B : ∀ u, u < 32 → (getB32 fwdBank.1 u).Finite ∧
      |numerical32 (getB32 fwdBank.1 u)| ≤ percB0 u := fun u hu => by
    have h1g := congrArg Prod.fst (forwardBankCslu_get s1 obs1 fwdRec.2.2 hBankBSz u (by omega))
    dsimp only at h1g; rw [ite_eq_left hu, h1.cfg_eq, h1.sparse_eq] at h1g
    have hU := forwardPool0Unit_perc_bound (percInit seed).sparse obs1 0 u hu
      (fun k hk => hI.valWP0 k hk) (fun k => hI.gateW k) (Or.inl rfl)
      ⟨by rw [hI.valB u]; exact b32_zero_fin, fun _ => hI.valB u, fun _ => hI.valB u,
        by rw [hI.valB u, b32_zero_num, abs_zero]⟩
      ⟨by rw [hI.gateB u]; exact b32_zero_fin, fun _ => hI.gateB u, fun _ => hI.gateB u,
        by rw [hI.gateB u, b32_zero_num, abs_zero]⟩
      hObs1P
    simp only [↓reduceIte] at hU
    rw [h1g]; exact ⟨hU.1, hU.2.2.2⟩
  have hP1 : ∀ u, 32 ≤ u → u < 64 →
      (getB32 fwdBank.1 u = .zero ∨ getB32 fwdBank.1 u = ⟨0x80000000⟩) ∧
      (percPool1Support (u - 32) = false → getB32 fwdBank.2.1 u = .zero) ∧
      (u = 38 ∨ u = 51 → getB32 fwdBank.2.1 u = cNeg32) ∧
      (u = 41 ∨ u = 54 → getB32 fwdBank.2.1 u = cPos32) ∧
      getB32 fwdBank.2.2 u = .zero := fun u hu1 hu2 => by
    have hG := forwardBankCslu_get s1 obs1 fwdRec.2.2 hBankBSz u hu2
    dsimp only at hG; rw [ite_eq_right (by omega : ¬ u < 32), h1.cfg_eq, h1.sparse_eq,
      h1.cross_eq] at hG
    have hF1 := congrArg Prod.fst hG
    have hF2 := congrArg (fun p => p.2.1) hG
    have hF3 := congrArg (fun p => p.2.2) hG
    dsimp only at hF1 hF2 hF3
    have hIdx : getNat (percInit seed).cross.pool1ValIdx (u - 32) = ((u - 32) * 5 + 3) % 64 :=
      hI.pool1ValIdx (u - 32) (by omega)
    have hQZ : getB32 fwdBank.2.2 u = .zero := by
      rw [hF3]; exact forwardPool1Unit_zeroQ_exact (percInit seed).sparse (percInit seed).cross
        obs1 fwdRec.2.2 u (hI.gateB u) (fun i _ => hHNextZ i)
    by_cases hSup : percPool1Support (u - 32) = true
    · have hCh := (percPool1Support_iff (u - 32) (by omega)).mp hSup
      by_cases hCue : u = 38 ∨ u = 51
      · have hOX : getB32 obs1 (getNat (percInit seed).cross.pool1ValIdx (u - 32)) = cNeg32 := by
          rw [hIdx, hObs1]
          rcases hCue with rfl | rfl
          · change (if 32 ≤ (6 * 5 + 3) % 64 ∧ (6 * 5 + 3) % 64 < 36 then cNeg32 else _) = cNeg32
            rw [percPool1_ch_6]; simp
          · change (if 32 ≤ (19 * 5 + 3) % 64 ∧ (19 * 5 + 3) % 64 < 36 then cNeg32 else _) = cNeg32
            rw [percPool1_ch_19]; simp
        have hAct := forwardPool1Unit_active_exact (percInit seed).sparse (percInit seed).cross
          obs1 fwdRec.2.2 u cNeg32 (hI.valB u) (hI.valWP1 u hu1 hu2) hOX (Or.inr rfl)
          ⟨by rw [hI.gateB u]; exact b32_zero_fin,
            by rw [hI.gateB u, b32_zero_num, abs_zero]; norm_num⟩
          (fun i hi => ⟨(hI.gateWMem (u - 32) i (by omega) hi).1,
            (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
          (fun i hi => ⟨by rw [hHNextZ i]; exact b32_zero_fin,
            by rw [hHNextZ i, b32_zero_num, abs_zero]; norm_num⟩)
        have hZ0 := hAct.2.2.2.2 (hI.gateB u) (fun i _ => hHNextZ i)
        refine ⟨by rw [hF1]; exact hZ0.2, fun hF => absurd hSup (by rw [hF]; decide),
          fun _ => by rw [hF2]; exact hAct.2.1, fun hM => by omega, hQZ⟩
      · have hM : u = 41 ∨ u = 54 := by omega
        have hOX : getB32 obs1 (getNat (percInit seed).cross.pool1ValIdx (u - 32)) = cPos32 := by
          rw [hIdx, hObs1]
          rcases hM with rfl | rfl
          · change (if 32 ≤ (9 * 5 + 3) % 64 ∧ (9 * 5 + 3) % 64 < 36 then cNeg32 else _) = cPos32
            rw [percPool1_ch_9]; simp
          · change (if 32 ≤ (22 * 5 + 3) % 64 ∧ (22 * 5 + 3) % 64 < 36 then cNeg32 else _) = cPos32
            rw [percPool1_ch_22]; simp
        have hAct := forwardPool1Unit_active_exact (percInit seed).sparse (percInit seed).cross
          obs1 fwdRec.2.2 u cPos32 (hI.valB u) (hI.valWP1 u hu1 hu2) hOX (Or.inl rfl)
          ⟨by rw [hI.gateB u]; exact b32_zero_fin,
            by rw [hI.gateB u, b32_zero_num, abs_zero]; norm_num⟩
          (fun i hi => ⟨(hI.gateWMem (u - 32) i (by omega) hi).1,
            (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
          (fun i hi => ⟨by rw [hHNextZ i]; exact b32_zero_fin,
            by rw [hHNextZ i, b32_zero_num, abs_zero]; norm_num⟩)
        have hZ0 := hAct.2.2.2.2 (hI.gateB u) (fun i _ => hHNextZ i)
        refine ⟨by rw [hF1]; exact hZ0.2, fun hF => absurd hSup (by rw [hF]; decide),
          fun hC => absurd hC hCue, fun _ => by rw [hF2]; exact hAct.2.1, hQZ⟩
    · have hNotIn : ¬ (32 ≤ ((u - 32) * 5 + 3) % 64 ∧ ((u - 32) * 5 + 3) % 64 < 36) ∧
          ¬ (48 ≤ ((u - 32) * 5 + 3) % 64 ∧ ((u - 32) * 5 + 3) % 64 < 52) := by
        have hIff := percPool1Support_iff (u - 32) (by omega)
        have hNot : ¬ (u - 32 = 6 ∨ u - 32 = 9 ∨ u - 32 = 19 ∨ u - 32 = 22) := fun h =>
          hSup (hIff.mpr h)
        have hDec : ∀ pu, pu < 32 → ¬ (pu = 6 ∨ pu = 9 ∨ pu = 19 ∨ pu = 22) →
            ¬ (32 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 36) ∧
            ¬ (48 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 52) := by decide
        exact hDec (u - 32) (by omega) hNot
      have hOX : getB32 obs1 (getNat (percInit seed).cross.pool1ValIdx (u - 32)) = .zero := by
        rw [hIdx, hObs1, ite_eq_right hNotIn.1, ite_eq_right hNotIn.2]
      have hZ := forwardPool1Unit_zeroObs_exact (percInit seed).sparse (percInit seed).cross
        obs1 fwdRec.2.2 u (hI.valB u) hOX
        ⟨by rw [hI.gateB u]; exact b32_zero_fin,
          by rw [hI.gateB u, b32_zero_num, abs_zero]; norm_num⟩
        (fun i hi => ⟨(hI.gateWMem (u - 32) i (by omega) hi).1,
          (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
        (fun i hi => ⟨by rw [hHNextZ i]; exact b32_zero_fin,
          by rw [hHNextZ i, b32_zero_num, abs_zero]; norm_num⟩)
      have hNotU : ¬ (u = 38 ∨ u = 51) ∧ ¬ (u = 41 ∨ u = 54) := by
        have hIff := percPool1Support_iff (u - 32) (by omega)
        constructor <;> (intro h; apply hSup; exact hIff.mpr (by omega))
      refine ⟨by rw [hF1]; exact hZ.1, fun _ => by rw [hF2]; exact hZ.2.1,
        fun h => absurd h hNotU.1, fun h => absurd h hNotU.2, hQZ⟩
  set qVals1 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s1 obs1 fwdBank.1
    fwdRec.2.2).val
  let a1 : Fin 2 := otherFin2 a0
  have hQ1 : IsZero32 (getB32 qVals1 a1.val) :=
    evalQValuesCslu_zero_exact s1 obs1 fwdBank.1 fwdRec.2.2 a1 h1.cfg_eq
      (by rw [h1.head_eq]; exact hI.wBias a1.val)
      (fun i _ => by rw [h1.head_eq]; exact hI.wLin (a1.val * 64 + i))
      (fun u hu => by rw [h1.head_eq]; exact hI.wNlP0 a1 u hu)
      (fun u hu1 hu2 => by
        rw [h1.head_eq]
        rcases a1 with ⟨v, hv⟩
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
        · simpa using (hI.wNlP1 u hu1 hu2).1
        · simpa using (hI.wNlP1 u hu1 hu2).2.1)
      (fun u hu1 hu2 => (hP1 u hu1 hu2).1) (fun i _ => hHNextZ i)
  set sel1 := (@selectActionRawCosted perceivingProbeWireInterface rOps s1.cfg.baseCfg qVals1
    p1.available s1.actRng).val
  have hSel1Eq : sel1 = (@selectActionRawCosted perceivingProbeWireInterface defaultR2A2CapOps
      s1.cfg.baseCfg qVals1 p1.available s1.actRng).val :=
    selectActionRawCosted_r2a2OpsFor_eq s1.cfg qVals1 p1.available s1.actRng
  have hSel1A : sel1.1 = a1 := by
    rw [hSel1Eq]
    exact select_singleton2_cslu perceivingProbeWireInterface rfl s1.cfg.baseCfg qVals1 a1
      s1.actRng (singletonMask2 a1) (perc_singleton_allowed a1)
  have hSel1R : sel1.2 = Rng.advance 4 (csluSeedToRng seed) := by
    rw [hSel1Eq, selectActionRaw_rng, h1.actRng_eq]; exact (Rng.advance_add 2 2 _).symm
  have hAllow1 : p1.available.allowed[sel1.1] = true := by
    have hA := (perc_singleton_allowed a1 a1).mpr rfl
    change (singletonMask2 a1).allowed[sel1.1] = true
    rw [hSel1A]; exact hA
  have hAct1 : (if p1.available.allowed[sel1.1] = true then sel1.1 else p1.available.firstLegal) =
      a1 := by
    rw [ite_eq_left hAllow1, hSel1A]
  rcases h1.prev_eq with ⟨pr, hPrEq, hPrAct, hPrQ, hPrObs, hPrFM, hPrFB, hPrFP1, hPrP1, hPrQ1,
    hPrH⟩
  have hSc := r2a2BiasScalarStep_step1_exact rPos (getB32 qVals1 a1.val) pr.base.qVal hQ1 hPrQ
  dsimp only at hSc
  set cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hRewAdm : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p1.reward = rew :=
    perc1_rew_admit rPos
  have hRn1 : applyRewNorm rOps s1.cfg.baseCfg s1.sigmaR
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p1.reward) = (Binary32.one, rew) := by
    dsimp only [rOps]; rw [h1.cfg_eq, h1.sigmaR_zero]
    exact Prod.ext hSc.1 hSc.2.1
  have hTd1Eq : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (rew.add ((cfg.baseCfg.gamma.mul (getB32 qVals1 a1.val)).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip = rew := by
    have h := hSc.2.2.1; rw [hSc.2.1] at h; exact h
  have hTd1F : rew.Finite := perc1_rew_fin rPos
  have hTd1Val : numerical32 rew = rSign rPos := perc1_rew_val rPos
  have hTd1Abs : |numerical32 rew| = 1 := by rw [hTd1Val, rSign_abs]
  set s0 := percInit seed
  obtain ⟨jPrev1, hJP1Def⟩ : ∃ x,
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        s0.memHead.wMem s0.head.wNl s0.cross.gateWMem pr.base.pPre pr.base.qPre a0.val).val =
        x := ⟨_, rfl⟩
  obtain ⟨ro1, hRo1Def⟩ : ∃ x,
      (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        s0.head s0.memHead pr rew).val = x := ⟨_, rfl⟩
  obtain ⟨bk1, hBk1Def⟩ : ∃ x,
      (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        s0.sparse s0.cross s0.head.wNl pr rew).val = x := ⟨_, rfl⟩
  obtain ⟨rec1, hRec1Def⟩ : ∃ x,
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s1.mem jPrev1 rew).val = x :=
    ⟨_, rfl⟩
  obtain ⟨rec3, hRec3Def⟩ : ∃ x,
      (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        rec1 obs1 fwdRec.1 fwdRec.2.1 fwdRec.2.2).val = x := ⟨_, rfl⟩
  have hStep' : let res := Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s1 p1
      res.1 = a1 ∧ res.2.cfg = s1.cfg ∧ res.2.actRng = sel1.2 ∧
      res.2.stepCount = s1.stepCount + 1 ∧ res.2.gtAccrualP0 = .zero ∧
      res.2.gtAccrualP1 = .zero ∧ res.2.sigmaR = Binary32.one ∧
      res.2.head = ro1.1 ∧ res.2.memHead = ro1.2 ∧
      res.2.sparse = bk1.1 ∧ res.2.cross = bk1.2 ∧
      res.2.mem.params = rec3.params ∧ res.2.mem.traces = rec3.traces ∧
      res.2.mem.dyn.hCur = fwdRec.2.2 ∧
      res.2.prev = some { base := { obs := obs1, feats := fwdBank.1, pPre := fwdBank.2.1,
                                    qPre := fwdBank.2.2, action := a1,
                                    qVal := getB32 qVals1 a1.val }, prevH := fwdRec.2.2 } := by
    set st2 := (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps
      { s1 with actRng := sel1.2, sigmaR := Binary32.one } pr rew (getB32 qVals1 a1.val)).val
    set rc3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      st2.cfg st2.mem obs1 fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
    have hStep0 := cslu_step_noGt_perc_some s1 p1 h1.cfg_eq (by rw [h1.stepCount_eq]; omega)
      h1.gtAccrualP0_zero h1.gtAccrualP1_zero obs1 fwdRec fwdBank qVals1 sel1 a1 pr
      (Binary32.one, rew) st2 rc3 rfl rfl rfl rfl rfl hAct1 hPrEq hRn1 rfl rfl
    dsimp only at hStep0 ⊢
    have hTd1S : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (rew.add ((s1.cfg.baseCfg.gamma.mul (getB32 qVals1 a1.val)).sub pr.base.qVal))).project
        Acorn.Cslu.defaultTdClip = rew := by
      have hG : s1.cfg.baseCfg.gamma = cfg.baseCfg.gamma := by rw [h1.cfg_eq]
      rw [hG]; exact hTd1Eq
    have hSt2Fields : st2.cfg = cfg ∧ st2.sigmaR = Binary32.one ∧ st2.head = ro1.1 ∧
        st2.memHead = ro1.2 ∧ st2.sparse = bk1.1 ∧ st2.cross = bk1.2 ∧ st2.mem = rec1 := by
      have hF := learnFromPrevCslu_fields
        { s1 with actRng := sel1.2, sigmaR := Binary32.one } pr rew
        (getB32 qVals1 a1.val) rew jPrev1 ro1 bk1 rec1
        (by dsimp only; exact hTd1S)
        (by dsimp only; rw [h1.cfg_eq, h1.head_eq, h1.memHead_eq]; exact hRo1Def)
        (by dsimp only; rw [h1.cfg_eq, h1.sparse_eq, h1.cross_eq, h1.head_eq]; exact hBk1Def)
        (by
          dsimp only; rw [h1.cfg_eq, h1.memHead_eq, h1.head_eq, h1.cross_eq, hPrAct]
          exact hJP1Def)
        (by dsimp only; rw [h1.cfg_eq]; exact hRec1Def)
      exact ⟨hF.1.trans h1.cfg_eq, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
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
  have hHead := updateReadout_perc_head_fields s0.head s0.memHead pr .zero rew
    (getB32 qVals1 a1.val) hSz0.1 hSz0.2.1 hSz0.2.2.1 hSz0.2.2.2.1
  dsimp only at hHead
  rw [hSc.2.1, hTd1Eq, hRo1Def, hPrAct, hI.wBias a0.val, hI.betaBias a0.val a0.isLt,
    hI.hBias a0.val, hI.vBias a0.val, hSc.2.2.2.2.1, hSc.2.2.2.2.2] at hHead
  have hLinU := updateBlockBetas_zero_hs_unit_xs .linear (a0.val * 64) rew pr.base.obs
    s0.head.betaLin s0.head.hLin s0.head.vLin (Or.inl rfl) (by have := a0.isLt; omega)
    hTd1F (by rw [hTd1Abs]; norm_num) (fun i _ => by
      rw [hPrObs i]; split
      · exact ⟨cPos32_fin, by rw [cPos32_num]; norm_num⟩
      · split
        · exact ⟨cPos32_fin, by rw [cPos32_num]; norm_num⟩
        · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
    hI.betaLin (fun i _ => hI.hLin _) hI.vLin
  have hNlU := updateBlockBetas_zero_hs_unit_xs .nonlinear (a0.val * 64) rew pr.base.feats
    s0.head.betaNl s0.head.hNl s0.head.vNl (Or.inr rfl) (by have := a0.isLt; omega)
    hTd1F (by rw [hTd1Abs]; norm_num) (fun u hu => by
      by_cases h32 : u < 32
      · exact ⟨(hPrFB u h32).1, (hPrFB u h32).2.trans (percB0_le_one hu)⟩
      · rcases hPrFP1 u (by omega) hu with hZ | hNZ
        · rw [hZ]; exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
        · rw [hNZ]; exact ⟨by decide, by decide⟩)
    hI.betaNl (fun i _ => hI.hNl _) hI.vNl
  have hA0Base : a0.val * 64 = 0 ∨ a0.val * 64 = 64 := by
    have := a0.isLt; omega
  have hWLin := updateWeightSlice_perc_lin rPos true (a0.val * 64) pr.base.obs s0.head.wLin
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .linear 64 (a0.val * 64) rew pr.base.obs s0.head.betaLin s0.head.hLin s0.head.vLin).val.1
    s0.head.hLin hA0Base hSz0.2.2.2.2.1 (fun i => by simpa using hPrObs i)
    (fun i _ => hI.wLin _) hLinU.1
  have hWNlC := updateWeightSlice_perc_nl_cslu rew (a0.val * 64) pr.base.feats s0.head.wNl
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .nonlinear 64 (a0.val * 64) rew pr.base.feats s0.head.betaNl s0.head.hNl s0.head.vNl).val.1
    s0.head.hNl hA0Base hSz0.2.2.2.2.2.1 hTd1F (by rw [hTd1Abs]; norm_num) hPrFB hPrFP1
    (fun u hu => hI.wNlP0 a0 u hu) (fun u hu1 hu2 => by
      rcases a0 with ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simpa using ⟨(hI.wNlP1 u hu1 hu2).1, (hI.wNlP1 u hu1 hu2).2.2.1.trans (by norm_num)⟩
      · simpa using ⟨(hI.wNlP1 u hu1 hu2).2.1, (hI.wNlP1 u hu1 hu2).2.2.2.1.trans (by norm_num)⟩)
    hNlU.1
  have hWNlA := updateWeightSlice_perc_nl_approx rew (a0.val * 64) pr.base.feats s0.head.wNl
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      .nonlinear 64 (a0.val * 64) rew pr.base.feats s0.head.betaNl s0.head.hNl s0.head.vNl).val.1
    s0.head.hNl hA0Base hSz0.2.2.2.2.2.1 hTd1F (by rw [hTd1Abs]; norm_num)
    (fun u hu => ⟨(hPrFB u hu).1, (hPrFB u hu).2.trans (percB0_le_one (by omega))⟩)
    (fun u hu => hI.wNlP0 a0 u hu) hNlU.1
  have hA1Ne : a1 ≠ a0 := otherFin2_ne a0
  have hA1Out64 : ∀ k, k < 64 →
      a1.val * 64 + k < a0.val * 64 ∨ a0.val * 64 + 64 ≤ a1.val * 64 + k := fun k hk => by
    have h1v := a0.isLt; have h2v := a1.isLt
    have hNe : a1.val ≠ a0.val := fun h => hA1Ne (Fin.ext h)
    omega
  have hMH := updateMemHead_perc_detail s0.head s0.memHead pr rew
    hSz0.2.2.2.2.2.2.2.1 hSz0.2.2.2.2.2.2.1 hTd1F (by rw [hTd1Abs]; norm_num)
    (fun i _ => ⟨by rw [hPrH i]; exact b32_zero_fin,
      by rw [hPrH i, b32_zero_num, abs_zero]; norm_num⟩)
    (fun i hi => by
      rw [hPrAct, hI.betaMem (a0.val * 16 + i) (by have := a0.isLt; omega)]
      exact ⟨csluBetaMemInitConst_spec.1, by linarith [csluBetaMemInitConst_spec.2.1],
        by linarith [csluBetaMemInitConst_spec.2.2]⟩)
    (fun i hi => by
      rw [hPrAct]
      by_cases hEv : i % 2 = 0
      · have hW := hI.wMem i hi hEv
        rcases a0 with ⟨v, hv⟩
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
        · simpa using ⟨hW.1, hW.2.2.1.trans (by norm_num)⟩
        · simpa using ⟨hW.2.1, hW.2.2.2.1.trans (by norm_num)⟩
      · rw [hI.wMemOdd a0 i hi (by omega)]
        exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
  dsimp only at hMH
  rw [hRo1Def] at hMH
  have hBk := updateBankBackpropCslu_t12_detail s0.sparse s0.cross s0.head.wNl pr rew
    hTd1F (by rw [hTd1Abs]; norm_num)
    (fun u hu => by rw [hPrAct]; exact hI.wNlP0 a0 u hu)
    (fun u hu1 hu2 => by
      rw [hPrAct]
      rcases a0 with ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simpa using ⟨(hI.wNlP1 u hu1 hu2).1, (hI.wNlP1 u hu1 hu2).2.2.1.trans (by norm_num)⟩
      · simpa using ⟨(hI.wNlP1 u hu1 hu2).2.1, (hI.wNlP1 u hu1 hu2).2.2.2.1.trans (by norm_num)⟩)
    (fun i _ => hPrH i)
    (fun i => by
      rw [hPrObs i]; split
      · exact cPos32_fin
      · split
        · exact cPos32_fin
        · exact b32_zero_fin)
    hPrQ1
    (fun u hu1 hu2 => ⟨(hPrP1 u hu1 hu2).1, fun hT => Or.inl ((hPrP1 u hu1 hu2).2 hT)⟩)
    ⟨hSz0.2.2.2.2.2.2.2.2.1, hSz0.2.2.2.2.2.2.2.2.2.1, hSz0.2.2.2.2.2.2.2.2.2.2.2.1,
      hSz0.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun k => ⟨(hI.valWAll k).1, (hI.valWAll k).2.trans (by norm_num), hI.valWP1⟩)
    (fun u _ => ⟨by rw [hI.gateB u]; exact b32_zero_fin,
      by rw [hI.gateB u, b32_zero_num, abs_zero]; norm_num,
      fun _ => hI.gateB u, fun _ _ => hI.gateB u⟩)
    (fun u _ => ⟨by rw [hI.vSp u]; exact b32_zero_fin,
      by rw [hI.vSp u, b32_zero_num], by rw [hI.vSp u, b32_zero_num]; norm_num⟩)
    (fun k => by
      by_cases hk : k < 512
      · have hEq : (k / 16) * 16 + k % 16 = k := by omega
        rw [← hEq]
        exact ⟨(hI.gateWMem (k / 16) (k % 16) (by omega) (by omega)).1,
          (hI.gateWMem (k / 16) (k % 16) (by omega) (by omega)).2.2.trans (by norm_num)⟩
      · unfold getB32; rw [dite_eq_right (by rw [hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)]
        exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
  dsimp only at hBk
  rw [hBk1Def] at hBk
  have hRecL1 := perc_step1_rec_learn seed a0 rPos s1 h1 pr hPrP1 hPrQ1 rec1
    (by rw [← hRec1Def, hJP1Def])
  obtain ⟨hR1Sz, hR1Eq, hRBg, hRWg, hRVWg, hRVBg, hRBv, hRWv, hRWvS⟩ := hRecL1
  have hRecT1 := perc_step1_rec_traces seed a0 s1 h1 rec1 obs1 fwdRec.1 fwdRec.2.1 fwdRec.2.2
    hR1Eq hObs1 (fun i hi => ⟨(hFR i hi).1, (hFR i hi).2.1⟩) rec3 hRec3Def.symm
  obtain ⟨hR3ESz, hR3Eq, hREBg, hREWg, hREBv, hREWv⟩ := hRecT1
  have hW0B : ∀ a : Fin 2, ∀ u, 32 ≤ u → u < 64 →
      (getB32 s0.head.wNl (a.val * 64 + u)).Finite ∧
      |numerical32 (getB32 s0.head.wNl (a.val * 64 + u))| ≤ 620 / 10000 := fun a u hu1 hu2 => by
    rcases a with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · simpa using ⟨(hI.wNlP1 u hu1 hu2).1, (hI.wNlP1 u hu1 hu2).2.2.1⟩
    · simpa using ⟨(hI.wNlP1 u hu1 hu2).2.1, (hI.wNlP1 u hu1 hu2).2.2.2.1⟩
  obtain ⟨hOut1, hOutCfg, hOutRng, hOutSC, hOutGt0, hOutGt1, hOutSR, hOutHead, hOutMH, hOutSp,
    hOutCr, hOutMP, hOutMT, hOutHC, hOutPrev⟩ := hStep'
  refine ⟨hOut1,
    { cfg_eq := hOutCfg.trans h1.cfg_eq
      stepCount_eq := by rw [hOutSC, h1.stepCount_eq]
      actRng_eq := hOutRng.trans hSel1R
      sigmaR_one := hOutSR
      gtAccrualP0_zero := hOutGt0
      gtAccrualP1_zero := hOutGt1
      sizes := by
        rw [hOutHead, hOutMH, hOutSp, hOutCr, hOutMP, hOutMT, hR3Eq.1, hR3Eq.2.1, hR3Eq.2.2.1,
          hR3Eq.2.2.2.1, hR3Eq.2.2.2.2,
          hHead.2.2.2.2.2.2.2.2.2.2.1, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hLinU.2.2.1, hNlU.2.2.1]
        exact ⟨hHead.2.1, hHead.2.2.1, hHead.2.2.2.1, hHead.2.2.2.2.1, hWLin.1, hWNlC.1,
          hMH.1, hMH.2.1, hBk.1, by rw [hBk.2.1]; exact hSz0.2.2.2.2.2.2.2.2.2.1,
          by rw [hBk.2.2.1]; exact hSz0.2.2.2.2.2.2.2.2.2.2.1,
          hBk.2.2.2.1, hBk.2.2.2.2.1, hBk.2.2.2.2.2.2.1,
          hR1Sz.1, hR1Sz.2.1, hR1Sz.2.2.1, hR1Sz.2.2.2.1,
          hR3ESz.1, hR3ESz.2.1, hR3ESz.2.2.1, hR3ESz.2.2.2,
          hR1Sz.2.2.2.2.1, hR1Sz.2.2.2.2.2.1, hR1Sz.2.2.2.2.2.2.1, hR1Sz.2.2.2.2.2.2.2⟩
      mem_inIdx_eq := hInIdx.trans h1.mem_inIdx_eq
      cross_idx_eq := by rw [hOutCr, hBk.2.2.2.2.2.1]
      wBias_a0 := by rw [hOutHead]; exact hHead.2.2.2.2.2.1
      wBias_a1 := by
        rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a1 hA1Ne).1, hI.wBias]
      betaBias_a0 := by rw [hOutHead]; exact hHead.2.2.2.2.2.2.1
      betaBias_a1 := by
        rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a1 hA1Ne).2.1, hI.betaBias a1.val a1.isLt]
      hBias_a1 := by rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a1 hA1Ne).2.2.1, hI.hBias]
      vBias_a1 := by rw [hOutHead, (hHead.2.2.2.2.2.2.2.2.2.1 a1 hA1Ne).2.2.2, hI.vBias]
      betaLin_init := fun i hi => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hLinU.2.1 i hi
      hLin_a1_zero := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1,
          updateWeightSlice_outside_h _ _ _ _ _ _ _ _ _ (hA1Out64 k hk), hI.hLin]
      vLin_zero := fun i => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hLinU.2.2.2 i
      betaNl_init := fun i hi => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hNlU.2.1 i hi
      hNl_a1_zero := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1,
          updateWeightSlice_outside_h _ _ _ _ _ _ _ _ _ (hA1Out64 k hk), hI.hNl]
      vNl_zero := fun i => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hNlU.2.2.2 i
      wLin_a0 := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1]
        have h := hWLin.2.1 k hk; simp only [beq_true] at h; exact h
      wLin_a1 := fun k hk => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.1, hLinU.2.2.1,
          hWLin.2.2 _ (hA1Out64 k hk), hI.wLin]
      wNl_p0_a0 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        have h1' := hWNlC.2.1 u hu
        have h2' := hWNlA u hu
        rw [hTd1Val, hPrFM u hu] at h2'
        have hEq : rSign rPos / 512 * numerical32 (getB32 (percFeats0 seed) u) =
            rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats0 seed) u) := by ring
        rw [hEq] at h2'
        exact ⟨h1'.1, h1'.2, h2'⟩
      wNl_p0_a1 := fun u hu => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1,
          hWNlC.2.2.2 _ (hA1Out64 u (by omega)), hI.wNlP0 a1 u hu]
      wNl_p1 := fun a u hu1 hu2 => by
        rw [hOutHead, hHead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNlU.2.2.1]
        by_cases hEq : a = a0
        · rw [hEq]
          have h := hWNlC.2.2.1 u hu1 hu2
          exact ⟨h.1, h.2, fun hNe => absurd rfl (hNe.symm ▸ hA1Ne)⟩
        · have hA : a = a1 := by
            have hNe : a.val ≠ a0.val := fun h => hEq (Fin.ext h)
            apply Fin.ext; dsimp only [a1, otherFin2]; have := a.isLt; have := a0.isLt; omega
          rw [hA, hWNlC.2.2.2 _ (hA1Out64 u hu2)]
          exact ⟨(hW0B a1 u hu1 hu2).1, rfl, fun _ => rfl⟩
      wMem_eq := fun a i hi => by
        rw [hOutMH]
        by_cases hEq : a = a0
        · rw [hEq]
          have h := hMH.2.2.2 i hi; rw [hPrAct] at h
          have hZ := h.2.2.2.2.2 (hPrH i)
          exact ⟨h.2.2.2.1, hZ.1, fun hO => hZ.2 (hI.wMemOdd a0 i hi hO),
            fun hNe => absurd rfl (hNe.symm ▸ hA1Ne)⟩
        · have hA : a = a1 := by
            have hNe : a.val ≠ a0.val := fun h => hEq (Fin.ext h)
            apply Fin.ext; dsimp only [a1, otherFin2]; have := a.isLt; have := a0.isLt; omega
          rw [hA, (hMH.2.2.1 a1 (by rw [hPrAct]; exact hA1Ne) i hi).1]
          refine ⟨?_, rfl, fun hO => hI.wMemOdd a1 i hi hO, fun _ => rfl⟩
          by_cases hEv : i % 2 = 0
          · have hW := hI.wMem i hi hEv
            rcases (by have := a1.isLt; omega : a1.val = 0 ∨ a1.val = 1) with h0 | h1v
            · rw [h0, Nat.zero_mul, Nat.zero_add]; exact hW.1
            · rw [h1v, Nat.one_mul]; exact hW.2.1
          · rw [hI.wMemOdd a1 i hi (by omega)]; exact b32_zero_fin
      betaMem_bound := fun a i hi => by
        rw [hOutMH]
        by_cases hEq : a = a0
        · rw [hEq]
          have h := hMH.2.2.2 i hi
          rw [hPrAct, hI.betaMem (a0.val * 16 + i) (by have := a0.isLt; omega)] at h
          exact ⟨h.1, h.2.1, h.2.2.1.trans (by linarith [csluBetaMemInitConst_spec.2.2])⟩
        · have hA : a = a1 := by
            have hNe : a.val ≠ a0.val := fun h => hEq (Fin.ext h)
            apply Fin.ext; dsimp only [a1, otherFin2]; have := a.isLt; have := a0.isLt; omega
          rw [hA, (hMH.2.2.1 a1 (by rw [hPrAct]; exact hA1Ne) i hi).2,
            hI.betaMem (a1.val * 16 + i) (by have := a1.isLt; omega)]
          exact ⟨csluBetaMemInitConst_spec.1, by linarith [csluBetaMemInitConst_spec.2.1],
            by linarith [csluBetaMemInitConst_spec.2.2]⟩
      valW_eq := fun k => by
        rw [hOutSp]
        refine ⟨?_, ?_, hBk.2.2.2.2.2.2.2.2.1⟩
        · rcases hBk.2.2.2.2.2.2.2.1 k with hEq | hF
          · rw [hEq]; exact (hI.valWAll k).1
          · exact hF.1
        · rcases hBk.2.2.2.2.2.2.2.1 k with hEq | hF
          · rw [hEq]
          · exact hF.2
      gateW_eq := fun k => by rw [hOutSp, hBk.2.2.1]; exact ⟨(hI.gateW k).1, rfl⟩
      valB_zero := fun u => by rw [hOutSp, hBk.2.1]; exact hI.valB u
      gateB_props := fun u hu => by
        rw [hOutSp]
        by_cases h32 : u < 32
        · rw [(hBk.2.2.2.2.2.2.2.2.2.2.1 u h32).1]
          exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num,
            fun _ => rfl, fun h => by omega, fun h => by omega⟩
        · by_cases hSup : percPool1Support (u - 32) = true
          · have hG := hBk.2.2.2.2.2.2.2.2.2.2.2.2 u (by omega) hu hSup
            rw [hPrAct, (hPrP1 u (by omega) hu).2 hSup, hI.gateB u, hI.vSp u] at hG
            have hA := perc_step1_gateB_active rew (getB32 s0.head.wNl (a0.val * 64 + u))
              (getB32 bk1.1.gateB u) (getB32 bk1.1.vSp u) hTd1F hTd1Abs
              (hW0B a0 u (by omega) hu).1 ((hW0B a0 u (by omega) hu).2.trans (by norm_num))
              hG.1 hG.2.1
              (fun hNZ => by have h := hG.2.2 hNZ; rw [b32_zero_num, zero_add] at h; exact h)
            exact ⟨hG.1, hA.1, fun h => by omega, fun _ hF => absurd hSup (by rw [hF]; decide),
              fun _ _ => ⟨hA.2.1, hA.2.2.1⟩⟩
          · have hF : percPool1Support (u - 32) = false := Bool.eq_false_iff.mpr hSup
            rw [(hBk.2.2.2.2.2.2.2.2.2.2.2.1 u (by omega) hu hF).1]
            exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num,
              fun h => by omega, fun _ _ => rfl, fun _ hT => absurd hT hSup⟩
      vSp_bound := fun u hu => by
        rw [hOutSp]
        by_cases h32 : u < 32
        · rw [(hBk.2.2.2.2.2.2.2.2.2.2.1 u h32).2, hI.vSp u]
          exact ⟨b32_zero_fin, by rw [b32_zero_num], by rw [b32_zero_num]; norm_num⟩
        · by_cases hSup : percPool1Support (u - 32) = true
          · have hG := hBk.2.2.2.2.2.2.2.2.2.2.2.2 u (by omega) hu hSup
            rw [hPrAct, (hPrP1 u (by omega) hu).2 hSup, hI.gateB u, hI.vSp u] at hG
            have hA := perc_step1_gateB_active rew (getB32 s0.head.wNl (a0.val * 64 + u))
              (getB32 bk1.1.gateB u) (getB32 bk1.1.vSp u) hTd1F hTd1Abs
              (hW0B a0 u (by omega) hu).1 ((hW0B a0 u (by omega) hu).2.trans (by norm_num))
              hG.1 hG.2.1
              (fun hNZ => by have h := hG.2.2 hNZ; rw [b32_zero_num, zero_add] at h; exact h)
            exact hA.2.2.2
          · have hF : percPool1Support (u - 32) = false := Bool.eq_false_iff.mpr hSup
            exact (hBk.2.2.2.2.2.2.2.2.2.2.2.1 u (by omega) hu hF).2
      gwMem_eq := fun u i hu hi => by rw [hOutCr]; exact hBk.2.2.2.2.2.2.2.2.2.1 (u * 16 + i)
      bg_eq := fun i hi => by rw [hOutMP, hR3Eq.1]; exact hRBg i hi
      wg_zero := fun idx => by rw [hOutMP, hR3Eq.1]; exact hRWg idx
      vWg_zero := fun idx => by rw [hOutMT, hR3Eq.2.2.2.1]; exact hRVWg idx
      vBg_zero := fun i hi => by rw [hOutMT, hR3Eq.2.1]; exact hRVBg i hi
      bv_props := fun i hi => by rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.1]; exact hRBv i hi
      wv_props := fun u k hu hk => by
        rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.2.2]; exact hRWv u k hu hk
      wv_sym := fun u k1 k2 hu hk1 hk2 hK1 hK2 => by
        rw [hOutMP, hR3Eq.1, hOutMT, hR3Eq.2.2.2.2]; exact hRWvS u k1 k2 hu hk1 hk2 hK1 hK2
      hCur_zero := fun i => by rw [hOutHC]; exact hHNextZ i
      eBg_zero := fun i => by rw [hOutMT]; exact hREBg i
      eWg_zero := fun idx => by rw [hOutMT]; exact hREWg idx
      eBv_props := fun i hi => by rw [hOutMT]; exact hREBv i hi
      eWv_props := fun u k hu hk => by rw [hOutMT]; exact hREWv u k hu hk
      prev_eq := ⟨{ base := { obs := obs1, feats := fwdBank.1, pPre := fwdBank.2.1,
                              qPre := fwdBank.2.2, action := a1, qVal := getB32 qVals1 a1.val },
                    prevH := fwdRec.2.2 }, hOutPrev,
        rfl, hQ1, hObs1, hP0Match, hP0B, fun u hu1 hu2 => (hP1 u hu1 hu2).1,
        fun u hu1 hu2 => ⟨(hP1 u hu1 hu2).2.1, (hP1 u hu1 hu2).2.2.1, (hP1 u hu1 hu2).2.2.2.1⟩,
        fun u hu1 hu2 => (hP1 u hu1 hu2).2.2.2.2, hHNextZ⟩ }⟩

end AcornVerif.V2.CsluPerceivingSteps
