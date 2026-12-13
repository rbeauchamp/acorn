module

public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2PerceivingFrame2Worlds
public import AcornVerif.V2.AgentV2PerceivingFrame2Dyn

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2PerceivingFrame2Rep
open AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

private theorem v2_actionAt_eq_r2a2_perc
    (world : PolyWorld perceivingProbeInterface) (seed : UInt64) (s0 : world.State) (t : Nat) :
    PolyKernel.actionAt world
        (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed) s0 t =
      PolyKernel.actionAt world
        (wireFactoryPolyAgent r2a2CapWireFactory perceivingProbeWireInterface seed) s0 t :=
  v2WireFactory_actionAt_eq_r2a2Cap perceivingProbeWireInterface world seed s0 t

private theorem perc_actionPerm_other_inv
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat) (a : Fin 2) :
    π.invFun (otherFin2 a) = otherFin2 (π.invFun a) := by
  have hNe : π.invFun (otherFin2 a) ≠ π.invFun a := fun h =>
    otherFin2_ne a
      ((π.right_inv (otherFin2 a)).symm.trans ((congrArg π.toFun h).trans (π.right_inv a)))
  exact (fin2_eq_or_eq_other (π.invFun a) (π.invFun (otherFin2 a))).resolve_left hNe

private theorem perc_permute_singleton_other
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat) (a : Fin 2) :
    permuteActionMask π (singletonMask2 (otherFin2 (π.invFun a))) =
      singletonMask2 (otherFin2 a) := by
  have h := permuteActionMask_singletonMask2 π (otherFin2 (π.invFun a))
  have hTo : π.toFun (otherFin2 (π.invFun a)) = otherFin2 a := by
    rw [← perc_actionPerm_other_inv π a]; exact π.right_inv (otherFin2 a)
  rw [hTo] at h; exact h

theorem perc_step4 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s4 : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (h4 : PercInv4 seed a0 rPos s4) :
    let w := perceivingProbeWireInterface
    let p4 :=
      perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)) Binary32.zero
    let out := r2a2CapWireFactory.step w s4 p4
    out.1 = otherFin2 a0 ∧ PercInv5 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let a1 := otherFin2 a0
  let p4 : PolyPercept w.iface :=
    perceivingProbePercept perceivingEmptyObs (singletonMask2 a1) Binary32.zero
  set obs4 := (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s4.cfg p4.obs).val
  have hObs4Z : ∀ i, getB32 obs4 i = .zero :=
    encodeObs_allZero s4.cfg p4.obs rfl (fun j => by
      simp [p4, perceivingProbePercept, perceivingEmptyObs, Vector.get])
  have hFwd4 := forwardBank_empty_t4_bound s4 obs4 h4.cfg_eq hObs4Z
    (fun k => (h4.valW_bound k).1) (fun k => (h4.gateW_bound k).1) h4.valB_bound h4.gateB_bound
  set fwd4 := (forwardBankCosted defaultR2A2CapOps s4 obs4).val
  set qVals4 := (evalQValuesCosted defaultR2A2CapOps s4 obs4 fwd4.1).val
  have hWLinF : ∀ i,
    (getB32 s4.head.wLin i).Finite ∧ |numerical32 (getB32 s4.head.wLin i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [h4.wLin_a0 k hk]; split
        · cases rPos
          · exact ⟨wStepM_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
          · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
        · split
          · cases rPos
            · exact ⟨wStepM_fin, by
                simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
            · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
          · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
      · rw [h4.wLin_a1 k hk]; split
        · cases rPos
          · exact ⟨wStepP_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepP_num]; norm_num⟩
          · exact ⟨wStepM_fin, by simp only [↓reduceIte, wStepM_num]; norm_num⟩
        · split
          · cases rPos
            · exact ⟨wStepM_fin, by
                simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
            · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
          · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
    · unfold getB32; rw [dite_eq_right (by rw [h4.sizes.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hWNlF : ∀ i, (getB32 s4.head.wNl i).Finite ∧ |numerical32 (getB32 s4.head.wNl i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · have h := h4.wNl_bound a0 k hk
        exact ⟨h.1, h.2.trans (by linarith [percB0_le_one hk])⟩
      · have h := h4.wNl_bound (otherFin2 a0) k hk
        exact ⟨h.1, h.2.trans (by linarith [percB0_le_one hk])⟩
    · unfold getB32; rw [dite_eq_right (by rw [h4.sizes.2.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hQ4Approx := evalQValues_t4_approx s4 obs4 fwd4.1 a1 h4.cfg_eq hObs4Z
    (fun i => (hWLinF i).1) (h4.wNl_bound a1) (fun u hu => ⟨(hFwd4 u hu).1, (hFwd4 u hu).2.2⟩)
    (by rw [h4.wBias_a1]; cases rPos <;> [exact s3mWBias_fin; exact s3pWBias_fin])
    (by rw [h4.wBias_a1]; cases rPos
        · simp only [Bool.false_eq_true, ↓reduceIte, s3mWBias_num]; norm_num
        · simp only [↓reduceIte, s3pWBias_num]; norm_num)
  have hSelAct4 : (@selectActionRawCosted w defaultR2A2CapOps s4.cfg qVals4 p4.available
    s4.rng).val.1 = a1 :=
    selectActionRaw_singleton w s4.cfg qVals4 p4.available a1
      (fun x => perc_singleton_allowed a1 x) s4.rng
  have hSelRng4 := selectActionRaw_rng w s4.cfg qVals4 p4.available s4.rng
  have hSelLeg4 : p4.available.allowed[a1] = true :=
    (perc_singleton_allowed a1 a1).mpr rfl
  set rng5 := Rng.advance 2 s4.rng
  set qAct4 := getB32 qVals4 a1.val
  have hStepEq := r2a2Step_unfold_perc s4 p4 a1 qAct4 rng5 hSelAct4 hSelRng4 rfl
  change (r2a2CapWireFactory.step w s4 p4).1 = a1 ∧
    PercInv5 seed a0 rPos (r2a2CapWireFactory.step w s4 p4).2
  rw [hStepEq]; refine ⟨rfl, ?_⟩; dsimp only
  obtain ⟨pr4, hPr4, hPrAct, hPrQ, hPrObs, hPrFeats, hPrP, hPrQPre⟩ := h4.prev_eq
  unfold stepCoreUpdateCosted; simp only [costedBind_val, CostedWith.op_val, hPr4]
  have hP4R : p4.reward = Binary32.zero := rfl
  have hRn : applyRewNorm defaultR2A2CapOps s4.cfg s4.sigmaR (admitOp defaultR2A2CapOps p4.reward) =
      (Binary32.one, .zero) := by
    rw [hP4R, h4.cfg_eq, h4.sigmaR_one]; exact perc_applyRewNorm_zero
  set td4 := (Binary32.zero.add ((s4.cfg.gamma.mul qAct4).sub pr4.qVal)).project ⟨0x43800000⟩
  have hTd4Bounds : td4.Finite ∧ |numerical32 td4| ≤ 1 / 500 := by
    dsimp only [td4]; rw [h4.cfg_eq, cfgForWire_gamma, hPrQ]
    have hQ4B : |numerical32 qAct4| ≤ 1 / 10 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 qAct4)
        (numerical32 (getB32 s4.head.wBias a1.val))
      have hQA := hQ4Approx.2
      rw [h4.wBias_a1] at h1 hQA
      cases rPos
      · simp only [Bool.false_eq_true, ↓reduceIte, s3mWBias_num] at h1 hQA
        norm_num at h1 hQA; linarith
      · simp only [↓reduceIte, s3pWBias_num] at h1 hQA
        norm_num at h1 hQA; linarith
    have hGM := b32_mul_rel defaultGamma qAct4 defaultGamma_fin hQ4Approx.1 (by
      rw [abs_mul, defaultGamma_num]; norm_num at hQ4B ⊢;
        nlinarith [abs_nonneg (numerical32 qAct4)])
    have hPrQF : (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).Finite := by
      cases rPos <;> [exact r2a2BiasNeg1_fin; exact r2a2BiasPos1_fin]
    have hPrQB : |numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)| =
      1 / 16 := by
      cases rPos
      · simp only [Bool.false_eq_true, ↓reduceIte, r2a2BiasNeg1_num]; norm_num
      · simp only [↓reduceIte, r2a2BiasPos1_num]; norm_num
    have hGMB : |numerical32 (defaultGamma.mul qAct4)| ≤ 1 / 10 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (defaultGamma.mul qAct4))
        (numerical32 defaultGamma * numerical32 qAct4)
      rw [defaultGamma_num] at h1 hGM
      have h2 := abs_mul (15938355 / 16777216 : ℚ) (numerical32 qAct4)
      rw [h2, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 15938355 / 16777216)] at h1
      linarith [hGM.2]
    have hSub := b32_sub_rel _ _ hGM.1 hPrQF (by
      have := abs_sub (numerical32 (defaultGamma.mul qAct4))
        (numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))
      linarith)
    have hSubSmall : |numerical32 ((defaultGamma.mul qAct4).sub
        (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))| ≤ 15 / 10000 := by
      have h1 := abs_sub_abs_le_abs_sub
        (numerical32 ((defaultGamma.mul qAct4).sub (if rPos then r2a2BiasPos1Const else
          r2a2BiasNeg1Const)))
        (numerical32 (defaultGamma.mul qAct4) - numerical32 (if rPos then
          r2a2BiasPos1Const else r2a2BiasNeg1Const))
      have h2 : |numerical32 defaultGamma * numerical32 qAct4 -
          numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)| ≤ 13 / 10000 := by
        have hSplit : numerical32 defaultGamma * numerical32 qAct4 -
            numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) =
            numerical32 defaultGamma * (numerical32 qAct4 -
              numerical32 (getB32 s4.head.wBias a1.val)) +
            (numerical32 defaultGamma * numerical32 (getB32 s4.head.wBias a1.val) -
              numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)) := by ring
        rw [hSplit, defaultGamma_num]
        have hT := abs_add_le
          ((15938355 / 16777216 : ℚ) * (numerical32 qAct4 -
            numerical32 (getB32 s4.head.wBias a1.val)))
          ((15938355 / 16777216 : ℚ) * numerical32 (getB32 s4.head.wBias a1.val) -
            numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))
        rw [abs_mul] at hT
        have hPart2 : |(15938355 / 16777216 : ℚ) * numerical32 (getB32 s4.head.wBias a1.val) -
            numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)| ≤ 7 / 10000 := by
          rw [h4.wBias_a1]
          cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, s3pWBias_num, s3mWBias_num,
            r2a2BiasPos1_num, r2a2BiasNeg1_num] <;> norm_num
        have hGPos : |(15938355 / 16777216 : ℚ)| = 15938355 / 16777216 := by norm_num
        rw [hGPos] at hT; linarith [hQ4Approx.2]
      have h3 : |numerical32 (defaultGamma.mul qAct4) -
          numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)| ≤ 14 / 10000 := by
        have hS : numerical32 (defaultGamma.mul qAct4) -
            numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) =
            (numerical32 (defaultGamma.mul qAct4) - numerical32 defaultGamma * numerical32 qAct4) +
            (numerical32 defaultGamma * numerical32 qAct4 -
              numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)) := by ring
        rw [hS]
        have :=
          abs_add_le (numerical32 (defaultGamma.mul qAct4) -
          numerical32 defaultGamma * numerical32 qAct4)
          (numerical32 defaultGamma * numerical32 qAct4 -
            numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))
        linarith [hGM.2]
      linarith [hSub.2]
    have hAdd0 := b32_add_rel .zero _ b32_zero_fin hSub.1 (by
      rw [b32_zero_num, zero_add]; linarith)
    have hAddB : |numerical32 (Binary32.zero.add ((defaultGamma.mul qAct4).sub
        (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)))| ≤ 1 / 500 := by
      have h1 := abs_sub_abs_le_abs_sub
        (numerical32 (Binary32.zero.add ((defaultGamma.mul qAct4).sub
          (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))))
        (numerical32 Binary32.zero + numerical32 ((defaultGamma.mul qAct4).sub
          (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)))
      rw [b32_zero_num, zero_add] at h1 hAdd0; linarith [hAdd0.2]
    have hProjId : (Binary32.zero.add ((defaultGamma.mul qAct4).sub
        (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))).project ⟨0x43800000⟩ =
        Binary32.zero.add ((defaultGamma.mul qAct4).sub
          (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const)) := by
      let x := Binary32.zero.add ((defaultGamma.mul qAct4).sub
        (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))
      change x.project ⟨0x43800000⟩ = x
      unfold Binary32.project
      have hNotNaN : x.isNaN = false := Binary32.finite_not_nan x hAdd0.1
      have hHiF : (⟨0x43800000⟩ : Binary32).Finite := by decide
      have hLoF : (⟨0x43800000⟩ : Binary32).negate.Finite := by decide
      have hHiN : numerical32 (⟨0x43800000⟩ : Binary32) = 256 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = 256; norm_num
      have hLoN : numerical32 (⟨0x43800000⟩ : Binary32).negate = -256 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = -256; norm_num
      have hB := abs_le.mp hAddB
      have hNLtHi : (⟨0x43800000⟩ : Binary32).less x = false := by
        rw [numerical32_less _ _ hHiF hAdd0.1, hHiN]
        exact decide_eq_false (not_lt.mpr (by linarith))
      have hNLtLo : x.less (⟨0x43800000⟩ : Binary32).negate = false := by
        rw [numerical32_less _ _ hAdd0.1 hLoF, hLoN]
        exact decide_eq_false (not_lt.mpr (by linarith))
      rw [ite_eq_right (by rw [hNotNaN]; exact Bool.false_ne_true),
        ite_eq_right (by rw [hNLtHi]; exact Bool.false_ne_true),
        ite_eq_right (by rw [hNLtLo]; exact Bool.false_ne_true)]
    rw [hProjId]; exact ⟨hAdd0.1, hAddB⟩
  unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, hRn]
  let s4' : Acorn.R2A2Cap.AgentState w :=
    { cfg := s4.cfg, rng := rng5, stepCount := s4.stepCount, gtAccrual := s4.gtAccrual,
      sigmaR := Binary32.one, sparse := s4.sparse, head := s4.head, stats := s4.stats,
      prev := some pr4 }
  have hLinB := updateBlockBetas_zero_xs (Config.forWire w) .linear 64 (a0.val * 64) 128 td4
    pr4.obs s4.head.betaLin s4.head.hLin s4.head.vLin (by have := a0.isLt; omega) hPrObs
    h4.betaLin_init h4.vLin_zero (cfgForWire_betaMin w) (cfgForWire_betaMaxLin w)
    (Or.inl (cfgForWire_etaLin w))
  have hNlB := updateBlockBetas_zero_xs (Config.forWire w) .nonlinear 64 (a0.val * 64) 128 td4
    pr4.feats s4.head.betaNl s4.head.hNl s4.head.vNl (by have := a0.isLt; omega) hPrFeats
    h4.betaNl_init h4.vNl_zero (cfgForWire_betaMin w) (cfgForWire_betaMaxNl w)
    (Or.inr (cfgForWire_etaNl w))
  set upd4 := (updateHeadBetasCosted defaultR2A2CapOps s4' pr4 td4).val
  have hUpdLin : upd4.lin = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .linear 64
      (a0.val * 64) td4 pr4.obs s4.head.betaLin s4.head.hLin s4.head.vLin).val := by
    dsimp only [upd4]
    rw [updateHeadBetas_lin_eq]
    dsimp only [s4']
    rw [h4.cfg_eq, hPrAct, cfgForWire_obsDim]
  have hUpdNl : upd4.nl = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .nonlinear 64
      (a0.val * 64) td4 pr4.feats s4.head.betaNl s4.head.hNl s4.head.vNl).val := by
    dsimp only [upd4]
    rw [updateHeadBetas_nl_eq]
    dsimp only [s4']
    rw [h4.cfg_eq, hPrAct, cfgForWire_bankSize]
  have hWLin4 := updateWeightSlice_zero_xs_preserves td4 (a0.val * 64) pr4.obs s4.head.wLin
    upd4.lin.1 s4.head.hLin (by have := a0.isLt; omega) h4.sizes.2.2.2.2.1 hTd4Bounds.1
    (hTd4Bounds.2.trans (by norm_num)) hPrObs hWLinF (by rw [hUpdLin]; exact hLinB.1)
  have hWNl4 := updateWeightSlice_zero_xs_preserves td4 (a0.val * 64) pr4.feats s4.head.wNl
    upd4.nl.1 s4.head.hNl (by have := a0.isLt; omega) h4.sizes.2.2.2.2.2.1 hTd4Bounds.1
    (hTd4Bounds.2.trans (by norm_num)) hPrFeats hWNlF (by rw [hUpdNl]; exact hNlB.1)
  have hSp4 := updateSparseBank_zeroObs_step s4.sparse s4.head.wNl pr4 td4 (96 / 10000)
    (by norm_num) le_rfl hTd4Bounds.1 (hTd4Bounds.2.trans (by norm_num))
    (fun u hu => by
      have h := h4.wNl_bound pr4.action u hu
      exact ⟨h.1, h.2.trans (by linarith [percB0_le_one hu])⟩)
    hPrObs hPrP hPrQPre h4.valB_bound h4.gateB_bound h4.vSp_even h4.valW_bound h4.gateW_bound
    ⟨h4.sizes.2.2.2.2.2.2.1, h4.sizes.2.2.2.2.2.2.2⟩
  set hd4 := (updateReadoutWeightsCosted defaultR2A2CapOps s4' pr4 td4 upd4).val
  set sp4 :=
    (updateSparseBankWeightsCosted defaultR2A2CapOps s4.cfg s4.sparse s4.head.wNl pr4 td4).val
  have hSp4Eq : sp4 = (updateSparseBankWeightsCosted defaultR2A2CapOps (Config.forWire w)
      s4.sparse s4.head.wNl pr4 td4).val := by dsimp only [sp4]; rw [h4.cfg_eq]
  have hU := r2a2_updateUtilities_preserves { s4' with sparse := sp4, head := hd4 } fwd4.1
  have hMat :
      (updateUtilitiesCosted defaultR2A2CapOps
        { s4' with sparse := sp4, head := hd4 } fwd4.1).val.stepCount + 1 <
      (updateUtilitiesCosted defaultR2A2CapOps
        { s4' with sparse := sp4, head := hd4 } fwd4.1).val.cfg.maturity := by
    rw [hU.2.2.1, hU.1]; dsimp only [s4']
    rw [h4.cfg_eq, h4.stepCount_eq, cfgForWire_maturity]; decide
  have hGt := r2a2_applyGt_noReplace
    { (updateUtilitiesCosted defaultR2A2CapOps
        { s4' with sparse := sp4, head := hd4 } fwd4.1).val with
      stepCount := (updateUtilitiesCosted defaultR2A2CapOps
        { s4' with sparse := sp4, head := hd4 } fwd4.1).val.stepCount + 1 }
    hMat (hU.2.2.2.1.trans h4.gtAccrual_zero)
  dsimp only [s4'] at hGt
  rw [hGt]; dsimp only
  have hEffABias4 : upd4.effABias.Finite ∧ 0 ≤ numerical32 upd4.effABias ∧
      numerical32 upd4.effABias ≤ 8 / 100 := by
    dsimp only [upd4]
    rw [updateHeadBetas_effABias_eq]
    dsimp only [s4']
    rw [h4.cfg_eq, hPrAct, h4.betaBias_a0]
    have hDbB : let dB := (computeDb defaultR2A2CapOps (Config.forWire w) td4 Binary32.one
        (getB32 s4.head.hBias a0.val) (getB32 s4.head.vBias a0.val)).2
      dB.Finite ∧ |numerical32 dB| ≤ 9 / 100 := by
      dsimp only; unfold computeDb
      dsimp (config := { zetaHave := true }) only
      have hAbs1 : (abs32 Binary32.one == .zero) = false := by decide
      rw [ite_eq_right (by rw [hAbs1]; exact Bool.false_ne_true), cfgForWire_normMin,
        cfgForWire_metaStep, cfgForWire_itoKappa]
      set g := admitOp defaultR2A2CapOps
        ((td4.mul Binary32.one).mul (getB32 s4.head.hBias a0.val))
      set vn := maxEmaUpdate defaultR2A2CapOps
        (Config.forWire perceivingProbeWireInterface).lambdaV
        (Config.forWire perceivingProbeWireInterface).oneMinusLambdaV
        (getB32 s4.head.vBias a0.val) (abs32 g)
      set u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vn
      have hU := maxEmaNorm_bounds g vn
      have hLinM := b32_mul_rel defaultMetaStep u defaultMetaStep_fin hU.1 (by
        rw [abs_mul, defaultMetaStep_num]; norm_num at hU ⊢; linarith [hU.2])
      have hLinB : |numerical32 (defaultMetaStep.mul u)| ≤ 81 / 1000 := by
        have h1 := abs_sub_abs_le_abs_sub
          (numerical32 (defaultMetaStep.mul u)) (numerical32 defaultMetaStep * numerical32 u)
        have hLM := hLinM.2
        rw [abs_mul, defaultMetaStep_num] at h1
        rw [defaultMetaStep_num] at hLM
        have hP : |(10737418 / 134217728 : ℚ)| = 10737418 / 134217728 := by norm_num
        rw [hP] at h1; linarith [hU.2]
      rw [admitOp_eq_self _ hLinM.1]
      set lin := defaultMetaStep.mul u
      have hSq := b32_mul_rel lin lin hLinM.1 hLinM.1 (by
        rw [abs_mul]; nlinarith [abs_nonneg (numerical32 lin)])
      have hSqB : |numerical32 (lin.mul lin)| ≤ 7 / 1000 := by
        have h1 := abs_sub_abs_le_abs_sub (numerical32 (lin.mul lin))
          (numerical32 lin * numerical32 lin)
        rw [abs_mul] at h1; nlinarith [hSq.2, abs_nonneg (numerical32 lin)]
      have hIto := b32_mul_rel defaultItoKappa (lin.mul lin) defaultItoKappa_fin hSq.1 (by
        rw [abs_mul, defaultItoKappa_num]
        have hP : |(1 / 2 : ℚ)| = 1 / 2 := by norm_num
        rw [hP]; linarith)
      have hItoB : |numerical32 (defaultItoKappa.mul (lin.mul lin))| ≤ 4 / 1000 := by
        have h1 := abs_sub_abs_le_abs_sub (numerical32 (defaultItoKappa.mul (lin.mul lin)))
          (numerical32 defaultItoKappa * numerical32 (lin.mul lin))
        have hIM := hIto.2
        rw [abs_mul, defaultItoKappa_num] at h1
        rw [defaultItoKappa_num] at hIM
        have hP : |(1 / 2 : ℚ)| = 1 / 2 := by norm_num
        rw [hP] at h1; linarith
      rw [admitOp_eq_self _ hIto.1]
      set ito := defaultItoKappa.mul (lin.mul lin)
      have hSub := b32_sub_rel lin ito hLinM.1 hIto.1 (by
        have h2 := abs_sub_le (numerical32 lin) 0 (numerical32 ito)
        rw [sub_zero, zero_sub, abs_neg] at h2; linarith)
      rw [admitOp_eq_self _ hSub.1]
      dsimp only
      refine ⟨hSub.1, ?_⟩
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (lin.sub ito))
        (numerical32 lin - numerical32 ito)
      have h2 := abs_sub_le (numerical32 lin) 0 (numerical32 ito)
      rw [sub_zero, zero_sub, abs_neg] at h2
      linarith [hSub.2]
    set dBB := (computeDb defaultR2A2CapOps (Config.forWire w) td4 Binary32.one
      (getB32 s4.head.hBias a0.val) (getB32 s4.head.vBias a0.val)).2
    set bB0 := updateBetaOp defaultR2A2CapOps (Config.forWire w) .bias r2a2BetaBiasInitConst dBB
    have hbB0Props : bB0.Finite ∧ -(3 : ℚ) ≤ numerical32 bB0 ∧ numerical32 bB0 ≤ -(268 / 100) := by
      dsimp only [bB0]
      rw [perc_updateBetaBias_eq]
      have hAd : ∀ x, admit32 x = admitOp defaultR2A2CapOps x := fun _ => rfl
      rw [hAd, hAd, admitOp_eq_self _ r2a2BetaBiasInit_fin, admitOp_eq_self _ hDbB.1]
      have hAdd := binary32_rounded_add r2a2BetaBiasInitConst dBB r2a2BetaBiasInit_fin hDbB.1 (by
        have h1 := abs_add_le (numerical32 r2a2BetaBiasInitConst) (numerical32 dBB)
        rw [r2a2BetaBiasInit_num] at h1 ⊢; norm_num at h1 ⊢; linarith [hDbB.2])
      have hRel :=
        binary32_add_relative r2a2BetaBiasInitConst dBB r2a2BetaBiasInit_fin hDbB.1 hAdd.1
      have hAddRange : -(3 : ℚ) ≤ numerical32 (r2a2BetaBiasInitConst.add dBB) ∧
          numerical32 (r2a2BetaBiasInitConst.add dBB) ≤ -(268 / 100) := by
        have hD := abs_le.mp hDbB.2
        have hE := abs_le.mp hRel
        have hP : (1 : ℚ) / 2 ^ 150 ≤ 1 / 16777216 := by norm_num
        have hAbsS : |numerical32 r2a2BetaBiasInitConst + numerical32 dBB| ≤ 3 := by
          rw [r2a2BetaBiasInit_num, abs_le]; constructor <;> linarith
        have hBI := r2a2BetaBiasInit_num
        constructor <;> linarith
      have hNotNaN : (r2a2BetaBiasInitConst.add dBB).isNaN = false :=
        Binary32.finite_not_nan _ hAdd.1
      have hNLtLo : (r2a2BetaBiasInitConst.add dBB).less defaultBetaMin = false := by
        rw [numerical32_less _ _ hAdd.1 r2a2BetaMin_fin, r2a2BetaMin_num]
        exact decide_eq_false (not_lt.mpr (by linarith))
      have hNGtHi : r2a2BetaBiasMaxConst.less (r2a2BetaBiasInitConst.add dBB) = false := by
        rw [numerical32_less _ _ r2a2BetaBiasMax_fin hAdd.1, r2a2BetaBiasMax_num]
        exact decide_eq_false (not_lt.mpr (by linarith))
      rw [Binary32.saturate_eq_less, hNotNaN, hNLtLo, hNGtHi]
      exact ⟨hAdd.1, hAddRange.1, hAddRange.2⟩
    have hExp := perc_exp_le_etaBias bB0 hbB0Props.1 hbB0Props.2.1 hbB0Props.2.2
    rw [cfgForWire_etaBias]
    have hSsEq : stepSizeOp defaultR2A2CapOps bB0 = stepSize32 bB0 := rfl
    rw [hSsEq, ite_eq_right (by rw [hExp.2.2.2]; exact Bool.false_ne_true)]
    exact ⟨hExp.1, hExp.2.1, hExp.2.2.1⟩
  have hWB4A0 : (getB32 hd4.wBias a0.val).Finite ∧
      |numerical32 (getB32 hd4.wBias a0.val) - (if rPos then 1 / 16 else -(1 / 16))| ≤
        1 / 4000 := by
    dsimp only [hd4]
    rw [updateReadoutWeights_wBias_eq]
    dsimp only [s4']
    rw [hPrAct, h4.cfg_eq, cfgForWire_weightBound,
      getB32_setB32_eq _ _ _ (by rw [h4.sizes.1]; exact a0.isLt), h4.wBias_a0]
    have hOldF : (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).Finite := by
      cases rPos <;> [exact r2a2BiasNeg1_fin; exact r2a2BiasPos1_fin]
    have hOldN : numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) =
        if rPos then 1 / 16 else -(1 / 16) := by
      cases rPos <;> [exact r2a2BiasNeg1_num; exact r2a2BiasPos1_num]
    have hStMul := b32_mul_rel upd4.effABias td4 hEffABias4.1 hTd4Bounds.1 (by
      rw [abs_mul, abs_of_nonneg hEffABias4.2.1]; nlinarith [hEffABias4.2.2, hTd4Bounds.2])
    have hStB : |numerical32 (upd4.effABias.mul td4)| ≤ 2 / 10000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (upd4.effABias.mul td4))
        (numerical32 upd4.effABias * numerical32 td4)
      rw [abs_mul, abs_of_nonneg hEffABias4.2.1] at h1
      nlinarith [hStMul.2, hEffABias4.2.2, hTd4Bounds.2]
    have hAdd := b32_add_rel _ _ hOldF hStMul.1 (by
      have := abs_add_le (numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const))
        (numerical32 (upd4.effABias.mul td4))
      rw [hOldN] at this ⊢
      cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
        norm_num at this ⊢ <;> linarith)
    have hAddDiff : |numerical32 ((if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).add
        (upd4.effABias.mul td4)) - (if rPos then 1 / 16 else -(1 / 16))| ≤ 1 / 4000 := by
      have hSplit : numerical32 ((if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).add
            (upd4.effABias.mul td4)) - (if rPos then 1 / 16 else -(1 / 16)) =
          (numerical32 ((if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).add
            (upd4.effABias.mul td4)) -
            (numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) +
              numerical32 (upd4.effABias.mul td4))) +
          numerical32 (upd4.effABias.mul td4) := by rw [hOldN]; ring
      rw [hSplit]
      have hT := abs_add_le
        (numerical32 ((if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).add
          (upd4.effABias.mul td4)) -
          (numerical32 (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) +
            numerical32 (upd4.effABias.mul td4)))
        (numerical32 (upd4.effABias.mul td4))
      linarith [hAdd.2, hT]
    have hAddAbs : |numerical32 ((if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).add
        (upd4.effABias.mul td4))| ≤ 512 := by
      have := abs_sub_abs_le_abs_sub
        (numerical32 ((if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const).add
          (upd4.effABias.mul td4)))
        (if rPos then (1 / 16 : ℚ) else -(1 / 16))
      cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at this hAddDiff ⊢ <;>
        norm_num at this hAddDiff <;> linarith
    rw [saturate_weightBound_id _ hAdd.1 hAddAbs]
    exact ⟨hAdd.1, hAddDiff⟩
  have hNeVal : a1.val ≠ a0.val := fun h => otherFin2_ne a0 (Fin.ext h)
  have hHdWLin : hd4.wLin = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td4 Binary32.one 64 (a0.val * 64) pr4.obs s4.head.wLin upd4.lin.1
      s4.head.hLin).val.1 := by
    dsimp only [hd4]
    rw [updateReadoutWeights_wLin_eq]
    dsimp only [s4']
    rw [h4.cfg_eq, hPrAct, cfgForWire_obsDim, cfgForWire_weightBound, hUpdLin, hLinB.2.2.1]
  have hHdWNl : hd4.wNl = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td4 Binary32.one 64 (a0.val * 64) pr4.feats s4.head.wNl upd4.nl.1
      s4.head.hNl).val.1 := by
    dsimp only [hd4]
    rw [updateReadoutWeights_wNl_eq]
    dsimp only [s4']
    rw [h4.cfg_eq, hPrAct, cfgForWire_bankSize, cfgForWire_weightBound, hUpdNl, hNlB.2.2.1]
  have hWLinExact : ∀ i, getB32 hd4.wLin i = getB32 s4.head.wLin i := fun i => by
    rw [hHdWLin]
    refine hWLin4.2.2 i ?_
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [h4.wLin_a0 k hk]; split
        · right
          cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
            norm_num
        · split
          · right
            cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
              norm_num
          · left; rfl
      · rw [h4.wLin_a1 k hk]; split
        · right
          cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
            norm_num
        · split
          · right
            cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
              norm_num
          · left; rfl
    · left; unfold getB32; rw [dite_eq_right (by rw [h4.sizes.2.2.2.2.1]; omega)]
  refine
    { cfg_eq := h4.cfg_eq
      rng_eq := by rw [hU.2.1]; dsimp only [s4', rng5]; rw [h4.rng_eq, ← Rng.advance_add]
      valB_bound := fun u => by
        rw [hU.2.2.2.2.2.1, hSp4Eq]
        have h := hSp4.2.2.1 u
        exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      gateB_bound := fun u => by
        rw [hU.2.2.2.2.2.1, hSp4Eq]
        have h := hSp4.2.2.2.1 u
        exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      valW_bound := by rw [hU.2.2.2.2.2.1, hSp4Eq]; exact hSp4.2.2.2.2.2.1
      gateW_bound := by rw [hU.2.2.2.2.2.1, hSp4Eq]; exact hSp4.2.2.2.2.2.2
      wBias_a0 := by rw [hU.2.2.2.2.2.2.1]; exact hWB4A0
      wBias_a1 := by
        rw [hU.2.2.2.2.2.2.1]; dsimp only [hd4]; rw [updateReadoutWeights_wBias_eq]
        dsimp only [s4']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h4.wBias_a1
      wLin_a0 := fun i hi => by rw [hU.2.2.2.2.2.2.1, hWLinExact]; exact h4.wLin_a0 i hi
      wLin_a1 := fun i hi => by rw [hU.2.2.2.2.2.2.1, hWLinExact]; exact h4.wLin_a1 i hi
      wNl_bound := fun a u hu => by
        rw [hU.2.2.2.2.2.2.1, hHdWNl]
        have hP := hWNl4.2.1 (a.val * 64 + u)
        exact ⟨hP.1, by rw [hP.2]; exact (h4.wNl_bound a u hu).2⟩ }

theorem perc_step5_picks (seed : UInt64) (a0 : Fin 2) (rPos hasCue : Bool)
    (hNoExp : seedExploresAt 5 v2SeedToRng seed = false)
    (s5 : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5) :
    let w := perceivingProbeWireInterface
    let p5 := perceivingProbePercept (if hasCue then perceivingMinusObs else perceivingPlusObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
    (r2a2CapWireFactory.step w s5 p5).1 =
      if (rPos == (!hasCue)) then a0 else otherFin2 a0 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let cPos : Bool := !hasCue
  let p5 : PolyPercept w.iface :=
    perceivingProbePercept (if hasCue then perceivingMinusObs else perceivingPlusObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hObsEqRaw : p5.obs = if cPos then perceivingPlusObs else perceivingMinusObs := by
    cases hasCue <;> rfl
  set obs5 := (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s5.cfg p5.obs).val
  have hObs5Eq : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero := fun i => by
    dsimp only [obs5]; rw [h5.cfg_eq, hObsEqRaw]; exact encodeObs_perc cPos i
  have hFwd5 := forwardBank_perc_bound s5 obs5 (192 / 10000) h5.cfg_eq h5.valW_bound h5.gateW_bound
    (Or.inr rfl)
    (fun u => ⟨(h5.valB_bound u).1, (h5.valB_bound u).2.1, fun h0 => by norm_num at h0,
      (h5.valB_bound u).2.2⟩)
    (fun u => ⟨(h5.gateB_bound u).1, (h5.gateB_bound u).2.1, fun h0 => by norm_num at h0,
      (h5.gateB_bound u).2.2⟩)
    (fun i => by dsimp only [obs5]; rw [h5.cfg_eq, hObsEqRaw]; exact percObs_support_bounds cPos i)
  set fwd5 := (forwardBankCosted defaultR2A2CapOps s5 obs5).val
  set qVals5 := (evalQValuesCosted defaultR2A2CapOps s5 obs5 fwd5.1).val
  have hFeats5 : ∀ u,
    u < 64 → (getB32 fwd5.1 u).Finite ∧ |numerical32 (getB32 fwd5.1 u)| ≤ percB5 u := by
    intro u hu; have h := hFwd5 u hu
    rw [ite_eq_right (by norm_num)] at h; exact h
  have hWB0B : |numerical32 (getB32 s5.head.wBias a0.val)| ≤ 1 / 10 := by
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 s5.head.wBias a0.val))
      (if rPos then (1 / 16 : ℚ) else -(1 / 16))
    have hB := h5.wBias_a0.2
    cases rPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 hB; norm_num at h1 hB; linarith
    · simp only [↓reduceIte] at h1 hB; norm_num at h1 hB; linarith
  have hWB1B : |numerical32 (getB32 s5.head.wBias (otherFin2 a0).val)| ≤ 1 / 10 := by
    rw [h5.wBias_a1]
    cases rPos
    · simp only [Bool.false_eq_true, ↓reduceIte, s3mWBias_num]; norm_num
    · simp only [↓reduceIte, s3pWBias_num]; norm_num
  have hQA0 := evalQValues_t5_approx s5 obs5 fwd5.1 a0 rPos cPos true h5.cfg_eq hObs5Eq
    (fun i hi => by simpa using h5.wLin_a0 i hi) (h5.wNl_bound a0) hFeats5 h5.wBias_a0.1 hWB0B
  have hQA1 := evalQValues_t5_approx s5 obs5 fwd5.1 (otherFin2 a0) rPos cPos false h5.cfg_eq
    hObs5Eq
    (fun i hi => by
      have h := h5.wLin_a1 i hi
      cases rPos <;> simpa using h)
    (h5.wNl_bound (otherFin2 a0)) hFeats5
    (by rw [h5.wBias_a1]; cases rPos <;> [exact s3mWBias_fin; exact s3pWBias_fin])
    hWB1B
  let win : Fin 2 := if rPos == cPos then a0 else otherFin2 a0
  let lose : Fin 2 := otherFin2 win
  have hBFt : (false == true) = false := rfl
  have hBTf : (true == false) = false := rfl
  have hGap : 1 / 1000 ≤
      numerical32 (getB32 qVals5 win.val) - numerical32 (getB32 qVals5 lose.val) := by
    have hB1 : |numerical32 (getB32 s5.head.wBias a0.val) -
        numerical32 (getB32 s5.head.wBias (otherFin2 a0).val)| ≤ 43 / 10000 := by
      have hSplit : numerical32 (getB32 s5.head.wBias a0.val) -
            numerical32 (getB32 s5.head.wBias (otherFin2 a0).val) =
          (numerical32 (getB32 s5.head.wBias a0.val) - (if rPos then 1 / 16 else -(1 / 16))) +
          ((if rPos then 1 / 16 else -(1 / 16)) -
            numerical32 (getB32 s5.head.wBias (otherFin2 a0).val)) := by ring
      rw [hSplit, h5.wBias_a1]
      have hT := abs_add_le
        (numerical32 (getB32 s5.head.wBias a0.val) - (if rPos then 1 / 16 else -(1 / 16)))
        ((if rPos then 1 / 16 else -(1 / 16)) - numerical32 (if rPos then s3pWBias else s3mWBias))
      have hP2 : |(if rPos then (1 / 16 : ℚ) else -(1 / 16)) -
          numerical32 (if rPos then s3pWBias else s3mWBias)| ≤ 401 / 100000 := by
        cases rPos
        · simp only [Bool.false_eq_true, ↓reduceIte, s3mWBias_num]; norm_num
        · simp only [↓reduceIte, s3pWBias_num]; norm_num
      linarith [h5.wBias_a0.2]
    have hProdVal : 8 * (numerical32 wStepP * numerical32 cPos32) ≥ 906 / 100000 := by
      rw [wStepP_num, cPos32_num]; norm_num
    have hE0 := abs_le.mp hQA0.2
    have hE1 := abs_le.mp hQA1.2
    have hBD := abs_le.mp hB1
    cases rPos <;> cases hasCue
    · dsimp only [win, lose, cPos] at *
      simp only [Bool.not_false, beq_self_eq_true, hBFt, Bool.false_eq_true,
        ↓reduceIte, otherFin2_other] at hE0 hE1 ⊢
      linarith
    · dsimp only [win, lose, cPos] at *
      simp only [Bool.not_true, beq_self_eq_true, hBFt, hBTf, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      linarith
    · dsimp only [win, lose, cPos] at *
      simp only [Bool.not_false, beq_self_eq_true, hBFt, hBTf, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      linarith
    · dsimp only [win, lose, cPos] at *
      simp only [Bool.not_true, beq_self_eq_true, hBTf, Bool.false_eq_true,
        ↓reduceIte, otherFin2_other] at hE0 hE1 ⊢
      linarith
  have hWinB : |numerical32 (getB32 qVals5 win.val)| ≤ 1 := by
    have hE0 := abs_le.mp hQA0.2
    have hE1 := abs_le.mp hQA1.2
    have hP : |numerical32 wStepP * numerical32 cPos32| ≤ 1 / 100 := by
      rw [wStepP_num, cPos32_num]; norm_num
    have hB0' := abs_le.mp hWB0B; have hB1' := abs_le.mp hWB1B; have hP' := abs_le.mp hP
    dsimp only [win]
    cases rPos <;> cases hasCue
    · dsimp only [cPos] at *
      simp only [Bool.not_false, beq_self_eq_true, hBFt, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
    · dsimp only [cPos] at *
      simp only [Bool.not_true, beq_self_eq_true, hBFt, hBTf, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
    · dsimp only [cPos] at *
      simp only [Bool.not_false, beq_self_eq_true, hBFt, hBTf, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
    · dsimp only [cPos] at *
      simp only [Bool.not_true, beq_self_eq_true, hBTf, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
  have hLoseB : |numerical32 (getB32 qVals5 lose.val)| ≤ 1 := by
    have hE0 := abs_le.mp hQA0.2
    have hE1 := abs_le.mp hQA1.2
    have hP : |numerical32 wStepP * numerical32 cPos32| ≤ 1 / 100 := by
      rw [wStepP_num, cPos32_num]; norm_num
    have hB0' := abs_le.mp hWB0B; have hB1' := abs_le.mp hWB1B; have hP' := abs_le.mp hP
    dsimp only [lose, win]
    cases rPos <;> cases hasCue
    · dsimp only [cPos] at *
      simp only [Bool.not_false, beq_self_eq_true, hBFt, Bool.false_eq_true,
        ↓reduceIte, otherFin2_other] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
    · dsimp only [cPos] at *
      simp only [Bool.not_true, beq_self_eq_true, hBFt, hBTf, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
    · dsimp only [cPos] at *
      simp only [Bool.not_false, beq_self_eq_true, hBFt, hBTf, Bool.false_eq_true,
        ↓reduceIte] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
    · dsimp only [cPos] at *
      simp only [Bool.not_true, beq_self_eq_true, hBTf, Bool.false_eq_true,
        ↓reduceIte, otherFin2_other] at hE0 hE1 ⊢
      rw [abs_le]; constructor <;> linarith
  have hWinF : (getB32 qVals5 win.val).Finite := by
    dsimp only [win]; split <;> [exact hQA0.1; exact hQA1.1]
  have hLoseF : (getB32 qVals5 lose.val).Finite := by
    dsimp only [lose, win]; split <;> [exact hQA1.1; (rw [otherFin2_other]; exact hQA0.1)]
  have hTie := selectTie_of_gap (getB32 qVals5 win.val) (getB32 qVals5 lose.val)
    hWinF hLoseF hWinB hLoseB hGap
  have hNoExp' : s5.rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps s5.cfg.epsilon)) = false := by
    rw [h5.rng_eq, h5.cfg_eq, cfgForWire_epsilon]
    have hAdEps : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
      unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
    rw [hAdEps]; exact hNoExp
  have hLeg : p5.available.allowed[win] = true := Vector.getElem_replicate win.isLt
  have hPick :
      (@selectActionRawCosted w defaultR2A2CapOps s5.cfg qVals5 p5.available s5.rng).val.1 =
        win := by
    refine selectActionRaw_picks_unique_argmax w s5.cfg qVals5 p5.available win s5.rng hNoExp'
      hLeg ?_ ?_ ?_
    · rw [h5.cfg_eq]; exact hTie.2.2.2.1
    · exact hTie.2.2.1
    · intro a _ hNe
      have hAL : a = lose := (fin2_eq_or_eq_other win a).resolve_left hNe
      rw [hAL, h5.cfg_eq]; exact ⟨hTie.1, hTie.2.1, hTie.2.2.2.2⟩
  have hSelRng5 := selectActionRaw_rng w s5.cfg qVals5 p5.available s5.rng
  have hStepEq := r2a2Step_unfold_perc s5 p5 win (getB32 qVals5 win.val) (Rng.advance 2 s5.rng)
    hPick hSelRng5 rfl
  change (r2a2CapWireFactory.step w s5 p5).1 = win
  rw [hStepEq]

theorem v2WireFactory_perceiving_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt 5 v2SeedToRng seed = false)
    (idx : Fin 2 × Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface) :
    (π.invFun (PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx)))
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed)
      perceivingProbeStart 5)).val = (perceivingGoalAction idx).val := by
  rcases idx with ⟨t1, hasCue⟩
  let W' : PolyWorld perceivingProbeWireInterface.iface :=
    permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
  change (π.invFun (PolyKernel.actionAt W'
    (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed)
    perceivingProbeStart 5)).val = (perceivingGoalAction (t1, hasCue)).val
  rw [v2_actionAt_eq_r2a2_perc W' seed perceivingProbeStart 5]
  let ag := wireFactoryPolyAgent r2a2CapWireFactory perceivingProbeWireInterface seed
  have hActEq : ∀ m p, ag.act m p = r2a2CapWireFactory.step perceivingProbeWireInterface m p :=
    wireFactoryPolyAgent_act_eq r2a2CapWireFactory perceivingProbeWireInterface seed
      (r2a2CapWireFactory_legal perceivingProbeWireInterface)
  let p0 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingPlusObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hPer0 : W'.percept perceivingProbeStart = p0 := by
    change permutePolyPercept π (relabelPolyPercept σ p0) = p0
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingPlus,
      permutePolyPercept_perceiving, permuteActionMask_all_eq]
  let r0 : ag.Memory := r2a2CapWireFactory.init perceivingProbeWireInterface seed
  obtain ⟨a0, r1, hOut0⟩ :
      ∃ (a0 : Fin 2) (r1 : Acorn.R2A2Cap.WireState perceivingProbeWireInterface),
        r2a2CapWireFactory.step perceivingProbeWireInterface r0 p0 = (a0, r1) :=
    ⟨_, _, rfl⟩
  have hInv1 : PercInv1 seed a0 r1 := by
    have h := perc_step0 seed
    dsimp (config := { zetaHave := true }) only at h
    rw [hOut0] at h; exact h
  let a0Inv : Fin 2 := π.invFun a0
  have hL1 : PolyKernel.loop W' ag perceivingProbeStart 1 = ((1, a0Inv), r1) := by
    change (W'.step perceivingProbeStart (ag.act r0 (W'.percept perceivingProbeStart)).1,
      (ag.act r0 (W'.percept perceivingProbeStart)).2) = _
    rw [hPer0, hActEq, hOut0]; rfl
  let rPos : Bool := decide (a0Inv = t1)
  let rew1 : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  have hRewEq : (if a0Inv = t1 then Binary32.one else perceivingNegOne32) = rew1 := by
    dsimp only [rew1, rPos]
    by_cases h : a0Inv = t1
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  let mkMask (a : Fin 2) : ActionMask perceivingProbeInterface.maxActions := singletonMask2 a
  have hPermMkOth : permuteActionMask π (mkMask (otherFin2 a0Inv)) = mkMask (otherFin2 a0) :=
    perc_permute_singleton_other π a0
  have hPermMkA0 : permuteActionMask π (mkMask a0Inv) = mkMask a0 :=
    (permuteActionMask_singletonMask2 π a0Inv).trans (congrArg mkMask (π.right_inv a0))
  let p1 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingMinusObs (mkMask (otherFin2 a0)) rew1
  have hPer1 : W'.percept (1, a0Inv) = p1 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingMinusObs
      (mkMask (otherFin2 a0Inv))
      (if a0Inv = t1 then Binary32.one else perceivingNegOne32))) = p1
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingMinus,
      permutePolyPercept_perceiving, hPermMkOth, hRewEq]
  obtain ⟨a1, r2, hOut1⟩ :
      ∃ a1 r2, r2a2CapWireFactory.step perceivingProbeWireInterface r1 p1 = (a1, r2) :=
    ⟨_, _, rfl⟩
  have hStep1 := perc_step1 seed a0 rPos r1 hInv1
  dsimp (config := { zetaHave := true }) only at hStep1
  rw [hOut1] at hStep1
  have hL2 : PolyKernel.loop W' ag perceivingProbeStart 2 = ((2, a0Inv), r2) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 1) = _
    rw [hL1]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer1, hActEq r1 p1, hOut1]; rfl
  let p2 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingEmptyObs (mkMask (otherFin2 a0)) rew1
  have hPer2 : W'.percept (2, a0Inv) = p2 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      (mkMask (otherFin2 a0Inv))
      (if a0Inv = t1 then Binary32.one else perceivingNegOne32))) = p2
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving, hPermMkOth, hRewEq]
  obtain ⟨a2, r3, hOut2⟩ :
      ∃ a2 r3, r2a2CapWireFactory.step perceivingProbeWireInterface r2 p2 = (a2, r3) :=
    ⟨_, _, rfl⟩
  have hStep2 := perc_step2 seed a0 rPos r2 hStep1.2
  dsimp (config := { zetaHave := true }) only at hStep2
  rw [hOut2] at hStep2
  have hL3 : PolyKernel.loop W' ag perceivingProbeStart 3 = ((3, a0Inv), r3) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 2) = _
    rw [hL2]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer2, hActEq r2 p2, hOut2]; rfl
  let p3 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingEmptyObs (mkMask a0) Binary32.zero
  have hPer3 : W'.percept (3, a0Inv) = p3 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      (mkMask a0Inv) Binary32.zero)) = p3
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving, hPermMkA0]
  obtain ⟨a3, r4, hOut3⟩ :
      ∃ a3 r4, r2a2CapWireFactory.step perceivingProbeWireInterface r3 p3 = (a3, r4) :=
    ⟨_, _, rfl⟩
  have hStep3 := perc_step3 seed a0 rPos r3 hStep2.2
  dsimp (config := { zetaHave := true }) only at hStep3
  rw [hOut3] at hStep3
  have hL4 : PolyKernel.loop W' ag perceivingProbeStart 4 = ((4, a0Inv), r4) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 3) = _
    rw [hL3]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer3, hActEq r3 p3, hOut3]; rfl
  let p4 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingEmptyObs (mkMask (otherFin2 a0)) Binary32.zero
  have hPer4 : W'.percept (4, a0Inv) = p4 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      (mkMask (otherFin2 a0Inv)) Binary32.zero)) = p4
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving, hPermMkOth]
  obtain ⟨a4, r5, hOut4⟩ :
      ∃ a4 r5, r2a2CapWireFactory.step perceivingProbeWireInterface r4 p4 = (a4, r5) :=
    ⟨_, _, rfl⟩
  have hStep4 := perc_step4 seed a0 rPos r4 hStep3.2
  dsimp (config := { zetaHave := true }) only at hStep4
  rw [hOut4] at hStep4
  have hL5 : PolyKernel.loop W' ag perceivingProbeStart 5 = ((5, a0Inv), r5) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 4) = _
    rw [hL4]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer4, hActEq r4 p4, hOut4]; rfl
  let p5 : PolyPercept perceivingProbeWireInterface.iface := perceivingProbePercept
    (if hasCue then perceivingMinusObs else perceivingPlusObs)
    (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hPer5 : W'.percept (5, a0Inv) = p5 := by
    change permutePolyPercept π (relabelPolyPercept σ p5) = p5
    rw [relabelPolyPercept_perceiving]
    cases hasCue <;> dsimp only [p5]
    · rw [ite_eq_right Bool.false_ne_true, relabelStructuredObs_perceivingPlus,
        permutePolyPercept_perceiving, permuteActionMask_all_eq]
    · rw [ite_eq_left rfl, relabelStructuredObs_perceivingMinus,
        permutePolyPercept_perceiving, permuteActionMask_all_eq]
  have hAct5 : PolyKernel.actionAt W' ag perceivingProbeStart 5 =
      (r2a2CapWireFactory.step perceivingProbeWireInterface r5 p5).1 := by
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL5, hPer5, hActEq]
  have hPick5 := perc_step5_picks seed a0 rPos hasCue hNoExp r5 hStep4.2
  dsimp (config := { zetaHave := true }) only at hPick5
  refine (congrArg (fun a : Fin perceivingProbeInterface.maxActions.word.toNat =>
    (π.invFun a).val) (hAct5.trans hPick5)).trans ?_
  have hTF : (true == false) = false := rfl
  have hFT : (false == true) = false := rfl
  cases hR : rPos with
  | true =>
    have hEqT : a0Inv = t1 := of_decide_eq_true hR
    cases hasCue
    · simp only [Bool.not_false, beq_self_eq_true, ↓reduceIte, perceivingGoalAction,
        Bool.false_eq_true]
      exact congrArg Fin.val hEqT
    · simp only [Bool.not_true, hTF, Bool.false_eq_true, ↓reduceIte, perceivingGoalAction]
      rw [perc_actionPerm_other_inv]
      exact congrArg (fun x => (otherFin2 x).val) hEqT
  | false =>
    have hNeT : a0Inv ≠ t1 := of_decide_eq_false hR
    have hOtherT : otherFin2 a0Inv = t1 :=
      (fin2_eq_or_eq_other a0Inv t1).resolve_left hNeT.symm |>.symm
    cases hasCue
    · simp only [Bool.not_false, hFT, Bool.false_eq_true, ↓reduceIte, perceivingGoalAction]
      rw [perc_actionPerm_other_inv]
      exact congrArg Fin.val hOtherT
    · simp only [Bool.not_true, beq_self_eq_true, ↓reduceIte, perceivingGoalAction]
      change a0Inv.val = (otherFin2 t1).val
      rw [← hOtherT, otherFin2_other]

theorem v2Seed0_noExplore5 : seedExploresAt 5 v2SeedToRng 0 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_0]; decide
private theorem v2Seed1_noExplore5 : seedExploresAt 5 v2SeedToRng 1 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_1]; decide
private theorem v2Seed2_noExplore5 : seedExploresAt 5 v2SeedToRng 2 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_2]; decide
private theorem v2Seed3_noExplore5 : seedExploresAt 5 v2SeedToRng 3 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_3]; decide
private theorem v2Seed4_noExplore5 : seedExploresAt 5 v2SeedToRng 4 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_4]; decide
private theorem v2Seed5_noExplore5 : seedExploresAt 5 v2SeedToRng 5 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_5]; decide
private theorem v2Seed6_noExplore5 : seedExploresAt 5 v2SeedToRng 6 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_6]; decide
private theorem v2Seed7_noExplore5 : seedExploresAt 5 v2SeedToRng 7 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_7]; decide
private theorem v2Seed8_noExplore5 : seedExploresAt 5 v2SeedToRng 8 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_8]; decide
private theorem v2Seed9_noExplore5 : seedExploresAt 5 v2SeedToRng 9 = false := by
  unfold seedExploresAt; rw [v2SeedToRng_9]; decide

private theorem defaultProbeSeedDist_v2_failProb5_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt 5 v2SeedToRng s = true) ≤ 1 / 4 := by
  have hAllFalse : ∀ s ∈ defaultProbeSeedDist.support,
      seedExploresAt 5 v2SeedToRng s = false := by
    intro s hs
    have hMem : s ∈ defaultProbeSeedList := by
      have hSupp : defaultProbeSeedSupport = defaultProbeSeedList.toFinset := by decide
      exact List.mem_toFinset.mp (hSupp ▸ hs)
    simp only [defaultProbeSeedList, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v2Seed0_noExplore5
    · exact v2Seed1_noExplore5
    · exact v2Seed2_noExplore5
    · exact v2Seed3_noExplore5
    · exact v2Seed4_noExplore5
    · exact v2Seed5_noExplore5
    · exact v2Seed6_noExplore5
    · exact v2Seed7_noExplore5
    · exact v2Seed8_noExplore5
    · exact v2Seed9_noExplore5
  have hZero : defaultProbeSeedDist.failProb
      (fun s => seedExploresAt 5 v2SeedToRng s = true) = 0 := by
    rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [hAllFalse s hs]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hZero]; norm_num

private theorem defaultProbeSeedDist_v2_expect5_le :
    defaultProbeSeedDist.expect (fun s => if seedExploresAt 5 v2SeedToRng s then 1 else 0) ≤
      1 / 4 := by
  have hEq : defaultProbeSeedDist.expect
        (fun s => if seedExploresAt 5 v2SeedToRng s then (1 : ℚ) else 0) =
      defaultProbeSeedDist.failProb (fun s => seedExploresAt 5 v2SeedToRng s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    by_cases h : seedExploresAt 5 v2SeedToRng s = true
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hEq]; exact defaultProbeSeedDist_v2_failProb5_le

abbrev v2PercCfg : AgentConfig := AgentConfig.forWire perceivingProbeWireInterface

def v2PerceivingStepCosted (m : Acorn.V2.Agent.WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    AgentCosted (PolyAction perceivingProbeInterface ×
      Acorn.V2.Agent.WireState perceivingProbeWireInterface) := do
  let res ← stepCosted v2PercCfg m p.obs p.reward p.available p.signals
  CostedWith.pure (res.1, res.2.1)

theorem v2PerceivingStepCosted_matches (m : Acorn.V2.Agent.WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    (v2PerceivingStepCosted m p).val =
      v2WireFactory.step perceivingProbeWireInterface m p := by
  unfold v2PerceivingStepCosted
  rw [CostedWith.bind_val, CostedWith.pure_val]
  have h1 := v2WireFactory_step_eq perceivingProbeWireInterface m p
  have h2 := v2WireStep_eq_step perceivingProbeWireInterface m p
  have h3 := step_eq_stepCosted_val v2PercCfg m p.obs p.reward p.available p.signals
  exact (congrArg (fun r => (r.1, r.2.1)) h3.symm).trans (h1.trans h2).symm

theorem v2PerceivingStepCosted_within (κ : CostsOf AgentSite)
    (m : Acorn.V2.Agent.WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    (v2PerceivingStepCosted m p).Within κ (v2StepWork v2PercCfg κ) := by
  unfold v2PerceivingStepCosted
  exact (CostedWith.bind_within_all
    (v2StepCosted_within v2PercCfg m p.obs p.reward p.available p.signals κ)
    fun _ => CostedWith.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _))

def v2WirePerceivingEnvelope : AcornVerif.Intent.Frame2.ResourceEnvelope where
  maxBytes := max xoshiroLocalBounds.maxBytes
    (stateFormat_boundedExact v2PercCfg).bounds.maxBytes
  maxEncodeWork := max xoshiroLocalBounds.maxEncodeSteps
    (stateFormat_boundedExact v2PercCfg).bounds.maxEncodeSteps
  maxDecodeWork := max xoshiroLocalBounds.maxDecodeSteps
    (stateFormat_boundedExact v2PercCfg).bounds.maxDecodeSteps
  maxMemoryBytes := max xoshiroLocalBounds.maxHeapBytes
    (stateFormat_boundedExact v2PercCfg).bounds.maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat

private theorem v2WirePerceiving_work_le_env :
    v2StepWork v2PercCfg (fun _ => 1) ≤
      (v2WireFactory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear v2PercCfg

private def perceivingTrackBCandidate {Seed : Type} (toSeed : Seed → UInt64) :
    TrackBCandidate Seed perceivingProbeInterface where
  seeded :=
    ⟨fun s => wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface (toSeed s)⟩
  costSite := AgentSite
  codec _ := exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg)
  actCosted _ m p := v2PerceivingStepCosted m p
  actMatches s m p := (v2PerceivingStepCosted_matches m p).trans
    (wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface (toSeed s)
      (v2WireFactory_legal perceivingProbeWireInterface) m p).symm
  stepWork _ κ := v2StepWork v2PercCfg κ
  stepWithin _ κ m p := v2PerceivingStepCosted_within κ m p

private def perceivingDetSpec : TrackBRungSpec Unit perceivingProbeInterface where
  scope := .monolithicTrackB
  task := perceivingProbeTask
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def perceivingHighProbSpec : TrackBHighProbSpec UInt64 perceivingProbeInterface where
  scope := .monolithicTrackB
  family := perceivingProbeClass
  spec := PolyHighProbSpec.ofPolyTask perceivingProbeTask defaultProbeSeedDist (1 / 4)
    (by norm_num) (by norm_num)
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def perceivingRegretSpec : TrackBExpectedRegretSpec UInt64 perceivingProbeInterface where
  scope := .monolithicTrackB
  family := perceivingProbeClass
  spec := perceivingProbeExpectedRegretSpec defaultProbeSeedDist (1 / 4)
  maxHorizon := 5
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private theorem perc_actionAt_id (idx : Fin 2 × Bool) (s : UInt64) (t : Nat) :
    PolyKernel.actionAt (perceivingProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s) perceivingProbeStart t =
    (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun
      (PolyKernel.actionAt
        (permutePolyWorld (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface)
            (perceivingProbeWorld idx)))
        (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
        perceivingProbeStart t) :=
  ((actionAt_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface) (perceivingProbeWorld idx))
    (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
    perceivingProbeStart t).trans
  (actionAt_relabelPolyWorld_id (perceivingProbeWorld idx)
    (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
    perceivingProbeStart t)).symm

private theorem frame2_perc_det_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {hor cut fw : Nat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.2.2.2⟩
  intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩

private theorem frame2_perc_highProb_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hFp : ∀ Bad, d₂.failProb Bad = d₁.failProb Bad)
    {hor cut fw : Nat} {del : Rat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₁, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₂, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i; rw [hFp]; exact hBase.2.2.2.2.1 i
  · intro π σ i; rw [hFp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i

private theorem frame2_perc_expectedRegret_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hExp : ∀ f, d₂.expect f = d₁.expect f)
    {minH maxH cut fw : Nat}
    {reg : (i : F.Index) → Nat → (Nat → (F.world i).State × I.Act) → Rat}
    {bnd : Nat → Rat} {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₁, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₂, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i h hMin; rw [hExp]; exact hBase.2.2.2.2.1 i h hMin
  · intro π σ i h hMin; rw [hExp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i h hMin

theorem v2WireFactory_perceiving_meets_frame2_det :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryDetView Acorn.V2.Agent.WireState v2WirePerceivingEnvelope 0
        v2WireFactory) := by
  have hJoint : ∀ idx : Fin 2 × Bool,
      PolyJointRelabelTraceInvariant (perceivingProbeWorld idx) perceivingProbeStart
        (perceivingProbeTask.Goal idx)
        (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded.agent :=
    fun idx π σ _ => v2WireFactory_perceiving_joint_solves 0 v2Seed0_noExplore5 idx π σ
  have hMeets : PolyDeterministicMeets perceivingProbeTask
      (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded := fun _ idx => by
    have hId := hJoint idx (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingProbeInterface) ()
    exact (congrArg Fin.val (perc_actionAt_id idx 0 5)).trans hId
  have hTr : TrackBRungStatement perceivingDetSpec
      (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            perceivingProbe_freezes12_fails rival
              (free.freezesWithWindowOnClass perceivingProbeClass 1 2)
          beatsReactive := fun rival react =>
            perceivingProbe_freezes12_fails rival
              (react.freezesWithWindowOnClass perceivingProbeClass 1 2)
          beatsRewardOnly := fun _ rival hRO => perceivingProbe_rewardOnly_fails rival hRO
          beatsStopsLearning := fun rival _ t ht w hw post postLegal =>
            perceivingProbe_freezes12_fails _
              (((polyFreezeWindowAt_freezesWithWindowOnClass perceivingProbeClass t w rival
                post postLegal).mono_time ht).mono_window hw)
          beatsPublicSolver := fun stream _ =>
            perceivingProbe_freezes12_fails (perceivingProbeOpenLoopComparator stream)
              ((perceivingProbeOpenLoopComparator_experienceFree stream).freezesWithWindowOnClass
                perceivingProbeClass 1 2)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  exact frame2_perc_det_transfer (fun _ _ _ => le_rfl) (trackBRung_meets_frame2 hTr)

theorem v2WireFactory_perceiving_meets_frame2_highProb :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryHighProbView Acorn.V2.Agent.WireState v2WirePerceivingEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelHighProbInvariant perceivingHighProbSpec.spec
      (perceivingTrackBCandidate id).seeded := by
    intro π σ idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot => ?_)
      defaultProbeSeedDist_v2_failProb5_le
    cases hE : seedExploresAt 5 v2SeedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (v2WireFactory_perceiving_joint_solves s hE idx π σ))
  have hMeets : PolyMeetsHighProb perceivingHighProbSpec.spec
      (perceivingTrackBCandidate id).seeded := fun idx => by
    have hId := hJoint (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingProbeInterface) idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot hIdSol => ?_) hId
    exact hNot ((congrArg Fin.val (perc_actionAt_id idx s 5)).trans hIdSol)
  have hTr : TrackBHighProbStatement perceivingHighProbSpec (perceivingTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            perceivingProbe_unionRivalMixture_highProb_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) perc_q_bounds.1 perc_q_bounds.2 defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  have hDistFp : ∀ Bad : UInt64 → Prop,
      defaultProbeIntentSeedDist.failProb Bad =
        (ofFrame2SeedDist defaultProbeSeedDist).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_failProb]
  exact frame2_perc_highProb_transfer hDistFp (fun _ _ _ => le_rfl)
    (trackBHighProb_meets_frame2 hTr)

theorem v2WireFactory_perceiving_meets_frame2_expectedRegret :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryExpectedRegretView Acorn.V2.Agent.WireState v2WirePerceivingEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelExpectedRegretInvariant perceivingRegretSpec.spec
      (perceivingTrackBCandidate id).seeded := by
    intro π σ idx _ _
    refine le_trans (defaultProbeSeedDist.expect_mono fun s _ => ?_)
      defaultProbeSeedDist_v2_expect5_le
    unfold perceivingRegretSpec perceivingProbeExpectedRegretSpec perceivingProbeRegret
    dsimp only
    cases hE : seedExploresAt 5 v2SeedToRng s with
    | true =>
      split
      · exact zero_le_one
      · exact le_rfl
    | false =>
      have hSol := v2WireFactory_perceiving_joint_solves s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx)))
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart 5)).val = (perceivingGoalAction idx).val
          then (0 : ℚ) else 1) = 0
        rw [ite_eq_left hSol])
  have hTr : TrackBExpectedRegretStatement perceivingRegretSpec (perceivingTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          horizonActive := le_rfl
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            perceivingProbe_unionRivalMixture_regret_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) perc_q_bounds.2 defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  have hDistExp : ∀ f : UInt64 → Rat,
      defaultProbeIntentSeedDist.expect f =
        (ofFrame2SeedDist defaultProbeSeedDist).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_expect]
  exact frame2_perc_expectedRegret_transfer hDistExp (fun _ _ _ => le_rfl)
    (trackBExpectedRegret_meets_frame2 hTr)


end AcornVerif.V2.AgentV2PerceivingFrame2
