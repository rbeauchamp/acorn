module

public import AcornVerif.V2.CsluPerceivingStepsPart1a
public import AcornVerif.V2.CsluPerceivingStepsPart2a
public import AcornVerif.V2.CsluPerceivingSelect
public import AcornVerif.V2.CsluPerceivingSelectPart1b
public import AcornVerif.V2.CsluZeroObsPart1a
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

private theorem perc_init_eSizes (seed : UInt64) :
    (percInit seed).mem.traces.eBg.size = 16 ∧ (percInit seed).mem.traces.eBv.size = 16 ∧
    (percInit seed).mem.traces.eWg.size = 256 ∧ (percInit seed).mem.traces.eWv.size = 256 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [percInit]; rw [Acorn.Cslu.csluWireFactory_init_eq]
     unfold Acorn.Cslu.CsluState.initial Acorn.Cslu.CsluState.initialWith Acorn.Cslu.initRecState
     exact Array.size_replicate)

theorem perc_step0 (seed : UInt64) :
    let w := perceivingProbeWireInterface
    let p0 := perceivingProbePercept perceivingPlusObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
    let out := Acorn.Cslu.csluWireFactory.step w (percInit seed) p0
    PercInv1 seed out.1 out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let s0 := percInit seed
  let p0 : PolyPercept w.iface :=
    perceivingProbePercept perceivingPlusObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hI := cslu_init_perc_props seed
  have hInIdx := cslu_step_noGt_perc_inIdx s0 p0 hI.cfg
    (by rw [hI.stepCount]; omega) hI.gtP0 hI.gtP1
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s0.cfg
  obtain ⟨obs0, hObs0Def⟩ : ∃ x, (encodeObsCosted rOps s0.cfg.baseCfg p0.obs).val = x := ⟨_, rfl⟩
  have hObs0 : ∀ i, getB32 obs0 i =
      if 32 ≤ i ∧ i < 36 then cPos32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero := by
    intro i
    rw [← hObs0Def]
    change getB32 (encodeObsCosted rOps s0.cfg.baseCfg perceivingPlusObs).val i = _
    rw [encodeObsCosted_r2a2OpsFor_eq, hI.cfg, cslu_perc_cfg_base]
    exact encodeObs_perc true i
  have hObs0F : ∀ i, (getB32 obs0 i).Finite := fun i => by
    rw [hObs0 i]; split
    · exact cPos32_fin
    · split
      · exact cPos32_fin
      · exact b32_zero_fin
  have hObs0P : ∀ i, (getB32 obs0 i).Finite ∧ (percSupport i = false → getB32 obs0 i = .zero) ∧
      |numerical32 (getB32 obs0 i)| ≤ 77 / 100 := fun i => by
    refine ⟨hObs0F i, fun hS => ?_, ?_⟩
    · unfold percSupport at hS
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hS
      have hOut : ¬(32 ≤ i ∧ i < 36) ∧ ¬(48 ≤ i ∧ i < 52) := by omega
      rw [hObs0 i, ite_eq_right hOut.1, ite_eq_right hOut.2]
    · rw [hObs0 i]; split
      · rw [cPos32_num]; norm_num
      · split
        · rw [cPos32_num]; norm_num
        · rw [b32_zero_num, abs_zero]; norm_num
  have hFwdRec := recForward_perc_zero_params s0.mem obs0 hI.bg (fun i _ => hI.bv i) hI.wg hI.wv
    (fun i _ => hI.hCur i) hObs0F
  obtain ⟨fwdRec, hFwdRecDef⟩ :
      ∃ x, (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s0.cfg s0.mem obs0).val = x :=
    ⟨_, rfl⟩
  have hFwdRecEq : fwdRec = (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s0.mem obs0).val := by
    rw [← hFwdRecDef, hI.cfg]
  have hFR : ∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      getB32 fwdRec.2.1 i = .zero ∧ getB32 fwdRec.2.2 i = .zero := fun i hi => by
    rw [hFwdRecEq]; exact hFwdRec i hi
  have hHNextZ : ∀ i, getB32 fwdRec.2.2 i = .zero := fun i => by
    by_cases hi : i < 16
    · exact (hFR i hi).2.2
    · have hSz : fwdRec.2.2.size = 16 := by
        rw [hFwdRecEq]; exact (recForward_perc_sizes s0.mem obs0).2.2
      unfold getB32; rw [dite_eq_right (by omega)]
  obtain ⟨fwdBank, hFwdBankDef⟩ :
      ∃ x, (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s0 obs0 fwdRec.2.2).val =
        x := ⟨_, rfl⟩
  have hBankBSz : s0.cfg.baseCfg.bankSize = 64 := by
    rw [hI.cfg, cslu_perc_cfg_base]; exact cfgForWire_bankSize perceivingProbeWireInterface
  have hP0Match : ∀ u, u < 32 → getB32 fwdBank.1 u = getB32 (percFeats0 seed) u := fun u hu => by
    have h1 := forwardBankCslu_get s0 obs0 fwdRec.2.2 hBankBSz u (by omega)
    rw [hFwdBankDef] at h1
    have h2 := forwardBankCslu_get (percInit seed)
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg perceivingPlusObs).val
      (Array.replicate 16 .zero) hBankBSz u (by omega)
    have hOEq : obs0 = (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
        perceivingPlusObs).val := by
      rw [← hObs0Def]; dsimp only [rOps, p0, perceivingProbePercept]; rw [hI.cfg]; rfl
    have hF1 := congrArg Prod.fst h1; have hF2 := congrArg Prod.fst h2
    dsimp only at hF1 hF2
    rw [ite_eq_left hu] at hF1 hF2
    rw [hF1, hOEq]; exact hF2.symm
  have hP0B : ∀ u, u < 32 → (getB32 fwdBank.1 u).Finite ∧
      |numerical32 (getB32 fwdBank.1 u)| ≤ percB0 u := fun u hu => by
    have h1 := congrArg Prod.fst (forwardBankCslu_get s0 obs0 fwdRec.2.2 hBankBSz u (by omega))
    dsimp only at h1; rw [hFwdBankDef, ite_eq_left hu, hI.cfg] at h1
    have hU := forwardPool0Unit_perc_bound s0.sparse obs0 0 u hu
      (fun k hk => hI.valWP0 k hk) (fun k => hI.gateW k)
      (Or.inl rfl)
      ⟨by rw [hI.valB u]; exact b32_zero_fin, fun _ => hI.valB u, fun _ => hI.valB u,
        by rw [hI.valB u, b32_zero_num, abs_zero]⟩
      ⟨by rw [hI.gateB u]; exact b32_zero_fin, fun _ => hI.gateB u, fun _ => hI.gateB u,
        by rw [hI.gateB u, b32_zero_num, abs_zero]⟩
      hObs0P
    simp only [↓reduceIte] at hU
    rw [h1]; exact ⟨hU.1, hU.2.2.2⟩
  have hP1 : ∀ u, 32 ≤ u → u < 64 →
      (getB32 fwdBank.1 u = .zero ∨ getB32 fwdBank.1 u = ⟨0x80000000⟩) ∧
      (percPool1Support (u - 32) = false → getB32 fwdBank.2.1 u = .zero) ∧
      (percPool1Support (u - 32) = true → getB32 fwdBank.2.1 u = cPos32) ∧
      getB32 fwdBank.2.2 u = .zero := fun u hu1 hu2 => by
    have hG := forwardBankCslu_get s0 obs0 fwdRec.2.2 hBankBSz u hu2
    dsimp only at hG; rw [hFwdBankDef, ite_eq_right (by omega : ¬ u < 32), hI.cfg] at hG
    have hF1 := congrArg Prod.fst hG
    have hF2 := congrArg (fun p => p.2.1) hG
    have hF3 := congrArg (fun p => p.2.2) hG
    dsimp only at hF1 hF2 hF3
    have hIdx : getNat s0.cross.pool1ValIdx (u - 32) = ((u - 32) * 5 + 3) % 64 :=
      hI.pool1ValIdx (u - 32) (by omega)
    have hQZ : getB32 fwdBank.2.2 u = .zero := by
      rw [hF3]; exact forwardPool1Unit_zeroQ_exact s0.sparse s0.cross obs0 fwdRec.2.2 u
        (hI.gateB u) (fun i _ => hHNextZ i)
    by_cases hSup : percPool1Support (u - 32) = true
    · have hCh := (percPool1Support_iff (u - 32) (by omega)).mp hSup
      have hOX : getB32 obs0 (getNat s0.cross.pool1ValIdx (u - 32)) = cPos32 := by
        rw [hIdx, hObs0]
        rcases hCh with h6 | h9 | h19 | h22
        · rw [h6, percPool1_ch_6]; simp
        · rw [h9, percPool1_ch_9]; simp
        · rw [h19, percPool1_ch_19]; simp
        · rw [h22, percPool1_ch_22]; simp
      have hAct := forwardPool1Unit_active_exact s0.sparse s0.cross obs0 fwdRec.2.2 u cPos32
        (hI.valB u) (hI.valWP1 u hu1 hu2) hOX (Or.inl rfl)
        ⟨by rw [hI.gateB u]; exact b32_zero_fin,
          by rw [hI.gateB u, b32_zero_num, abs_zero]; norm_num⟩
        (fun i hi => ⟨(hI.gateWMem (u - 32) i (by omega) hi).1,
          (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
        (fun i hi => ⟨by rw [hHNextZ i]; exact b32_zero_fin,
          by rw [hHNextZ i, b32_zero_num, abs_zero]; norm_num⟩)
      have hZ0 := hAct.2.2.2.2 (hI.gateB u) (fun i _ => hHNextZ i)
      refine ⟨by rw [hF1]; exact hZ0.2, fun hF => absurd hSup (by rw [hF]; decide),
        fun _ => by rw [hF2]; exact hAct.2.1, hQZ⟩
    · have hSupF : percPool1Support (u - 32) = false := Bool.eq_false_iff.mpr hSup
      have hNotIn : ¬ (32 ≤ ((u - 32) * 5 + 3) % 64 ∧ ((u - 32) * 5 + 3) % 64 < 36) ∧
          ¬ (48 ≤ ((u - 32) * 5 + 3) % 64 ∧ ((u - 32) * 5 + 3) % 64 < 52) := by
        have hIff := percPool1Support_iff (u - 32) (by omega)
        have hNot : ¬ (u - 32 = 6 ∨ u - 32 = 9 ∨ u - 32 = 19 ∨ u - 32 = 22) := fun h =>
          hSup (hIff.mpr h)
        have hDec : ∀ pu, pu < 32 → ¬ (pu = 6 ∨ pu = 9 ∨ pu = 19 ∨ pu = 22) →
            ¬ (32 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 36) ∧
            ¬ (48 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 52) := by decide
        exact hDec (u - 32) (by omega) hNot
      have hOX : getB32 obs0 (getNat s0.cross.pool1ValIdx (u - 32)) = .zero := by
        rw [hIdx, hObs0, ite_eq_right hNotIn.1, ite_eq_right hNotIn.2]
      have hZ := forwardPool1Unit_zeroObs_exact s0.sparse s0.cross obs0 fwdRec.2.2 u
        (hI.valB u) hOX
        ⟨by rw [hI.gateB u]; exact b32_zero_fin,
          by rw [hI.gateB u, b32_zero_num, abs_zero]; norm_num⟩
        (fun i hi => ⟨(hI.gateWMem (u - 32) i (by omega) hi).1,
          (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
        (fun i hi => ⟨by rw [hHNextZ i]; exact b32_zero_fin,
          by rw [hHNextZ i, b32_zero_num, abs_zero]; norm_num⟩)
      refine ⟨by rw [hF1]; exact hZ.1, fun _ => by rw [hF2]; exact hZ.2.1,
        fun hT => absurd hT hSup, hQZ⟩
  obtain ⟨qVals0, hQVals0Def⟩ :
      ∃ x, (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s0 obs0 fwdBank.1
        fwdRec.2.2).val = x := ⟨_, rfl⟩
  obtain ⟨sel0, hSel0Def⟩ :
      ∃ x, (@selectActionRawCosted perceivingProbeWireInterface rOps s0.cfg.baseCfg qVals0
        p0.available s0.actRng).val = x := ⟨_, rfl⟩
  set a0 : Fin 2 := sel0.1
  have hQ0 : IsZero32 (getB32 qVals0 a0.val) := by
    rw [← hQVals0Def]
    exact evalQValuesCslu_zero_exact s0 obs0 fwdBank.1 fwdRec.2.2 a0 hI.cfg
      (hI.wBias a0.val) (fun i _ => hI.wLin (a0.val * 64 + i)) (fun u hu => hI.wNlP0 a0 u hu)
      (fun u hu1 hu2 => by
        rcases a0 with ⟨v, hv⟩
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
        · simpa using (hI.wNlP1 u hu1 hu2).1
        · simpa using (hI.wNlP1 u hu1 hu2).2.1)
      (fun u hu1 hu2 => (hP1 u hu1 hu2).1) (fun i _ => hHNextZ i)
  have hSel0Eq : sel0 = (@selectActionRawCosted perceivingProbeWireInterface defaultR2A2CapOps
      s0.cfg.baseCfg qVals0 p0.available s0.actRng).val :=
    hSel0Def.symm.trans (selectActionRawCosted_r2a2OpsFor_eq s0.cfg qVals0 p0.available s0.actRng)
  have hSel0R : sel0.2 = Rng.advance 2 (csluSeedToRng seed) := by
    rw [hSel0Eq, selectActionRaw_rng, hI.actRng]
  have hAllow0 : p0.available.allowed[sel0.1] = true := Vector.getElem_replicate sel0.1.isLt
  have hAct0 : (if p0.available.allowed[sel0.1] = true then sel0.1 else p0.available.firstLegal) =
      a0 := by
    rw [ite_eq_left hAllow0]
  have hESz0 := perc_init_eSizes seed
  obtain ⟨rec3, hRec3Def⟩ : ∃ x,
      (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s0.mem obs0 fwdRec.1
        fwdRec.2.1 fwdRec.2.2).val = x := ⟨_, rfl⟩
  have hRec3 := recAdvance_perc_zero_vh s0.mem obs0 fwdRec.1 fwdRec.2.1 fwdRec.2.2 true
    hESz0 hI.inIdx hObs0
    (fun i _ => hI.hCur i) (fun i hi => (hFR i hi).1) (fun i hi => (hFR i hi).2.1)
    (fun i _ => by rw [hI.eBg i]; exact isZero32_zero)
    (fun idx _ => by rw [hI.eWg idx]; exact isZero32_zero)
  dsimp only at hRec3
  rw [hRec3Def] at hRec3
  have hStep' := cslu_step_noGt_perc_none s0 p0 hI.cfg (by rw [hI.stepCount]; omega)
    hI.gtP0 hI.gtP1 obs0 fwdRec fwdBank qVals0 sel0 a0 rec3 hObs0Def.symm hFwdRecDef.symm
    hFwdBankDef.symm hQVals0Def.symm hSel0Def.symm hAct0 hI.prev
    (by rw [hI.cfg]; exact hRec3Def.symm)
  dsimp only at hStep'
  rw [hStep'.1]
  exact
    { cfg_eq := hStep'.2.1.trans hI.cfg
      stepCount_eq := by rw [hStep'.2.2.2.1, hI.stepCount]
      actRng_eq := hStep'.2.2.1.trans hSel0R
      sigmaR_zero := hStep'.2.2.2.2.2.2.1.trans hI.sigmaR
      gtAccrualP0_zero := hStep'.2.2.2.2.1
      gtAccrualP1_zero := hStep'.2.2.2.2.2.1
      head_eq := hStep'.2.2.2.2.2.2.2.1
      memHead_eq := hStep'.2.2.2.2.2.2.2.2.1
      sparse_eq := hStep'.2.2.2.2.2.2.2.2.2.1
      cross_eq := hStep'.2.2.2.2.2.2.2.2.2.2.1
      mem_params_eq := hStep'.2.2.2.2.2.2.2.2.2.2.2.1.trans hRec3.2.2.2.2.1
      mem_inIdx_eq := hInIdx
      eSizes := by
        rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact ⟨hRec3.1, hRec3.2.1, hRec3.2.2.1, hRec3.2.2.2.1⟩
      vBg_eq := by rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1, hRec3.2.2.2.2.2.2.1]
      vBv_eq := by rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1, hRec3.2.2.2.2.2.2.2.1]
      vWg_eq := by rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1, hRec3.2.2.2.2.2.2.2.2.1]
      vWv_eq := by rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1, hRec3.2.2.2.2.2.2.2.2.2.1]
      hCur_zero := fun i => by rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hHNextZ i
      eBg_zero := fun i => by
        rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hRec3.2.2.2.2.2.2.2.2.2.2.2.1 i
      eWg_zero := fun idx => by
        rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hRec3.2.2.2.2.2.2.2.2.2.2.2.2.1 idx
      eBv_props := fun i hi => by
        rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1, hRec3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi, hI.eBv i]
        have hGB := g0Val_all_bounds i hi
        have hGF := unitAct32_gate_init_fin i hi
        have hGVal : numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) =
            g0Val i := rfl
        have hP := rtrlTrace32_small_props .zero
          (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
          (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
          b32_zero_fin hGF hGF (by rw [b32_zero_num, abs_zero]; norm_num)
          (by rw [hGVal]; linarith only [hGB.1]) (by rw [hGVal]; linarith only [hGB.2])
          (by rw [hGVal, abs_of_nonneg (by linarith only [hGB.1])]; linarith only [hGB.2])
        refine ⟨hP.1, ?_⟩
        have hE := hP.2.1
        rw [b32_zero_num, hGVal, Rat.cast_zero, mul_zero, zero_add] at hE
        exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hE.trans (by norm_num))
      eWv_props := fun u k hu hk => by
        have hW := hRec3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u k hu hk
        rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1, hW.1, hI.eWv (u * 16 + k)]
        have hGB := g0Val_all_bounds u hu
        have hGF := unitAct32_gate_init_fin u hu
        have hGVal : numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) =
            g0Val u := rfl
        by_cases hK0 : percSlotKind u k = 0
        · have hZ := hW.2.1 hK0
          have hP := rtrlTrace32_small_props .zero
            (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) _
            b32_zero_fin hGF hZ.1 (by rw [b32_zero_num, abs_zero]; norm_num)
            (by rw [hGVal]; linarith only [hGB.1]) (by rw [hGVal]; linarith only [hGB.2])
            (by rw [hZ.2, abs_zero]; norm_num)
          have hLocZ : IsZero32 (Acorn.Cslu.rtrlTrace32 .zero
              (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))
              (admit32 (Conversion.narrow ((Conversion.widen
                (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))).mul
                (Conversion.widen (getB32 obs0 (Acorn.Cslu.slotChannel 64 8 u k))))))) := by
            refine ⟨hP.1, ?_⟩
            unfold Acorn.Cslu.rtrlTrace32; dsimp only
            rw [admit32_of_finite _ b32_zero_fin, admit32_of_finite _ hGF,
              admit32_of_finite _ hZ.1]
            have hWGF := Conversion.widen_finite _ hGF
            have hWGV := numerical_widen_exact _ hGF
            have hOm := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
              one64_finite hWGF (by rw [one64_val, hWGV, hGVal, abs_le]; constructor <;>
                linarith only [hGB.1, hGB.2])
            have hMZ := mul64_zero_right hOm.1 (widen_of_isZero32 isZero32_zero)
            have hAZ := add64_zero_right hMZ.1 (widen_of_isZero32 hZ)
              (by rw [hMZ.2, abs_zero]; norm_num)
            have hNZ := narrow_eq_of_val hAZ.1 b32_zero_fin
              (by rw [b32_zero_num, abs_zero]; norm_num)
              (hAZ.2.trans (hMZ.2.trans b32_zero_num.symm))
            rw [admit32_of_finite _ hNZ.1]; exact hNZ.2.trans b32_zero_num
          exact ⟨hLocZ.1, fun _ => hLocZ, fun hNe => absurd hK0 hNe⟩
        · have hK12 : percSlotKind u k = 1 ∨ percSlotKind u k = 2 := by
            unfold percSlotKind at hK0 ⊢; dsimp only at hK0 ⊢
            split at hK0
            · left; rw [ite_eq_left ‹_›]
            · split at hK0
              · right; rw [ite_eq_right ‹_›, ite_eq_left ‹_›]
              · exact absurd rfl hK0
          have hL : (admit32 (Conversion.narrow ((Conversion.widen
              (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))).mul
              (Conversion.widen (getB32 obs0 (Acorn.Cslu.slotChannel 64 8 u k)))))).Finite ∧
              |numerical32 (admit32 (Conversion.narrow ((Conversion.widen
                (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))).mul
                (Conversion.widen (getB32 obs0 (Acorn.Cslu.slotChannel 64 8 u k)))))) -
                g0Val u * numerical32 cPos32| ≤ 1 / 1000000 := by
            rcases hK12 with h1 | h2
            · have h := hW.2.2.1 h1; simp only [cSign, ↓reduceIte, one_mul] at h; exact h
            · exact hW.2.2.2 h2
          have hLB : |numerical32 (admit32 (Conversion.narrow ((Conversion.widen
              (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))).mul
              (Conversion.widen (getB32 obs0 (Acorn.Cslu.slotChannel 64 8 u k))))))| ≤ 4 := by
            have h1 := abs_le.mp hL.2
            have h2 : |g0Val u * numerical32 cPos32| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg (by linarith only [hGB.1]), cPos32_num]
              norm_num; linarith only [hGB.2]
            have h2' := abs_le.mp h2
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
          set locV := admit32 (Conversion.narrow ((Conversion.widen
            (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))).mul
            (Conversion.widen (getB32 obs0 (Acorn.Cslu.slotChannel 64 8 u k)))))
          have hP := rtrlTrace32_small_props .zero
            (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV
            b32_zero_fin hGF hL.1 (by rw [b32_zero_num, abs_zero]; norm_num)
            (by rw [hGVal]; linarith only [hGB.1]) (by rw [hGVal]; linarith only [hGB.2]) hLB
          have hEQ : |numerical32 (Acorn.Cslu.rtrlTrace32 .zero
              (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV) -
              numerical32 locV| ≤ 1 / 100000 := by
            have hE := hP.2.1; rw [b32_zero_num, Rat.cast_zero, mul_zero, zero_add] at hE
            exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hE)
          have h1 := abs_le.mp hEQ; have h2 := abs_le.mp hL.2
          refine ⟨hP.1, fun h0 => absurd h0 hK0, fun _ => ?_⟩
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
      eWv_sym := fun u k1 k2 hu hk1 hk2 h1 h2 => by
        have hW1 := (hRec3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u k1 hu hk1).1
        have hW2 := (hRec3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u k2 hu hk2).1
        have hC1 := (percSlotKind_eq_1_iff u k1).mp h1
        have hC2 := (percSlotKind_eq_2_iff u k2).mp h2
        have hO1 : getB32 obs0 (Acorn.Cslu.slotChannel 64 8 u k1) = cPos32 := by
          rw [hObs0, ite_eq_left hC1]
        have hO2 : getB32 obs0 (Acorn.Cslu.slotChannel 64 8 u k2) = cPos32 := by
          rw [hObs0, ite_eq_right (by omega), ite_eq_left hC2]
        rw [hStep'.2.2.2.2.2.2.2.2.2.2.2.2.1, hW1, hW2, hI.eWv (u * 16 + k1), hI.eWv (u * 16 + k2),
          hO1, hO2]
      prev_eq := ⟨{ base := { obs := obs0, feats := fwdBank.1, pPre := fwdBank.2.1,
                              qPre := fwdBank.2.2, action := a0, qVal := getB32 qVals0 a0.val },
                    prevH := fwdRec.2.2 }, hStep'.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        rfl, hQ0, hObs0, hP0Match, hP0B, fun u hu1 hu2 => (hP1 u hu1 hu2).1,
        fun u hu1 hu2 => ⟨(hP1 u hu1 hu2).2.1, (hP1 u hu1 hu2).2.2.1⟩,
        fun u hu1 hu2 => (hP1 u hu1 hu2).2.2.2, hHNextZ⟩ }

end AcornVerif.V2.CsluPerceivingSteps
