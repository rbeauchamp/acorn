module

public import AcornVerif.V2.CsluZeroObsPart1c
public import AcornVerif.V2.CsluZeroObsPart3a
public import AcornVerif.V2.CsluZeroObsSeeds
public import AcornVerif.V2.CsluPerceivingDynPart4

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

private theorem applyParamSlice_gateBias_size (cfg : Acorn.Cslu.Config)
    (arr rs : Array Binary32) (hSz : arr.size = 16) :
    (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .gateBias
      Binary32.one 16 arr rs).val.size = 16 := by
  unfold Acorn.Cslu.applyParamSliceCosted
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  have hSzR : ∀ (rem start : Nat) (a : Array Binary32), a.size = 16 →
      (foldNatRec rem start a fun curArr idx =>
        let r := getB32 rs idx
        if r == .zero then curArr
        else
          let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 curArr idx))
          let upd := Conversion.narrow (cur.add
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              Binary32.one)).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
          setB32 curArr idx
            (Acorn.Cslu.defaultCsluOps.clampParam cfg .gateBias upd)).size = 16 := by
    intro rem; induction rem with
    | zero => intro _ _ h; exact h
    | succ rem ih =>
      intro start a h; unfold foldNatRec; dsimp only
      split
      · exact ih (start + 1) a h
      · exact ih (start + 1) _ (by rw [setB32_size_eq, h])
  exact hSzR 16 0 arr hSz

private theorem recLearn_capScale_one (dq : Binary64) (td : Binary32)
    (hDqF : dq.Finite) (hDqB : |numerical64 dq| ≤ 75 / 1000)
    (hTdF : td.Finite) (hTdLo : 9 / 10 ≤ |numerical32 td|) :
    Acorn.Cslu.defaultCsluOps.capScale
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (dq.div (Conversion.widen
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)))))
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).etaRec = Binary32.one := by
  have hAdTd : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td = td :=
    admit32_of_finite td hTdF
  have hWTd := widen_fin_val td hTdF
  have hTdNe : numerical64 (Conversion.widen td) ≠ 0 := by
    rw [hWTd.2]; intro h0; rw [h0, abs_zero] at hTdLo; norm_num at hTdLo
  have hDiv := binary64_div_finite_error dq (Conversion.widen td)
    hDqF hWTd.1 hTdNe (by
      rw [abs_div, hWTd.2, div_le_iff₀ (by linarith only [hTdLo])]
      linarith only [hDqB, hTdLo])
  have hDivB : |numerical64 (dq.div (Conversion.widen td))| ≤ 85 / 1000 := by
    have hE := abs_le.mp hDiv.2; rw [hWTd.2] at hE
    have hQ : |numerical64 dq / numerical32 td| ≤ 75 / 900 := by
      rw [abs_div, div_le_iff₀ (by linarith only [hTdLo])]; linarith only [hDqB, hTdLo]
    have hQ' := abs_le.mp hQ
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hQ'.1, hQ'.2]
  have hNarEff := narrow_err_le _ hDiv.1 0 (1 / 10000) (by decide) (by decide) (by norm_num)
    (by have hP0 : (2 : ℚ) ^ (0 : Int) = 1 := by norm_num
        rw [hP0]; linarith only [hDivB])
  rw [hAdTd, admitCsluOp_default, admit32_of_finite _ hNarEff.1]
  change Acorn.Cslu.capScale32 (Conversion.narrow (dq.div (Conversion.widen td)))
    Acorn.Cslu.defaultEtaRec = Binary32.one
  unfold Acorn.Cslu.capScale32; dsimp only
  rw [admit32_of_finite _ hNarEff.1,
    admit32_of_finite _ (by decide : Acorn.Cslu.defaultEtaRec.Finite)]
  have hNotLt : Acorn.Cslu.defaultEtaRec.less
      (Conversion.narrow (dq.div (Conversion.widen td))) = false := by
    rw [numerical32_less _ _ (by decide) hNarEff.1, defaultEtaRec_val, decide_eq_false_iff_not]
    have h1 := (abs_le.mp hNarEff.2).2; have h2 := (abs_le.mp hDivB).2
    linarith only [h1, h2]
  rw [hNotLt]; rfl

private theorem recLearnCore_eq_of (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hMU : cfg.memUnits = 16) (hSF : cfg.sparseFanIn = 16)
    (bgRes bvRes wgRes wvRes : Array Binary32 × Array Binary32 × Binary64)
    (hBg : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = bgRes)
    (hBv : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eBv rec.traces.vBv bgRes.2.2).val = bvRes)
    (hWg : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eWg rec.traces.vWg bvRes.2.2).val = wgRes)
    (hWv : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eWv rec.traces.vWv wgRes.2.2).val = wvRes)
    (hSc : Acorn.Cslu.defaultCsluOps.capScale
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (wvRes.2.2.div (Conversion.widen
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)))))
      cfg.etaRec = Binary32.one)
    (wg1 wv1 : Array Binary32)
    (hWg1 : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
      .weight Binary32.one 256 rec.params.wg wgRes.2.1).val = wg1)
    (hWv1 : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
      .weight Binary32.one 256 rec.params.wv wvRes.2.1).val = wv1)
    (hWgP : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
      cfg.gateL2Max wg1).val = wg1)
    (hWvP : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
      cfg.valL2Max wv1).val = wv1) :
    (Acorn.Cslu.recLearnCoreCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val =
      { rec with
        params :=
          { bg := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
              .gateBias Binary32.one 16 rec.params.bg bgRes.2.1).val
            bv := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
              .valBias Binary32.one 16 rec.params.bv bvRes.2.1).val
            wg := wg1, wv := wv1 }
        traces := { rec.traces with
          vBg := bgRes.1, vBv := bvRes.1, vWg := wgRes.1, vWv := wvRes.1 } } := by
  unfold Acorn.Cslu.recLearnCoreCosted
  rw [costedBind_val, hBg]
  rw [costedBind_val, hBv]
  rw [costedBind_val, hWg]
  rw [costedBind_val, hWv]
  dsimp only
  rw [hSc, hMU, hSF]
  rw [costedBind_val, costedBind_val, costedBind_val, hWg1, costedBind_val, hWv1,
    costedBind_val, hWgP, costedBind_val, hWvP, CostedWith.op_val]

theorem recLearn_perc_detail (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32)
    (BBg BBv BWv : Nat → ℚ)
    (hSizes : rec.params.bg.size = 16 ∧ rec.params.bv.size = 16 ∧
      rec.params.wg.size = 256 ∧ rec.params.wv.size = 256 ∧
      rec.traces.vBg.size = 16 ∧ rec.traces.vBv.size = 16 ∧
      rec.traces.vWg.size = 256 ∧ rec.traces.vWv.size = 256)
    (hTdF : td.Finite) (hTdLo : 9 / 10 ≤ |numerical32 td|) (hTdHi : |numerical32 td| ≤ 2)
    (hWgZ : ∀ idx, getB32 rec.params.wg idx = .zero)
    (hEWgZ : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hVWgZ : ∀ idx, IsZero32 (getB32 rec.traces.vWg idx))
    (hBgB : ∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      |numerical32 (getB32 rec.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ 1 / 2)
    (hBvB : ∀ i, i < 16 →
      (getB32 rec.params.bv i).Finite ∧ |numerical32 (getB32 rec.params.bv i)| ≤ 1 / 2)
    (hWvB : ∀ u k, u < 16 → k < 16 → (getB32 rec.params.wv (u * 16 + k)).Finite ∧
      |numerical32 (getB32 rec.params.wv (u * 16 + k))| ≤ 1 / 2 ∧
      (percSlotKind u k = 0 → getB32 rec.params.wv (u * 16 + k) = .zero))
    (hJ : ∀ i, i < 16 → (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ 1 / 5)
    (hEBg : ∀ i, i < 16 → (getB32 rec.traces.eBg i).Finite ∧
      |numerical32 (getB32 rec.traces.eBg i)| ≤ 4 ∧
      (getB32 rec.traces.vBg i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBg i) ∧
      numerical32 (getB32 rec.traces.vBg i) ≤ 1024 ∧
      |numerical32 (getB32 jPrev i)| * |numerical32 (getB32 rec.traces.eBg i)| ≤ BBg i)
    (hEBv : ∀ i, i < 16 → (getB32 rec.traces.eBv i).Finite ∧
      |numerical32 (getB32 rec.traces.eBv i)| ≤ 4 ∧
      (getB32 rec.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBv i) ∧
      numerical32 (getB32 rec.traces.vBv i) ≤ 1024 ∧
      |numerical32 (getB32 jPrev i)| * |numerical32 (getB32 rec.traces.eBv i)| ≤ BBv i)
    (hEWv : ∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      (getB32 rec.traces.eWv idx).Finite ∧ |numerical32 (getB32 rec.traces.eWv idx)| ≤ 4 ∧
      (getB32 rec.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vWv idx) ∧
      numerical32 (getB32 rec.traces.vWv idx) ≤ 1024 ∧
      (percSlotKind u k = 0 → IsZero32 (getB32 rec.traces.eWv idx)) ∧
      (percSlotKind u k ≠ 0 →
        |numerical32 (getB32 jPrev u)| * |numerical32 (getB32 rec.traces.eWv idx)| ≤ BWv u))
    (hBNN : ∀ i, i < 16 → 0 ≤ BBg i ∧ 0 ≤ BBv i ∧ 0 ≤ BWv i)
    (hSumTotal : (∑ i ∈ Finset.range 16, BBg i) + (∑ i ∈ Finset.range 16, BBv i) +
      2 * (∑ i ∈ Finset.range 16, BWv i) ≤ 14 / 10) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let out := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val
    out.params.bg.size = 16 ∧ out.params.bv.size = 16 ∧
    out.params.wg.size = 256 ∧ out.params.wv.size = 256 ∧
    out.traces.vBg.size = 16 ∧ out.traces.vBv.size = 16 ∧
    out.traces.vWg.size = 256 ∧ out.traces.vWv.size = 256 ∧
    out.traces.eBg = rec.traces.eBg ∧ out.traces.eBv = rec.traces.eBv ∧
    out.traces.eWg = rec.traces.eWg ∧ out.traces.eWv = rec.traces.eWv ∧
    out.dyn = rec.dyn ∧ out.wiring = rec.wiring ∧
    (∀ idx, getB32 out.params.wg idx = .zero) ∧
    (∀ idx, IsZero32 (getB32 out.traces.vWg idx)) ∧
    (∀ i, i < 16 →
      let rBg := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
        (getB32 jPrev i) (getB32 rec.traces.eBg i) (getB32 rec.traces.vBg i)
      let rBv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
        (getB32 jPrev i) (getB32 rec.traces.eBv i) (getB32 rec.traces.vBv i)
      (getB32 out.params.bg i).Finite ∧
      |numerical32 (getB32 out.params.bg i) - numerical32 (getB32 rec.params.bg i)| ≤
        502 / 10000 ∧
      (IsZero32 (getB32 jPrev i) ∨ IsZero32 (getB32 rec.traces.eBg i) →
        numerical32 (getB32 out.params.bg i) = numerical32 (getB32 rec.params.bg i)) ∧
      (getB32 out.traces.vBg i).Finite ∧ numerical32 (getB32 out.traces.vBg i) = numerical32 rBg.1 ∧
      (getB32 out.params.bv i).Finite ∧
      |numerical32 (getB32 out.params.bv i) -
        (numerical32 (getB32 rec.params.bv i) + numerical32 rBv.2.1)| ≤ 1 / 100000 ∧
      (IsZero32 (getB32 jPrev i) ∨ IsZero32 (getB32 rec.traces.eBv i) →
        numerical32 (getB32 out.params.bv i) = numerical32 (getB32 rec.params.bv i)) ∧
      (getB32 out.traces.vBv i).Finite ∧
      numerical32 (getB32 out.traces.vBv i) = numerical32 rBv.1) ∧
    (∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      let rWv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
        (getB32 jPrev u) (getB32 rec.traces.eWv idx) (getB32 rec.traces.vWv idx)
      (getB32 out.params.wv idx).Finite ∧
      |numerical32 (getB32 out.params.wv idx) -
        (numerical32 (getB32 rec.params.wv idx) + numerical32 rWv.2.1)| ≤ 1 / 1000000 ∧
      (IsZero32 (getB32 jPrev u) ∨ IsZero32 (getB32 rec.traces.eWv idx) →
        numerical32 (getB32 out.params.wv idx) = numerical32 (getB32 rec.params.wv idx)) ∧
      (percSlotKind u k = 0 → getB32 out.params.wv idx = .zero) ∧
      (getB32 out.traces.vWv idx).Finite ∧
      numerical32 (getB32 out.traces.vWv idx) = numerical32 rWv.1) := by
  dsimp only
  generalize hCfg : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  generalize hOutDef :
    (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val = out
  have hTdNe0 : (td == .zero) = false := by
    rw [beq_eq_false_iff_ne]; intro h0; rw [h0, b32_zero_num, abs_zero] at hTdLo; norm_num at hTdLo
  have hStep0 : out = if (Acorn.Cslu.anyNonZeroCosted jPrev cfg.memUnits).val = true then
      (Acorn.Cslu.recLearnCoreCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val
    else (CostedWith.op R2A2CapSite.scalarOp rec).val := by
    rw [← hOutDef]; unfold Acorn.Cslu.recLearnCosted
    rw [CostedWith.ite_val, hTdNe0, ite_eq_right Bool.false_ne_true, costedBind_val,
      CostedWith.ite_val]
  by_cases hHasJ : (Acorn.Cslu.anyNonZeroCosted jPrev cfg.memUnits).val = true
  · have hOutCore : out =
        (Acorn.Cslu.recLearnCoreCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val := by
      rw [hStep0, ite_eq_left hHasJ]
    have hSumBgNN : 0 ≤ ∑ i ∈ Finset.range 16, BBg i :=
      Finset.sum_nonneg fun i hi => (hBNN i (Finset.mem_range.mp hi)).1
    have hSumBvNN : 0 ≤ ∑ i ∈ Finset.range 16, BBv i :=
      Finset.sum_nonneg fun i hi => (hBNN i (Finset.mem_range.mp hi)).2.1
    have hSumWvNN : 0 ≤ ∑ i ∈ Finset.range 16, BWv i :=
      Finset.sum_nonneg fun i hi => (hBNN i (Finset.mem_range.mp hi)).2.2
    obtain ⟨bgRes, hBgDef⟩ : ∃ x, (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg
        td jPrev rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = x := ⟨_, rfl⟩
    have hBgStep := recLearnBiasVec_perc_detail td jPrev rec.traces.eBg rec.traces.vBg
      PortableTrig.zero64 BBg hSizes.2.2.2.2.1 hTdF hTdHi zero64_finite
      (by rw [zero64_val, abs_zero]; norm_num) (by linarith only [hSumTotal, hSumBvNN, hSumWvNN])
      (fun i hi => (hBNN i hi).1) (fun i hi =>
        ⟨(hJ i hi).1, (hJ i hi).2, (hEBg i hi).1, (hEBg i hi).2.1, (hEBg i hi).2.2.1,
          (hEBg i hi).2.2.2.1, (hEBg i hi).2.2.2.2.1, (hEBg i hi).2.2.2.2.2⟩)
    dsimp only at hBgStep; rw [hCfg, hBgDef] at hBgStep
    have hDq1B : |numerical64 bgRes.2.2| ≤
        (∑ i ∈ Finset.range 16, BBg i) * (502 / 10000) + 16 * (2 / 100000) := by
      have := hBgStep.2.2.2.1; rw [zero64_val, sub_zero] at this; exact this
    obtain ⟨bvRes, hBvDef⟩ : ∃ x, (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg
        td jPrev rec.traces.eBv rec.traces.vBv bgRes.2.2).val = x := ⟨_, rfl⟩
    have hBvStep := recLearnBiasVec_perc_detail td jPrev rec.traces.eBv rec.traces.vBv
      bgRes.2.2 BBv hSizes.2.2.2.2.2.1 hTdF hTdHi hBgStep.2.2.1
      (by linarith only [hDq1B, hSumTotal, hSumBvNN, hSumWvNN])
      (by linarith only [hSumTotal, hSumBgNN, hSumWvNN])
      (fun i hi => (hBNN i hi).2.1) (fun i hi =>
        ⟨(hJ i hi).1, (hJ i hi).2, (hEBv i hi).1, (hEBv i hi).2.1, (hEBv i hi).2.2.1,
          (hEBv i hi).2.2.2.1, (hEBv i hi).2.2.2.2.1, (hEBv i hi).2.2.2.2.2⟩)
    dsimp only at hBvStep; rw [hCfg, hBvDef] at hBvStep
    have hDq2B : |numerical64 bvRes.2.2| ≤
        ((∑ i ∈ Finset.range 16, BBg i) + ∑ i ∈ Finset.range 16, BBv i) * (502 / 10000) +
          32 * (2 / 100000) := by
      have h1 := abs_le.mp hBvStep.2.2.2.1; have h2 := abs_le.mp hDq1B
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    obtain ⟨wgRes, hWgDef⟩ : ∃ x, (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td
        jPrev rec.traces.eWg rec.traces.vWg bvRes.2.2).val = x := ⟨_, rfl⟩
    have hWgStep := recLearnMat_zero_dq perceivingProbeWireInterface td jPrev rec.traces.eWg
      rec.traces.vWg hEWgZ bvRes.2.2 hBvStep.2.2.1
      (by linarith only [hDq2B, hSumTotal, hSumWvNN])
    dsimp only at hWgStep; rw [hCfg, hWgDef] at hWgStep
    have hWgInfo0 := recLearnMat_zero perceivingProbeWireInterface
      td jPrev rec.traces.eWg rec.traces.vWg hEWgZ hVWgZ hSizes.2.2.2.2.2.2.1 bvRes.2.2
    dsimp only at hWgInfo0; rw [hCfg, hWgDef] at hWgInfo0
    obtain ⟨wvRes, hWvDef⟩ : ∃ x, (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td
        jPrev rec.traces.eWv rec.traces.vWv wgRes.2.2).val = x := ⟨_, rfl⟩
    have hWvStep := recLearnMat_perc_detail td jPrev rec.traces.eWv rec.traces.vWv wgRes.2.2 BWv
      hSizes.2.2.2.2.2.2.2 hTdF hTdHi hWgStep.1
      (by rw [hWgStep.2]; linarith only [hDq2B, hSumTotal, hSumWvNN])
      (by linarith only [hSumTotal, hSumBgNN, hSumBvNN])
      (fun u hu => (hBNN u hu).2.2) hJ hEWv
    dsimp only at hWvStep; rw [hCfg, hWvDef] at hWvStep
    have hDq4B : |numerical64 wvRes.2.2| ≤ 75 / 1000 := by
      have h1 := abs_le.mp hWvStep.2.2.2.1; rw [hWgStep.2] at h1
      have h2 := abs_le.mp hDq2B
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hSumTotal]
    have hScEq : Acorn.Cslu.defaultCsluOps.capScale
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (wvRes.2.2.div (Conversion.widen
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)))))
        cfg.etaRec = Binary32.one := by
      rw [← hCfg]; exact recLearn_capScale_one wvRes.2.2 td hWvStep.2.2.1 hDq4B hTdF hTdLo
    have hBgRsB : ∀ i, i < 16 → (getB32 bgRes.2.1 i).Finite ∧
        |numerical32 (getB32 bgRes.2.1 i)| ≤ 501 / 10000 := fun i hi => by
      rw [(hBgStep.2.2.2.2 i hi).2]
      have hSt := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBg i)
        (getB32 rec.traces.vBg i) hTdF hTdHi (hJ i hi).1 (hJ i hi).2 (hEBg i hi).1 (hEBg i hi).2.1
        (hEBg i hi).2.2.1 (hEBg i hi).2.2.2.1 (hEBg i hi).2.2.2.2.1
      rw [hCfg] at hSt
      exact ⟨hSt.2.1, hSt.2.2.2.2.2.1⟩
    have hBvRsB : ∀ i, i < 16 → (getB32 bvRes.2.1 i).Finite ∧
        |numerical32 (getB32 bvRes.2.1 i)| ≤ 501 / 10000 := fun i hi => by
      rw [(hBvStep.2.2.2.2 i hi).2]
      have hSt := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBv i)
        (getB32 rec.traces.vBv i) hTdF hTdHi (hJ i hi).1 (hJ i hi).2 (hEBv i hi).1 (hEBv i hi).2.1
        (hEBv i hi).2.2.1 (hEBv i hi).2.2.2.1 (hEBv i hi).2.2.2.2.1
      rw [hCfg] at hSt
      exact ⟨hSt.2.1, hSt.2.2.2.2.2.1⟩
    have hWvRsB : ∀ idx, idx < 256 → (getB32 wvRes.2.1 idx).Finite ∧
        |numerical32 (getB32 wvRes.2.1 idx)| ≤ 501 / 10000 := fun idx hidx => by
      have hU : idx / 16 < 16 := by omega
      have hK : idx % 16 < 16 := by omega
      have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
      have hS := hWvStep.2.2.2.2 (idx / 16) (idx % 16) hU hK
      rw [hEq] at hS; rw [hS.2]
      have hA := hEWv (idx / 16) (idx % 16) hU hK; dsimp only at hA; rw [hEq] at hA
      have hSt := slotStepUpdate_perc_props td (getB32 jPrev (idx / 16)) (getB32 rec.traces.eWv idx)
        (getB32 rec.traces.vWv idx) hTdF hTdHi (hJ _ hU).1 (hJ _ hU).2 hA.1 hA.2.1
        hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
      rw [hCfg] at hSt
      exact ⟨hSt.2.1, hSt.2.2.2.2.2.1⟩
    have hMU : cfg.memUnits = 16 := by rw [← hCfg]; rfl
    have hSF : cfg.sparseFanIn = 16 := by rw [← hCfg]; rfl
    have hBgAp := applyParamSlice_gateBias_bound perceivingProbeWireInterface Binary32.one
      b32_one_fin (by rw [b32_one_num]; norm_num) (by rw [b32_one_num]) rec.params.bg bgRes.2.1
      hSizes.1 (fun i hi => by
        have hI := initBgForUnit_finite_bounds i hi
        have h1 := abs_le.mp (hBgB i hi).2
        exact ⟨(hBgB i hi).1, by linarith only [h1.1, hI.2.1], by linarith only [h1.2, hI.2.2]⟩)
      hBgRsB
    rw [hCfg] at hBgAp
    have hBgSz := applyParamSlice_gateBias_size cfg rec.params.bg bgRes.2.1 hSizes.1
    have hBvAp := applyParamSlice_valBias_detail perceivingProbeWireInterface Binary32.one
      b32_one_fin (by rw [b32_one_num]; norm_num) (by rw [b32_one_num]) rec.params.bv bvRes.2.1
      hSizes.2.1 (fun i hi => ⟨(hBvB i hi).1, (hBvB i hi).2.trans (by norm_num)⟩) hBvRsB
    rw [hCfg] at hBvAp
    have hBvStepSz := applyParamSlice_step_bound perceivingProbeWireInterface .valBias Binary32.one
      16 rec.params.bv bvRes.2.1 (501 / 10000) 3 b32_one_fin (by rw [b32_one_num]; norm_num)
      (by rw [b32_one_num]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBvRsB
      (fun i hi => ⟨(hBvB i hi).1, (hBvB i hi).2.trans (by norm_num)⟩) (by rw [hSizes.2.1])
    rw [hCfg] at hBvStepSz
    have hWgInfo : wgRes.1.size = 256 ∧
        (∀ idx, IsZero32 (getB32 wgRes.1 idx)) ∧
        (∀ idx, idx < 256 → IsZero32 (getB32 wgRes.2.1 idx)) :=
      ⟨hWgInfo0.1, hWgInfo0.2.1, fun idx _ => hWgInfo0.2.2 idx⟩
    have hWgRsZ := hWgInfo.2.2
    obtain ⟨wg1, hWg1Def⟩ : ∃ x, (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
        .weight Binary32.one 256 rec.params.wg wgRes.2.1).val = x := ⟨_, rfl⟩
    have hWgAp := applyParamSlice_weight_one rec.params.wg wgRes.2.1 hSizes.2.2.1
      (fun idx _ => ⟨by rw [hWgZ idx]; exact b32_zero_fin,
        by rw [hWgZ idx, b32_zero_num, abs_zero]; norm_num⟩)
      (fun idx hidx => ⟨(hWgRsZ idx hidx).1, by rw [(hWgRsZ idx hidx).2, abs_zero]; norm_num⟩)
    dsimp only at hWgAp; rw [hCfg, hWg1Def] at hWgAp
    have hWg1Z : ∀ idx, getB32 wg1 idx = .zero := fun idx => by
      by_cases h : idx < 256
      · exact (hWgAp.2 idx h).2.2.2 (hWgZ idx) (hWgRsZ idx h)
      · unfold getB32; rw [dite_eq_right (by rw [hWgAp.1]; omega)]
    have hWgProj : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
        cfg.gateL2Max wg1).val = wg1 :=
      l2ProjectMatrix_zero cfg.gateL2Max (Or.inl (by rw [← hCfg]; rfl)) wg1
        (fun idx => by rw [hWg1Z idx]; exact isZero32_zero)
    obtain ⟨wv1, hWv1Def⟩ : ∃ x, (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
        .weight Binary32.one 256 rec.params.wv wvRes.2.1).val = x := ⟨_, rfl⟩
    have hWvAp := applyParamSlice_weight_one rec.params.wv wvRes.2.1 hSizes.2.2.2.1
      (fun idx hidx => by
        have hU : idx / 16 < 16 := by omega
        have hK : idx % 16 < 16 := by omega
        have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
        have h := hWvB (idx / 16) (idx % 16) hU hK; rw [hEq] at h; exact ⟨h.1, h.2.1⟩)
      hWvRsB
    dsimp only at hWvAp; rw [hCfg, hWv1Def] at hWvAp
    have hWvProj : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
        cfg.valL2Max wv1).val = wv1 :=
      l2ProjectMatrix_perc_id wv1 cfg.valL2Max
        (by rw [← hCfg]; exact (by decide : Acorn.Cslu.defaultValL2Max.Finite))
        (by rw [← hCfg]; change 5 ≤ numerical32 Acorn.Cslu.defaultValL2Max
            rw [defaultValL2Max_val]; norm_num)
        (fun u k hu hk => by
          have hA := hWvAp.2 (u * 16 + k) (by omega)
          have hOld := hWvB u k hu hk
          have hR := hWvRsB (u * 16 + k) (by omega)
          have h1 := abs_le.mp hA.2.1; have h2 := abs_le.mp hOld.2.1; have h3 := abs_le.mp hR.2
          refine ⟨hA.1, by
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2],
            fun hK0 => ?_⟩
          have hRS := (hWvStep.2.2.2.2 u k hu hk).2
          have hE := hEWv u k hu hk; dsimp only at hE
          have hSt := slotStepUpdate_perc_props td (getB32 jPrev u)
            (getB32 rec.traces.eWv (u * 16 + k)) (getB32 rec.traces.vWv (u * 16 + k))
            hTdF hTdHi (hJ u hu).1 (hJ u hu).2
            hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
          rw [hCfg] at hSt
          have hRZ : IsZero32 (getB32 wvRes.2.1 (u * 16 + k)) := by
            rw [hRS]; exact (hSt.2.2.2.2.2.2.2.1 (Or.inr (hE.2.2.2.2.2.1 hK0))).2.1
          rw [hA.2.2.2 (hOld.2.2 hK0) hRZ]; exact isZero32_zero)
    have hOutEq := hOutCore.trans (recLearnCore_eq_of cfg rec jPrev td hMU hSF bgRes bvRes wgRes
      wvRes hBgDef hBvDef hWgDef hWvDef hScEq wg1 wv1 hWg1Def hWv1Def hWgProj hWvProj)
    rw [hOutEq]
    refine ⟨hBgSz, by rw [hBvStepSz.1, hSizes.2.1],
      hWgAp.1, hWvAp.1, hBgStep.1, hBvStep.1, hWgInfo.1, hWvStep.1,
      rfl, rfl, rfl, rfl, rfl, rfl, hWg1Z, hWgInfo.2.1,
      fun i hi => ?_, fun u k hu hk => ?_⟩
    · have hBgI := hBgStep.2.2.2.2 i hi
      have hBvI := hBvStep.2.2.2.2 i hi
      have hBgA := hBgAp i hi
      have hBvA := hBvAp i hi; have hBvS := hBvStepSz.2.1 i hi
      have hStBg := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBg i)
        (getB32 rec.traces.vBg i) hTdF hTdHi (hJ i hi).1 (hJ i hi).2 (hEBg i hi).1 (hEBg i hi).2.1
        (hEBg i hi).2.2.1 (hEBg i hi).2.2.2.1 (hEBg i hi).2.2.2.2.1
      rw [hCfg] at hStBg
      have hStBv := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBv i)
        (getB32 rec.traces.vBv i) hTdF hTdHi (hJ i hi).1 (hJ i hi).2 (hEBv i hi).1 (hEBv i hi).2.1
        (hEBv i hi).2.2.1 (hEBv i hi).2.2.2.1 (hEBv i hi).2.2.2.2.1
      rw [hCfg] at hStBv
      rw [hBgI.1, hBvI.1]
      refine ⟨hBgA.1, hBgA.2.1,
        fun hZ => hBgA.2.2 (by rw [hBgI.2]; exact (hStBg.2.2.2.2.2.2.2.1 hZ).2.1),
        hStBg.1, rfl, hBvA.1, ?_,
        fun hZ => hBvS.2.2.1 (by rw [hBvI.2]; exact (hStBv.2.2.2.2.2.2.2.1 hZ).2.1), hStBv.1, rfl⟩
      · have h1 := hBvA.2.2.2.2.2 rfl; rw [hBvI.2] at h1; exact h1
    · have hWvI := hWvStep.2.2.2.2 u k hu hk
      have hWvA := hWvAp.2 (u * 16 + k) (by omega)
      have hE := hEWv u k hu hk; dsimp only at hE
      have hStWv := slotStepUpdate_perc_props td (getB32 jPrev u)
        (getB32 rec.traces.eWv (u * 16 + k)) (getB32 rec.traces.vWv (u * 16 + k))
        hTdF hTdHi (hJ u hu).1 (hJ u hu).2
        hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
      rw [hCfg] at hStWv
      rw [hWvI.1]
      refine ⟨hWvA.1, by rw [← hWvI.2]; exact hWvA.2.1,
        fun hZ => hWvA.2.2.1 (by rw [hWvI.2]; exact (hStWv.2.2.2.2.2.2.2.1 hZ).2.1),
        fun hK0 => hWvA.2.2.2 ((hWvB u k hu hk).2.2 hK0)
          (by rw [hWvI.2]; exact (hStWv.2.2.2.2.2.2.2.1 (Or.inr (hE.2.2.2.2.2.1 hK0))).2.1),
        hStWv.1, rfl⟩
  · have hOutRec : out = rec := by rw [hStep0, ite_eq_right hHasJ, CostedWith.op_val]
    rw [hOutRec]
    have hMU : cfg.memUnits = 16 := by rw [← hCfg]; rfl
    rw [hMU] at hHasJ
    have hAllJ0 : ∀ i, i < 16 → IsZero32 (getB32 jPrev i) := by
      intro i hi
      refine ⟨(hJ i hi).1, ?_⟩
      by_contra hNe
      exact hHasJ (anyNonZero_true_of_ne_zero jPrev ⟨i, hi, hNe⟩)
    refine ⟨hSizes.1, hSizes.2.1, hSizes.2.2.1, hSizes.2.2.2.1, hSizes.2.2.2.2.1,
      hSizes.2.2.2.2.2.1, hSizes.2.2.2.2.2.2.1, hSizes.2.2.2.2.2.2.2,
      rfl, rfl, rfl, rfl, rfl, rfl, hWgZ, hVWgZ, fun i hi => ?_, fun u k hu hk => ?_⟩
    · have hJi0 : IsZero32 (getB32 jPrev i) := hAllJ0 i hi
      have hStBg := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBg i)
        (getB32 rec.traces.vBg i) hTdF hTdHi (hJ i hi).1 (hJ i hi).2 (hEBg i hi).1 (hEBg i hi).2.1
        (hEBg i hi).2.2.1 (hEBg i hi).2.2.2.1 (hEBg i hi).2.2.2.2.1
      rw [hCfg] at hStBg
      have hStBv := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBv i)
        (getB32 rec.traces.vBv i) hTdF hTdHi (hJ i hi).1 (hJ i hi).2 (hEBv i hi).1 (hEBv i hi).2.1
        (hEBv i hi).2.2.1 (hEBv i hi).2.2.2.1 (hEBv i hi).2.2.2.2.1
      rw [hCfg] at hStBv
      have hZBg := hStBg.2.2.2.2.2.2.2.1 (Or.inl hJi0)
      have hZBv := hStBv.2.2.2.2.2.2.2.1 (Or.inl hJi0)
      refine ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; norm_num,
        fun _ => rfl, (hEBg i hi).2.2.1, hZBg.1.symm, (hBvB i hi).1,
        by rw [hZBv.2.1.2, add_zero, sub_self, abs_zero]; norm_num,
        fun _ => rfl, (hEBv i hi).2.2.1, hZBv.1.symm⟩
    · have hJu0 : IsZero32 (getB32 jPrev u) := hAllJ0 u hu
      have hE := hEWv u k hu hk; dsimp only at hE
      have hStWv := slotStepUpdate_perc_props td (getB32 jPrev u)
        (getB32 rec.traces.eWv (u * 16 + k)) (getB32 rec.traces.vWv (u * 16 + k))
        hTdF hTdHi (hJ u hu).1 (hJ u hu).2
        hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
      rw [hCfg] at hStWv
      have hZWv := hStWv.2.2.2.2.2.2.2.1 (Or.inl hJu0)
      exact ⟨(hWvB u k hu hk).1,
        by rw [hZWv.2.1.2, add_zero, sub_self, abs_zero]; norm_num,
        fun _ => rfl, (hWvB u k hu hk).2.2, hE.2.2.1, hZWv.1.symm⟩


end AcornVerif.V2.CsluPerceiving
