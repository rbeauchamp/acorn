module

public import AcornVerif.V2.CsluPerceivingStepsPart1a
public import AcornVerif.V2.CsluPerceivingSelectPart2a
public import AcornVerif.V2.CsluPerceivingDynPart4
public import AcornVerif.V2.CsluZeroObsPart1c
public import AcornVerif.V2.CsluZeroObsPart3a
public import AcornVerif.V2.CsluBridgePart2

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

private theorem recLearnCore_small_eq_of (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hMU : cfg.memUnits = 16) (hSF : cfg.sparseFanIn = 16)
    (bgRes bvRes wgRes wvRes : Array Binary32 × Array Binary32 × Binary64) (sc : Binary32)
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
      cfg.etaRec = sc)
    (wg1 wv1 : Array Binary32)
    (hWg1 : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
      .weight sc 256 rec.params.wg wgRes.2.1).val = wg1)
    (hWv1 : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
      .weight sc 256 rec.params.wv wvRes.2.1).val = wv1)
    (hWgP : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
      cfg.gateL2Max wg1).val = wg1)
    (hWvP : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
      cfg.valL2Max wv1).val = wv1) :
    (Acorn.Cslu.recLearnCoreCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val =
      { rec with
        params :=
          { bg := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
              .gateBias sc 16 rec.params.bg bgRes.2.1).val
            bv := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
              .valBias sc 16 rec.params.bv bvRes.2.1).val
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

theorem recLearn_perc_small_td (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32)
    (hSizes : rec.params.bg.size = 16 ∧ rec.params.bv.size = 16 ∧
      rec.params.wg.size = 256 ∧ rec.params.wv.size = 256 ∧
      rec.traces.vBg.size = 16 ∧ rec.traces.vBv.size = 16 ∧
      rec.traces.vWg.size = 256 ∧ rec.traces.vWv.size = 256)
    (hTdF : td.Finite) (hTdHi : |numerical32 td| ≤ 2)
    (hWgZ : ∀ idx, getB32 rec.params.wg idx = .zero)
    (hEWgZ : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hVWgZ : ∀ idx, IsZero32 (getB32 rec.traces.vWg idx))
    (hBgB : ∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      -55 / 10 ≤ numerical32 (getB32 rec.params.bg i) ∧
      numerical32 (getB32 rec.params.bg i) ≤ 35 / 10)
    (hBvB : ∀ i, i < 16 →
      (getB32 rec.params.bv i).Finite ∧ |numerical32 (getB32 rec.params.bv i)| ≤ 1 / 2)
    (hWvB : ∀ u k, u < 16 → k < 16 → (getB32 rec.params.wv (u * 16 + k)).Finite ∧
      |numerical32 (getB32 rec.params.wv (u * 16 + k))| ≤ 1 / 2 ∧
      (percSlotKind u k = 0 → getB32 rec.params.wv (u * 16 + k) = .zero))
    (hJ : ∀ i, i < 16 → (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ 1 / 10)
    (hEBg : ∀ i, i < 16 → (getB32 rec.traces.eBg i).Finite ∧
      |numerical32 (getB32 rec.traces.eBg i)| ≤ 1 ∧
      (getB32 rec.traces.vBg i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBg i) ∧
      numerical32 (getB32 rec.traces.vBg i) ≤ 1024)
    (hEBv : ∀ i, i < 16 → (getB32 rec.traces.eBv i).Finite ∧
      |numerical32 (getB32 rec.traces.eBv i)| ≤ 1 ∧
      (getB32 rec.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBv i) ∧
      numerical32 (getB32 rec.traces.vBv i) ≤ 1024)
    (hEWv : ∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      (getB32 rec.traces.eWv idx).Finite ∧ |numerical32 (getB32 rec.traces.eWv idx)| ≤ 1 ∧
      (getB32 rec.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vWv idx) ∧
      numerical32 (getB32 rec.traces.vWv idx) ≤ 1024 ∧
      (percSlotKind u k = 0 → IsZero32 (getB32 rec.traces.eWv idx))) :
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
        |numerical32 rBg.2.1| + 1 / 100000 ∧
      (IsZero32 (getB32 jPrev i) →
        numerical32 (getB32 out.params.bg i) = numerical32 (getB32 rec.params.bg i)) ∧
      (getB32 out.traces.vBg i).Finite ∧ 0 ≤ numerical32 (getB32 out.traces.vBg i) ∧
      numerical32 (getB32 out.traces.vBg i) ≤ 1024 ∧
      (getB32 out.params.bv i).Finite ∧
      |numerical32 (getB32 out.params.bv i) - numerical32 (getB32 rec.params.bv i)| ≤
        |numerical32 rBv.2.1| + 1 / 100000 ∧
      (IsZero32 (getB32 jPrev i) →
        numerical32 (getB32 out.params.bv i) = numerical32 (getB32 rec.params.bv i)) ∧
      (getB32 out.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 out.traces.vBv i) ∧
      numerical32 (getB32 out.traces.vBv i) ≤ 1024 ∧
      (1 / 1000000 ≤ numerical32 (getB32 rec.traces.vBv i) →
        (97 / 100) * numerical32 (getB32 rec.traces.vBv i) ≤
          numerical32 (getB32 out.traces.vBv i))) ∧
    (∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      let rWv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
        (getB32 jPrev u) (getB32 rec.traces.eWv idx) (getB32 rec.traces.vWv idx)
      (getB32 out.params.wv idx).Finite ∧
      |numerical32 (getB32 out.params.wv idx) - numerical32 (getB32 rec.params.wv idx)| ≤
        |numerical32 rWv.2.1| + 1 / 100000 ∧
      (IsZero32 (getB32 jPrev u) →
        numerical32 (getB32 out.params.wv idx) = numerical32 (getB32 rec.params.wv idx)) ∧
      (0 ≤ numerical32 rWv.2.1 →
        numerical32 (getB32 rec.params.wv idx) - 1 / 100000 ≤
          numerical32 (getB32 out.params.wv idx)) ∧
      (numerical32 rWv.2.1 ≤ 0 →
        numerical32 (getB32 out.params.wv idx) ≤
          numerical32 (getB32 rec.params.wv idx) + 1 / 100000) ∧
      (percSlotKind u k = 0 → getB32 out.params.wv idx = .zero) ∧
      (getB32 out.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 out.traces.vWv idx) ∧
      numerical32 (getB32 out.traces.vWv idx) ≤ 1024 ∧
      (1 / 1000000 ≤ numerical32 (getB32 rec.traces.vWv idx) →
        (97 / 100) * numerical32 (getB32 rec.traces.vWv idx) ≤
          numerical32 (getB32 out.traces.vWv idx))) := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  have hSF : cfg.sparseFanIn = 16 := by rw [← hCfgDef]; rfl
  have hNoOp :
      rec.params.bg.size = 16 ∧ rec.params.bv.size = 16 ∧
      rec.params.wg.size = 256 ∧ rec.params.wv.size = 256 ∧
      rec.traces.vBg.size = 16 ∧ rec.traces.vBv.size = 16 ∧
      rec.traces.vWg.size = 256 ∧ rec.traces.vWv.size = 256 ∧
      rec.traces.eBg = rec.traces.eBg ∧ rec.traces.eBv = rec.traces.eBv ∧
      rec.traces.eWg = rec.traces.eWg ∧ rec.traces.eWv = rec.traces.eWv ∧
      rec.dyn = rec.dyn ∧ rec.wiring = rec.wiring ∧
      (∀ idx, getB32 rec.params.wg idx = .zero) ∧
      (∀ idx, IsZero32 (getB32 rec.traces.vWg idx)) ∧
      (∀ i, i < 16 →
        let rBg := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev i) (getB32 rec.traces.eBg i) (getB32 rec.traces.vBg i)
        let rBv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev i) (getB32 rec.traces.eBv i) (getB32 rec.traces.vBv i)
        (getB32 rec.params.bg i).Finite ∧
        |numerical32 (getB32 rec.params.bg i) - numerical32 (getB32 rec.params.bg i)| ≤
          |numerical32 rBg.2.1| + 1 / 100000 ∧
        (IsZero32 (getB32 jPrev i) →
          numerical32 (getB32 rec.params.bg i) = numerical32 (getB32 rec.params.bg i)) ∧
        (getB32 rec.traces.vBg i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBg i) ∧
        numerical32 (getB32 rec.traces.vBg i) ≤ 1024 ∧
        (getB32 rec.params.bv i).Finite ∧
        |numerical32 (getB32 rec.params.bv i) - numerical32 (getB32 rec.params.bv i)| ≤
          |numerical32 rBv.2.1| + 1 / 100000 ∧
        (IsZero32 (getB32 jPrev i) →
          numerical32 (getB32 rec.params.bv i) = numerical32 (getB32 rec.params.bv i)) ∧
        (getB32 rec.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBv i) ∧
        numerical32 (getB32 rec.traces.vBv i) ≤ 1024 ∧
        (1 / 1000000 ≤ numerical32 (getB32 rec.traces.vBv i) →
          (97 / 100) * numerical32 (getB32 rec.traces.vBv i) ≤
            numerical32 (getB32 rec.traces.vBv i))) ∧
      (∀ u k, u < 16 → k < 16 →
        let idx := u * 16 + k
        let rWv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev u) (getB32 rec.traces.eWv idx) (getB32 rec.traces.vWv idx)
        (getB32 rec.params.wv idx).Finite ∧
        |numerical32 (getB32 rec.params.wv idx) - numerical32 (getB32 rec.params.wv idx)| ≤
          |numerical32 rWv.2.1| + 1 / 100000 ∧
        (IsZero32 (getB32 jPrev u) →
          numerical32 (getB32 rec.params.wv idx) = numerical32 (getB32 rec.params.wv idx)) ∧
        (0 ≤ numerical32 rWv.2.1 →
          numerical32 (getB32 rec.params.wv idx) - 1 / 100000 ≤
            numerical32 (getB32 rec.params.wv idx)) ∧
        (numerical32 rWv.2.1 ≤ 0 →
          numerical32 (getB32 rec.params.wv idx) ≤
            numerical32 (getB32 rec.params.wv idx) + 1 / 100000) ∧
        (percSlotKind u k = 0 → getB32 rec.params.wv idx = .zero) ∧
        (getB32 rec.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vWv idx) ∧
        numerical32 (getB32 rec.traces.vWv idx) ≤ 1024 ∧
        (1 / 1000000 ≤ numerical32 (getB32 rec.traces.vWv idx) →
          (97 / 100) * numerical32 (getB32 rec.traces.vWv idx) ≤
            numerical32 (getB32 rec.traces.vWv idx))) :=
    ⟨hSizes.1, hSizes.2.1, hSizes.2.2.1, hSizes.2.2.2.1, hSizes.2.2.2.2.1, hSizes.2.2.2.2.2.1,
      hSizes.2.2.2.2.2.2.1, hSizes.2.2.2.2.2.2.2, rfl, rfl, rfl, rfl, rfl, rfl, hWgZ, hVWgZ,
      fun i hi => by
        dsimp only
        refine ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; positivity,
          fun _ => rfl, (hEBg i hi).2.2.1, (hEBg i hi).2.2.2.1, (hEBg i hi).2.2.2.2,
          (hBvB i hi).1, by rw [sub_self, abs_zero]; positivity,
          fun _ => rfl, (hEBv i hi).2.2.1, (hEBv i hi).2.2.2.1, (hEBv i hi).2.2.2.2,
          fun h => by linarith only [h]⟩,
      fun u k hu hk => by
        dsimp only
        refine ⟨(hWvB u k hu hk).1, by rw [sub_self, abs_zero]; positivity,
          fun _ => rfl, fun _ => by linarith only, fun _ => by linarith only, (hWvB u k hu hk).2.2,
          (hEWv u k hu hk).2.2.1, (hEWv u k hu hk).2.2.2.1, (hEWv u k hu hk).2.2.2.2.1,
          fun h => by linarith only [h]⟩⟩
  unfold Acorn.Cslu.recLearnCosted
  rw [CostedWith.ite_val]
  by_cases hTd0 : (td == .zero) = true
  · rw [ite_eq_left hTd0, CostedWith.op_val]; exact hNoOp
  · rw [ite_eq_right hTd0, costedBind_val, CostedWith.ite_val]
    by_cases hHasJ : (Acorn.Cslu.anyNonZeroCosted jPrev cfg.memUnits).val = true
    · rw [ite_eq_left hHasJ]
      have hSum16 : ∑ _i ∈ Finset.range 16, (1 / 10 : ℚ) = 16 / 10 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
      obtain ⟨bgRes, hBgDef⟩ : ∃ x, (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg
          td jPrev rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = x := ⟨_, rfl⟩
      have hBgStep := recLearnBiasVec_perc_detail td jPrev rec.traces.eBg rec.traces.vBg
        PortableTrig.zero64 (fun _ => 1 / 10) hSizes.2.2.2.2.1 hTdF hTdHi zero64_finite
        (by rw [zero64_val, abs_zero]; norm_num) (by rw [hSum16]; norm_num) (fun _ _ => by norm_num)
        (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.trans (by norm_num), (hEBg i hi).1,
          (hEBg i hi).2.1.trans (by norm_num), (hEBg i hi).2.2.1, (hEBg i hi).2.2.2.1,
          (hEBg i hi).2.2.2.2, by
            nlinarith only [(hJ i hi).2, (hEBg i hi).2.1,
              abs_nonneg (numerical32 (getB32 jPrev i)),
              abs_nonneg (numerical32 (getB32 rec.traces.eBg i))]⟩)
      dsimp only at hBgStep; rw [hCfgDef, hBgDef] at hBgStep
      have hDq1B : |numerical64 bgRes.2.2| ≤ 1 / 10 := by
        have := hBgStep.2.2.2.1; rw [zero64_val, sub_zero, hSum16] at this; linarith only [this]
      obtain ⟨bvRes, hBvDef⟩ : ∃ x, (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg
          td jPrev rec.traces.eBv rec.traces.vBv bgRes.2.2).val = x := ⟨_, rfl⟩
      have hBvStep := recLearnBiasVec_perc_detail td jPrev rec.traces.eBv rec.traces.vBv
        bgRes.2.2 (fun _ => 1 / 10) hSizes.2.2.2.2.2.1 hTdF hTdHi hBgStep.2.2.1
        (hDq1B.trans (by norm_num)) (by rw [hSum16]; norm_num) (fun _ _ => by norm_num)
        (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.trans (by norm_num), (hEBv i hi).1,
          (hEBv i hi).2.1.trans (by norm_num), (hEBv i hi).2.2.1, (hEBv i hi).2.2.2.1,
          (hEBv i hi).2.2.2.2, by
            nlinarith only [(hJ i hi).2, (hEBv i hi).2.1,
              abs_nonneg (numerical32 (getB32 jPrev i)),
              abs_nonneg (numerical32 (getB32 rec.traces.eBv i))]⟩)
      dsimp only at hBvStep; rw [hCfgDef, hBvDef] at hBvStep
      have hDq2B : |numerical64 bvRes.2.2| ≤ 2 / 10 := by
        have h1 := abs_le.mp hBvStep.2.2.2.1; rw [hSum16] at h1
        have h2 := abs_le.mp hDq1B
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
      obtain ⟨wgRes, hWgDef⟩ : ∃ x, (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg
          td jPrev rec.traces.eWg rec.traces.vWg bvRes.2.2).val = x := ⟨_, rfl⟩
      have hWgStep := recLearnMat_zero_dq perceivingProbeWireInterface td jPrev rec.traces.eWg
        rec.traces.vWg hEWgZ bvRes.2.2 hBvStep.2.2.1 (hDq2B.trans (by norm_num))
      dsimp only at hWgStep; rw [hCfgDef, hWgDef] at hWgStep
      obtain ⟨wvRes, hWvDef⟩ : ∃ x, (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg
          td jPrev rec.traces.eWv rec.traces.vWv wgRes.2.2).val = x := ⟨_, rfl⟩
      have hWvStep := recLearnMat_perc_detail td jPrev rec.traces.eWv rec.traces.vWv wgRes.2.2
        (fun _ => 1 / 10) hSizes.2.2.2.2.2.2.2 hTdF hTdHi hWgStep.1
        (by rw [hWgStep.2]; exact hDq2B.trans (by norm_num)) (by rw [hSum16]; norm_num)
        (fun _ _ => by norm_num) (fun u hu => ⟨(hJ u hu).1, (hJ u hu).2.trans (by norm_num)⟩)
        (fun u k hu hk => by
          have hA := hEWv u k hu hk; dsimp only at hA
          exact ⟨hA.1, hA.2.1.trans (by norm_num), hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1,
            hA.2.2.2.2.2, fun _ => by
              nlinarith only [(hJ u hu).2, hA.2.1, abs_nonneg (numerical32 (getB32 jPrev u)),
                abs_nonneg (numerical32 (getB32 rec.traces.eWv (u * 16 + k)))]⟩)
      dsimp only at hWvStep; rw [hCfgDef, hWvDef] at hWvStep
      obtain ⟨sc, hScDef⟩ : ∃ x, Acorn.Cslu.defaultCsluOps.capScale
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (Conversion.narrow (wvRes.2.2.div (Conversion.widen
              (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))) cfg.etaRec = x := ⟨_, rfl⟩
      have hScProps : sc.Finite ∧ 0 ≤ numerical32 sc ∧ numerical32 sc ≤ 1 := by
        rw [← hScDef]
        set eff := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (wvRes.2.2.div (Conversion.widen
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))
        have hEffF : eff.Finite := admitOp_finite _
        have hCp := capScale32_props eff Acorn.Cslu.defaultEtaRec
        have hLimP : 0 < numerical32 Acorn.Cslu.defaultEtaRec := by
          rw [defaultEtaRec_val]; norm_num
        have hBr := hCp.2.1 hEffF (by decide) hLimP
        have hEta : cfg.etaRec = Acorn.Cslu.defaultEtaRec := by rw [← hCfgDef]; rfl
        rw [hEta]
        change (Acorn.Cslu.capScale32 eff Acorn.Cslu.defaultEtaRec).Finite ∧
          0 ≤ numerical32 (Acorn.Cslu.capScale32 eff Acorn.Cslu.defaultEtaRec) ∧
          numerical32 (Acorn.Cslu.capScale32 eff Acorn.Cslu.defaultEtaRec) ≤ 1
        by_cases hLe : numerical32 eff ≤ numerical32 Acorn.Cslu.defaultEtaRec
        · rw [hBr.1 hLe]; exact ⟨b32_one_fin, by rw [b32_one_num]; norm_num, by rw [b32_one_num]⟩
        · have hB2 := hBr.2 (lt_of_not_ge hLe)
          exact ⟨hCp.1, hB2.1, hB2.2.1⟩
      have hBgRsB : ∀ i, i < 16 → (getB32 bgRes.2.1 i).Finite ∧
          |numerical32 (getB32 bgRes.2.1 i)| ≤ 501 / 10000 := fun i hi => by
        rw [(hBgStep.2.2.2.2 i hi).2]
        have hSt := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBg i)
          (getB32 rec.traces.vBg i) hTdF hTdHi (hJ i hi).1 ((hJ i hi).2.trans (by norm_num))
          (hEBg i hi).1 ((hEBg i hi).2.1.trans (by norm_num)) (hEBg i hi).2.2.1
          (hEBg i hi).2.2.2.1 (hEBg i hi).2.2.2.2
        rw [hCfgDef] at hSt
        exact ⟨hSt.2.1, hSt.2.2.2.2.2.1⟩
      have hBvRsB : ∀ i, i < 16 → (getB32 bvRes.2.1 i).Finite ∧
          |numerical32 (getB32 bvRes.2.1 i)| ≤ 501 / 10000 := fun i hi => by
        rw [(hBvStep.2.2.2.2 i hi).2]
        have hSt := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBv i)
          (getB32 rec.traces.vBv i) hTdF hTdHi (hJ i hi).1 ((hJ i hi).2.trans (by norm_num))
          (hEBv i hi).1 ((hEBv i hi).2.1.trans (by norm_num)) (hEBv i hi).2.2.1
          (hEBv i hi).2.2.2.1 (hEBv i hi).2.2.2.2
        rw [hCfgDef] at hSt
        exact ⟨hSt.2.1, hSt.2.2.2.2.2.1⟩
      have hWvRsB : ∀ idx, idx < 256 → (getB32 wvRes.2.1 idx).Finite ∧
          |numerical32 (getB32 wvRes.2.1 idx)| ≤ 501 / 10000 := fun idx hidx => by
        have hU : idx / 16 < 16 := by omega
        have hK : idx % 16 < 16 := by omega
        have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
        have hS := hWvStep.2.2.2.2 (idx / 16) (idx % 16) hU hK
        rw [hEq] at hS; rw [hS.2]
        have hA := hEWv (idx / 16) (idx % 16) hU hK; dsimp only at hA; rw [hEq] at hA
        have hSt := slotStepUpdate_perc_props td (getB32 jPrev (idx / 16))
          (getB32 rec.traces.eWv idx) (getB32 rec.traces.vWv idx) hTdF hTdHi (hJ _ hU).1
          ((hJ _ hU).2.trans (by norm_num)) hA.1 (hA.2.1.trans (by norm_num))
          hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
        rw [hCfgDef] at hSt
        exact ⟨hSt.2.1, hSt.2.2.2.2.2.1⟩
      have hBgAp := applyParamSlice_bg_le_one sc rec.params.bg bgRes.2.1
        hScProps.1 hScProps.2.1 hScProps.2.2 hSizes.1 hBgB hBgRsB
      dsimp only at hBgAp; rw [hCfgDef] at hBgAp
      have hBvAp := applyParamSlice_valBias_detail perceivingProbeWireInterface sc
        hScProps.1 hScProps.2.1 hScProps.2.2 rec.params.bv bvRes.2.1 hSizes.2.1
        (fun i hi => ⟨(hBvB i hi).1, (hBvB i hi).2.trans (by norm_num)⟩) hBvRsB
      dsimp only at hBvAp; rw [hCfgDef] at hBvAp
      have hBvStepSz := applyParamSlice_step_bound perceivingProbeWireInterface .valBias sc 16
        rec.params.bv bvRes.2.1 (501 / 10000) 3 hScProps.1 hScProps.2.1 hScProps.2.2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBvRsB
        (fun i hi => ⟨(hBvB i hi).1, (hBvB i hi).2.trans (by norm_num)⟩) (by rw [hSizes.2.1])
      rw [hCfgDef] at hBvStepSz
      have hWgInfo0 := recLearnMat_zero perceivingProbeWireInterface
        td jPrev rec.traces.eWg rec.traces.vWg hEWgZ hVWgZ hSizes.2.2.2.2.2.2.1 bvRes.2.2
      dsimp only at hWgInfo0; rw [hCfgDef, hWgDef] at hWgInfo0
      have hWgInfo : wgRes.1.size = 256 ∧
          (∀ idx, IsZero32 (getB32 wgRes.1 idx)) ∧
          (∀ idx, idx < 256 → IsZero32 (getB32 wgRes.2.1 idx)) :=
        ⟨hWgInfo0.1, hWgInfo0.2.1, fun idx _ => hWgInfo0.2.2 idx⟩
      obtain ⟨wg1, hWg1Def⟩ : ∃ x, (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
          .weight sc 256 rec.params.wg wgRes.2.1).val = x := ⟨_, rfl⟩
      have hWgAp := applyParamSlice_weight_le_one sc rec.params.wg wgRes.2.1
        hScProps.1 hScProps.2.1 hScProps.2.2 hSizes.2.2.1
        (fun idx _ => ⟨by rw [hWgZ idx]; exact b32_zero_fin,
          by rw [hWgZ idx, b32_zero_num, abs_zero]; norm_num⟩)
        (fun idx hidx => ⟨(hWgInfo.2.2 idx hidx).1,
          by rw [(hWgInfo.2.2 idx hidx).2, abs_zero]; norm_num⟩)
      dsimp only at hWgAp; rw [hCfgDef, hWg1Def] at hWgAp
      have hWg1Z : ∀ idx, getB32 wg1 idx = .zero := fun idx => by
        by_cases h : idx < 256
        · exact (hWgAp.2 idx h).2.2.2.2.1 (hWgZ idx) (hWgInfo.2.2 idx h)
        · unfold getB32; rw [dite_eq_right (by rw [hWgAp.1]; omega)]
      have hWgProj : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
          cfg.gateL2Max wg1).val = wg1 :=
        l2ProjectMatrix_zero cfg.gateL2Max (Or.inl (by rw [← hCfgDef]; rfl)) wg1
          (fun idx => by rw [hWg1Z idx]; exact isZero32_zero)
      obtain ⟨wv1, hWv1Def⟩ : ∃ x, (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
          .weight sc 256 rec.params.wv wvRes.2.1).val = x := ⟨_, rfl⟩
      have hWvAp := applyParamSlice_weight_le_one sc rec.params.wv wvRes.2.1
        hScProps.1 hScProps.2.1 hScProps.2.2 hSizes.2.2.2.1
        (fun idx hidx => by
          have hU : idx / 16 < 16 := by omega
          have hK : idx % 16 < 16 := by omega
          have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
          have h := hWvB (idx / 16) (idx % 16) hU hK; rw [hEq] at h; exact ⟨h.1, h.2.1⟩)
        hWvRsB
      dsimp only at hWvAp; rw [hCfgDef, hWv1Def] at hWvAp
      have hWvProj : (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16
          cfg.valL2Max wv1).val = wv1 :=
        l2ProjectMatrix_perc_id wv1 cfg.valL2Max (by rw [← hCfgDef]; decide)
          (by rw [← hCfgDef]; change 5 ≤ numerical32 Acorn.Cslu.defaultValL2Max
              rw [defaultValL2Max_val]; norm_num)
          (fun u k hu hk => by
            have hA := hWvAp.2 (u * 16 + k) (by omega)
            have hOld := hWvB u k hu hk
            have hR := hWvRsB (u * 16 + k) (by omega)
            have h1 := abs_le.mp hA.2.1; have h2 := abs_le.mp hOld.2.1
            refine ⟨hA.1, by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2,
              hR.2], fun hK0 => ?_⟩
            have hRS := (hWvStep.2.2.2.2 u k hu hk).2
            have hE := hEWv u k hu hk; dsimp only at hE
            have hSt := slotStepUpdate_perc_props td (getB32 jPrev u)
              (getB32 rec.traces.eWv (u * 16 + k)) (getB32 rec.traces.vWv (u * 16 + k))
              hTdF hTdHi (hJ u hu).1 ((hJ u hu).2.trans (by norm_num)) hE.1
              (hE.2.1.trans (by norm_num)) hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
            rw [hCfgDef] at hSt
            have hRZ : IsZero32 (getB32 wvRes.2.1 (u * 16 + k)) := by
              rw [hRS]; exact (hSt.2.2.2.2.2.2.2.1 (Or.inr (hE.2.2.2.2.2 hK0))).2.1
            rw [hA.2.2.2.2.1 (hOld.2.2 hK0) hRZ]; exact isZero32_zero)
      rw [recLearnCore_small_eq_of cfg rec jPrev td hMU hSF bgRes bvRes wgRes wvRes sc
        hBgDef hBvDef hWgDef hWvDef hScDef wg1 wv1 hWg1Def hWv1Def hWgProj hWvProj]
      refine ⟨hBgAp.1, by rw [hBvStepSz.1, hSizes.2.1],
        hWgAp.1, hWvAp.1, hBgStep.1, hBvStep.1, hWgInfo.1, hWvStep.1,
        rfl, rfl, rfl, rfl, rfl, rfl, hWg1Z, hWgInfo.2.1,
        fun i hi => ?_, fun u k hu hk => ?_⟩
      · have hBgI := hBgStep.2.2.2.2 i hi; have hBvI := hBvStep.2.2.2.2 i hi
        have hBgA := hBgAp.2 i hi; have hBvA := hBvAp i hi; have hBvS := hBvStepSz.2.1 i hi
        have hStBg := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBg i)
          (getB32 rec.traces.vBg i) hTdF hTdHi (hJ i hi).1 ((hJ i hi).2.trans (by norm_num))
          (hEBg i hi).1 ((hEBg i hi).2.1.trans (by norm_num)) (hEBg i hi).2.2.1
          (hEBg i hi).2.2.2.1 (hEBg i hi).2.2.2.2
        rw [hCfgDef] at hStBg
        have hStBv := slotStepUpdate_perc_props td (getB32 jPrev i) (getB32 rec.traces.eBv i)
          (getB32 rec.traces.vBv i) hTdF hTdHi (hJ i hi).1 ((hJ i hi).2.trans (by norm_num))
          (hEBv i hi).1 ((hEBv i hi).2.1.trans (by norm_num)) (hEBv i hi).2.2.1
          (hEBv i hi).2.2.2.1 (hEBv i hi).2.2.2.2
        rw [hCfgDef] at hStBv
        rw [hBgI.1, hBvI.1]
        refine ⟨hBgA.1, by rw [← hBgI.2]; exact hBgA.2.1,
          fun hZ => hBgA.2.2 (by rw [hBgI.2]; exact (hStBg.2.2.2.2.2.2.2.1 (Or.inl hZ)).2.1),
          hStBg.1, hStBg.2.2.2.1, hStBg.2.2.2.2.1,
          hBvA.1, by rw [← hBvI.2]; exact hBvA.2.2.2.2.1,
          fun hZ => hBvS.2.2.1 (by rw [hBvI.2]; exact (hStBv.2.2.2.2.2.2.2.1 (Or.inl hZ)).2.1),
          hStBv.1, hStBv.2.2.2.1, hStBv.2.2.2.2.1, hStBv.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · have hWvI := hWvStep.2.2.2.2 u k hu hk
        have hWvA := hWvAp.2 (u * 16 + k) (by omega)
        have hE := hEWv u k hu hk; dsimp only at hE
        have hStWv := slotStepUpdate_perc_props td (getB32 jPrev u)
          (getB32 rec.traces.eWv (u * 16 + k)) (getB32 rec.traces.vWv (u * 16 + k))
          hTdF hTdHi (hJ u hu).1 ((hJ u hu).2.trans (by norm_num)) hE.1
          (hE.2.1.trans (by norm_num)) hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
        rw [hCfgDef] at hStWv
        rw [hWvI.1]
        refine ⟨hWvA.1, by rw [← hWvI.2]; exact hWvA.2.1,
          fun hZ => hWvA.2.2.1 (by rw [hWvI.2]; exact (hStWv.2.2.2.2.2.2.2.1 (Or.inl hZ)).2.1),
          fun hP => hWvA.2.2.2.2.2.1 (by rw [hWvI.2]; exact hP),
          fun hN => hWvA.2.2.2.2.2.2 (by rw [hWvI.2]; exact hN),
          fun hK0 => hWvA.2.2.2.2.1 ((hWvB u k hu hk).2.2 hK0)
            (by rw [hWvI.2]; exact (hStWv.2.2.2.2.2.2.2.1 (Or.inr (hE.2.2.2.2.2 hK0))).2.1),
          hStWv.1, hStWv.2.2.2.1, hStWv.2.2.2.2.1, hStWv.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · rw [ite_eq_right hHasJ, CostedWith.op_val]; exact hNoOp

theorem updateReadout_perc_head_fields
    (hd : Acorn.R2A2Cap.ReadoutParams) (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord 2) (sigmaR rew qAct : Binary32)
    (hWBSz : hd.wBias.size = 2) (hBBSz : hd.betaBias.size = 2)
    (hHBSz : hd.hBias.size = 2) (hVBSz : hd.vBias.size = 2) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg
    let rewAdm := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew
    let rn := applyRewNorm rOps cfg.baseCfg sigmaR rewAdm
    let tdRaw := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (rn.2.add ((cfg.baseCfg.gamma.mul qAct).sub pr.base.qVal))
    let td := tdRaw.project Acorn.Cslu.defaultTdClip
    let pa := pr.base.action.val
    let hd' := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps cfg hd mh pr td).val.1
    let sc := r2a2BiasScalarStep sigmaR (getB32 hd.wBias pa) (getB32 hd.betaBias pa)
      (getB32 hd.hBias pa) (getB32 hd.vBias pa) rew qAct pr.base.qVal
    let linU := (updateBlockBetasCosted defaultR2A2CapOps
      (Config.forWire perceivingProbeWireInterface) .linear 64 (pa * 64) td
      pr.base.obs hd.betaLin hd.hLin hd.vLin).val
    let nlU := (updateBlockBetasCosted defaultR2A2CapOps
      (Config.forWire perceivingProbeWireInterface) .nonlinear 64 (pa * 64) td
      pr.base.feats hd.betaNl hd.hNl hd.vNl).val
    rn.1 = sc.1 ∧
    hd'.wBias.size = 2 ∧ hd'.betaBias.size = 2 ∧ hd'.hBias.size = 2 ∧ hd'.vBias.size = 2 ∧
    getB32 hd'.wBias pa = sc.2.1 ∧ getB32 hd'.betaBias pa = sc.2.2.1 ∧
    getB32 hd'.hBias pa = sc.2.2.2.1 ∧ getB32 hd'.vBias pa = sc.2.2.2.2 ∧
    (∀ a : Fin 2, a ≠ pr.base.action →
      getB32 hd'.wBias a.val = getB32 hd.wBias a.val ∧
      getB32 hd'.betaBias a.val = getB32 hd.betaBias a.val ∧
      getB32 hd'.hBias a.val = getB32 hd.hBias a.val ∧
      getB32 hd'.vBias a.val = getB32 hd.vBias a.val) ∧
    hd'.wLin = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td linU.2.2.1 64 (pa * 64) pr.base.obs hd.wLin linU.1 hd.hLin).val.1 ∧
    hd'.hLin = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td linU.2.2.1 64 (pa * 64) pr.base.obs hd.wLin linU.1 hd.hLin).val.2 ∧
    hd'.betaLin = linU.2.1 ∧ hd'.vLin = linU.2.2.2 ∧
    hd'.wNl = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td nlU.2.2.1 64 (pa * 64) pr.base.feats hd.wNl nlU.1 hd.hNl).val.1 ∧
    hd'.hNl = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td nlU.2.2.1 64 (pa * 64) pr.base.feats hd.wNl nlU.1 hd.hNl).val.2 ∧
    hd'.betaNl = nlU.2.1 ∧ hd'.vNl = nlU.2.2.2 := by
  dsimp only
  set cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg
  set rewAdm := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew
  set rn := applyRewNorm rOps cfg.baseCfg sigmaR rewAdm
  set tdRaw := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    (rn.2.add ((cfg.baseCfg.gamma.mul qAct).sub pr.base.qVal))
  set td := tdRaw.project Acorn.Cslu.defaultTdClip
  unfold Acorn.Cslu.updateReadoutCsluCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hPaLt : pr.base.action.val < 2 := pr.base.action.isLt
  have hLinUEq : (updateBlockBetasCosted rOps cfg.baseCfg .linear cfg.baseCfg.obsDim
      (pr.base.action.val * cfg.baseCfg.obsDim) td pr.base.obs hd.betaLin hd.hLin hd.vLin).val =
      (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
        .linear 64 (pr.base.action.val * 64) td pr.base.obs hd.betaLin hd.hLin hd.vLin).val := by
    rw [updateBlockBetasCosted_r2a2OpsFor_eq]; rfl
  have hNlUEq : (updateBlockBetasCosted rOps cfg.baseCfg .nonlinear cfg.baseCfg.bankSize
      (pr.base.action.val * cfg.baseCfg.bankSize) td pr.base.feats hd.betaNl hd.hNl hd.vNl).val =
      (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
        .nonlinear 64 (pr.base.action.val * 64) td pr.base.feats hd.betaNl hd.hNl hd.vNl).val := by
    rw [updateBlockBetasCosted_r2a2OpsFor_eq]; rfl
  have hBiasAux : ∀ (bcfg : Config),
      bcfg.gamma = defaultGamma → bcfg.lambdaV = defaultLambdaV →
      bcfg.oneMinusLambdaV = defaultOneMinusLambdaV → bcfg.normMin = defaultNormMin →
      bcfg.metaStep = defaultMetaStep → bcfg.itoKappa = defaultItoKappa →
      bcfg.betaMin = defaultBetaMin → bcfg.betaMaxBias = r2a2BetaBiasMaxConst →
      bcfg.etaBias = defaultEtaBias → bcfg.weightBound = defaultWeightBound →
      let pa := pr.base.action.val
      let rn' := applyRewNorm defaultR2A2CapOps bcfg sigmaR (admit32 rew)
      let td' := (admit32 (rn'.2.add ((bcfg.gamma.mul qAct).sub pr.base.qVal))).project
        Acorn.Cslu.defaultTdClip
      let db := computeDb defaultR2A2CapOps bcfg td' Binary32.one (getB32 hd.hBias pa)
        (getB32 hd.vBias pa)
      let bBias0 := updateBeta32 bcfg .bias (getB32 hd.betaBias pa) db.2
      let aBias0 := stepSize32 bBias0
      let cap :=
        if bcfg.etaBias.less aBias0 then
          let sc := admit32 (bcfg.etaBias.div aBias0)
          (updateBeta32 bcfg .bias bBias0 (admit32 (Portable.ln sc)), admit32 (aBias0.mul sc))
        else (bBias0, aBias0)
      let stepBias := cap.2.mul td'
      let wBiasNew := ((getB32 hd.wBias pa).add stepBias).saturate
        bcfg.weightBound.negate bcfg.weightBound
      let hBiasNew := (((getB32 hd.hBias pa).mul
        (clampNonneg32 (Binary32.one.sub cap.2))).add stepBias).saturate
        bcfg.weightBound.negate bcfg.weightBound
      (rn'.1, wBiasNew, cap.1, hBiasNew, db.1) =
        r2a2BiasScalarStep sigmaR (getB32 hd.wBias pa) (getB32 hd.betaBias pa)
          (getB32 hd.hBias pa) (getB32 hd.vBias pa) rew qAct pr.base.qVal := by
    intro bcfg hG hLV h1LV hNM hMS hIK hBMin hBMax hEB hWB
    unfold r2a2BiasScalarStep applyRewNorm computeDb updateBeta32 Config.betaMaxOf
    dsimp only
    rw [hG, hLV, h1LV, hNM, hMS, hIK, hBMin, hBMax, hEB, hWB]
    rfl
  have hRnEq : ∀ (c : Acorn.Cslu.Config) (bcfg : Config) (sr rw : Binary32),
      applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c) bcfg sr rw =
      applyRewNorm defaultR2A2CapOps bcfg sr rw := fun _ _ _ _ => rfl
  have hBFields : cfg.baseCfg.gamma = defaultGamma ∧ cfg.baseCfg.lambdaV = defaultLambdaV ∧
      cfg.baseCfg.oneMinusLambdaV = defaultOneMinusLambdaV ∧ cfg.baseCfg.normMin = defaultNormMin ∧
      cfg.baseCfg.metaStep = defaultMetaStep ∧ cfg.baseCfg.itoKappa = defaultItoKappa ∧
      cfg.baseCfg.betaMin = defaultBetaMin ∧ cfg.baseCfg.betaMaxBias = r2a2BetaBiasMaxConst ∧
      cfg.baseCfg.etaBias = defaultEtaBias ∧ cfg.baseCfg.weightBound = defaultWeightBound := by
    have hB : cfg.baseCfg = Config.forWire perceivingProbeWireInterface := cslu_perc_cfg_base
    rw [hB]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      cfgForWire_betaMaxBias perceivingProbeWireInterface, rfl, rfl⟩
  have hBiasMatch := hBiasAux cfg.baseCfg hBFields.1 hBFields.2.1 hBFields.2.2.1
    hBFields.2.2.2.1 hBFields.2.2.2.2.1 hBFields.2.2.2.2.2.1 hBFields.2.2.2.2.2.2.1
    hBFields.2.2.2.2.2.2.2.1 hBFields.2.2.2.2.2.2.2.2.1 hBFields.2.2.2.2.2.2.2.2.2
  dsimp only at hBiasMatch
  have hRnSame : rn = applyRewNorm defaultR2A2CapOps cfg.baseCfg sigmaR (admit32 rew) :=
    hRnEq cfg cfg.baseCfg sigmaR (admit32 rew)
  have hTdSame : td = (admit32 (rn.2.add ((cfg.baseCfg.gamma.mul qAct).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip := rfl
  have hDbSame := r2a2OpsFor_computeDb cfg cfg.baseCfg td Binary32.one
    (getB32 hd.hBias pr.base.action.val) (getB32 hd.vBias pr.base.action.val)
  have hBM1 : rn.1 = (r2a2BiasScalarStep sigmaR (getB32 hd.wBias pr.base.action.val)
      (getB32 hd.betaBias pr.base.action.val) (getB32 hd.hBias pr.base.action.val)
      (getB32 hd.vBias pr.base.action.val) rew qAct pr.base.qVal).1 := by
    rw [hRnSame]; exact congrArg (fun p => p.1) hBiasMatch
  have hLinW : (updateWeightSliceCosted rOps cfg.baseCfg.weightBound.negate cfg.baseCfg.weightBound
      td (updateBlockBetasCosted rOps cfg.baseCfg .linear cfg.baseCfg.obsDim
        (pr.base.action.val * cfg.baseCfg.obsDim) td pr.base.obs hd.betaLin hd.hLin
        hd.vLin).val.2.2.1
      cfg.baseCfg.obsDim (pr.base.action.val * cfg.baseCfg.obsDim) pr.base.obs hd.wLin
      (updateBlockBetasCosted rOps cfg.baseCfg .linear cfg.baseCfg.obsDim
        (pr.base.action.val * cfg.baseCfg.obsDim) td pr.base.obs hd.betaLin hd.hLin hd.vLin).val.1
      hd.hLin).val =
      (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate defaultWeightBound
        td (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
          .linear 64 (pr.base.action.val * 64) td pr.base.obs hd.betaLin hd.hLin hd.vLin).val.2.2.1
        64 (pr.base.action.val * 64) pr.base.obs hd.wLin
        (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
          .linear 64 (pr.base.action.val * 64) td pr.base.obs hd.betaLin hd.hLin hd.vLin).val.1
        hd.hLin).val := by
    rw [updateWeightSliceCosted_r2a2OpsFor_eq, hLinUEq]; rfl
  have hNlW : (updateWeightSliceCosted rOps cfg.baseCfg.weightBound.negate cfg.baseCfg.weightBound
      td (updateBlockBetasCosted rOps cfg.baseCfg .nonlinear cfg.baseCfg.bankSize
        (pr.base.action.val * cfg.baseCfg.bankSize) td pr.base.feats hd.betaNl hd.hNl
        hd.vNl).val.2.2.1
      cfg.baseCfg.bankSize (pr.base.action.val * cfg.baseCfg.bankSize) pr.base.feats hd.wNl
      (updateBlockBetasCosted rOps cfg.baseCfg .nonlinear cfg.baseCfg.bankSize
        (pr.base.action.val * cfg.baseCfg.bankSize) td pr.base.feats hd.betaNl hd.hNl hd.vNl).val.1
      hd.hNl).val =
      (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate defaultWeightBound
        td (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
          .nonlinear 64 (pr.base.action.val * 64) td pr.base.feats hd.betaNl hd.hNl
          hd.vNl).val.2.2.1
        64 (pr.base.action.val * 64) pr.base.feats hd.wNl
        (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
          .nonlinear 64 (pr.base.action.val * 64) td pr.base.feats hd.betaNl hd.hNl hd.vNl).val.1
        hd.hNl).val := by
    rw [updateWeightSliceCosted_r2a2OpsFor_eq, hNlUEq]; rfl
  refine ⟨hBM1,
    by rw [setB32_size_eq, hWBSz], by rw [setB32_size_eq, hBBSz],
    by rw [setB32_size_eq, hHBSz], by rw [setB32_size_eq, hVBSz],
    by rw [getB32_setB32_eq _ _ _ (by omega), hDbSame, hTdSame, hRnSame]
       exact congrArg (fun p => p.2.1) hBiasMatch,
    by rw [getB32_setB32_eq _ _ _ (by omega), hDbSame, hTdSame, hRnSame]
       exact congrArg (fun p => p.2.2.1) hBiasMatch,
    by rw [getB32_setB32_eq _ _ _ (by omega), hDbSame, hTdSame, hRnSame]
       exact congrArg (fun p => p.2.2.2.1) hBiasMatch,
    by rw [getB32_setB32_eq _ _ _ (by omega), hDbSame, hTdSame, hRnSame]
       exact congrArg (fun p => p.2.2.2.2) hBiasMatch,
    fun a hNe => by
      have hNeV : a.val ≠ pr.base.action.val := fun h => hNe (Fin.ext h)
      exact ⟨getB32_setB32_ne _ _ _ _ hNeV, getB32_setB32_ne _ _ _ _ hNeV,
        getB32_setB32_ne _ _ _ _ hNeV, getB32_setB32_ne _ _ _ _ hNeV⟩,
    congrArg Prod.fst hLinW, congrArg Prod.snd hLinW,
    congrArg (fun p => p.2.1) hLinUEq, congrArg (fun p => p.2.2.2) hLinUEq,
    congrArg Prod.fst hNlW, congrArg Prod.snd hNlW,
    congrArg (fun p => p.2.1) hNlUEq, congrArg (fun p => p.2.2.2) hNlUEq⟩

theorem bankUnitSteps_pool1_t12_cancel (rPos : Bool) (td2 w0 w1 : Binary32)
    (hTd2F : td2.Finite) (hTd2Lo : 99 / 100 ≤ rSign rPos * numerical32 td2)
    (hTd2Hi : rSign rPos * numerical32 td2 ≤ 1001 / 1000)
    (hW0F : w0.Finite) (hW0B : |numerical32 w0| ≤ 1 / 10)
    (hW1F : w1.Finite) (hW1B : |numerical32 w1| ≤ 1 / 10)
    (hW01 : |numerical32 w0 + numerical32 w1| ≤ 1 / 100000) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let td1 : Binary32 := if rPos then Binary32.one else perceivingNegOne32
    let st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td1 w0 cPos32 .zero
      spLrConst .zero true
    let st2Cue := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td2 w1 cNeg32
      .zero spLrConst st1.2.2 true
    let st2Mask := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td2 w1 cPos32
      .zero spLrConst st1.2.2 true;
    -(1 / 1000000) ≤ rSign rPos * numerical32 w0 * numerical32 st1.2.1 ∧
    -(1 / 100000) ≤
      rSign rPos * numerical32 w0 * (numerical32 st1.2.1 + numerical32 st2Cue.2.1) ∧
    |numerical32 st1.2.1 + numerical32 st2Mask.2.1| ≤ 18 / 10000 := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let td1 : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  have hTd1F : td1.Finite := by cases rPos <;> decide
  have hTd1V : numerical32 td1 = rSign rPos := by
    have hNeg1 : numerical32 perceivingNegOne32 = -1 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
    cases rPos
    · simp only [td1, rSign, Bool.false_eq_true, ↓reduceIte, hNeg1]
    · simp only [td1, rSign, ↓reduceIte, b32_one_num]
  have hTd1B : |numerical32 td1| ≤ 1 := by rw [hTd1V]; cases rPos <;> norm_num [rSign]
  have hTd2B : |numerical32 td2| ≤ 101 / 100 := by
    cases rPos
    · simp only [rSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hTd2Lo hTd2Hi
      rw [abs_le]; constructor <;> linarith only [hTd2Lo, hTd2Hi]
    · simp only [rSign, ↓reduceIte, one_mul] at hTd2Lo hTd2Hi
      rw [abs_le]; constructor <;> linarith only [hTd2Lo, hTd2Hi]
  have hW1Close : |numerical32 w1 - -numerical32 w0| ≤ 1 / 100000 := by
    have hEq : numerical32 w1 - -numerical32 w0 = numerical32 w0 + numerical32 w1 := by ring
    rwa [hEq]
  have hB1 := bankUnitSteps_pool1_active_qZero td1 w0 cPos32 .zero hTd1F
    (hTd1B.trans (by norm_num)) hW0F hW0B
    (Or.inl rfl) b32_zero_fin (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
  dsimp only at hB1
  set gQ1 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td1.mul w0)).mul (Portable.tanh cPos32))
  set st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td1 w0 cPos32 .zero
    spLrConst .zero true
  have hLvB : cfg.lv.Finite ∧ 0 ≤ numerical32 cfg.lv ∧ numerical32 cfg.lv ≤ 1 / 4 := by
    have hV : numerical32 defaultLambdaV = 10737418 / 1073741824 := by
      change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) = 10737418 / 1073741824; norm_num
    change defaultLambdaV.Finite ∧ 0 ≤ numerical32 defaultLambdaV ∧
      numerical32 defaultLambdaV ≤ 1 / 4
    refine ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩
  have hEpsC : cfg.epsSlot.Finite ∧ 1 / 100000 ≤ numerical32 cfg.epsSlot ∧
      numerical32 cfg.epsSlot ≤ 1 := by
    change Acorn.Cslu.defaultEpsSlot.Finite ∧ 1 / 100000 ≤ numerical32 Acorn.Cslu.defaultEpsSlot ∧
      numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1
    refine ⟨by decide, by rw [defaultEpsSlot_val]; norm_num, by rw [defaultEpsSlot_val]; norm_num⟩
  have hV1Val : st1.2.2.Finite ∧ numerical32 st1.2.2 = |numerical32 gQ1| := by
    rw [hB1.2.2.2.1]
    have hAg := abs32_finite_and_val gQ1 hB1.2.2.2.2.1
    have hPr := slotScaleUpdate32_props cfg .zero (abs32 gQ1)
    have hU := slotScaleUpdate32_universal cfg .zero (abs32 gQ1) hLvB.1 hLvB.2.1 hLvB.2.2
      hEpsC.1 hEpsC.2.1 hEpsC.2.2 b32_zero_fin (by rw [b32_zero_num])
      (by rw [b32_zero_num]; norm_num) hAg.1 (by rw [hAg.2]; exact abs_nonneg _)
      (by rw [hAg.2]; exact hB1.2.2.2.2.2.1.trans (by norm_num))
    dsimp only at hU
    have hAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg .zero (abs32 gQ1))
    refine ⟨hAd.1, ?_⟩
    rw [hAd.2.2.2 hPr.1 hPr.2.1]
    rw [hAg.2, b32_zero_num, max_eq_right (abs_nonneg _)] at hU
    exact le_antisymm hU.2.1 hU.1
  have hB2C := bankUnitSteps_pool1_active_qZero td2 w1 cNeg32 st1.2.2 hTd2F hTd2B
    hW1F hW1B (Or.inr rfl) hV1Val.1 (by rw [hV1Val.2]; exact abs_nonneg _)
    (by rw [hV1Val.2]; exact hB1.2.2.2.2.2.1.trans (by norm_num))
  have hB2M := bankUnitSteps_pool1_active_qZero td2 w1 cPos32 st1.2.2 hTd2F hTd2B
    hW1F hW1B (Or.inl rfl) hV1Val.1 (by rw [hV1Val.2]; exact abs_nonneg _)
    (by rw [hV1Val.2]; exact hB1.2.2.2.2.2.1.trans (by norm_num))
  dsimp only at hB2C hB2M
  set gQ2C := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td2.mul w1)).mul
      (Portable.tanh cNeg32))
  set gQ2M := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td2.mul w1)).mul
      (Portable.tanh cPos32))
  set st2Cue := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td2 w1 cNeg32
    .zero spLrConst st1.2.2 true
  set st2Mask := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td2 w1 cPos32
    .zero spLrConst st1.2.2 true
  have hTC := percTanhC_bounds
  have hTCNeg : numerical32 (Portable.tanh cNeg32) = -percTanhC := by
    have hOdd := tanh_odd cPos32 cPos32_fin
    have hCN : cPos32.negate = cNeg32 := by decide
    rw [hCN] at hOdd; exact hOdd
  have hSignAux : ∀ (gQ st : Binary32) (c : ℚ),
      9 / 10 ≤ c → |numerical32 st| ≤ 95 / 10000 →
      |numerical32 gQ - c * (rSign rPos * numerical32 w0) * percTanhC| ≤ 1 / 100000 →
      (0 ≤ numerical32 gQ → 0 ≤ numerical32 st) →
      (numerical32 gQ ≤ 0 → numerical32 st ≤ 0) →
      -(1 / 1000000) ≤ rSign rPos * numerical32 w0 * numerical32 st := by
    intro gQ st c hc hStB hGE hPos hNeg
    set rw0 := rSign rPos * numerical32 w0
    have hE := abs_le.mp hGE
    have hCP : 57 / 100 ≤ c * percTanhC := by nlinarith only [hc, hTC.2.1]
    by_cases hP : 0 ≤ rw0
    · by_cases hGP : 0 ≤ numerical32 gQ
      · have hS0 := hPos hGP; nlinarith only [hP, hS0]
      · have hSmall : rw0 ≤ 2 / 100000 := by nlinarith only [hE.1, hGP, hCP, hP]
        have hSB := abs_le.mp hStB; nlinarith only [hP, hSmall, hSB.1, hSB.2]
    · have hNeg0 : rw0 ≤ 0 := le_of_not_ge hP
      by_cases hGN : numerical32 gQ ≤ 0
      · have hS0 := hNeg hGN; nlinarith only [hNeg0, hS0]
      · have hSmall : -rw0 ≤ 2 / 100000 := by nlinarith only [hE.2, hGN, hCP, hNeg0]
        have hSB := abs_le.mp hStB; nlinarith only [hNeg0, hSmall, hSB.1, hSB.2]
  have hS1 : -(1 / 1000000) ≤ rSign rPos * numerical32 w0 * numerical32 st1.2.1 := by
    refine hSignAux gQ1 st1.2.1 1 (by norm_num) hB1.2.2.1 ?_ hB1.2.2.2.2.2.2.2.1
      hB1.2.2.2.2.2.2.2.2.1
    have h1 := hB1.2.2.2.2.2.2.1; rw [hTd1V] at h1
    change |numerical32 gQ1 - 1 * (rSign rPos * numerical32 w0) * percTanhC| ≤ 1 / 100000
    rw [one_mul]; exact h1.trans (by norm_num)
  have hS2C : -(1 / 1000000) ≤ rSign rPos * numerical32 w0 * numerical32 st2Cue.2.1 := by
    refine hSignAux gQ2C st2Cue.2.1 (rSign rPos * numerical32 td2) (by linarith only [hTd2Lo])
      hB2C.2.2.1 ?_ hB2C.2.2.2.2.2.2.2.1 hB2C.2.2.2.2.2.2.2.2.1
    have h1 := hB2C.2.2.2.2.2.2.1; rw [hTCNeg] at h1
    have hSq : rSign rPos * rSign rPos = 1 := by cases rPos <;> norm_num [rSign]
    have hEq : numerical32 td2 * -numerical32 w0 * -percTanhC =
        rSign rPos * numerical32 td2 * (rSign rPos * numerical32 w0) * percTanhC := by
      have : rSign rPos * numerical32 td2 * (rSign rPos * numerical32 w0) * percTanhC =
          (rSign rPos * rSign rPos) * (numerical32 td2 * numerical32 w0 * percTanhC) := by ring
      rw [this, hSq]; ring
    rw [← hEq]
    have hSp : numerical32 gQ2C - numerical32 td2 * -numerical32 w0 * -percTanhC =
        (numerical32 gQ2C - numerical32 td2 * numerical32 w1 * -percTanhC) +
        (numerical32 td2 * (numerical32 w1 - -numerical32 w0) * -percTanhC) := by ring
    rw [hSp]
    have hT := abs_add_le
      (numerical32 gQ2C - numerical32 td2 * numerical32 w1 * -percTanhC)
      (numerical32 td2 * (numerical32 w1 - -numerical32 w0) * -percTanhC)
    have hAbsTerm : |numerical32 td2 * (numerical32 w1 - -numerical32 w0) * -percTanhC| =
        |numerical32 td2| * |numerical32 w1 - -numerical32 w0| * percTanhC := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ percTanhC by linarith only [hTC.2.1])]
    rw [hAbsTerm] at hT
    have hTW : |numerical32 td2| * |numerical32 w1 - -numerical32 w0| ≤ 101 / 10000000 :=
      (mul_le_mul hTd2B hW1Close (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hP : |numerical32 td2| * |numerical32 w1 - -numerical32 w0| * percTanhC ≤
        (101 / 10000000) * (643 / 1000) :=
      mul_le_mul hTW hTC.2.2 (by linarith only [hTC.2.1]) (by norm_num)
    linarith only [hT, h1, hP]
  refine ⟨hS1, by linarith only [hS1, hS2C], ?_⟩
  have hR1 := hB1.2.2.2.2.2.2.2.2.2 (by rw [hV1Val.2])
  have hAg2M := abs32_finite_and_val gQ2M hB2M.2.2.2.2.1
  have hSc2Pr := slotScaleUpdate32_props cfg st1.2.2 (abs32 gQ2M)
  have hSc2U := slotScaleUpdate32_universal cfg st1.2.2 (abs32 gQ2M) hLvB.1 hLvB.2.1 hLvB.2.2
    hEpsC.1 hEpsC.2.1 hEpsC.2.2 hV1Val.1 (by rw [hV1Val.2]; exact abs_nonneg _)
    (by rw [hV1Val.2]; exact hB1.2.2.2.2.2.1.trans (by norm_num))
    hAg2M.1 (by rw [hAg2M.2]; exact abs_nonneg _)
    (by rw [hAg2M.2]; exact hB2M.2.2.2.2.2.1.trans (by norm_num))
  have hV2Val : st2Mask.2.2.Finite ∧
      |numerical32 gQ2M| ≤ numerical32 st2Mask.2.2 ∧
      (97 / 100) * |numerical32 gQ1| - 1 / 1000000 ≤ numerical32 st2Mask.2.2 ∧
      numerical32 st2Mask.2.2 ≤ max |numerical32 gQ1| |numerical32 gQ2M| := by
    have hAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg st1.2.2 (abs32 gQ2M))
    have hEqV : numerical32 st2Mask.2.2 =
        numerical32 (Acorn.Cslu.slotScaleUpdate32 cfg st1.2.2 (abs32 gQ2M)) := by
      rw [hB2M.2.2.2.1]; exact hAd.2.2.2 hSc2Pr.1 hSc2Pr.2.1
    refine ⟨by rw [hB2M.2.2.2.1]; exact hAd.1, ?_, ?_, ?_⟩
    · rw [hEqV, ← hAg2M.2]; exact hSc2U.1
    · rw [hEqV]
      by_cases hBig : 1 / 1000000 ≤ |numerical32 gQ1|
      · have hDec := slotScaleUpdate32_ge_decay perceivingProbeWireInterface st1.2.2 (abs32 gQ2M)
          hV1Val.1 (by rw [hV1Val.2]; exact hBig)
          (by rw [hV1Val.2]; exact hB1.2.2.2.2.2.1.trans (by norm_num))
          hAg2M.1 (by rw [hAg2M.2]; exact abs_nonneg _)
          (by rw [hAg2M.2]; exact hB2M.2.2.2.2.2.1.trans (by norm_num))
        rw [hV1Val.2] at hDec; linarith only [hDec]
      · linarith only [hBig, hSc2Pr.2.1]
    · rw [hEqV]; rw [hV1Val.2, hAg2M.2] at hSc2U; exact hSc2U.2.1
  have hR2 := hB2M.2.2.2.2.2.2.2.2.2 hV2Val.2.1
  set t2 : ℚ := rSign rPos * numerical32 td2
  have hQRel : |numerical32 gQ2M + t2 * numerical32 gQ1| ≤ 1 / 100000 := by
    have h1 := hB1.2.2.2.2.2.2.1; rw [hTd1V] at h1
    have h2 := hB2M.2.2.2.2.2.2.1
    have hSq : rSign rPos * rSign rPos = 1 := by cases rPos <;> norm_num [rSign]
    have hEq : numerical32 td2 * -numerical32 w0 * numerical32 (Portable.tanh cPos32) =
        -t2 * (rSign rPos * numerical32 w0 * numerical32 (Portable.tanh cPos32)) := by
      dsimp only [t2]
      have : -(rSign rPos * numerical32 td2) *
          (rSign rPos * numerical32 w0 * numerical32 (Portable.tanh cPos32)) =
          -(rSign rPos * rSign rPos) *
            (numerical32 td2 * numerical32 w0 * numerical32 (Portable.tanh cPos32)) := by ring
      rw [this, hSq]; ring
    have hSplit : numerical32 gQ2M + t2 * numerical32 gQ1 =
        (numerical32 gQ2M - numerical32 td2 * numerical32 w1 *
          numerical32 (Portable.tanh cPos32)) +
        (numerical32 td2 * (numerical32 w1 - -numerical32 w0) *
          numerical32 (Portable.tanh cPos32)) +
        t2 * (numerical32 gQ1 - rSign rPos * numerical32 w0 *
          numerical32 (Portable.tanh cPos32)) := by
      linarith only [hEq]
    rw [hSplit]
    have hT1 := abs_add_le
      ((numerical32 gQ2M - numerical32 td2 * numerical32 w1 *
          numerical32 (Portable.tanh cPos32)) +
        (numerical32 td2 * (numerical32 w1 - -numerical32 w0) *
          numerical32 (Portable.tanh cPos32)))
      (t2 * (numerical32 gQ1 - rSign rPos * numerical32 w0 *
        numerical32 (Portable.tanh cPos32)))
    have hT2 := abs_add_le
      (numerical32 gQ2M - numerical32 td2 * numerical32 w1 *
        numerical32 (Portable.tanh cPos32))
      (numerical32 td2 * (numerical32 w1 - -numerical32 w0) *
        numerical32 (Portable.tanh cPos32))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t2 by linarith only [hTd2Lo])] at hT1
    have hAbsT : |numerical32 td2 * (numerical32 w1 - -numerical32 w0) *
        numerical32 (Portable.tanh cPos32)| =
        |numerical32 td2| * |numerical32 w1 - -numerical32 w0| * percTanhC := by
      change |numerical32 td2 * (numerical32 w1 - -numerical32 w0) * percTanhC| = _
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ percTanhC by linarith only [hTC.2.1])]
    rw [hAbsT] at hT2
    have hTW : |numerical32 td2| * |numerical32 w1 - -numerical32 w0| ≤ 101 / 10000000 :=
      (mul_le_mul hTd2B hW1Close (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hP : |numerical32 td2| * |numerical32 w1 - -numerical32 w0| * percTanhC ≤
        (101 / 10000000) * (643 / 1000) :=
      mul_le_mul hTW hTC.2.2 (by linarith only [hTC.2.1]) (by norm_num)
    nlinarith only [hT1, hT2, h1, h2, hP, hTd2Lo, hTd2Hi]
  set eps : ℚ := numerical32 Acorn.Cslu.defaultEpsSlot
  have hEpsB : 99 / 1000000 ≤ eps ∧ eps ≤ 101 / 1000000 := by
    dsimp only [eps]; rw [defaultEpsSlot_val]; constructor <;> norm_num
  set a1 : ℚ := |numerical32 gQ1|
  set v2 : ℚ := numerical32 st2Mask.2.2
  have hD1 : 0 < a1 + eps := by linarith only [abs_nonneg (numerical32 gQ1), hEpsB.1]
  have hD2 : 0 < v2 + eps := by linarith only [hV2Val.2.1, abs_nonneg (numerical32 gQ2M), hEpsB.1]
  have hA2B : |numerical32 gQ2M| ≤ (1001 / 1000) * a1 + 1 / 100000 := by
    have h1 := abs_sub_abs_le_abs_sub (numerical32 gQ2M) (-t2 * numerical32 gQ1)
    have hEqS : numerical32 gQ2M - -t2 * numerical32 gQ1 =
        numerical32 gQ2M + t2 * numerical32 gQ1 := by ring
    rw [hEqS, abs_mul, abs_neg,
      abs_of_nonneg (show 0 ≤ t2 by linarith only [hTd2Lo])] at h1
    nlinarith only [h1, hQRel, hTd2Hi, abs_nonneg (numerical32 gQ1)]
  have hV2Diff : |v2 - t2 * a1| ≤ (32 / 1000) * a1 + 1 / 100000 := by
    have hHi : v2 ≤ (1001 / 1000) * a1 + 1 / 100000 := by
      have hMx : max a1 |numerical32 gQ2M| ≤ (1001 / 1000) * a1 + 1 / 100000 :=
        max_le (by linarith only [abs_nonneg (numerical32 gQ1)]) hA2B
      linarith only [hV2Val.2.2.2, hMx]
    rw [abs_le]; constructor <;>
      nlinarith only [hV2Val.2.2.1, hHi, hTd2Lo, hTd2Hi, abs_nonneg (numerical32 gQ1)]
  have hRatio : |numerical32 gQ1 / (a1 + eps) + numerical32 gQ2M / (v2 + eps)| ≤ 17 / 100 := by
    have hComb : numerical32 gQ1 / (a1 + eps) + numerical32 gQ2M / (v2 + eps) =
        (numerical32 gQ1 * (v2 - t2 * a1) + numerical32 gQ1 * eps * (1 - t2) +
          (numerical32 gQ2M + t2 * numerical32 gQ1) * (a1 + eps)) /
        ((a1 + eps) * (v2 + eps)) := by
      field_simp [hD1.ne', hD2.ne']; ring
    rw [hComb, abs_div, abs_of_pos (mul_pos hD1 hD2), div_le_iff₀ (mul_pos hD1 hD2)]
    have hTri1 := abs_add_le
      (numerical32 gQ1 * (v2 - t2 * a1) + numerical32 gQ1 * eps * (1 - t2))
      ((numerical32 gQ2M + t2 * numerical32 gQ1) * (a1 + eps))
    have hTri2 := abs_add_le
      (numerical32 gQ1 * (v2 - t2 * a1)) (numerical32 gQ1 * eps * (1 - t2))
    rw [abs_mul, abs_of_pos hD1] at hTri1
    have hAbsA : |numerical32 gQ1 * (v2 - t2 * a1)| = a1 * |v2 - t2 * a1| := abs_mul _ _
    have hAbsB : |numerical32 gQ1 * eps * (1 - t2)| = a1 * eps * |1 - t2| := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < eps by linarith only [hEpsB.1])]
    rw [hAbsA, hAbsB] at hTri2
    have hP1 : a1 * |v2 - t2 * a1| ≤ a1 * ((32 / 1000) * a1 + 1 / 100000) :=
      mul_le_mul_of_nonneg_left hV2Diff (abs_nonneg _)
    have hP2 : |numerical32 gQ2M + t2 * numerical32 gQ1| * (a1 + eps) ≤
        (1 / 100000) * (a1 + eps) :=
      mul_le_mul_of_nonneg_right hQRel hD1.le
    have hV2Lo : (97 / 100) * a1 + 98 / 1000000 ≤ v2 + eps := by
      linarith only [hV2Val.2.2.1, hEpsB.1]
    have hA1NN : 0 ≤ a1 := abs_nonneg _
    have hProdLo : (a1 + eps) * ((97 / 100) * a1 + 98 / 1000000) ≤ (a1 + eps) * (v2 + eps) :=
      mul_le_mul_of_nonneg_left hV2Lo hD1.le
    have h1mAbs : |1 - t2| ≤ 1 / 100 := by
      rw [abs_le]; constructor <;> linarith only [hTd2Lo, hTd2Hi]
    have h1m : a1 * eps * |1 - t2| ≤ (1 / 100) * (a1 * eps) := by
      have hAE0 : 0 ≤ a1 * eps := mul_nonneg hA1NN (by linarith only [hEpsB.1])
      nlinarith only [hAE0, h1mAbs]
    nlinarith only [hTri1, hTri2, hP1, hP2, hProdLo, h1m, hA1NN, hEpsB.1, hEpsB.2]
  have hSpLe : 0 ≤ numerical32 spLrConst ∧ numerical32 spLrConst ≤ 1 / 100 := by
    have h1 := spLrConst_num; rw [h1]; norm_num
  rw [hV1Val.2] at hR1
  have hE1 := abs_le.mp hR1; have hE2 := abs_le.mp hR2
  have hSumR : |numerical32 spLrConst *
      (numerical32 gQ1 / (a1 + eps) + numerical32 gQ2M / (v2 + eps))| ≤ 17 / 10000 := by
    rw [abs_mul, abs_of_nonneg hSpLe.1]
    nlinarith only [hSpLe.1, hSpLe.2, hRatio, abs_nonneg (numerical32 gQ1 / (a1 + eps) +
      numerical32 gQ2M / (v2 + eps))]
  have hSR := abs_le.mp hSumR
  rw [abs_le]; constructor <;> linarith only [hE1.1, hE1.2, hE2.1, hE2.2, hSR.1, hSR.2]


end AcornVerif.V2.CsluPerceivingSteps
