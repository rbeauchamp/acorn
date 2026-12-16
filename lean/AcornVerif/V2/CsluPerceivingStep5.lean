module

public import AcornVerif.V2.CsluPerceivingStep5Part1a
public import AcornVerif.V2.CsluPerceivingStep5Part1b
public import AcornVerif.V2.CsluPerceivingStep5Part1
public import AcornVerif.V2.CsluPerceivingStep5FwdPart1
public import AcornVerif.V2.CsluPerceivingStep5Fwd
public import AcornVerif.V2.CsluPerceivingSelectPart1a
public import AcornVerif.V2.CsluPerceivingSelect

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep5

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.PolyKernel AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingSteps
open AcornVerif.V2.CsluPerceivingStep4

theorem perc_step5_picks (seed : UInt64) (a0 : Fin 2) (rPos hasCue : Bool)
    (hNoExp : seedExploresAt 5 csluSeedToRng seed = false)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5) :
    let w := perceivingProbeWireInterface
    let p5 := perceivingProbePercept (if hasCue then perceivingMinusObs else perceivingPlusObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
    (Acorn.Cslu.csluWireFactory.step w s5 p5).1 =
      if (rPos == (!hasCue)) then a0 else otherFin2 a0 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let a1 := otherFin2 a0
  let cPos : Bool := !hasCue
  let p5 : PolyPercept w.iface :=
    perceivingProbePercept (if hasCue then perceivingMinusObs else perceivingPlusObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hI := cslu_init_perc_props seed
  have hObsRaw : p5.obs = if cPos then perceivingPlusObs else perceivingMinusObs := by
    cases hasCue <;> rfl
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s5.cfg
  set obs5 := (encodeObsCosted rOps s5.cfg.baseCfg p5.obs).val
  have hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero := fun i => by
    dsimp only [obs5, rOps]; rw [encodeObsCosted_r2a2OpsFor_eq, h5.cfg_eq, cslu_perc_cfg_base,
      hObsRaw]; exact encodeObs_perc cPos i
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s5.cfg s5.mem obs5).val
  have hFwdRecEq : fwdRec =
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val := by
    dsimp only [fwdRec]; rw [h5.cfg_eq]
  set fwdBank :=
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwdRec.2.2).val
  set qVals5 :=
    (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwdBank.1 fwdRec.2.2).val
  have hRF := perc_step5_rec_fwd seed a0 rPos cPos s5 h5 obs5 hObs5
  dsimp only at hRF; rw [← hFwdRecEq] at hRF
  obtain ⟨hH5B, hSum16, hSumOdd, hH5Ev, hH5Odd⟩ := hRF
  have hBSz : s5.cfg.baseCfg.bankSize = 64 := by
    rw [h5.cfg_eq, cslu_perc_cfg_base]; exact cfgForWire_bankSize perceivingProbeWireInterface
  have hF5P0 : ∀ u, u < 32 → getB32 fwdBank.1 u =
      (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps cfg s5.sparse obs5 u).val.1 := by
    intro u hu
    have h := congrArg Prod.fst (forwardBankCslu_get s5 obs5 fwdRec.2.2 hBSz u (by omega))
    dsimp only at h; rw [ite_eq_left hu, h5.cfg_eq] at h; exact h
  have hF5P1 : ∀ u, 32 ≤ u → u < 64 → getB32 fwdBank.1 u =
      (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps cfg s5.sparse s5.cross
        obs5 fwdRec.2.2 u).val.1 := by
    intro u hu1 hu2
    have h := congrArg Prod.fst (forwardBankCslu_get s5 obs5 fwdRec.2.2 hBSz u hu2)
    dsimp only at h; rw [ite_eq_right (by omega), h5.cfg_eq] at h; exact h
  have hP0Gap := perc_step5_pool0_gap seed a0 rPos cPos s5 h5 obs5 fwdBank.1 hObs5 hF5P0
  have hP1Gap := perc_step5_pool1_gap seed a0 rPos cPos s5 h5 obs5 fwdRec.2.2 fwdBank.1
    hObs5 hH5B hSumOdd hH5Odd hF5P1
  have hMemGap := perc_step5_mem_gap seed a0 rPos cPos s5 h5 fwdRec.2.2 hSum16 hH5Ev
  have hLinGap : 897 / 100000 ≤ rSign rPos * cSign cPos *
      ∑ k ∈ Finset.range 64,
        (numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
          numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) * numerical32 (getB32 obs5 k) := by
    rw [Finset.mul_sum]
    have hEq8 : (∑ k ∈ Finset.range 64, rSign rPos * cSign cPos *
          ((numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
            numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) * numerical32 (getB32 obs5 k))) =
        (∑ k ∈ (Finset.range 64).filter (fun k => 32 ≤ k ∧ k < 36), rSign rPos * cSign cPos *
          ((numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
            numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) * numerical32 (getB32 obs5 k))) +
        (∑ k ∈ (Finset.range 64).filter (fun k => 48 ≤ k ∧ k < 52), rSign rPos * cSign cPos *
          ((numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
            numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
              numerical32 (getB32 obs5 k))) := by
      have hDisj : Disjoint ((Finset.range 64).filter fun k => 32 ≤ k ∧ k < 36)
          ((Finset.range 64).filter fun k => 48 ≤ k ∧ k < 52) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [← Finset.sum_union hDisj]; symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) fun k hk hNot => ?_
      have hN1 : ¬ (32 ≤ k ∧ k < 36) := fun h =>
        hNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h⟩))
      have hN2 : ¬ (48 ≤ k ∧ k < 52) := fun h =>
        hNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h⟩))
      rw [hObs5 k, ite_eq_right hN1, ite_eq_right hN2, b32_zero_num, mul_zero, mul_zero]
    rw [hEq8]
    have hC : 76159 / 100000 ≤ numerical32 cPos32 ∧ numerical32 cPos32 ≤ 76160 / 100000 := by
      rw [cPos32_num]; constructor <;> norm_num
    have hWStepEq : numerical32 wStepP = numerical32 cPos32 / 512 := by
      rw [wStepP_num, cPos32_num]; norm_num
    have hWStepMEq : numerical32 wStepM = -numerical32 cPos32 / 512 := by
      rw [wStepM_num, cPos32_num]; norm_num
    have hS1 : (9017 / 1000000 : ℚ) ≤
        ∑ k ∈ (Finset.range 64).filter (fun k => 32 ≤ k ∧ k < 36), rSign rPos * cSign cPos *
          ((numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
            numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
              numerical32 (getB32 obs5 k)) := by
      have hCard : ((Finset.range 64).filter (fun k => 32 ≤ k ∧ k < 36)).card = 4 := by decide
      calc (9017 / 1000000 : ℚ)
          ≤ ∑ _ ∈ (Finset.range 64).filter (fun k => 32 ≤ k ∧ k < 36),
              (225425 / 100000000 : ℚ) := by
            rw [Finset.sum_const, hCard]; norm_num
        _ ≤ _ := Finset.sum_le_sum fun k hk => by
            have hk64 : k < 64 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            have h32 : 32 ≤ k ∧ k < 36 := (Finset.mem_filter.mp hk).2
            have hA0 : rSign rPos * numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) =
                numerical32 cPos32 / 512 := by
              rw [h5.wLin_a0 k hk64, ite_eq_left h32]
              cases rPos <;> simp [rSign, hWStepEq, hWStepMEq]; ring
            have hA1 : |rSign rPos * numerical32 (getB32 s5.head.wLin (a1.val * 64 + k)) -
                (-numerical32 cPos32 / 512)| ≤ 15 / 1000000 := by
              have h1 := (h5.wLin_a1 k hk64).2.1 h32
              have hId : rSign rPos * (numerical32 (getB32 s5.head.wLin (a1.val * 64 + k)) -
                    -rSign rPos * numerical32 cPos32 / 512) =
                  rSign rPos * numerical32 (getB32 s5.head.wLin (a1.val * 64 + k)) -
                    (-numerical32 cPos32 / 512) := by
                have hRS := rSign_sq rPos
                linear_combination (numerical32 cPos32 / 512) * hRS
              rw [← hId, abs_mul, rSign_abs, one_mul]; exact h1
            have hObsK : cSign cPos * numerical32 (getB32 obs5 k) = numerical32 cPos32 := by
              rw [hObs5 k, ite_eq_left h32]
              cases cPos <;> simp [cSign, cPos32_num, cNeg32_num]
            have hId : rSign rPos * cSign cPos *
                ((numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
                  numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
                    numerical32 (getB32 obs5 k)) =
                (rSign rPos * numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
                  rSign rPos * numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
                  (cSign cPos * numerical32 (getB32 obs5 k)) := by ring
            rw [hId, hA0, hObsK]
            have h1 := abs_le.mp hA1
            nlinarith only [h1.2, hC.1, hC.2]
    have hS2 : -(46 / 1000000 : ℚ) ≤
        ∑ k ∈ (Finset.range 64).filter (fun k => 48 ≤ k ∧ k < 52), rSign rPos * cSign cPos *
          ((numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
            numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
              numerical32 (getB32 obs5 k)) := by
      have hCard : ((Finset.range 64).filter (fun k => 48 ≤ k ∧ k < 52)).card = 4 := by decide
      calc -(46 / 1000000 : ℚ)
          ≤ ∑ _ ∈ (Finset.range 64).filter (fun k => 48 ≤ k ∧ k < 52),
              -(115 / 10000000 : ℚ) := by
            rw [Finset.sum_const, hCard]; norm_num
        _ ≤ _ := Finset.sum_le_sum fun k hk => by
            have hk64 : k < 64 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            have h48 : 48 ≤ k ∧ k < 52 := (Finset.mem_filter.mp hk).2
            have hA0 : numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) =
                rSign rPos * numerical32 cPos32 / 512 := by
              rw [h5.wLin_a0 k hk64, ite_eq_right (by omega), ite_eq_left h48]
              cases rPos <;> simp [rSign, hWStepEq, hWStepMEq]
            have h1 := (h5.wLin_a1 k hk64).2.2.1 h48
            have hObsK : numerical32 (getB32 obs5 k) = numerical32 cPos32 := by
              rw [hObs5 k, ite_eq_right (by omega), ite_eq_left h48]
            rw [hA0, hObsK]
            have hA : |rSign rPos * cSign cPos *
                ((rSign rPos * numerical32 cPos32 / 512 -
                  numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
                  numerical32 cPos32)| ≤ 115 / 10000000 := by
              rw [abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul,
                abs_sub_comm, abs_of_nonneg (show 0 ≤ numerical32 cPos32 by linarith only [hC.1])]
              nlinarith only [h1, hC.1, hC.2]
            linarith only [(abs_le.mp hA).1]
    linarith only [hS1, hS2]
  have hQBounds := perc_step5_q_bounds seed a0 rPos cPos s5 h5 obs5 fwdBank.1 fwdRec.2.2
    hObs5 hF5P0 hF5P1 hH5B hSum16
  dsimp only at hQBounds
  have hQ0 := hQBounds a0
  have hQ1 := hQBounds a1
  let win : Fin 2 := if rPos == cPos then a0 else a1
  let lose : Fin 2 := otherFin2 win
  have hGap : 2 / 10000 ≤
      numerical32 (getB32 qVals5 win.val) - numerical32 (getB32 qVals5 lose.val) := by
    have hSignDiff : numerical32 (getB32 qVals5 win.val) - numerical32 (getB32 qVals5 lose.val) =
        rSign rPos * cSign cPos *
          (numerical32 (getB32 qVals5 a0.val) - numerical32 (getB32 qVals5 a1.val)) := by
      dsimp only [win, lose, a1]
      cases rPos <;> cases cPos <;> simp [rSign, cSign, otherFin2_other]
    rw [hSignDiff]
    have hBiasGap : (if cPos then -(54 / 10000) else 28 / 10000) ≤
        rSign rPos * cSign cPos *
          (numerical32 (getB32 s5.head.wBias a0.val) -
            numerical32 (getB32 s5.head.wBias a1.val)) := by
      cases cPos
      · simp only [Bool.false_eq_true, ↓reduceIte, cSign]
        have hId : rSign rPos * (-1) *
            (numerical32 (getB32 s5.head.wBias a0.val) -
              numerical32 (getB32 s5.head.wBias a1.val)) =
            rSign rPos * numerical32 (getB32 s5.head.wBias a1.val) -
            rSign rPos * numerical32 (getB32 s5.head.wBias a0.val) := by ring
        rw [hId]; linarith only [h5.wBias_a0.2.2, h5.wBias_a1.2.1]
      · simp only [↓reduceIte, cSign, mul_one]
        have hId : rSign rPos *
            (numerical32 (getB32 s5.head.wBias a0.val) -
              numerical32 (getB32 s5.head.wBias a1.val)) =
            rSign rPos * numerical32 (getB32 s5.head.wBias a0.val) -
            rSign rPos * numerical32 (getB32 s5.head.wBias a1.val) := by ring
        rw [hId]; linarith only [h5.wBias_a0.2.1, h5.wBias_a1.2.2]
    have hDiffE : |rSign rPos * cSign cPos *
          (numerical32 (getB32 qVals5 a0.val) - numerical32 (getB32 qVals5 a1.val)) -
        (rSign rPos * cSign cPos * (numerical32 (getB32 s5.head.wBias a0.val) -
            numerical32 (getB32 s5.head.wBias a1.val)) +
          rSign rPos * cSign cPos * (∑ k ∈ Finset.range 64,
            (numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
              numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) * numerical32 (getB32 obs5 k)) +
          rSign rPos * cSign cPos * (∑ u ∈ Finset.range 32,
            (numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
              numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))) *
              numerical32 (getB32 fwdBank.1 u)) +
          rSign rPos * cSign cPos * (∑ pu ∈ Finset.range 32,
            (numerical32 (getB32 s5.head.wNl (a0.val * 64 + (32 + pu))) -
              numerical32 (getB32 s5.head.wNl (a1.val * 64 + (32 + pu)))) *
              numerical32 (getB32 fwdBank.1 (32 + pu))) +
          rSign rPos * cSign cPos * (∑ i ∈ Finset.range 16,
            (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
              numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i))) *
              numerical32 (getB32 fwdRec.2.2 i)))| ≤ 2 / 100000 := by
      have hNlSplit : (∑ u ∈ Finset.range 64,
            numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) * numerical32 (getB32 fwdBank.1 u)) -
          (∑ u ∈ Finset.range 64,
            numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)) * numerical32 (getB32 fwdBank.1 u)) =
          (∑ u ∈ Finset.range 32,
            (numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
              numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))) *
              numerical32 (getB32 fwdBank.1 u)) +
          (∑ pu ∈ Finset.range 32,
            (numerical32 (getB32 s5.head.wNl (a0.val * 64 + (32 + pu))) -
              numerical32 (getB32 s5.head.wNl (a1.val * 64 + (32 + pu)))) *
              numerical32 (getB32 fwdBank.1 (32 + pu))) := by
        rw [← Finset.sum_sub_distrib, show (64 : Nat) = 32 + 32 by rfl, Finset.sum_range_add]
        congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => by ring)
      have hLinSub : (∑ k ∈ Finset.range 64,
            numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) * numerical32 (getB32 obs5 k)) -
          (∑ k ∈ Finset.range 64,
            numerical32 (getB32 s5.head.wLin (a1.val * 64 + k)) * numerical32 (getB32 obs5 k)) =
          ∑ k ∈ Finset.range 64,
            (numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
              numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
                numerical32 (getB32 obs5 k) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hMemSub : (∑ i ∈ Finset.range 16,
            numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) *
              numerical32 (getB32 fwdRec.2.2 i)) -
          (∑ i ∈ Finset.range 16,
            numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) *
              numerical32 (getB32 fwdRec.2.2 i)) =
          ∑ i ∈ Finset.range 16,
            (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
              numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i))) *
              numerical32 (getB32 fwdRec.2.2 i) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hT := abs_sub_le (numerical32 (getB32 qVals5 a0.val) -
          (numerical32 (getB32 s5.head.wBias a0.val) +
            (∑ k ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
            (∑ u ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) *
                numerical32 (getB32 fwdBank.1 u)) +
            (∑ i ∈ Finset.range 16,
              numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) *
                numerical32 (getB32 fwdRec.2.2 i))))
        0 (numerical32 (getB32 qVals5 a1.val) -
          (numerical32 (getB32 s5.head.wBias a1.val) +
            (∑ k ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wLin (a1.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
            (∑ u ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)) *
                numerical32 (getB32 fwdBank.1 u)) +
            (∑ i ∈ Finset.range 16,
              numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) *
                numerical32 (getB32 fwdRec.2.2 i))))
      rw [sub_zero, zero_sub, abs_neg] at hT
      have hM : |rSign rPos * cSign cPos * ((numerical32 (getB32 qVals5 a0.val) -
          (numerical32 (getB32 s5.head.wBias a0.val) +
            (∑ k ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
            (∑ u ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) *
                numerical32 (getB32 fwdBank.1 u)) +
            (∑ i ∈ Finset.range 16,
              numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) *
                numerical32 (getB32 fwdRec.2.2 i)))) -
          (numerical32 (getB32 qVals5 a1.val) -
          (numerical32 (getB32 s5.head.wBias a1.val) +
            (∑ k ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wLin (a1.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
            (∑ u ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)) *
                numerical32 (getB32 fwdBank.1 u)) +
            (∑ i ∈ Finset.range 16,
              numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) *
                numerical32 (getB32 fwdRec.2.2 i)))))| ≤ 2 / 100000 := by
        rw [abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul]
        linarith only [hT, hQ0.2.1, hQ1.2.1]
      have hId : rSign rPos * cSign cPos * ((numerical32 (getB32 qVals5 a0.val) -
          (numerical32 (getB32 s5.head.wBias a0.val) +
            (∑ k ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
            (∑ u ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) *
                numerical32 (getB32 fwdBank.1 u)) +
            (∑ i ∈ Finset.range 16,
              numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) *
                numerical32 (getB32 fwdRec.2.2 i)))) -
          (numerical32 (getB32 qVals5 a1.val) -
          (numerical32 (getB32 s5.head.wBias a1.val) +
            (∑ k ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wLin (a1.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
            (∑ u ∈ Finset.range 64,
              numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)) *
                numerical32 (getB32 fwdBank.1 u)) +
            (∑ i ∈ Finset.range 16,
              numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) *
                numerical32 (getB32 fwdRec.2.2 i))))) =
          rSign rPos * cSign cPos *
            (numerical32 (getB32 qVals5 a0.val) - numerical32 (getB32 qVals5 a1.val)) -
          (rSign rPos * cSign cPos * (numerical32 (getB32 s5.head.wBias a0.val) -
              numerical32 (getB32 s5.head.wBias a1.val)) +
            rSign rPos * cSign cPos * (∑ k ∈ Finset.range 64,
              (numerical32 (getB32 s5.head.wLin (a0.val * 64 + k)) -
                numerical32 (getB32 s5.head.wLin (a1.val * 64 + k))) *
                  numerical32 (getB32 obs5 k)) +
            rSign rPos * cSign cPos * (∑ u ∈ Finset.range 32,
              (numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
                numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))) *
                numerical32 (getB32 fwdBank.1 u)) +
            rSign rPos * cSign cPos * (∑ pu ∈ Finset.range 32,
              (numerical32 (getB32 s5.head.wNl (a0.val * 64 + (32 + pu))) -
                numerical32 (getB32 s5.head.wNl (a1.val * 64 + (32 + pu)))) *
                numerical32 (getB32 fwdBank.1 (32 + pu))) +
            rSign rPos * cSign cPos * (∑ i ∈ Finset.range 16,
              (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
                numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i))) *
                numerical32 (getB32 fwdRec.2.2 i))) := by
        linear_combination -rSign rPos * cSign cPos * (hLinSub + hNlSplit + hMemSub)
      rwa [hId] at hM
    have hD1 := (abs_le.mp hDiffE).1
    dsimp only [a1] at hD1 hBiasGap hLinGap ⊢
    cases hCP : cPos
    · rw [hCP] at hD1 hBiasGap hLinGap hP0Gap hP1Gap hMemGap
      simp only [Bool.false_eq_true, ↓reduceIte] at hBiasGap hP1Gap hMemGap
      linarith only [hD1, hBiasGap, hLinGap, hP0Gap, hP1Gap, hMemGap]
    · rw [hCP] at hD1 hBiasGap hLinGap hP0Gap hP1Gap hMemGap
      simp only [↓reduceIte] at hBiasGap hP1Gap hMemGap
      linarith only [hD1, hBiasGap, hLinGap, hP0Gap, hP1Gap, hMemGap]
  have hWinF : (getB32 qVals5 win.val).Finite := by
    dsimp only [win]; split <;> [exact hQ0.1; exact hQ1.1]
  have hLoseF : (getB32 qVals5 lose.val).Finite := by
    dsimp only [lose, win]; split <;> [exact hQ1.1; (rw [otherFin2_other]; exact hQ0.1)]
  have hWinB : |numerical32 (getB32 qVals5 win.val)| ≤ 1 := by
    dsimp only [win]; split <;> [exact hQ0.2.2; exact hQ1.2.2]
  have hLoseB : |numerical32 (getB32 qVals5 lose.val)| ≤ 1 := by
    dsimp only [lose, win]; split <;> [exact hQ1.2.2; (rw [otherFin2_other]; exact hQ0.2.2)]
  have hTie := selectTie_of_gap (getB32 qVals5 win.val) (getB32 qVals5 lose.val)
    hWinF hLoseF hWinB hLoseB hGap
  have hNoExp' : s5.actRng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps s5.cfg.baseCfg.epsilon)) = false := by
    rw [h5.actRng_eq, h5.cfg_eq, cslu_perc_cfg_base, cfgForWire_epsilon]
    have hAdEps : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
      unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
    rw [hAdEps]; exact hNoExp
  have hLeg : p5.available.allowed[win] = true := Vector.getElem_replicate win.isLt
  have hPick : (@selectActionRawCosted w defaultR2A2CapOps s5.cfg.baseCfg qVals5 p5.available
      s5.actRng).val.1 = win := by
    refine selectActionRaw_picks_unique_argmax w s5.cfg.baseCfg qVals5 p5.available win s5.actRng
      hNoExp' hLeg ?_ ?_ ?_
    · rw [h5.cfg_eq, cslu_perc_cfg_base]; exact hTie.2.2.2.1
    · exact hTie.2.2.1
    · intro a _ hNe
      have hAL : a = lose := (fin2_eq_or_eq_other win a).resolve_left hNe
      rw [hAL, h5.cfg_eq, cslu_perc_cfg_base]; exact ⟨hTie.1, hTie.2.1, hTie.2.2.2.2⟩
  have hStep := cslu_step_noGt_perc s5 p5 h5.cfg_eq (by rw [h5.stepCount_eq]; omega)
    h5.gtAccrualP0_zero h5.gtAccrualP1_zero
  have hSelEq : (@selectActionRawCosted w rOps s5.cfg.baseCfg qVals5 p5.available s5.actRng).val =
      (@selectActionRawCosted w defaultR2A2CapOps s5.cfg.baseCfg qVals5 p5.available
        s5.actRng).val := selectActionRawCosted_r2a2OpsFor_eq s5.cfg qVals5 p5.available s5.actRng
  have hPickR : (@selectActionRawCosted w rOps s5.cfg.baseCfg qVals5 p5.available
      s5.actRng).val.1 = win := by rw [hSelEq]; exact hPick
  have hOut := hStep.1
  change (Acorn.Cslu.csluWireFactory.step w s5 p5).1 = (win : PolyAction w.iface)
  refine hOut.trans ?_
  change (if p5.available.allowed[(@selectActionRawCosted w rOps s5.cfg.baseCfg qVals5
      p5.available s5.actRng).val.1] = true then
      (@selectActionRawCosted w rOps s5.cfg.baseCfg qVals5 p5.available s5.actRng).val.1
    else p5.available.firstLegal) = win
  exact (ite_eq_left (Vector.getElem_replicate _)).trans hPickR

end AcornVerif.V2.CsluPerceivingStep5
