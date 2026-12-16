module

public import AcornVerif.V2.CsluPerceivingStepsPart1
public import AcornVerif.V2.CsluPerceivingStepsPart2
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

theorem r2a2BiasScalarStep_step1_exact (rPos : Bool) (qAct qPrev : Binary32)
    (hQA : IsZero32 qAct) (hQP : IsZero32 qPrev) :
    let rew : Binary32 := if rPos then Binary32.one else perceivingNegOne32
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg
    let rewAdm := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew
    let rn := applyRewNorm rOps cfg.baseCfg .zero rewAdm
    let tdRaw := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (rn.2.add ((cfg.baseCfg.gamma.mul qAct).sub qPrev))
    let td := tdRaw.project Acorn.Cslu.defaultTdClip
    let sc := r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero rew qAct qPrev
    rn.1 = Binary32.one ∧ rn.2 = rew ∧ td = rew ∧
    sc.1 = Binary32.one ∧
    sc.2.1 = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    sc.2.2.1 = r2a2BetaBiasInitConst := by
  dsimp only
  set rew : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  have hRewAdm : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew = rew := by
    cases rPos <;> dsimp only [rew] <;> unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps <;>
      decide
  have hRnAux : ∀ (bcfg : Config), bcfg.lambdaV = defaultLambdaV →
      bcfg.oneMinusLambdaV = defaultOneMinusLambdaV → bcfg.normMin = defaultNormMin →
      applyRewNorm defaultR2A2CapOps bcfg .zero rew = (Binary32.one, rew) := by
    intro bcfg h1 h2 h3
    unfold applyRewNorm; dsimp only; rw [h1, h2, h3]
    cases rPos <;> dsimp only [rew] <;> decide
  have hRnOps : ∀ (c : Acorn.Cslu.Config) (bcfg : Config) (sr r : Binary32),
      applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c) bcfg sr r =
      applyRewNorm defaultR2A2CapOps bcfg sr r := fun _ _ _ _ => rfl
  have hRnEq : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg .zero
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew) = (Binary32.one, rew) := by
    rw [hRewAdm, hRnOps, cslu_perc_cfg_base]
    exact hRnAux _ (cfgForWire_lambdaV _) (cfgForWire_oneMinusLambdaV _) (cfgForWire_normMin _)
  have hGam : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.gamma =
      defaultGamma := by rw [cslu_perc_cfg_base]; exact cfgForWire_gamma _
  have hTdEq : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (rew.add ((defaultGamma.mul qAct).sub qPrev))).project Acorn.Cslu.defaultTdClip = rew := by
    rcases isZero32_cases hQA with rfl | rfl <;> rcases isZero32_cases hQP with rfl | rfl <;>
      cases rPos <;> dsimp only [rew] <;>
      unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps <;> decide
  have hScEq : r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero rew qAct qPrev =
      r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero rew .zero .zero := by
    have hAdd : rew.add ((defaultGamma.mul qAct).sub qPrev) =
        rew.add ((defaultGamma.mul .zero).sub .zero) := by
      rcases isZero32_cases hQA with rfl | rfl <;> rcases isZero32_cases hQP with rfl | rfl <;>
        cases rPos <;> dsimp only [rew] <;> decide
    have hRnS : (let rewAdm := admit32 rew; let ar := abs32 rewAdm;
        if ar == .zero then (Binary32.zero, Binary32.zero)
        else let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
                .zero ar;
             (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')) =
        (Binary32.one, rew) := by
      cases rPos <;> dsimp only [rew] <;> decide
    unfold r2a2BiasScalarStep; dsimp only
    rw [hRnS]; dsimp only; rw [hAdd]
  have hNeg1Eq : perceivingNegOne32 = Binary32.one.negate := by decide
  have hSc0 :
      (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero rew .zero .zero).1 =
        Binary32.one ∧
      (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero rew .zero .zero).2.1 =
        (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
      (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero rew .zero .zero).2.2.1 =
        r2a2BetaBiasInitConst := by
    have hW1 : (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
        rew .zero .zero).2.1 = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
      cases rPos
      · simp only [rew, Bool.false_eq_true, ↓reduceIte, hNeg1Eq]
        exact r2a2BiasScalarStep_neg1
      · simp only [rew, ↓reduceIte]
        exact r2a2BiasScalarStep_pos1
    have hB0Eq : ∀ (r : Binary32), r = Binary32.one ∨ r = Binary32.one.negate →
        (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero r .zero .zero).1 =
          Binary32.one ∧
        (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero r .zero .zero).2.2.1 =
          r2a2BetaBiasInitConst := by
      intro r hr
      unfold r2a2BiasScalarStep; dsimp only
      have hRnD : (let rewAdm := admit32 r; let ar := abs32 rewAdm;
          if ar == .zero then (Binary32.zero, Binary32.zero)
          else let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
                  .zero ar;
               (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')) =
          (Binary32.one, r) := by
        rcases hr with rfl | rfl <;> decide
      rw [hRnD]; dsimp only
      have hTdD : (admit32 (r.add ((defaultGamma.mul .zero).sub .zero))).project ⟨0x43800000⟩ =
          r := by rcases hr with rfl | rfl <;> decide
      rw [hTdD]
      have hGD : admit32 ((r.mul Binary32.one).mul .zero) =
          (if r = Binary32.one then .zero else ⟨0x80000000⟩) := by
        rcases hr with rfl | rfl <;> decide
      have hDbD : ∀ g0 : Binary32, g0 = .zero ∨ g0 = ⟨0x80000000⟩ →
          (let vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
             .zero (abs32 g0);
           let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g0 vNew;
           let lin := admit32 (defaultMetaStep.mul u);
           admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))) = .zero := by
        intro g0 hg0; rcases hg0 with rfl | rfl
        · have hV : maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
              .zero (abs32 .zero) = .zero := by decide
          have hU : maxEmaNorm defaultR2A2CapOps defaultNormMin .zero .zero = .zero := by decide
          dsimp only; rw [hV, hU]; decide
        · have hV : maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
              .zero (abs32 ⟨0x80000000⟩) = .zero := by decide
          have hU : maxEmaNorm defaultR2A2CapOps defaultNormMin ⟨0x80000000⟩ .zero =
              .zero := by decide
          dsimp only; rw [hV, hU]; decide
      have hDbR := hDbD (admit32 ((r.mul Binary32.one).mul .zero)) (by
        rcases hr with rfl | rfl
        · left; rw [hGD]; decide
        · right; rw [hGD]; decide)
      have hSatD : ((admit32 r2a2BetaBiasInitConst).add (admit32 .zero)).saturate
          defaultBetaMin r2a2BetaBiasMaxConst = r2a2BetaBiasInitConst := by decide
      refine ⟨rfl, ?_⟩
      rw [hDbR, hSatD, r2a2_stepSize_biasInit]
      have hLt : defaultEtaBias.less r2a2AlphaBiasInitConst = false := by decide
      rw [hLt]; rfl
    have hP := hB0Eq rew (by cases rPos <;> simp [rew, hNeg1Eq])
    exact ⟨hP.1, hW1, hP.2⟩
  refine ⟨congrArg Prod.fst hRnEq, congrArg Prod.snd hRnEq, ?_,
    by rw [hScEq]; exact hSc0.1, by rw [hScEq]; exact hSc0.2.1,
    by rw [hScEq]; exact hSc0.2.2⟩
  rw [congrArg Prod.snd hRnEq, hGam]; exact hTdEq

theorem updateWeightSlice_outside_h (td sc : Binary32) (count base : Nat)
    (xs ws betas hs : Array Binary32) (j : Nat) (hOut : j < base ∨ base + count ≤ j) :
    getB32 (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td sc count base xs ws betas hs).val.2 j = getB32 hs j := by
  unfold updateWeightSliceCosted; rw [foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  have hLoop : ∀ rem start (wArr hArr : Array Binary32), start + rem = count →
      getB32 hArr j = getB32 hs j →
      getB32 (foldNatRec rem start (wArr, hArr) fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let ai := admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps (getB32 betas idx)).mul sc)
        let stp := (ai.mul td).mul xi
        let wNew := ((getB32 p.1 idx).add stp).saturate defaultWeightBound.negate defaultWeightBound
        let decay := clampNonnegOp defaultR2A2CapOps (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 p.2 idx).mul decay).add stp).saturate
          defaultWeightBound.negate defaultWeightBound
        (setB32 p.1 idx wNew, setB32 p.2 idx hNew)).2 j = getB32 hs j := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ hH; exact hH
    | succ rem ih =>
      intro start wArr hArr hS hH
      unfold foldNatRec; dsimp only
      exact ih (start + 1) _ _ (by omega)
        (by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hH)
  exact hLoop count 0 ws hs (Nat.zero_add count) rfl

theorem perc_init_sizes (seed : UInt64) :
    let s0 := percInit seed
    s0.head.wBias.size = 2 ∧ s0.head.betaBias.size = 2 ∧ s0.head.hBias.size = 2 ∧
    s0.head.vBias.size = 2 ∧ s0.head.wLin.size = 128 ∧ s0.head.wNl.size = 128 ∧
    s0.memHead.wMem.size = 32 ∧ s0.memHead.betaMem.size = 32 ∧
    s0.sparse.valW.size = 512 ∧ s0.sparse.valB.size = 64 ∧ s0.sparse.gateW.size = 512 ∧
    s0.sparse.gateB.size = 64 ∧ s0.sparse.vSp.size = 64 ∧ s0.cross.gateWMem.size = 512 ∧
    s0.mem.params.bg.size = 16 ∧ s0.mem.params.bv.size = 16 ∧ s0.mem.params.wg.size = 256 ∧
    s0.mem.params.wv.size = 256 ∧ s0.mem.traces.eBg.size = 16 ∧ s0.mem.traces.eBv.size = 16 ∧
    s0.mem.traces.eWg.size = 256 ∧ s0.mem.traces.eWv.size = 256 ∧
    s0.mem.traces.vBg.size = 16 ∧ s0.mem.traces.vBv.size = 16 ∧
    s0.mem.traces.vWg.size = 256 ∧ s0.mem.traces.vWv.size = 256 := by
  have hWf := (cslu_init_perc_props seed).wf
  exact ⟨hWf.headWf.wBiasSize, hWf.headWf.betaBiasSize, hWf.headWf.hBiasSize,
    hWf.headWf.vBiasSize, hWf.headWf.wLinSize, hWf.headWf.wNlSize,
    hWf.memHeadWf.wMemSize, hWf.memHeadWf.betaMemSize,
    hWf.sparseWf.valWSize, hWf.sparseWf.valBSize, hWf.sparseWf.gateWSize,
    hWf.sparseWf.gateBSize, hWf.sparseWf.vSpSize, hWf.crossWf.gateWMemSize,
    hWf.recWf.bgSize, hWf.recWf.bvSize, hWf.recWf.wgSize, hWf.recWf.wvSize,
    hWf.recWf.eBgSize, hWf.recWf.eBvSize, hWf.recWf.eWgSize, hWf.recWf.eWvSize,
    hWf.recWf.vBgSize, hWf.recWf.vBvSize, hWf.recWf.vWgSize, hWf.recWf.vWvSize⟩

private theorem r2a2_step1_ratio_err {x y δ : ℚ} (hxy : |x - y| ≤ δ) :
    (|y| + 1 / 10000) *
      |(1 / 20 : ℚ) * x / (|x| + 1 / 10000) - (1 / 20) * y / (|y| + 1 / 10000)| ≤
      (1 / 10) * δ := by
  have hDxP : (0 : ℚ) < |x| + 1 / 10000 := by linarith [abs_nonneg x]
  have hDyP : (0 : ℚ) < |y| + 1 / 10000 := by linarith [abs_nonneg y]
  have hProdP : (0 : ℚ) < (|x| + 1 / 10000) * (|y| + 1 / 10000) := mul_pos hDxP hDyP
  have hDiff : (1 / 20 : ℚ) * x / (|x| + 1 / 10000) - (1 / 20) * y / (|y| + 1 / 10000) =
      (1 / 20) * ((x - y) * (|x| + 1 / 10000) + x * (|y| - |x|)) /
        ((|x| + 1 / 10000) * (|y| + 1 / 10000)) := by
    field_simp; ring
  rw [hDiff, abs_div, abs_of_pos hProdP]
  have hCancel : (|y| + 1 / 10000) *
      (|(1 / 20 : ℚ) * ((x - y) * (|x| + 1 / 10000) + x * (|y| - |x|))| /
        ((|x| + 1 / 10000) * (|y| + 1 / 10000))) =
      |(1 / 20 : ℚ) * ((x - y) * (|x| + 1 / 10000) + x * (|y| - |x|))| /
        (|x| + 1 / 10000) := by
    have hDyNe : |y| + 1 / 10000 ≠ 0 := ne_of_gt hDyP
    field_simp
  rw [hCancel, div_le_iff₀ hDxP]
  have hAbsDiff : |(|y| - |x|)| ≤ |x - y| := by
    rw [abs_sub_comm |y| |x|]; exact abs_abs_sub_abs_le_abs_sub x y
  have hNum : |(1 / 20 : ℚ) * ((x - y) * (|x| + 1 / 10000) + x * (|y| - |x|))| ≤
      (1 / 20) * (|x - y| * (|x| + 1 / 10000) + |x| * |x - y|) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc |(x - y) * (|x| + 1 / 10000) + x * (|y| - |x|)|
        ≤ |(x - y) * (|x| + 1 / 10000)| + |x * (|y| - |x|)| := abs_add_le _ _
      _ = |x - y| * (|x| + 1 / 10000) + |x| * |(|y| - |x|)| := by
          rw [abs_mul, abs_mul, abs_of_pos hDxP]
      _ ≤ |x - y| * (|x| + 1 / 10000) + |x| * |x - y| := by
          linarith [mul_le_mul_of_nonneg_left hAbsDiff (abs_nonneg x)]
  nlinarith [abs_nonneg x, abs_nonneg (x - y)]


theorem perc_step1_param_approx (rPos : Bool) (rew ji eVal pNew vNew : Binary32)
    (j1 eTarget : ℚ) (isEven : Bool)
    (hTdF : rew.Finite) (hTdVal : numerical32 rew = rSign rPos)
    (hJF : ji.Finite) (hJB : |numerical32 ji| ≤ 9 / 100)
    (hEF : eVal.Finite) (hEB : |numerical32 eVal| ≤ 51 / 100)
    (hJ1B : |j1| ≤ if isEven then 9 / 100 else 57 / 1000) (hETB : |eTarget| ≤ 1 / 2)
    (hJE : if isEven then numerical32 ji = j1 else |numerical32 ji - j1| ≤ 2 / 100000)
    (hEE : |numerical32 eVal - eTarget| ≤ 2 / 100000)
    (hPNew : |numerical32 pNew - numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rew ji eVal .zero).2.1| ≤
        1 / 100000 ∧
      numerical32 vNew = numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rew ji eVal .zero).1) :
    let gp1 : ℚ := rSign rPos * j1 * eTarget
    |numerical32 pNew| ≤ 502 / 10000 ∧
    (|gp1| + 1 / 10000) * |numerical32 pNew - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
      (92 / 100000) * (|gp1| + 1 / 10000) +
        (if isEven then 2 / 10000000 else 12 / 10000000) ∧
    0 ≤ numerical32 vNew ∧ numerical32 vNew ≤ 1 ∧
    |numerical32 vNew - (|gp1|)| ≤ 3 / 100000 := by
  dsimp only at hPNew ⊢
  have hRs : |rSign rPos| = 1 := by cases rPos <;> norm_num [rSign]
  have hTdAbs : |numerical32 rew| = 1 := by rw [hTdVal, hRs]
  have hS := slotStepUpdate_perc_props rew ji eVal .zero hTdF (by rw [hTdAbs]; norm_num) hJF
    (hJB.trans (by norm_num)) hEF (hEB.trans (by norm_num)) b32_zero_fin
    (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
  dsimp only at hS
  have hSv0 := hS.2.2.2.2.2.2.2.2.1 b32_zero_num
  set gp1 : ℚ := rSign rPos * j1 * eTarget
  have hGpDiff : |numerical32 rew * numerical32 ji * numerical32 eVal - gp1| ≤
      (if isEven then 2 / 1000000 else 12 / 1000000) := by
    rw [hTdVal]
    have hEq : rSign rPos * numerical32 ji * numerical32 eVal - gp1 =
        rSign rPos * ((numerical32 ji - j1) * numerical32 eVal +
          j1 * (numerical32 eVal - eTarget)) := by dsimp only [gp1]; ring
    rw [hEq, abs_mul, hRs, one_mul]
    cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte] at hJ1B hJE ⊢
      calc |(numerical32 ji - j1) * numerical32 eVal + j1 * (numerical32 eVal - eTarget)|
          ≤ |(numerical32 ji - j1) * numerical32 eVal| +
            |j1 * (numerical32 eVal - eTarget)| := abs_add_le _ _
        _ = |numerical32 ji - j1| * |numerical32 eVal| +
            |j1| * |numerical32 eVal - eTarget| := by rw [abs_mul, abs_mul]
        _ ≤ (2 / 100000) * (51 / 100) + (57 / 1000) * (2 / 100000) := by
            have hA := mul_le_mul hJE hEB (abs_nonneg _) (by norm_num)
            have hB := mul_le_mul hJ1B hEE (abs_nonneg _) (by norm_num)
            linarith only [hA, hB]
        _ ≤ 12 / 1000000 := by norm_num
    · simp only [↓reduceIte] at hJ1B hJE ⊢
      rw [hJE, sub_self, zero_mul, zero_add, abs_mul]
      exact (mul_le_mul hJ1B hEE (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hGpDiff12 : |numerical32 rew * numerical32 ji * numerical32 eVal - gp1| ≤ 12 / 1000000 :=
    hGpDiff.trans (by cases isEven <;> norm_num)
  have hRat := r2a2_step1_ratio_err hGpDiff
  have hPNewB : |numerical32 pNew| ≤ 502 / 10000 := by
    have h1' := abs_le.mp hPNew.1; have h2' := abs_le.mp hS.2.2.2.2.2.1
    rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2]
  have hApprox : (|gp1| + 1 / 10000) * |numerical32 pNew -
      (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
      (92 / 100000) * (|gp1| + 1 / 10000) +
        (if isEven then 2 / 10000000 else 12 / 10000000) := by
    have h1' := abs_le.mp hPNew.1; have h2' := abs_le.mp hSv0.2
    have hTri : |numerical32 pNew - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        92 / 100000 + |(1 / 20 : ℚ) * (numerical32 rew * numerical32 ji * numerical32 eVal) /
          (|numerical32 rew * numerical32 ji * numerical32 eVal| + 1 / 10000) -
          (1 / 20) * gp1 / (|gp1| + 1 / 10000)| := by
      have h3' := abs_le.mp (le_refl |(1 / 20 : ℚ) * (numerical32 rew * numerical32 ji *
        numerical32 eVal) / (|numerical32 rew * numerical32 ji * numerical32 eVal| + 1 / 10000) -
        (1 / 20) * gp1 / (|gp1| + 1 / 10000)|)
      rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]
    have hMul := mul_le_mul_of_nonneg_left hTri
      (show (0 : ℚ) ≤ |gp1| + 1 / 10000 by linarith only [abs_nonneg gp1])
    rw [mul_add] at hMul
    have hR2 : (1 / 10 : ℚ) * (if isEven then 2 / 1000000 else 12 / 1000000) =
        if isEven then 2 / 10000000 else 12 / 10000000 := by cases isEven <;> norm_num
    linarith only [hMul, hRat, hR2]
  have hAbsGp := (abs_abs_sub_abs_le_abs_sub _ _).trans hGpDiff12
  have hVErr : |numerical32 vNew - (|gp1|)| ≤ 3 / 100000 := by
    rw [hPNew.2]
    have h1' := abs_le.mp hSv0.1; have h2' := abs_le.mp hAbsGp
    rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2]
  have hJ19 : |j1| ≤ 9 / 100 := hJ1B.trans (by cases isEven <;> norm_num)
  have hGp1B : |gp1| ≤ 1 / 10 := by
    dsimp only [gp1]; rw [abs_mul, abs_mul, hRs, one_mul]
    nlinarith only [hJ19, hETB, abs_nonneg j1]
  refine ⟨hPNewB, hApprox, by rw [hPNew.2]; exact hS.2.2.2.1, ?_, hVErr⟩
  have h1' := abs_le.mp hVErr
  linarith only [h1'.2, hGp1B]

theorem perc_step1_gateB_active (rew w0 gNew vNew : Binary32)
    (hTdF : rew.Finite) (hTdAbs : |numerical32 rew| = 1)
    (hWF : w0.Finite) (hWB : |numerical32 w0| ≤ 9 / 100)
    (_hGF : gNew.Finite)
    (hZ : w0 = .zero → gNew = .zero ∧ vNew = .zero)
    (hNZ : w0 ≠ .zero →
      |numerical32 gNew - numerical32 (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rew w0 cPos32
        .zero spLrConst .zero true).2.1| ≤ 1 / 1000000 ∧
      vNew = (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rew w0 cPos32
        .zero spLrConst .zero true).2.2) :
    let st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rew w0 cPos32
      .zero spLrConst .zero true
    |numerical32 gNew| ≤ 1 / 100 ∧
    |numerical32 gNew - numerical32 st1.2.1| ≤ 1 / 1000000 ∧ vNew = st1.2.2 ∧
    vNew.Finite ∧ 0 ≤ numerical32 vNew ∧ numerical32 vNew ≤ 1 := by
  dsimp only at hNZ ⊢
  set cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  set st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg rew w0 cPos32
    .zero spLrConst .zero true
  have hSt := bankUnitSteps_pool1_active_qZero rew w0 cPos32 .zero hTdF
    (by rw [hTdAbs]; norm_num) hWF (hWB.trans (by norm_num)) (Or.inl rfl)
    b32_zero_fin (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
  dsimp only at hSt
  have hMain : |numerical32 gNew - numerical32 st1.2.1| ≤ 1 / 1000000 ∧ vNew = st1.2.2 ∧
      vNew.Finite ∧ 0 ≤ numerical32 vNew ∧ numerical32 vNew ≤ 1 := by
    by_cases hW0 : w0 = .zero
    · have h := hZ hW0
      rw [h.1, h.2, b32_zero_num, zero_sub, abs_neg]
      have hG0 : numerical32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (rew.mul w0)).mul
            (Portable.tanh cPos32))) = 0 := by
        have hM0 : rew.mul w0 = .zero ∨ rew.mul w0 = ⟨0x80000000⟩ :=
          b32_mul_signedZero_eq rew w0 hTdF (Or.inl hW0)
        have hAdm0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (rew.mul w0) = .zero ∨
            Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (rew.mul w0) = ⟨0x80000000⟩ := by
          rcases hM0 with h0 | h0 <;> rw [h0]
          · left; unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
          · right; unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
        have hM1 := b32_signedZero_mul _ (Portable.tanh cPos32) hAdm0
          (tanh_finite cPos32 cPos32_fin)
        rcases hM1 with h1' | h1' <;> rw [h1'] <;>
          unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps <;> decide
      have hSt0 : numerical32 st1.2.1 = 0 :=
        le_antisymm (hSt.2.2.2.2.2.2.2.2.1 (by rw [hG0])) (hSt.2.2.2.2.2.2.2.1 (by rw [hG0]))
      have hAbs0 : abs32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (rew.mul w0)).mul
            (Portable.tanh cPos32))) = .zero :=
        abs32_of_isZero32 ⟨hSt.2.2.2.2.1, hG0⟩
      have hV0 : Acorn.Cslu.admitNonneg32
          (Acorn.Cslu.slotScaleUpdate32 cfg .zero .zero) = .zero := by
        unfold Acorn.Cslu.slotScaleUpdate32 Acorn.Cslu.admitNonneg32
        have hZ0 : (if Binary32.zero.bits < 0x7f800000 then Binary32.zero else Binary32.zero) =
            .zero := by decide
        dsimp only; rw [hZ0]; simp only [beq_self_eq_true, ↓reduceIte, hZ0]
      exact ⟨by rw [hSt0, abs_zero]; norm_num, by rw [hSt.2.2.2.1, hAbs0, hV0],
        b32_zero_fin, le_rfl, by norm_num⟩
    · have h := hNZ hW0
      refine ⟨h.1, h.2, ?_⟩
      rw [h.2, hSt.2.2.2.1]
      set gQ := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (rew.mul w0)).mul
          (Portable.tanh cPos32))
      have hAg := abs32_finite_and_val gQ hSt.2.2.2.2.1
      have hScP := slotScaleUpdate32_props cfg .zero (abs32 gQ)
      have hAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg .zero (abs32 gQ))
      have hU := slotScaleUpdate32_universal cfg .zero (abs32 gQ)
        (by change defaultLambdaV.Finite; decide)
        (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
        (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
        (by change Acorn.Cslu.defaultEpsSlot.Finite; decide)
        (by change 1 / 100000 ≤ numerical32 Acorn.Cslu.defaultEpsSlot
            rw [defaultEpsSlot_val]; norm_num)
        (by change numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1
            rw [defaultEpsSlot_val]; norm_num)
        b32_zero_fin (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
        hAg.1 (by rw [hAg.2]; exact abs_nonneg _)
        (by rw [hAg.2]; exact hSt.2.2.2.2.2.1.trans (by norm_num))
      refine ⟨hAd.1, hAd.2.1, ?_⟩
      rw [hAd.2.2.2 hScP.1 hScP.2.1]
      exact hU.2.1.trans (max_le (by rw [b32_zero_num]; norm_num)
        (by rw [hAg.2]; exact hSt.2.2.2.2.2.1.trans (by norm_num)))
  have hGBB : |numerical32 gNew| ≤ 1 / 100 := by
    have h1' := abs_le.mp hMain.1; have h2' := abs_le.mp hSt.2.2.1
    rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2]
  exact ⟨hGBB, hMain⟩

theorem perc_step1_eWv_slot (u k : Nat) (hu : u < 16) (eOld locV : Binary32)
    (hEOldF : eOld.Finite)
    (hE0 : percSlotKind u k = 0 → IsZero32 eOld ∧ IsZero32 locV)
    (hENe : percSlotKind u k ≠ 0 →
      |numerical32 eOld - g0Val u * numerical32 cPos32| ≤ 2 / 100000)
    (hL1 : percSlotKind u k = 1 → locV.Finite ∧
      |numerical32 locV - -(g0Val u * numerical32 cPos32)| ≤ 1 / 100000)
    (hL2 : percSlotKind u k = 2 → locV.Finite ∧
      |numerical32 locV - g0Val u * numerical32 cPos32| ≤ 1 / 100000) :
    let res := Acorn.Cslu.rtrlTrace32 eOld
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV
    res.Finite ∧
    (percSlotKind u k = 0 → IsZero32 res) ∧
    (percSlotKind u k = 1 →
      |numerical32 res - -(g0Val u * g0Val u * numerical32 cPos32)| ≤ 5 / 100000) ∧
    (percSlotKind u k = 2 →
      |numerical32 res - g0Val u * (2 - g0Val u) * numerical32 cPos32| ≤ 5 / 100000) := by
  dsimp only
  have hGB := g0Val_all_bounds u hu
  have hGF := unitAct32_gate_init_fin u hu
  have hGVal : numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) =
      g0Val u := rfl
  by_cases hK0 : percSlotKind u k = 0
  · obtain ⟨hEZ, hLZ⟩ := hE0 hK0
    have hP := rtrlTrace32_small_props eOld
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV
      hEZ.1 hGF hLZ.1 (by rw [hEZ.2, abs_zero]; norm_num)
      (by rw [hGVal]; linarith only [hGB.1]) (by rw [hGVal]; linarith only [hGB.2])
      (by rw [hLZ.2, abs_zero]; norm_num)
    have hLocZ : IsZero32 (Acorn.Cslu.rtrlTrace32 eOld
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV) := by
      refine ⟨hP.1, ?_⟩
      unfold Acorn.Cslu.rtrlTrace32; dsimp only
      rw [admit32_of_finite _ hEZ.1, admit32_of_finite _ hGF, admit32_of_finite _ hLZ.1]
      have hWGF := Conversion.widen_finite _ hGF
      have hWGV := numerical_widen_exact _ hGF
      have hOm := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
        one64_finite hWGF (by rw [one64_val, hWGV, hGVal, abs_le]; constructor <;>
          linarith only [hGB.1, hGB.2])
      have hMZ := mul64_zero_right hOm.1 (widen_of_isZero32 hEZ)
      have hAZ := add64_zero_right hMZ.1 (widen_of_isZero32 hLZ)
        (by rw [hMZ.2, abs_zero]; norm_num)
      have hNZ := narrow_eq_of_val hAZ.1 b32_zero_fin
        (by rw [b32_zero_num, abs_zero]; norm_num)
        (hAZ.2.trans (hMZ.2.trans b32_zero_num.symm))
      rw [admit32_of_finite _ hNZ.1]; exact hNZ.2.trans b32_zero_num
    exact ⟨hLocZ.1, fun _ => hLocZ, fun h => by omega, fun h => by omega⟩
  · have hE1 := hENe hK0
    have hE1B : |numerical32 eOld| ≤ 4 := by
      have h := abs_le.mp hE1; rw [cPos32_num] at h
      rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1, hGB.2]
    have hOm : 0 ≤ 1 - g0Val u ∧ 1 - g0Val u ≤ 1 := by constructor <;> linarith only [hGB.1, hGB.2]
    by_cases hK1 : percSlotKind u k = 1
    · have hL := hL1 hK1
      have hLB : |numerical32 locV| ≤ 4 := by
        have h := abs_le.mp hL.2; rw [cPos32_num] at h
        rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1, hGB.2]
      have hP := rtrlTrace32_small_props eOld
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV
        hEOldF hGF hL.1 hE1B (by rw [hGVal]; linarith only [hGB.1])
        (by rw [hGVal]; linarith only [hGB.2]) hLB
      have hEQ : |numerical32 (Acorn.Cslu.rtrlTrace32 eOld
          (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV) -
          ((1 - g0Val u) * numerical32 eOld + numerical32 locV)| ≤ 1 / 100000 := by
        have hE := hP.2.1; rw [hGVal] at hE
        exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hE)
      have h1' := abs_le.mp hEQ; have h2' := abs_le.mp hE1; have h3' := abs_le.mp hL.2
      have hAlg : (1 - g0Val u) * (g0Val u * numerical32 cPos32) +
          -(g0Val u * numerical32 cPos32) = -(g0Val u * g0Val u * numerical32 cPos32) := by ring
      refine ⟨hP.1, fun h => absurd h hK0, fun _ => ?_, fun h => by omega⟩
      rw [abs_le]; constructor <;>
        nlinarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2, hAlg, hOm.1, hOm.2]
    · have hK2 : percSlotKind u k = 2 := by
        unfold percSlotKind at hK0 hK1 ⊢; dsimp only at hK0 hK1 ⊢
        split at hK0
        · rw [ite_eq_left ‹_›] at hK1; exact absurd rfl hK1
        · split at hK0
          · rw [ite_eq_right ‹_›, ite_eq_left ‹_›]
          · exact absurd rfl hK0
      have hL := hL2 hK2
      have hLB : |numerical32 locV| ≤ 4 := by
        have h := abs_le.mp hL.2; rw [cPos32_num] at h
        rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1, hGB.2]
      have hP := rtrlTrace32_small_props eOld
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV
        hEOldF hGF hL.1 hE1B (by rw [hGVal]; linarith only [hGB.1])
        (by rw [hGVal]; linarith only [hGB.2]) hLB
      have hEQ : |numerical32 (Acorn.Cslu.rtrlTrace32 eOld
          (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) locV) -
          ((1 - g0Val u) * numerical32 eOld + numerical32 locV)| ≤ 1 / 100000 := by
        have hE := hP.2.1; rw [hGVal] at hE
        exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hE)
      have h1' := abs_le.mp hEQ; have h2' := abs_le.mp hE1; have h3' := abs_le.mp hL.2
      have hAlg : (1 - g0Val u) * (g0Val u * numerical32 cPos32) +
          (g0Val u * numerical32 cPos32) = g0Val u * (2 - g0Val u) * numerical32 cPos32 := by ring
      refine ⟨hP.1, fun h => absurd h hK0, fun h => by omega, fun _ => ?_⟩
      rw [abs_le]; constructor <;>
        nlinarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2, hAlg, hOm.1, hOm.2]


end AcornVerif.V2.CsluPerceivingSteps
