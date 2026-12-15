module

public import AcornVerif.V2.CsluZeroObsPart2a

@[expose] public section

namespace AcornVerif.V2.CsluZeroObs

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded forWire_betaMax_eq_ln_eta
  abs32_finite_and_val maxEmaNorm_props maxEmaUpdate_props)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact ulp32_le_m24 ulp32_le_m23
  defaultBetaMin_val defaultEtaBias_val etaBias_ln_spec etaLin_ln_spec
  forWire_betaMin forWire_betaMaxLin forWire_betaMaxBias forWire_betaMaxOf_bias
  forWire_betaMaxOf_linear forWire_etaOf_bias)
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge

theorem updateMemHead_coord_step (w : WireInterface) (wOld bNew td prevH : Binary32)
    (hWO : wOld.Finite ∧ |numerical32 wOld| ≤ 1)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hXi : prevH.Finite ∧ |numerical32 prevH| ≤ 1 / 2)
    (hStF : (stepSize32 bNew).Finite)
    (hStPos : 0 < numerical32 (stepSize32 bNew))
    (hStLe : numerical32 (stepSize32 bNew) ≤ 2 / 100) :
    let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
    let ai := admitOp rOps ((stepSizeOp rOps bNew).mul Binary32.one)
    let step := (ai.mul td).mul prevH
    let wNew := (wOld.add step).saturate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
    wNew.Finite ∧
    |numerical32 wNew - numerical32 wOld| ≤
      (2 / 100) * |numerical32 td| * |numerical32 prevH| + 1 / 100000 := by
  dsimp only
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
  have hAiEq : admitOp rOps ((stepSizeOp rOps bNew).mul Binary32.one) = stepSize32 bNew := by
    dsimp only [rOps]
    rw [admitOp_r2a2OpsFor, stepSizeOp_r2a2OpsFor]
    have hM := binary32_rounded_mul (stepSize32 bNew) Binary32.one hStF one32_finite (by
      rw [one32_val, mul_one, abs_of_pos hStPos]; linarith only [hStLe])
    have hV : numerical32 ((stepSize32 bNew).mul Binary32.one) = numerical32 (stepSize32 bNew) := by
      have h1 := binary32_mul_roundNearestEven (stepSize32 bNew) Binary32.one hStF one32_finite hM.1
      rw [one32_val, Rat.cast_one, mul_one, roundNearestEven_exact32 _ hStF] at h1
      exact Rat.cast_injective h1
    rw [admit32_of_finite _ hM.1]
    exact eq_of_numerical32_eq_ne_zero _ _ hM.1 hStF hV (ne_of_gt hStPos)
  rw [hAiEq]
  have hM1 := binary32_rounded_mul (stepSize32 bNew) td hStF hTdF (by
    rw [abs_mul, abs_of_pos hStPos]
    nlinarith only [hStPos, hStLe, hTdB, abs_nonneg (numerical32 td)])
  have hM1R := binary32_mul_relative (stepSize32 bNew) td hStF hTdF hM1.1
  have hM1B : |numerical32 ((stepSize32 bNew).mul td)| ≤ (2 / 100) * |numerical32 td| +
      1 / 1000000 := by
    have hE := abs_le.mp hM1R
    have hP : |numerical32 (stepSize32 bNew) * numerical32 td| ≤ (2 / 100) * |numerical32 td| := by
      rw [abs_mul, abs_of_pos hStPos]
      exact mul_le_mul_of_nonneg_right hStLe (abs_nonneg _)
    have hP4 : |numerical32 (stepSize32 bNew) * numerical32 td| ≤ 1 := by
      linarith only [hP, hTdB]
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * 1 + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2, hP4, hC]
  have hM1B1 : |numerical32 ((stepSize32 bNew).mul td)| ≤ 1 / 10 := by
    linarith only [hM1B, hTdB]
  have hM2 := binary32_rounded_mul ((stepSize32 bNew).mul td) prevH hM1.1 hXi.1 (by
    rw [abs_mul]; nlinarith only [hM1B1, hXi.2, abs_nonneg (numerical32 prevH)])
  have hM2R := binary32_mul_relative ((stepSize32 bNew).mul td) prevH hM1.1 hXi.1 hM2.1
  set step := ((stepSize32 bNew).mul td).mul prevH
  have hStepB : |numerical32 step| ≤ (2 / 100) * |numerical32 td| * |numerical32 prevH| +
      2 / 1000000 := by
    have hE := abs_le.mp hM2R
    have hP : |numerical32 ((stepSize32 bNew).mul td) * numerical32 prevH| ≤
        (2 / 100) * |numerical32 td| * |numerical32 prevH| + 1 / 1000000 := by
      rw [abs_mul]
      have h1 := mul_le_mul_of_nonneg_right hM1B (abs_nonneg (numerical32 prevH))
      nlinarith only [h1, hXi.2, abs_nonneg (numerical32 prevH)]
    have hP1 : |numerical32 ((stepSize32 bNew).mul td) * numerical32 prevH| ≤ 1 := by
      rw [abs_mul]; nlinarith only [hM1B1, hXi.2, abs_nonneg (numerical32 prevH)]
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * 1 + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2, hP1, hC]
  have hStepSmall : |numerical32 step| ≤ 1 / 10 := by
    have hT : (2 / 100 : ℚ) * |numerical32 td| * |numerical32 prevH| ≤ 2 / 100 := by
      nlinarith only [hTdB, hXi.2, abs_nonneg (numerical32 td), abs_nonneg (numerical32 prevH)]
    linarith only [hStepB, hT]
  have hAdd := binary32_rounded_add wOld step hWO.1 hM2.1 (by
    have h1 := abs_le.mp hWO.2; have h2 := abs_le.mp hStepSmall
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2])
  have hAddR := binary32_add_relative wOld step hWO.1 hM2.1 hAdd.1
  have hWbEq : (Acorn.Cslu.Config.forWire w).baseCfg.weightBound = defaultWeightBound := rfl
  have hWbF : defaultWeightBound.Finite := by decide
  have hWbNegF : defaultWeightBound.negate.Finite := by decide
  have hWbV : numerical32 defaultWeightBound = 512 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = 512; norm_num
  have hWbNegV : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hSat := saturate32_exact defaultWeightBound.negate defaultWeightBound (wOld.add step)
    hWbNegF hWbF (by rw [hWbNegV, hWbV]; norm_num)
  rw [hWbEq]
  refine ⟨hSat.1, ?_⟩
  rw [saturate32_val _ _ _ hWbNegF hWbF (by rw [hWbNegV, hWbV]; norm_num) hAdd.1, hWbNegV, hWbV]
  have hE := abs_le.mp hAddR; have hS := abs_le.mp hStepB; have hW := abs_le.mp hWO.2
  have hSumB : |numerical32 wOld + numerical32 step| ≤ 2 := by
    have hSs := abs_le.mp hStepSmall
    rw [abs_le]; constructor <;> linarith only [hW.1, hW.2, hSs.1, hSs.2]
  have hC : (1 : ℚ) / 2 ^ 24 * 2 + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
  have hAddB : |numerical32 (wOld.add step)| ≤ 3 := by
    have hSb := abs_le.mp hSumB
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hSumB, hSb.1, hSb.2, hC]
  have hAddB' := abs_le.mp hAddB
  rw [min_eq_right (by linarith only [hAddB'.2]),
    max_eq_right (by linarith only [hAddB'.1]), abs_le]
  constructor <;> linarith only [hE.1, hE.2, hS.1, hS.2, hSumB, hC]

theorem updateMemHead_betaLoop_detail (w : WireInterface)
    (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    {bLim : ℚ} (hbLim : bLim ≤ -403 / 100)
    (hPaSz : pr.base.action.val * 16 + 16 ≤ mh.betaMem.size)
    (hPrevHF : ∀ i, i < 16 →
      (getB32 pr.prevH i).Finite ∧ |numerical32 (getB32 pr.prevH i)| ≤ 1 / 2)
    (hPrevHOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 pr.prevH i))
    (hBMB : ∀ i, i < 16 →
      (getB32 mh.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ≤ bLim) :
    let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
    let base := pr.base.action.val * 16
    let bRes := (foldNatRecCosted 16 0 (mh.betaMem, .zero, mh.vMem) fun (bArr, acc, vArr) i =>
      let idx := base + i
      let xi := getB32 pr.prevH i
      let (vNew, dB) := computeDb rOps (Acorn.Cslu.Config.forWire w).baseCfg td xi
        (getB32 mh.hMem idx) (getB32 vArr idx)
      let bNew := updateBetaOp rOps (Acorn.Cslu.Config.forWire w).baseCfg .linear
        (getB32 bArr idx) dB
      let term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta
        (setB32 bArr idx bNew, admitOp rOps (acc.add term), setB32 vArr idx vNew)).val
    (updateBlockBetasCosted rOps (Acorn.Cslu.Config.forWire w).baseCfg .linear 16 base
      td pr.prevH mh.betaMem mh.hMem mh.vMem).val =
      (bRes.1, bRes.1, Binary32.one, bRes.2.2) ∧
    (∀ idx, (idx < base ∨ base + 16 ≤ idx) → getB32 bRes.1 idx = getB32 mh.betaMem idx) ∧
    (∀ i, i < 16 →
      (getB32 bRes.1 (base + i)).Finite ∧ -16 ≤ numerical32 (getB32 bRes.1 (base + i)) ∧
      numerical32 (getB32 bRes.1 (base + i)) ≤
        numerical32 (getB32 mh.betaMem (base + i)) + 11 / 100 ∧
      (stepSize32 (getB32 bRes.1 (base + i))).Finite ∧
      0 < numerical32 (stepSize32 (getB32 bRes.1 (base + i))) ∧
      numerical32 (stepSize32 (getB32 bRes.1 (base + i))) ≤ 2 / 100) := by
  dsimp only
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
  set base := pr.base.action.val * 16
  have hBetaLoop : ∀ rem start (bArr : Array Binary32) (eff : Binary32) (vArr : Array Binary32),
      start + rem = 16 → bArr.size = mh.betaMem.size → eff.Finite →
      0 ≤ numerical32 eff → numerical32 eff ≤ ((start + 1) / 2 : Nat) * (6 / 1000 : ℚ) →
      (∀ idx, (idx < base ∨ base + 16 ≤ idx) → getB32 bArr idx = getB32 mh.betaMem idx) →
      (∀ i, start ≤ i → i < 16 → getB32 bArr (base + i) = getB32 mh.betaMem (base + i)) →
      (∀ i, i < start →
        (getB32 bArr (base + i)).Finite ∧ -16 ≤ numerical32 (getB32 bArr (base + i)) ∧
        numerical32 (getB32 bArr (base + i)) ≤
          numerical32 (getB32 mh.betaMem (base + i)) + 11 / 100 ∧
        (stepSize32 (getB32 bArr (base + i))).Finite ∧
        0 < numerical32 (stepSize32 (getB32 bArr (base + i))) ∧
        numerical32 (stepSize32 (getB32 bArr (base + i))) ≤ 2 / 100) →
      let out := (foldNatRecCosted rem start (bArr, eff, vArr) fun (bArr, acc, vArr) i =>
        let idx := base + i
        let xi := getB32 pr.prevH i
        let (vNew, dB) := computeDb rOps (Acorn.Cslu.Config.forWire w).baseCfg td xi
          (getB32 mh.hMem idx) (getB32 vArr idx)
        let bNew := updateBetaOp rOps (Acorn.Cslu.Config.forWire w).baseCfg .linear
          (getB32 bArr idx) dB
        let term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
        CostedWith.op .metaBeta
          (setB32 bArr idx bNew, admitOp rOps (acc.add term), setB32 vArr idx vNew)).val
      out.1.size = mh.betaMem.size ∧ out.2.1.Finite ∧ numerical32 out.2.1 ≤ 5 / 100 ∧
      (∀ idx, (idx < base ∨ base + 16 ≤ idx) → getB32 out.1 idx = getB32 mh.betaMem idx) ∧
      (∀ i, i < 16 →
        (getB32 out.1 (base + i)).Finite ∧ -16 ≤ numerical32 (getB32 out.1 (base + i)) ∧
        numerical32 (getB32 out.1 (base + i)) ≤
          numerical32 (getB32 mh.betaMem (base + i)) + 11 / 100 ∧
        (stepSize32 (getB32 out.1 (base + i))).Finite ∧
        0 < numerical32 (stepSize32 (getB32 out.1 (base + i))) ∧
        numerical32 (stepSize32 (getB32 out.1 (base + i))) ≤ 2 / 100) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum hSz hEF _ hELe hOut _ hPre
      have hE : start = 16 := by omega
      subst hE; unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact ⟨hSz, hEF, hELe.trans (by norm_num), hOut, hPre⟩
    | succ rem ih =>
      intro start bArr eff vArr hSum hSz hEF hE0 hELe hOut hTail hPre
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hOldEq : getB32 bArr (base + start) = getB32 mh.betaMem (base + start) :=
        hTail start le_rfl hStLt
      set xi := getB32 pr.prevH start
      have hIto := computeDb_default_ito_bounded w td xi (getB32 mh.hMem (base + start))
        (getB32 vArr (base + start))
      have hDbEq : computeDb rOps (Acorn.Cslu.Config.forWire w).baseCfg td xi
          (getB32 mh.hMem (base + start)) (getB32 vArr (base + start)) =
          computeDb defaultR2A2CapOps (Acorn.R2A2Cap.Config.forWire w) td xi
            (getB32 mh.hMem (base + start)) (getB32 vArr (base + start)) := by
        dsimp only [rOps]
        rw [computeDb_r2a2OpsFor, csluForWire_baseCfg]
      set dB := (computeDb rOps (Acorn.Cslu.Config.forWire w).baseCfg td xi
        (getB32 mh.hMem (base + start)) (getB32 vArr (base + start))).2
      have hDbF : dB.Finite := by dsimp only [dB]; rw [hDbEq]; exact hIto.1
      have hDbB : |numerical32 dB| ≤ 1 / 10 := by dsimp only [dB]; rw [hDbEq]; exact hIto.2.1
      have hBOld := hBMB start hStLt
      set bNew := updateBetaOp rOps (Acorn.Cslu.Config.forWire w).baseCfg .linear
        (getB32 bArr (base + start)) dB
      have hBNewEq : bNew = updateBeta32 (Acorn.R2A2Cap.Config.forWire w) .linear
          (getB32 mh.betaMem (base + start)) dB := by
        dsimp only [bNew, rOps]; rw [hOldEq, updateBetaOp_r2a2OpsFor, csluForWire_baseCfg]
      have hBUpd := updateBeta32_and_stepSize32_bounds w .linear
        (getB32 mh.betaMem (base + start)) dB
      dsimp only at hBUpd
      rw [← hBNewEq] at hBUpd
      have hBNewLo : -16 ≤ numerical32 bNew := by
        have := hBUpd.2.1
        rwa [forWire_betaMin, defaultBetaMin_val] at this
      have hBNewAdd := binary32_rounded_add (getB32 mh.betaMem (base + start)) dB hBOld.1 hDbF (by
        have h1 := abs_le.mp hDbB
        rw [abs_le]; constructor <;> linarith only [hBOld.2.1, hBOld.2.2, hbLim, h1.1, h1.2])
      have hBNewAddR := binary32_add_relative (getB32 mh.betaMem (base + start)) dB hBOld.1 hDbF
        hBNewAdd.1
      have hBNewHi :
          numerical32 bNew ≤ numerical32 (getB32 mh.betaMem (base + start)) + 11 / 100 := by
        have hEq2 : bNew = ((getB32 mh.betaMem (base + start)).add dB).saturate
            (Acorn.R2A2Cap.Config.forWire w).betaMin
            ((Acorn.R2A2Cap.Config.forWire w).betaMaxOf .linear) := by
          rw [hBNewEq]; unfold updateBeta32
          rw [admit32_of_finite _ hBOld.1, admit32_of_finite _ hDbF]
        rw [hEq2, saturate32_val (Acorn.R2A2Cap.Config.forWire w).betaMin
          ((Acorn.R2A2Cap.Config.forWire w).betaMaxOf .linear)
          ((getB32 mh.betaMem (base + start)).add dB)
          (by rw [forWire_betaMin]; decide)
          (forWire_betaMax_eq_ln_eta w .linear).2.1
          (by rw [forWire_betaMin, defaultBetaMin_val, forWire_betaMaxOf_linear]
              linarith only [etaLin_ln_spec.2.2.1]) hBNewAdd.1, forWire_betaMin, defaultBetaMin_val]
        have h1 := abs_le.mp hBNewAddR; have h2 := abs_le.mp hDbB
        have hS : |numerical32 (getB32 mh.betaMem (base + start)) + numerical32 dB| ≤ 17 := by
          rw [abs_le]; constructor <;> linarith only [hBOld.2.1, hBOld.2.2, hbLim, h2.1, h2.2]
        have hC : (1 : ℚ) / 2 ^ 24 * 17 + 1 / 2 ^ 150 ≤ 1 / 100000 := by norm_num
        exact max_le (by linarith only [hBOld.2.1])
          (min_le_of_right_le (by linarith only [h1.2, h2.2, hS, hC]))
      have hStM := stepSize32_mem_le_two_hundredths_ext w bNew hBUpd.1 hBNewLo
        (hBNewHi.trans (by linarith only [hBOld.2.2, hbLim]))
      have hXi := hPrevHF start hStLt
      set term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
      have hXiSq := binary32_rounded_mul xi xi hXi.1 hXi.1 (by
        rw [abs_mul]; nlinarith only [hXi.2, abs_nonneg (numerical32 xi)])
      have hXiSq0 : 0 ≤ numerical32 (xi.mul xi) := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary32_mul_roundNearestEven xi xi hXi.1 hXi.1 hXiSq.1]
        exact roundNearestEven_nonneg Format.binary32 (mul_self_nonneg _)
      have hXiSqB : numerical32 (xi.mul xi) ≤ 26 / 100 := by
        have hR := binary32_mul_relative xi xi hXi.1 hXi.1 hXiSq.1
        have hP : |numerical32 xi * numerical32 xi| ≤ 1 / 4 := by
          rw [abs_mul]; nlinarith only [hXi.2, abs_nonneg (numerical32 xi)]
        have hP' := abs_le.mp hP; have hE := abs_le.mp hR; linarith only [hE.2, hP, hP'.2]
      have hTM := binary32_rounded_mul (stepSize32 bNew) (xi.mul xi) hStM.1 hXiSq.1 (by
        rw [abs_mul, abs_of_pos hStM.2.1, abs_of_nonneg hXiSq0]
        nlinarith only [hStM.2.1, hStM.2.2, hXiSq0, hXiSqB])
      have hTermEq : term = (stepSize32 bNew).mul (xi.mul xi) := by
        dsimp only [term, rOps]; rw [admitOp_r2a2OpsFor, stepSizeOp_r2a2OpsFor]
        exact admit32_of_finite _ hTM.1
      have hTerm0 : 0 ≤ numerical32 term := by
        rw [hTermEq]; apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary32_mul_roundNearestEven _ _ hStM.1 hXiSq.1 hTM.1]
        exact roundNearestEven_nonneg Format.binary32
          (mul_nonneg (by exact_mod_cast hStM.2.1.le) (by exact_mod_cast hXiSq0))
      have hTermLe : numerical32 term ≤ 55 / 10000 := by
        rw [hTermEq]
        have hR := binary32_mul_relative _ _ hStM.1 hXiSq.1 hTM.1
        have hP : |numerical32 (stepSize32 bNew) * numerical32 (xi.mul xi)| ≤ 52 / 10000 := by
          rw [abs_of_nonneg (mul_nonneg hStM.2.1.le hXiSq0)]
          nlinarith only [hStM.2.1, hStM.2.2, hXiSq0, hXiSqB]
        have hE := abs_le.mp hR; have hP' := abs_le.mp hP; linarith only [hE.2, hP, hP'.2]
      have hEffSmall : numerical32 eff ≤ 5 / 100 := by
        have hCnt : ((start + 1) / 2 : Nat) ≤ 8 := by omega
        have hCntQ : (((start + 1) / 2 : Nat) : ℚ) ≤ 8 := Nat.cast_le.mpr hCnt
        linarith only [hELe, hCntQ]
      have hAccAdd := binary32_rounded_add eff term hEF (by rw [hTermEq]; exact hTM.1) (by
        rw [abs_of_nonneg (by linarith only [hE0, hTerm0])]
        linarith only [hEffSmall, hTermLe])
      have hAccEq : admitOp rOps (eff.add term) = eff.add term := by
        dsimp only [rOps]; rw [admitOp_r2a2OpsFor]; exact admit32_of_finite _ hAccAdd.1
      have hAcc0 : 0 ≤ numerical32 (admitOp rOps (eff.add term)) := by
        rw [hAccEq]; apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary32_add_roundNearestEven eff term hEF
          (by rw [hTermEq]; exact hTM.1) hAccAdd.1]
        exact roundNearestEven_nonneg Format.binary32
          (add_nonneg (by exact_mod_cast hE0) (by exact_mod_cast hTerm0))
      have hAccLe : numerical32 (admitOp rOps (eff.add term)) ≤
          (((start + 1 + 1) / 2 : Nat) : ℚ) * (6 / 1000 : ℚ) := by
        rw [hAccEq]
        by_cases hEv : start % 2 = 0
        · have hR := binary32_add_relative eff term hEF (by rw [hTermEq]; exact hTM.1) hAccAdd.1
          have hE := abs_le.mp hR
          have hB : |numerical32 eff + numerical32 term| ≤ 1 := by
            rw [abs_of_nonneg (by linarith only [hE0, hTerm0])]
            linarith only [hEffSmall, hTermLe]
          have hStep : ((start + 1 + 1) / 2 : Nat) = (start + 1) / 2 + 1 := by omega
          rw [hStep, Nat.cast_add, Nat.cast_one]
          linarith only [hELe, hTermLe, hE.2, hB]
        · have hOdd : start % 2 = 1 := by omega
          have hXi0 := hPrevHOdd start hStLt hOdd
          have hTerm0' : numerical32 term = 0 := by
            rw [hTermEq]
            exact (mul32_zero_right_isZero hStM.1 (mul32_zero_right_isZero hXi.1 hXi0)).2
          have hEq : numerical32 (eff.add term) = numerical32 eff := by
            have h1 := binary32_add_roundNearestEven eff term hEF (by rw [hTermEq]; exact hTM.1)
              hAccAdd.1
            rw [hTerm0', Rat.cast_zero, add_zero, roundNearestEven_exact32 eff hEF] at h1
            exact Rat.cast_injective h1
          have hStep : ((start + 1 + 1) / 2 : Nat) = (start + 1) / 2 := by omega
          rw [hEq, hStep]; exact hELe
      refine ih (start + 1) (setB32 bArr (base + start) bNew) (admitOp rOps (eff.add term)) _
        (by omega) (setB32_size_eq bArr _ _ ▸ hSz) (by rw [hAccEq]; exact hAccAdd.1) hAcc0 hAccLe
        (fun idx hOutIdx => by
          rw [getB32_setB32_ne bArr (base + start) idx _ (by omega)]; exact hOut idx hOutIdx)
        (fun i hi1 hi2 => by
          rw [getB32_setB32_ne bArr (base + start) (base + i) _ (by omega)]
          exact hTail i (by omega) hi2)
        (fun i hi => ?_)
      by_cases hLt : i < start
      · rw [getB32_setB32_ne bArr (base + start) (base + i) _ (by omega)]; exact hPre i hLt
      · have hEq : i = start := by omega
        subst hEq
        rw [getB32_setB32_eq bArr (base + i) _ (by rw [hSz]; omega)]
        exact ⟨hBUpd.1, hBNewLo, hBNewHi, hStM.1, hStM.2.1, hStM.2.2⟩
  have hBRes := hBetaLoop 16 0 mh.betaMem .zero mh.vMem rfl rfl zero32_finite
    (by rw [zero32_val]) (by rw [zero32_val]; norm_num) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  set bRes := (foldNatRecCosted 16 0 (mh.betaMem, .zero, mh.vMem) fun (bArr, acc, vArr) i =>
    let idx := base + i
    let xi := getB32 pr.prevH i
    let (vNew, dB) := computeDb rOps (Acorn.Cslu.Config.forWire w).baseCfg td xi
      (getB32 mh.hMem idx) (getB32 vArr idx)
    let bNew := updateBetaOp rOps (Acorn.Cslu.Config.forWire w).baseCfg .linear
      (getB32 bArr idx) dB
    let term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
    CostedWith.op .metaBeta
      (setB32 bArr idx bNew, admitOp rOps (acc.add term), setB32 vArr idx vNew)).val
  have hMemU : (updateBlockBetasCosted rOps (Acorn.Cslu.Config.forWire w).baseCfg .linear 16 base
      td pr.prevH mh.betaMem mh.hMem mh.vMem).val =
      (bRes.1, bRes.1, Binary32.one, bRes.2.2) := by
    unfold updateBlockBetasCosted foldNatCosted
    rw [costedBind_val, CostedWith.ite_val]
    have hNotLt : ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf .linear).less bRes.2.1 = false := by
      have hEL : (Acorn.Cslu.Config.forWire w).baseCfg.etaOf .linear = defaultEtaLin := rfl
      rw [hEL, numerical32_less _ _ (by decide) hBRes.2.1,
        AcornVerif.Intent.R2A2CapImplementation.Internal.defaultEtaLin_val, decide_eq_false_iff_not]
      linarith only [hBRes.2.2.1]
    rw [ite_eq_right (by rw [hNotLt]; decide), CostedWith.op_val]
  exact ⟨hMemU, hBRes.2.2.2.1, hBRes.2.2.2.2⟩

end AcornVerif.V2.CsluZeroObs
