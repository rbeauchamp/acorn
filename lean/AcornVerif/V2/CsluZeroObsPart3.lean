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

private theorem updateMemHead_coord_step (w : WireInterface) (wOld bNew td prevH : Binary32)
    (hWO : wOld.Finite ∧ |numerical32 wOld| ≤ 1)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hXi : prevH.Finite ∧ |numerical32 prevH| ≤ 1 / 2)
    (hStF : (stepSize32 bNew).Finite)
    (hStPos : 0 < numerical32 (stepSize32 bNew))
    (hStLe : numerical32 (stepSize32 bNew) ≤ 2 / 100) :
    let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
    let ai := admitOp rOps ((stepSizeOp rOps bNew).mul Binary32.one)
    let wNew := (wOld.add ((ai.mul td).mul prevH)).saturate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
    wNew.Finite ∧ |numerical32 wNew - numerical32 wOld| ≤
      (2 / 100) * |numerical32 td| * |numerical32 prevH| + 1 / 100000 := by
  dsimp only
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
  have hAiM := binary32_rounded_mul (stepSize32 bNew) Binary32.one hStF one32_finite (by
    rw [one32_val, mul_one, abs_of_pos hStPos]; linarith only [hStLe])
  have hAiV : numerical32 ((stepSize32 bNew).mul Binary32.one) =
      numerical32 (stepSize32 bNew) := by
    have h1 := binary32_mul_roundNearestEven _ Binary32.one hStF one32_finite hAiM.1
    rw [one32_val, Rat.cast_one, mul_one, roundNearestEven_exact32 _ hStF] at h1
    exact Rat.cast_injective h1
  set ai := admitOp rOps ((stepSizeOp rOps bNew).mul Binary32.one)
  have hAiF : ai.Finite := admit32_finite _
  have hAiEq : numerical32 ai = numerical32 (stepSize32 bNew) := by
    change numerical32 (admit32 ((stepSize32 bNew).mul Binary32.one)) = _
    rw [admit32_of_finite _ hAiM.1]; exact hAiV
  have hAtM := binary32_rounded_mul ai td hAiF hTdF (by
    rw [abs_mul, hAiEq, abs_of_pos hStPos]; nlinarith only [hStPos, hStLe, hTdB])
  have hAtR := binary32_mul_relative ai td hAiF hTdF hAtM.1
  have hAtB : |numerical32 (ai.mul td)| ≤ (2 / 100) * |numerical32 td| + 1 / 1000000 := by
    have hE := abs_le.mp hAtR
    have hP : |numerical32 ai * numerical32 td| ≤ (2 / 100) * |numerical32 td| := by
      rw [abs_mul, hAiEq, abs_of_pos hStPos]
      exact mul_le_mul_of_nonneg_right hStLe (abs_nonneg _)
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * ((2 / 100) * 2) + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;> nlinarith only [hE.1, hE.2, hP, hP'.1, hP'.2, hC, hTdB]
  set step := (ai.mul td).mul prevH
  have hStM := binary32_rounded_mul (ai.mul td) prevH hAtM.1 hXi.1 (by
    rw [abs_mul]; nlinarith only [hAtB, hXi.2, hTdB, abs_nonneg (numerical32 (ai.mul td))])
  have hStR := binary32_mul_relative (ai.mul td) prevH hAtM.1 hXi.1 hStM.1
  have hStB : |numerical32 step| ≤
      (2 / 100) * |numerical32 td| * |numerical32 prevH| + 1 / 200000 := by
    have hE := abs_le.mp hStR
    have hP : |numerical32 (ai.mul td) * numerical32 prevH| ≤
        ((2 / 100) * |numerical32 td| + 1 / 1000000) * |numerical32 prevH| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hAtB (abs_nonneg _)
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * (1 / 20) + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;>
      nlinarith only [hE.1, hE.2, hP, hP'.1, hP'.2, hC, hTdB, hXi.2,
        abs_nonneg (numerical32 td), abs_nonneg (numerical32 prevH)]
  have hS1 : (2 / 100 : ℚ) * |numerical32 td| * |numerical32 prevH| ≤ 1 := by
    nlinarith only [hTdB, hXi.2, abs_nonneg (numerical32 td)]
  have hWAdd := binary32_rounded_add wOld step hWO.1 hStM.1 (by
    have hO := abs_le.mp hWO.2; have hS := abs_le.mp hStB
    rw [abs_le]; constructor <;> linarith only [hO.1, hO.2, hS.1, hS.2, hS1])
  have hWAddR := binary32_add_relative wOld step hWO.1 hStM.1 hWAdd.1
  have hWbCfg : (Acorn.Cslu.Config.forWire w).baseCfg.weightBound = defaultWeightBound := rfl
  have hWbV : numerical32 defaultWeightBound = 512 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = 512; norm_num
  have hWbNV : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  rw [hWbCfg]
  refine ⟨(saturate32_exact defaultWeightBound.negate defaultWeightBound _
    (by decide) (by decide) (by rw [hWbNV, hWbV]; norm_num)).1, ?_⟩
  rw [saturate32_val defaultWeightBound.negate defaultWeightBound _
    (by decide) (by decide) (by rw [hWbNV, hWbV]; norm_num) hWAdd.1, hWbNV, hWbV]
  have hE := abs_le.mp hWAddR; have hS := abs_le.mp hStB; have hO := abs_le.mp hWO.2
  have hSumB : |numerical32 wOld + numerical32 step| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith only [hO.1, hO.2, hS.1, hS.2, hS1]
  have hC : (1 : ℚ) / 2 ^ 24 * 3 + 1 / 2 ^ 150 ≤ 1 / 200000 := by norm_num
  have hAddB : |numerical32 (wOld.add step)| ≤ 4 := by
    have hSumB' := abs_le.mp hSumB
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hSumB'.1, hSumB'.2, hSumB, hC]
  have hAddB' := abs_le.mp hAddB
  rw [min_eq_right (by linarith only [hAddB'.2]),
    max_eq_right (by linarith only [hAddB'.1]), abs_le]
  constructor <;> linarith only [hE.1, hE.2, hS.1, hS.2, hSumB, hC]

theorem updateMemHead_zeroObs_detail_of (w : WireInterface)
    (hd : Acorn.R2A2Cap.ReadoutParams) (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    {bLim : ℚ} (hbLim : bLim ≤ -403 / 100)
    (hBMSize : mh.betaMem.size = w.iface.maxActions.word.toNat * 16)
    (hWMSize : mh.wMem.size = w.iface.maxActions.word.toNat * 16)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hPrevHF : ∀ i, i < 16 →
      (getB32 pr.prevH i).Finite ∧ |numerical32 (getB32 pr.prevH i)| ≤ 1 / 2)
    (hPrevHOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 pr.prevH i))
    (hBMB : ∀ i, i < 16 →
      (getB32 mh.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ≤ bLim)
    (hWMB : ∀ i, i < 16 →
      (getB32 mh.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤ 1) :
    let mh' := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) hd mh pr td).val.2
    (∀ a : Fin w.iface.maxActions.word.toNat, a ≠ pr.base.action → ∀ i, i < 16 →
      getB32 mh'.wMem (a.val * 16 + i) = getB32 mh.wMem (a.val * 16 + i) ∧
      getB32 mh'.betaMem (a.val * 16 + i) = getB32 mh.betaMem (a.val * 16 + i)) ∧
    (∀ i, i < 16 →
      (getB32 mh'.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh'.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh'.betaMem (pr.base.action.val * 16 + i)) ≤
        numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) + 11 / 100 ∧
      (getB32 mh'.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh'.wMem (pr.base.action.val * 16 + i)) -
        numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤
        (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000) := by
  unfold Acorn.Cslu.updateReadoutCsluCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  have hPaLt : pr.base.action.val < w.iface.maxActions.word.toNat := pr.base.action.isLt
  have hPaSz : pr.base.action.val * 16 + 16 ≤ mh.betaMem.size := by
    rw [hBMSize]; have : (pr.base.action.val + 1) * 16 ≤ w.iface.maxActions.word.toNat * 16 :=
      Nat.mul_le_mul_right 16 (by omega)
    linarith
  have hPaWSz : pr.base.action.val * 16 + 16 ≤ mh.wMem.size := by
    rw [hWMSize]; have : (pr.base.action.val + 1) * 16 ≤ w.iface.maxActions.word.toNat * 16 :=
      Nat.mul_le_mul_right 16 (by omega)
    linarith
  rw [hCfgM]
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
      intro start _ _ _ hSum hSz hEF hE0 hELe hOut _ hPre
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
        have := abs_le.mp hDbB; rw [abs_le]; constructor <;> linarith [hBOld.2.1, hBOld.2.2])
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
              linarith [etaLin_ln_spec.2.2.1]) hBNewAdd.1, forWire_betaMin, defaultBetaMin_val]
        have h1 := abs_le.mp hBNewAddR; have h2 := abs_le.mp hDbB
        have hS : |numerical32 (getB32 mh.betaMem (base + start)) + numerical32 dB| ≤ 17 := by
          rw [abs_le]; constructor <;> linarith [hBOld.2.1, hBOld.2.2]
        have hC : (1 : ℚ) / 2 ^ 24 * 17 + 1 / 2 ^ 150 ≤ 1 / 100000 := by norm_num
        exact max_le (by linarith [hBOld.2.1]) (min_le_of_right_le (by linarith))
      have hStM := stepSize32_mem_le_two_hundredths_ext w bNew hBUpd.1 hBNewLo
        (hBNewHi.trans (by linarith [hBOld.2.2, hbLim]))
      have hXi := hPrevHF start hStLt
      set term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
      have hXiSq := binary32_rounded_mul xi xi hXi.1 hXi.1 (by
        rw [abs_mul]; nlinarith [hXi.2, abs_nonneg (numerical32 xi)])
      have hXiSq0 : 0 ≤ numerical32 (xi.mul xi) := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary32_mul_roundNearestEven xi xi hXi.1 hXi.1 hXiSq.1]
        exact roundNearestEven_nonneg Format.binary32 (mul_self_nonneg _)
      have hXiSqB : numerical32 (xi.mul xi) ≤ 26 / 100 := by
        have hR := binary32_mul_relative xi xi hXi.1 hXi.1 hXiSq.1
        have hP : |numerical32 xi * numerical32 xi| ≤ 1 / 4 := by
          rw [abs_mul]; nlinarith [hXi.2, abs_nonneg (numerical32 xi)]
        have hP' := abs_le.mp hP; have hE := abs_le.mp hR; linarith
      have hStepEq : stepSizeOp rOps bNew = stepSize32 bNew :=
        stepSizeOp_r2a2OpsFor (Acorn.Cslu.Config.forWire w) bNew
      have hTM := binary32_rounded_mul (stepSize32 bNew) (xi.mul xi) hStM.1 hXiSq.1 (by
        rw [abs_mul, abs_of_pos hStM.2.1, abs_of_nonneg hXiSq0]; nlinarith [hStM.2.2, hXiSqB])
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
          rw [abs_of_nonneg (mul_nonneg hStM.2.1.le hXiSq0)]; nlinarith [hStM.2.2, hXiSqB]
        have hE := abs_le.mp hR; have hP' := abs_le.mp hP; linarith
      have hEffSmall : numerical32 eff ≤ 5 / 100 := by
        have hCnt : ((start + 1) / 2 : Nat) ≤ 8 := by omega
        have hCntQ : (((start + 1) / 2 : Nat) : ℚ) ≤ 8 := Nat.cast_le.mpr hCnt
        nlinarith [hELe, hCntQ]
      have hAccAdd := binary32_rounded_add eff term hEF (by rw [hTermEq]; exact hTM.1) (by
        rw [abs_of_nonneg (by linarith)]; linarith)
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
            rw [abs_of_nonneg (by linarith)]; linarith
          have hStep : ((start + 1 + 1) / 2 : Nat) = (start + 1) / 2 + 1 := by omega
          rw [hStep, Nat.cast_add, Nat.cast_one]
          linarith [hELe, hTermLe, hE.2, hB]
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
      linarith [hBRes.2.2.1]
    rw [ite_eq_right (by rw [hNotLt]; decide), CostedWith.op_val]
  rw [hMemU]; dsimp only
  have hWLoop : ∀ rem start (wArr hArr : Array Binary32),
      start + rem = 16 → wArr.size = mh.wMem.size →
      (∀ idx, (idx < base ∨ base + 16 ≤ idx) → getB32 wArr idx = getB32 mh.wMem idx) →
      (∀ i, start ≤ i → i < 16 → getB32 wArr (base + i) = getB32 mh.wMem (base + i)) →
      (∀ i, i < start →
        (getB32 wArr (base + i)).Finite ∧
        |numerical32 (getB32 wArr (base + i)) - numerical32 (getB32 mh.wMem (base + i))| ≤
          (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000) →
      let out := (foldNatRecCosted rem start (wArr, hArr) fun (wArr, hArr) i =>
        let idx := base + i
        let xi := getB32 pr.prevH i
        let ai := admitOp rOps ((stepSizeOp rOps (getB32 bRes.1 idx)).mul Binary32.one)
        let step := (ai.mul td).mul xi
        let wNew := ((getB32 wArr idx).add step).saturate
          (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
          (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
        let decay := clampNonnegOp rOps (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 hArr idx).mul decay).add step).saturate
          (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
          (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
        CostedWith.op .weightUpdate (setB32 wArr idx wNew, setB32 hArr idx hNew)).val
      (∀ idx, (idx < base ∨ base + 16 ≤ idx) → getB32 out.1 idx = getB32 mh.wMem idx) ∧
      (∀ i, i < 16 →
        (getB32 out.1 (base + i)).Finite ∧
        |numerical32 (getB32 out.1 (base + i)) - numerical32 (getB32 mh.wMem (base + i))| ≤
          (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ hSum _ hOut _ hPre
      have hE : start = 16 := by omega
      subst hE; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hOut, hPre⟩
    | succ rem ih =>
      intro start wArr hArr hSum hSz hOut hTail hPre
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hOldEq := hTail start le_rfl hStLt
      have hBi := hBRes.2.2.2.2 start hStLt
      have hStep := updateMemHead_coord_step w (getB32 mh.wMem (base + start))
        (getB32 bRes.1 (base + start)) td (getB32 pr.prevH start)
        (hWMB start hStLt) hTdF hTdB (hPrevHF start hStLt)
        hBi.2.2.2.1 hBi.2.2.2.2.1 hBi.2.2.2.2.2
      dsimp only at hStep
      set xi := getB32 pr.prevH start
      set ai := admitOp rOps ((stepSizeOp rOps (getB32 bRes.1 (base + start))).mul Binary32.one)
      set step := (ai.mul td).mul xi
      set wNew := ((getB32 wArr (base + start)).add step).saturate
        (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
        (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
      set decay := clampNonnegOp rOps (Binary32.one.sub (ai.mul (xi.mul xi)))
      set hNew := (((getB32 hArr (base + start)).mul decay).add step).saturate
        (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
        (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
      refine ih (start + 1) (setB32 wArr (base + start) wNew) (setB32 hArr (base + start) hNew)
        (by omega) (setB32_size_eq wArr _ _ ▸ hSz)
        (fun idx hOutIdx => by
          rw [getB32_setB32_ne wArr (base + start) idx wNew (by omega)]; exact hOut idx hOutIdx)
        (fun i hi1 hi2 => by
          rw [getB32_setB32_ne wArr (base + start) (base + i) wNew (by omega)]
          exact hTail i (by omega) hi2)
        (fun i hi => ?_)
      by_cases hLt : i < start
      · rw [getB32_setB32_ne wArr (base + start) (base + i) wNew (by omega)]; exact hPre i hLt
      · have hEq : i = start := by omega
        subst hEq
        rw [getB32_setB32_eq wArr (base + i) wNew (by rw [hSz]; omega)]
        dsimp only [wNew]; rw [hOldEq]
        exact hStep
  have hWRes := hWLoop 16 0 mh.wMem mh.hMem rfl rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  unfold updateWeightSliceCosted foldNatCosted
  refine ⟨fun a hNe i hi => ?_, fun i hi => ?_⟩
  · have hOutIdx : a.val * 16 + i < base ∨ base + 16 ≤ a.val * 16 + i := by
      have hVNe : a.val ≠ pr.base.action.val := fun h => hNe (Fin.ext h)
      dsimp only [base]; omega
    exact ⟨hWRes.1 _ hOutIdx, hBRes.2.2.2.1 _ hOutIdx⟩
  · have hBi := hBRes.2.2.2.2 i hi
    have hWi := hWRes.2 i hi
    exact ⟨hBi.1, hBi.2.1, hBi.2.2.1, hWi.1, hWi.2⟩

theorem updateMemHead_zeroObs_detail (w : WireInterface)
    (hd : Acorn.R2A2Cap.ReadoutParams) (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hBMSize : mh.betaMem.size = w.iface.maxActions.word.toNat * 16)
    (hWMSize : mh.wMem.size = w.iface.maxActions.word.toNat * 16)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hPrevHF : ∀ i, i < 16 →
      (getB32 pr.prevH i).Finite ∧ |numerical32 (getB32 pr.prevH i)| ≤ 1 / 2)
    (hPrevHOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 pr.prevH i))
    (hBMB : ∀ i, i < 16 →
      (getB32 mh.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ≤ -411 / 100)
    (hWMB : ∀ i, i < 16 →
      (getB32 mh.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤ 1) :
    let mh' := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) hd mh pr td).val.2
    (∀ a : Fin w.iface.maxActions.word.toNat, a ≠ pr.base.action → ∀ i, i < 16 →
      getB32 mh'.wMem (a.val * 16 + i) = getB32 mh.wMem (a.val * 16 + i) ∧
      getB32 mh'.betaMem (a.val * 16 + i) = getB32 mh.betaMem (a.val * 16 + i)) ∧
    (∀ i, i < 16 →
      (getB32 mh'.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh'.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh'.betaMem (pr.base.action.val * 16 + i)) ≤
        numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) + 11 / 100 ∧
      (getB32 mh'.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh'.wMem (pr.base.action.val * 16 + i)) -
        numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤
        (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000) :=
  updateMemHead_zeroObs_detail_of w hd mh pr td (bLim := -411 / 100) (by norm_num)
    hBMSize hWMSize hTdF hTdB hPrevHF hPrevHOdd hBMB hWMB

end AcornVerif.V2.CsluZeroObs
