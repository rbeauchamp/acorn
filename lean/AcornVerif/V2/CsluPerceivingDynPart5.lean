module

public import AcornVerif.V2.CsluZeroObsPart2a1
public import AcornVerif.V2.CsluPerceivingDynPart1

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

theorem updateMemHead_perc_detail
    (hd : Acorn.R2A2Cap.ReadoutParams) (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord 2) (td : Binary32)
    (hBMSize : mh.betaMem.size = 32) (hWMSize : mh.wMem.size = 32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hPrevHF : ∀ i, i < 16 →
      (getB32 pr.prevH i).Finite ∧ |numerical32 (getB32 pr.prevH i)| ≤ 1 / 10)
    (hBMB : ∀ i, i < 16 →
      (getB32 mh.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ≤ -411 / 100)
    (hWMB : ∀ i, i < 16 →
      (getB32 mh.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤ 1) :
    let mh' := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) hd mh pr td).val.2
    mh'.wMem.size = 32 ∧ mh'.betaMem.size = 32 ∧
    (∀ a : Fin 2, a ≠ pr.base.action → ∀ i, i < 16 →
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
        (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000 ∧
      (getB32 pr.prevH i = .zero →
        numerical32 (getB32 mh'.wMem (pr.base.action.val * 16 + i)) =
          numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i)) ∧
        (getB32 mh.wMem (pr.base.action.val * 16 + i) = .zero →
          getB32 mh'.wMem (pr.base.action.val * 16 + i) = .zero))) := by
  dsimp only
  unfold Acorn.Cslu.updateReadoutCsluCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hCfgM : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).memUnits = 16 := rfl
  have hPaLt : pr.base.action.val < 2 := pr.base.action.isLt
  have hPaSz : pr.base.action.val * 16 + 16 ≤ mh.betaMem.size := by rw [hBMSize]; omega
  have hPaWSz : pr.base.action.val * 16 + 16 ≤ mh.wMem.size := by rw [hWMSize]; omega
  rw [hCfgM]
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
  set base := pr.base.action.val * 16
  have hBetaLoop : ∀ (rem start : Nat) (bArr : Array Binary32) (eff : Binary32)
      (vArr : Array Binary32),
      start + rem = 16 → bArr.size = 32 → eff.Finite →
      0 ≤ numerical32 eff → numerical32 eff ≤ (start : ℚ) * (1 / 1000) →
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
        let (vNew, dB) := computeDb rOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg td xi
          (getB32 mh.hMem idx) (getB32 vArr idx)
        let bNew := updateBetaOp rOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg .linear
          (getB32 bArr idx) dB
        let term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
        CostedWith.op .metaBeta
          (setB32 bArr idx bNew, admitOp rOps (acc.add term), setB32 vArr idx vNew)).val
      out.1.size = 32 ∧ out.2.1.Finite ∧ numerical32 out.2.1 ≤ 5 / 100 ∧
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
      have hBOldEq := hTail start le_rfl (by omega)
      have hBM := hBMB start (by omega)
      have hXi := hPrevHF start (by omega)
      have hDb := computeDb_default_ito_bounded perceivingProbeWireInterface td
        (getB32 pr.prevH start) (getB32 mh.hMem (base + start)) (getB32 vArr (base + start))
      have hCfgBase := cslu_perc_cfg_base
      have hDbB : (computeDb rOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg td
          (getB32 pr.prevH start) (getB32 mh.hMem (base + start))
          (getB32 vArr (base + start))).2.Finite ∧
          |numerical32 (computeDb rOps
            (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg td
            (getB32 pr.prevH start) (getB32 mh.hMem (base + start))
            (getB32 vArr (base + start))).2| ≤ 1 / 10 := by
        rw [r2a2OpsFor_computeDb, hCfgBase]; exact ⟨hDb.1, hDb.2.1⟩
      set bNew := updateBetaOp rOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg .linear
        (getB32 bArr (base + start))
        (computeDb rOps (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg td
          (getB32 pr.prevH start) (getB32 mh.hMem (base + start))
          (getB32 vArr (base + start))).2
      have hBNProps : bNew.Finite ∧ -16 ≤ numerical32 bNew ∧
          numerical32 bNew ≤ numerical32 (getB32 mh.betaMem (base + start)) + 11 / 100 ∧
          (stepSize32 bNew).Finite ∧ 0 < numerical32 (stepSize32 bNew) ∧
          numerical32 (stepSize32 bNew) ≤ 2 / 100 := by
        set dB := (computeDb rOps (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
          td (getB32 pr.prevH start) (getB32 mh.hMem (base + start))
          (getB32 vArr (base + start))).2
        have hEqB : bNew = updateBeta32 (Acorn.R2A2Cap.Config.forWire perceivingProbeWireInterface)
            .linear (getB32 mh.betaMem (base + start)) dB := by
          dsimp only [bNew, dB]; rw [r2a2OpsFor_updateBetaOp, hCfgBase, hBOldEq]; rfl
        have hUp := updateBeta32_and_stepSize32_bounds perceivingProbeWireInterface .linear
          (getB32 mh.betaMem (base + start)) dB
        dsimp only at hUp; rw [← hEqB] at hUp
        have hBMinEq : (Acorn.R2A2Cap.Config.forWire perceivingProbeWireInterface).betaMin =
            defaultBetaMin := cfgForWire_betaMin perceivingProbeWireInterface
        have hBMaxEq : (Acorn.R2A2Cap.Config.forWire perceivingProbeWireInterface).betaMaxOf
            .linear = r2a2BetaLinMaxConst := by
          unfold Config.betaMaxOf; exact cfgForWire_betaMaxLin perceivingProbeWireInterface
        have hBMinV : numerical32 defaultBetaMin = -16 := by
          change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num
        have hBNewLo : -16 ≤ numerical32 bNew := by
          have := hUp.2.1; rwa [hBMinEq, hBMinV] at this
        have hBNewAdd := binary32_rounded_add (getB32 mh.betaMem (base + start)) dB hBM.1 hDbB.1
          (by have := abs_le.mp hDbB.2
              rw [abs_le]; constructor <;> linarith only [hBM.2.1, hBM.2.2, this.1, this.2])
        have hBNewAddR := binary32_add_relative (getB32 mh.betaMem (base + start)) dB hBM.1 hDbB.1
          hBNewAdd.1
        have hBNewHi :
            numerical32 bNew ≤ numerical32 (getB32 mh.betaMem (base + start)) + 11 / 100 := by
          have hEq2 : bNew = ((getB32 mh.betaMem (base + start)).add dB).saturate
              defaultBetaMin r2a2BetaLinMaxConst := by
            rw [hEqB]; unfold updateBeta32
            rw [admit32_of_finite _ hBM.1, admit32_of_finite _ hDbB.1, hBMinEq, hBMaxEq]
          have hMinLeMax : numerical32 defaultBetaMin ≤ numerical32 r2a2BetaLinMaxConst := by
            rw [← hBMinEq, ← hBMaxEq]; exact hUp.2.1.trans hUp.2.2.1
          rw [hEq2, saturate32_val _ _ _ (by decide) (by decide) hMinLeMax hBNewAdd.1, hBMinV]
          have h1 := abs_le.mp hBNewAddR; have h2 := abs_le.mp hDbB.2
          have hS : |numerical32 (getB32 mh.betaMem (base + start)) + numerical32 dB| ≤ 17 := by
            rw [abs_le]; constructor <;> linarith only [hBM.2.1, hBM.2.2, h2.1, h2.2]
          have hC : (1 : ℚ) / 2 ^ 24 * 17 + 1 / 2 ^ 150 ≤ 1 / 100000 := by norm_num
          exact max_le (by linarith only [hBM.2.1])
            (min_le_of_right_le (by linarith only [h1.2, h2.2, hS, hC]))
        have hSt2 := stepSize32_mem_le_two_hundredths_ext perceivingProbeWireInterface bNew hUp.1
          hBNewLo (by linarith only [hBNewHi, hBM.2.2])
        exact ⟨hUp.1, hBNewLo, hBNewHi, hSt2.1, hSt2.2.1, hSt2.2.2⟩
      have hX2 := b32_mul_rel (getB32 pr.prevH start) (getB32 pr.prevH start) hXi.1 hXi.1 (by
        rw [abs_mul]; nlinarith only [hXi.2, abs_nonneg (numerical32 (getB32 pr.prevH start))])
      have hX2NN : 0 ≤ numerical32 ((getB32 pr.prevH start).mul (getB32 pr.prevH start)) := by
        have hR := binary32_mul_roundNearestEven _ _ hXi.1 hXi.1 hX2.1
        exact (Rat.cast_nonneg (K := ℝ)).mp
          (hR ▸ roundNearestEven_nonneg _root_.Float.Model.Format.binary32
            (mul_self_nonneg _))
      set x2 := (getB32 pr.prevH start).mul (getB32 pr.prevH start)
      have hX2Hi : numerical32 x2 ≤ 2 / 100 := by
        have h1 := (abs_le.mp hX2.2).2
        have h2 := abs_le.mp hXi.2
        nlinarith only [h1, h2.1, h2.2]
      have hTermM := b32_mul_rel (stepSize32 bNew) x2 hBNProps.2.2.2.1 hX2.1 (by
        rw [abs_mul, abs_of_pos hBNProps.2.2.2.2.1, abs_of_nonneg hX2NN]
        nlinarith only [hBNProps.2.2.2.2.2, hX2Hi, hBNProps.2.2.2.2.1, hX2NN])
      set term := (stepSize32 bNew).mul x2
      have hTermNN : 0 ≤ numerical32 term := by
        have hR := binary32_mul_roundNearestEven (stepSize32 bNew) x2 hBNProps.2.2.2.1 hX2.1
          hTermM.1
        have hP : (0 : ℝ) ≤ (numerical32 (stepSize32 bNew) : ℝ) * (numerical32 x2 : ℝ) :=
          mul_nonneg (by exact_mod_cast hBNProps.2.2.2.2.1.le) (by exact_mod_cast hX2NN)
        exact (Rat.cast_nonneg (K := ℝ)).mp
          (hR ▸ roundNearestEven_nonneg _root_.Float.Model.Format.binary32 hP)
      have hTermHi : numerical32 term ≤ 5 / 10000 := by
        have h1 := (abs_le.mp hTermM.2).2
        nlinarith only [h1, hBNProps.2.2.2.2.2, hX2Hi, hBNProps.2.2.2.2.1, hX2NN]
      have hStLe : (start : ℚ) ≤ 16 := by exact_mod_cast (by omega : start ≤ 16)
      have hAccA := b32_add_rel eff term hEF hTermM.1 (by
        rw [abs_of_nonneg (by linarith only [hE0, hTermNN])]; linarith only [hELe, hStLe, hTermHi])
      have hAccNN : 0 ≤ numerical32 (eff.add term) := by
        have hR := binary32_add_roundNearestEven eff term hEF hTermM.1 hAccA.1
        have hP : (0 : ℝ) ≤ (numerical32 eff : ℝ) + (numerical32 term : ℝ) := by
          have h1 : (0 : ℝ) ≤ (numerical32 eff : ℝ) := by exact_mod_cast hE0
          have h2 : (0 : ℝ) ≤ (numerical32 term : ℝ) := by exact_mod_cast hTermNN
          linarith
        exact (Rat.cast_nonneg (K := ℝ)).mp
          (hR ▸ roundNearestEven_nonneg _root_.Float.Model.Format.binary32 hP)
      have hAdTerm : admitOp rOps ((stepSizeOp rOps bNew).mul x2) = term := by
        rw [r2a2OpsFor_admitOp, r2a2OpsFor_stepSizeOp]; exact admitOp_eq_self _ hTermM.1
      have hAdAcc : admitOp rOps (eff.add term) = eff.add term := by
        rw [r2a2OpsFor_admitOp]; exact admitOp_eq_self _ hAccA.1
      rw [hAdTerm, hAdAcc]
      refine ih (start + 1) _ _ _ (by omega) (by rw [setB32_size_eq, hSz]) hAccA.1 hAccNN ?_
        (fun idx hOutIdx => by
          rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hOut idx hOutIdx)
        (fun i hi1 hi2 => by
          rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hTail i (by omega) hi2)
        (fun i hi => ?_)
      · have h1 := (abs_le.mp hAccA.2).2
        have hCast : ((start + 1 : Nat) : ℚ) = (start : ℚ) + 1 := by push_cast; ring
        rw [hCast]; linarith only [h1, hELe, hTermHi]
      · by_cases hE : i = start
        · subst hE; rw [getB32_setB32_eq _ _ _ (by omega)]; exact hBNProps
        · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hPre i (by omega)
  have hBL := hBetaLoop 16 0 mh.betaMem Binary32.zero mh.vMem rfl hBMSize b32_zero_fin
    (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  set bl := (foldNatRecCosted 16 0 (mh.betaMem, Binary32.zero, mh.vMem) fun (bArr, acc, vArr) i =>
    let idx := base + i
    let xi := getB32 pr.prevH i
    let (vNew, dB) := computeDb rOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg td xi
      (getB32 mh.hMem idx) (getB32 vArr idx)
    let bNew := updateBetaOp rOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg .linear
      (getB32 bArr idx) dB
    let term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
    CostedWith.op .metaBeta
      (setB32 bArr idx bNew, admitOp rOps (acc.add term), setB32 vArr idx vNew)).val
  have hMemU : (updateBlockBetasCosted rOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg .linear 16 base
      td pr.prevH mh.betaMem mh.hMem mh.vMem).val =
      (bl.1, bl.1, Binary32.one, bl.2.2) := by
    unfold updateBlockBetasCosted foldNatCosted
    rw [costedBind_val, CostedWith.ite_val]
    have hEtaEq : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.etaOf .linear =
        defaultEtaLin := rfl
    have hNoCap : ((Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.etaOf
        .linear).less bl.2.1 = false := by
      rw [hEtaEq, numerical32_less _ _ defaultEtaLin_fin hBL.2.1, defaultEtaLin_num,
        decide_eq_false_iff_not]
      linarith only [hBL.2.2.1]
    rw [hNoCap, ite_eq_right Bool.false_ne_true, CostedWith.op_val]
  rw [hMemU]; dsimp only
  have hWL : ∀ (rem start : Nat) (wArr hArr : Array Binary32), start + rem = 16 → wArr.size = 32 →
      (∀ idx, (idx < base ∨ base + 16 ≤ idx) → getB32 wArr idx = getB32 mh.wMem idx) →
      (∀ i, start ≤ i → i < 16 → getB32 wArr (base + i) = getB32 mh.wMem (base + i)) →
      (∀ i, i < start → (getB32 wArr (base + i)).Finite ∧
        |numerical32 (getB32 wArr (base + i)) - numerical32 (getB32 mh.wMem (base + i))| ≤
          (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000 ∧
        (getB32 pr.prevH i = .zero →
          numerical32 (getB32 wArr (base + i)) = numerical32 (getB32 mh.wMem (base + i)) ∧
          (getB32 mh.wMem (base + i) = .zero → getB32 wArr (base + i) = .zero))) →
      let out := (foldNatRecCosted rem start (wArr, hArr) fun (wArr, hArr) i =>
        let idx := base + i
        let xi := getB32 pr.prevH i
        let a := admitOp rOps ((stepSizeOp rOps (getB32 bl.1 idx)).mul Binary32.one)
        let step := (a.mul td).mul xi
        let wNew := ((getB32 wArr idx).add step).saturate
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.weightBound.negate
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.weightBound
        let hNew := (((getB32 hArr idx).mul
          (clampNonneg32 (Binary32.one.sub (a.mul (xi.mul xi))))).add step).saturate
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.weightBound.negate
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.weightBound
        CostedWith.op .weightUpdate (setB32 wArr idx wNew, setB32 hArr idx hNew)).val
      out.1.size = 32 ∧
      (∀ idx, (idx < base ∨ base + 16 ≤ idx) → getB32 out.1 idx = getB32 mh.wMem idx) ∧
      (∀ i, i < 16 → (getB32 out.1 (base + i)).Finite ∧
        |numerical32 (getB32 out.1 (base + i)) - numerical32 (getB32 mh.wMem (base + i))| ≤
          (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000 ∧
        (getB32 pr.prevH i = .zero →
          numerical32 (getB32 out.1 (base + i)) = numerical32 (getB32 mh.wMem (base + i)) ∧
          (getB32 mh.wMem (base + i) = .zero → getB32 out.1 (base + i) = .zero))) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ hSum hSz hOut _ hPre
      have : start = 16 := by omega
      subst this; unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact ⟨hSz, hOut, hPre⟩
    | succ rem ih =>
      intro start wArr hArr hSum hSz hOut hTail hPre
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hBi := hBL.2.2.2.2 start (by omega)
      have hXi := hPrevHF start (by omega)
      have hWOld := hWMB start (by omega)
      have hWOldEq := hTail start le_rfl (by omega)
      have hAM := b32_mul_rel (stepSize32 (getB32 bl.1 (base + start))) Binary32.one
        hBi.2.2.2.1 b32_one_fin (by
          rw [abs_mul, b32_one_num, abs_one, mul_one, abs_of_pos hBi.2.2.2.2.1]
          linarith only [hBi.2.2.2.2.2])
      have hAVal : numerical32 ((stepSize32 (getB32 bl.1 (base + start))).mul Binary32.one) =
          numerical32 (stepSize32 (getB32 bl.1 (base + start))) := by
        have hR := binary32_mul_roundNearestEven _ _ hBi.2.2.2.1 b32_one_fin hAM.1
        rw [b32_one_num, Rat.cast_one, mul_one, roundNearestEven_exact32 _ hBi.2.2.2.1] at hR
        exact Rat.cast_injective hR
      have hAdA : admitOp rOps ((stepSizeOp rOps (getB32 bl.1 (base + start))).mul Binary32.one) =
          (stepSize32 (getB32 bl.1 (base + start))).mul Binary32.one := by
        rw [r2a2OpsFor_admitOp, r2a2OpsFor_stepSizeOp]; exact admitOp_eq_self _ hAM.1
      set a := (stepSize32 (getB32 bl.1 (base + start))).mul Binary32.one
      have hAB : |numerical32 a| ≤ 2 / 100 := by
        rw [hAVal, abs_of_pos hBi.2.2.2.2.1]; exact hBi.2.2.2.2.2
      have hAT := b32_mul_rel a td hAM.1 hTdF (by
        rw [abs_mul]
        nlinarith only [hAB, hTdB, abs_nonneg (numerical32 a), abs_nonneg (numerical32 td)])
      have hATB : |numerical32 (a.mul td)| ≤ (2 / 100) * |numerical32 td| + 1 / 1000000 := by
        have h1 := abs_sub_abs_le_abs_sub (numerical32 (a.mul td)) (numerical32 a * numerical32 td)
        rw [abs_mul] at h1
        have h2 : |numerical32 a| * |numerical32 td| ≤ (2 / 100) * |numerical32 td| :=
          mul_le_mul_of_nonneg_right hAB (abs_nonneg _)
        linarith only [h1, hAT.2, h2]
      have hStp := b32_mul_rel (a.mul td) (getB32 pr.prevH start) hAT.1 hXi.1 (by
        rw [abs_mul]
        nlinarith only [hATB, hTdB, hXi.2, abs_nonneg (numerical32 (a.mul td)),
          abs_nonneg (numerical32 (getB32 pr.prevH start))])
      have hStpB : |numerical32 ((a.mul td).mul (getB32 pr.prevH start))| ≤
          (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH start)| + 5 / 1000000 := by
        have h1 := abs_sub_abs_le_abs_sub (numerical32 ((a.mul td).mul (getB32 pr.prevH start)))
          (numerical32 (a.mul td) * numerical32 (getB32 pr.prevH start))
        rw [abs_mul] at h1
        have h2 : |numerical32 (a.mul td)| * |numerical32 (getB32 pr.prevH start)| ≤
            ((2 / 100) * |numerical32 td| + 1 / 1000000) *
              |numerical32 (getB32 pr.prevH start)| :=
          mul_le_mul_of_nonneg_right hATB (abs_nonneg _)
        nlinarith only [h1, hStp.2, h2, hXi.2, abs_nonneg (numerical32 (getB32 pr.prevH start))]
      set stp := (a.mul td).mul (getB32 pr.prevH start)
      have hWAdd := b32_add_rel (getB32 mh.wMem (base + start)) stp hWOld.1 hStp.1 (by
        have hTri := abs_add_le (numerical32 (getB32 mh.wMem (base + start))) (numerical32 stp)
        nlinarith only [hTri, hWOld.2, hStpB, hTdB, hXi.2,
          abs_nonneg (numerical32 td), abs_nonneg (numerical32 (getB32 pr.prevH start))])
      have hWAddB : |numerical32 ((getB32 mh.wMem (base + start)).add stp)| ≤ 2 := by
        have h1 := abs_le.mp hWAdd.2; have h2 := abs_le.mp hWOld.2; have h3 := abs_le.mp hStpB
        have h4 : (2 / 100 : ℚ) * |numerical32 td| *
            |numerical32 (getB32 pr.prevH start)| ≤ 1 / 10 := by
          nlinarith only [hTdB, hXi.2, abs_nonneg (numerical32 td),
            abs_nonneg (numerical32 (getB32 pr.prevH start))]
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4]
      have hSat : ((getB32 mh.wMem (base + start)).add stp).saturate
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.weightBound.negate
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.weightBound =
          (getB32 mh.wMem (base + start)).add stp :=
        saturate_weightBound_id ((getB32 mh.wMem (base + start)).add stp) hWAdd.1
          (hWAddB.trans (by norm_num))
      rw [hAdA, hWOldEq, hSat]
      refine ih (start + 1) _ _ (by omega) (by rw [setB32_size_eq, hSz])
        (fun idx hOutIdx => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hOut idx hOutIdx)
        (fun i hi1 hi2 => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hTail i (by omega) hi2)
        (fun i hi => ?_)
      by_cases hE : i = start
      · subst hE; rw [getB32_setB32_eq _ _ _ (by omega)]
        refine ⟨hWAdd.1, ?_, fun hX0 => ?_⟩
        · have h1 := abs_le.mp hWAdd.2; have h2 := abs_le.mp hStpB
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
        · dsimp only [stp]; rw [hX0]
          have hZ := b32_mul_signedZero_eq (a.mul td) .zero hAT.1 (Or.inl rfl)
          refine ⟨(b32_add_signedZero_num (getB32 mh.wMem (base + i)) _ hWOld.1
            (hWOld.2.trans (by norm_num)) hZ).2, fun hW0 => ?_⟩
          rw [hW0]; rcases hZ with h | h <;> rw [h] <;> decide
      · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hPre i (by omega)
  unfold updateWeightSliceCosted foldNatCosted
  have hWRes := hWL 16 0 mh.wMem mh.hMem rfl hWMSize (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨hWRes.1, hBL.1, fun a hNe i hi => ?_, fun i hi => ?_⟩
  · have hOutIdx : a.val * 16 + i < base ∨ base + 16 ≤ a.val * 16 + i := by
      dsimp only [base]
      have hNeV : a.val ≠ pr.base.action.val := fun h => hNe (Fin.ext h)
      have haLt := a.isLt; have hpLt := pr.base.action.isLt
      omega
    exact ⟨hWRes.2.1 _ hOutIdx, hBL.2.2.2.1 _ hOutIdx⟩
  · have hBi := hBL.2.2.2.2 i hi; have hWi := hWRes.2.2 i hi
    exact ⟨hBi.1, hBi.2.1, hBi.2.2.1, hWi.1, hWi.2.1, hWi.2.2⟩

end AcornVerif.V2.CsluPerceiving
