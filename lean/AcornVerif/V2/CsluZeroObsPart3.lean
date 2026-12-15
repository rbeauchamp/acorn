module

public import AcornVerif.V2.CsluZeroObsPart3c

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
    rw [hBMSize]; have h1 : (pr.base.action.val + 1) * 16 ≤ w.iface.maxActions.word.toNat * 16 :=
      Nat.mul_le_mul_right 16 (by omega)
    omega
  have hPaWSz : pr.base.action.val * 16 + 16 ≤ mh.wMem.size := by
    rw [hWMSize]; have h1 : (pr.base.action.val + 1) * 16 ≤ w.iface.maxActions.word.toNat * 16 :=
      Nat.mul_le_mul_right 16 (by omega)
    omega
  rw [hCfgM]
  set rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
  set base := pr.base.action.val * 16
  obtain ⟨hMemU, hBOut, hBAll⟩ :=
    updateMemHead_betaLoop_detail w mh pr td hbLim hPaSz hPrevHF hPrevHOdd hBMB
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
      have hBi := hBAll start hStLt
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
    exact ⟨hWRes.1 _ hOutIdx, hBOut _ hOutIdx⟩
  · have hBi := hBAll i hi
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
