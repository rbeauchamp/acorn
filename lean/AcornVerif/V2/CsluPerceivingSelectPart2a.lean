module

public import AcornVerif.V2.CsluPerceivingSelectPart1
public import AcornVerif.V2.CsluPerceivingRep

import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluZeroObs
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)

theorem bankUnitSteps_pool1_active_qZero (td wOut pPre vSpOld : Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 101 / 100)
    (hWF : wOut.Finite) (hWB : |numerical32 wOut| ≤ 1 / 10)
    (hP : pPre = cPos32 ∨ pPre = cNeg32)
    (hVF : vSpOld.Finite) (hV0 : 0 ≤ numerical32 vSpOld) (hVHi : numerical32 vSpOld ≤ 1) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let res := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut pPre .zero
      spLrConst vSpOld true
    let gQ := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td.mul wOut)).mul (Portable.tanh pPre))
    (res.1 = .zero ∨ res.1 = ⟨0x80000000⟩) ∧
    res.2.1.Finite ∧ |numerical32 res.2.1| ≤ 95 / 10000 ∧
    res.2.2 = Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg vSpOld (abs32 gQ)) ∧
    gQ.Finite ∧ |numerical32 gQ| ≤ 1 / 10 ∧
    |numerical32 gQ - numerical32 td * numerical32 wOut * numerical32 (Portable.tanh pPre)| ≤
      1 / 1000000 ∧
    (0 ≤ numerical32 gQ → 0 ≤ numerical32 res.2.1) ∧
    (numerical32 gQ ≤ 0 → numerical32 res.2.1 ≤ 0) ∧
    (|numerical32 gQ| ≤ numerical32 res.2.2 →
      |numerical32 res.2.1 - numerical32 spLrConst *
        (numerical32 gQ / (numerical32 res.2.2 + numerical32 Acorn.Cslu.defaultEpsSlot))| ≤
        1 / 1000000) := by
  dsimp only
  have hPF : pPre.Finite := by rcases hP with rfl | rfl <;> [exact cPos32_fin; exact cNeg32_fin]
  have hTP := tanh_finite pPre hPF
  have hTP1 : |numerical32 (Portable.tanh pPre)| ≤ 1 := abs_le.mpr (tanh_bounds pPre hPF)
  have hBaseM := b32_mul_rel td wOut hTdF hWF (by
    rw [abs_mul]; nlinarith [hTdB, hWB, abs_nonneg (numerical32 td)])
  have hBaseB : |numerical32 (td.mul wOut)| ≤ 102 / 1000 := by
    have h1 := abs_le.mp hBaseM.2
    have h2 : |numerical32 td * numerical32 wOut| ≤ 101 / 1000 := by
      rw [abs_mul]; nlinarith [hTdB, hWB, abs_nonneg (numerical32 td)]
    have h2' := abs_le.mp h2; rw [abs_le]; constructor <;> linarith
  have hGM := b32_mul_rel (td.mul wOut) (Portable.tanh pPre) hBaseM.1 hTP (by
    rw [abs_mul]; nlinarith [hBaseB, hTP1, abs_nonneg (numerical32 (td.mul wOut))])
  have hGQB : |numerical32 ((td.mul wOut).mul (Portable.tanh pPre))| ≤ 1 / 10 := by
    have hTP8 : |numerical32 (Portable.tanh pPre)| ≤ 8 / 10 := by
      have hE := tanh_error_one_ulp pPre hPF
      have hAbs1 : |(numerical32 (Portable.tanh pPre) : ℝ)| ≤ 1 := by exact_mod_cast hTP1
      have hUlp : ulp Format.binary32 (numerical32 (Portable.tanh pPre) : ℝ) ≤
          (2 : ℝ) ^ (-23 : Int) :=
        ulp32_le_of_abs_le_zpow (k := 0) (by norm_num) (by norm_num at hAbs1 ⊢; exact hAbs1)
      have hTanh1 : realTanh 1 < 78 / 100 := by
        rw [realTanh_eq_expm1]
        have hE1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hE2 : Real.exp (2 * 1) < 8 := by
          have hMul2 : Real.exp (2 * 1) = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; ring_nf
          rw [hMul2]; nlinarith [Real.exp_pos 1]
        have hDen : 0 < (2 : ℝ) + (Real.exp (2 * 1) - 1) := by linarith [Real.exp_pos (2 * 1)]
        rw [div_lt_div_iff₀ hDen (by norm_num : (0 : ℝ) < 100)]
        linarith [hE2]
      have hP1 : |numerical32 pPre| ≤ 77 / 100 := by
        rcases hP with rfl | rfl <;> [rw [cPos32_num]; rw [cNeg32_num]] <;> norm_num
      have hP1R : |(numerical32 pPre : ℝ)| ≤ 77 / 100 := by
        simpa using cast_abs_le_real_s hP1
      have hP1B := abs_le.mp hP1R
      have hTanh : |realTanh (numerical32 pPre : ℝ)| ≤ 78 / 100 := by
        rw [abs_le]; constructor
        · have h1 := realTanh_strictMono (show (-1 : ℝ) < (numerical32 pPre : ℝ) by linarith)
          rw [realTanh_odd] at h1; linarith
        · have h1 := realTanh_strictMono (show (numerical32 pPre : ℝ) < 1 by linarith)
          linarith
      have hTri := abs_sub_abs_le_abs_sub (numerical32 (Portable.tanh pPre) : ℝ)
        (realTanh (numerical32 pPre : ℝ))
      have hPow : (2 : ℝ) ^ (-23 : Int) ≤ 1 / 100 := by norm_num
      have hErr1 : |(numerical32 (Portable.tanh pPre) : ℝ) - realTanh (numerical32 pPre : ℝ)| ≤
          1 / 100 := (hE.2.trans hUlp).trans hPow
      have hReal : |(numerical32 (Portable.tanh pPre) : ℝ)| ≤ 8 / 10 := by
        linarith [hErr1, hTanh, hTri]
      exact Rat.cast_le (K := ℝ).mp (by simpa using hReal)
    have h1 := abs_le.mp hGM.2
    have h2 : |numerical32 (td.mul wOut) * numerical32 (Portable.tanh pPre)| ≤
        (102 / 1000) * (8 / 10) := by
      rw [abs_mul]; exact mul_le_mul hBaseB hTP8 (abs_nonneg _) (by norm_num)
    have h2' := abs_le.mp h2; rw [abs_le]; constructor <;> linarith
  have hGQErr : |numerical32 ((td.mul wOut).mul (Portable.tanh pPre)) -
      numerical32 td * numerical32 wOut * numerical32 (Portable.tanh pPre)| ≤ 1 / 1000000 := by
    have h1 := abs_le.mp hGM.2; have h2 := abs_le.mp hBaseM.2
    have hD : |(numerical32 (td.mul wOut) - numerical32 td * numerical32 wOut) *
        numerical32 (Portable.tanh pPre)| ≤ 1 / 4000000 := by
      rw [abs_mul]; exact (mul_le_mul hBaseM.2 hTP1 (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hD' := abs_le.mp hD
    have hId : numerical32 ((td.mul wOut).mul (Portable.tanh pPre)) -
        numerical32 td * numerical32 wOut * numerical32 (Portable.tanh pPre) =
        (numerical32 ((td.mul wOut).mul (Portable.tanh pPre)) -
          numerical32 (td.mul wOut) * numerical32 (Portable.tanh pPre)) +
        (numerical32 (td.mul wOut) - numerical32 td * numerical32 wOut) *
          numerical32 (Portable.tanh pPre) := by ring
    rw [hId, abs_le]; constructor <;> linarith
  have hU := bankUnitSteps_universal_props td wOut pPre .zero vSpOld true
    hTdF hTdB hWF (hWB.trans (by norm_num)) hPF b32_zero_fin hVF hV0 (hVHi.trans (by norm_num))
  have hAdBase : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td.mul wOut) = td.mul wOut := by
    rw [admitCsluOp_default, admit32_of_finite _ hBaseM.1]
  have hAdTP : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.tanh pPre) =
      Portable.tanh pPre := by rw [admitCsluOp_default, admit32_of_finite _ hTP]
  have hAdGQ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      ((td.mul wOut).mul (Portable.tanh pPre)) = (td.mul wOut).mul (Portable.tanh pPre) := by
    rw [admitCsluOp_default, admit32_of_finite _ hGM.1]
  have hDTq1 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.one.sub ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Portable.tanh .zero)).mul (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Portable.tanh .zero)))) = Binary32.one := by
    rw [tanh_zero]; unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hMulOne : ∀ x : Binary32, x.Finite → |numerical32 x| ≤ 1 / 10 →
      x.mul Binary32.one = x := by
    intro x hx hB
    have hM := b32_mul_rel x .one hx b32_one_fin
      (by rw [b32_one_num, mul_one]; exact hB.trans (by norm_num))
    have hR := binary32_mul_roundNearestEven x .one hx b32_one_fin hM.1
    rw [b32_one_num, Rat.cast_one, mul_one, roundNearestEven_exact32 x hx] at hR
    have hEqN : numerical32 (x.mul Binary32.one) = numerical32 x := by exact_mod_cast hR
    by_cases hZ : numerical32 x = 0
    · rcases zero_or_negZero_of_numerical_eq_zero x hx hZ with rfl | rfl <;> decide
    · exact eq_of_numerical32_eq_ne_zero _ _ hM.1 hx hEqN hZ
  have hTP2 := b32_mul_rel _ _ hTP hTP (by
    rw [abs_mul]; nlinarith [hTP1, abs_nonneg (numerical32 (Portable.tanh pPre))])
  have hDTp := b32_sub_rel .one _ b32_one_fin hTP2.1 (by
    have h1 := abs_le.mp hTP2.2; rw [b32_one_num]
    have hSq : 0 ≤ numerical32 (Portable.tanh pPre) * numerical32 (Portable.tanh pPre) ∧
        numerical32 (Portable.tanh pPre) * numerical32 (Portable.tanh pPre) ≤ 1 :=
      ⟨mul_self_nonneg _, by nlinarith [(tanh_bounds pPre hPF).1, (tanh_bounds pPre hPF).2]⟩
    rw [abs_le]; constructor <;> linarith)
  have hAdDTp : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh pPre))) =
      Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh pPre)) := by
    rw [admitCsluOp_default, admit32_of_finite _ hDTp.1]
  have hAdT0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.tanh .zero) = .zero := by
    rw [tanh_zero]; unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hGP0 : abs32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (((td.mul wOut).mul .zero).mul
        (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh pPre))))) = .zero := by
    have hZ1 := b32_mul_signedZero_eq (td.mul wOut) .zero hBaseM.1 (Or.inl rfl)
    have hZ2 := b32_signedZero_mul _ _ hZ1 hDTp.1
    rcases hZ2 with h | h <;> rw [h] <;>
      (unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide)
  set gQ := (td.mul wOut).mul (Portable.tanh pPre)
  have hAQ := abs32_finite_and_val gQ hGM.1
  have hGMagEq : (if Binary32.zero.less (abs32 gQ) then abs32 gQ else Binary32.zero) =
      abs32 gQ := by
    by_cases hL : Binary32.zero.less (abs32 gQ) = true
    · rw [ite_eq_left hL]
    · rw [ite_eq_right hL]
      rw [numerical32_less .zero (abs32 gQ) b32_zero_fin hAQ.1, b32_zero_num, hAQ.2,
        decide_eq_true_eq, not_lt] at hL
      have h0 : numerical32 gQ = 0 := abs_nonpos_iff.mp hL
      rcases zero_or_negZero_of_numerical_eq_zero gQ hGM.1 h0 with h | h <;> rw [h] <;> decide
  have hUnf : Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) td wOut pPre .zero
      spLrConst vSpOld true =
      let vNew := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vSpOld (abs32 gQ))
      let denom := (Conversion.widen vNew).add (Conversion.widen
        (Acorn.Cslu.admitNonneg32 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).epsSlot))
      let gP := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (((td.mul wOut).mul .zero).mul
        (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh pPre))))
      let rp := (Conversion.narrow ((Conversion.widen gP).div denom)).saturate
        Binary32.one.negate Binary32.one
      let rq := (Conversion.narrow ((Conversion.widen gQ).div denom)).saturate
        Binary32.one.negate Binary32.one
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (spLrConst.mul rp),
       Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (spLrConst.mul rq), vNew) := by
    unfold Acorn.Cslu.bankUnitSteps; dsimp only; simp only [↓reduceIte]
    rw [hAdTP, hAdDTp, hAdBase, hDTq1, hAdT0, hMulOne gQ hGM.1 hGQB, hAdGQ, hGP0, hGMagEq]
    rfl
  rw [hAdBase, hAdGQ]
  have hVScP := slotScaleUpdate32_props (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    vSpOld (abs32 gQ)
  have hVNewAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vSpOld (abs32 gQ))
  have hVNewU := slotScaleUpdate32_universal (Acorn.Cslu.Config.forWire
    perceivingProbeWireInterface)
    vSpOld (abs32 gQ) (by decide)
    (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
    (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
    (by decide)
    (by change 1 / 100000 ≤
      numerical32 Acorn.Cslu.defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
    (by change numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
    hVF hV0 (hVHi.trans (by norm_num)) hAQ.1 (by rw [hAQ.2]; exact abs_nonneg _)
    (by rw [hAQ.2]; exact hGQB.trans (by norm_num))
  have hVNewHi : numerical32 (Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vSpOld (abs32 gQ))) ≤ 1024 := by
    rw [hVNewAd.2.2.2 hVScP.1 hVScP.2.1]
    have hGQ1024 : numerical32 (abs32 gQ) ≤ 1024 := by
      rw [hAQ.2]; exact hGQB.trans (by norm_num)
    exact hVNewU.2.1.trans (max_le (hVHi.trans (by norm_num)) hGQ1024)
  have hRP := bank_ratio_props gQ (Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vSpOld (abs32 gQ)))
    hGM.1 (hGQB.trans (by norm_num)) hVNewAd.1 hVNewAd.2.1 hVNewHi
  refine ⟨hU.2.2.2.2.2.2.2.2 rfl rfl, hU.2.1, hU.2.2.2.2.1, by rw [hUnf], hGM.1, hGQB, hGQErr,
    by rw [hUnf]; exact hRP.2.2.2.1, by rw [hUnf]; exact hRP.2.2.2.2.1,
    by rw [hUnf]; exact hRP.2.2.2.2.2⟩

theorem updateBankBackpropCslu_t12_detail
    (sp : SparseParams) (cross : Acorn.Cslu.CrossExtra) (oldWNl : Array Binary32)
    (pr : Acorn.Cslu.CsluPrevRecord 2) (td : Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 101 / 100)
    (hWNlP0 : ∀ u, u < 32 → getB32 oldWNl (pr.base.action.val * 64 + u) = .zero)
    (hWNlP1 : ∀ u, 32 ≤ u → u < 64 →
      (getB32 oldWNl (pr.base.action.val * 64 + u)).Finite ∧
      |numerical32 (getB32 oldWNl (pr.base.action.val * 64 + u))| ≤ 1 / 10)
    (hPrH : ∀ i, i < 16 → getB32 pr.prevH i = .zero)
    (hObsF : ∀ i, (getB32 pr.base.obs i).Finite)
    (hPrQ : ∀ u, 32 ≤ u → u < 64 → getB32 pr.base.qPre u = .zero)
    (hPrP : ∀ u, 32 ≤ u → u < 64 →
      (percPool1Support (u - 32) = false → getB32 pr.base.pPre u = .zero) ∧
      (percPool1Support (u - 32) = true →
        getB32 pr.base.pPre u = cPos32 ∨ getB32 pr.base.pPre u = cNeg32))
    (hSizes : sp.valW.size = 512 ∧ sp.valB.size = 64 ∧ sp.gateB.size = 64 ∧ sp.vSp.size = 64 ∧
      cross.gateWMem.size = 512)
    (hValW : ∀ k, (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 2 ∧
      (∀ u, 32 ≤ u → u < 64 → getB32 sp.valW (u * 8) = Binary32.one))
    (hGateB : ∀ u, u < 64 → (getB32 sp.gateB u).Finite ∧
      |numerical32 (getB32 sp.gateB u)| ≤ 1 / 10 ∧
      (u < 32 → getB32 sp.gateB u = .zero) ∧
      (32 ≤ u → percPool1Support (u - 32) = false → getB32 sp.gateB u = .zero))
    (hVSp : ∀ u, u < 64 → (getB32 sp.vSp u).Finite ∧ 0 ≤ numerical32 (getB32 sp.vSp u) ∧
      numerical32 (getB32 sp.vSp u) ≤ 1)
    (hGWMem : ∀ k, (getB32 cross.gateWMem k).Finite ∧ |numerical32 (getB32 cross.gateWMem k)| ≤ 1) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let res := (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps cfg sp cross oldWNl
      pr td).val
    res.1.valW.size = 512 ∧ res.1.valB = sp.valB ∧ res.1.gateW = sp.gateW ∧
    res.1.gateB.size = 64 ∧ res.1.vSp.size = 64 ∧
    res.2.pool1ValIdx = cross.pool1ValIdx ∧ res.2.gateWMem.size = 512 ∧
    (∀ k, getB32 res.1.valW k = getB32 sp.valW k ∨
      ((getB32 res.1.valW k).Finite ∧
        numerical32 (getB32 res.1.valW k) = numerical32 (getB32 sp.valW k))) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 res.1.valW (u * 8) = Binary32.one) ∧
    (∀ k, (getB32 res.2.gateWMem k).Finite ∧
      numerical32 (getB32 res.2.gateWMem k) = numerical32 (getB32 cross.gateWMem k)) ∧
    (∀ u, u < 32 → getB32 res.1.gateB u = .zero ∧ getB32 res.1.vSp u = getB32 sp.vSp u) ∧
    (∀ u, 32 ≤ u → u < 64 → percPool1Support (u - 32) = false →
      getB32 res.1.gateB u = .zero ∧
      (getB32 res.1.vSp u).Finite ∧ 0 ≤ numerical32 (getB32 res.1.vSp u) ∧
      numerical32 (getB32 res.1.vSp u) ≤ 1) ∧
    (∀ u, 32 ≤ u → u < 64 → percPool1Support (u - 32) = true →
      let wOut := getB32 oldWNl (pr.base.action.val * 64 + u)
      let st := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut
        (getB32 pr.base.pPre u) .zero spLrConst (getB32 sp.vSp u) true
      (getB32 res.1.gateB u).Finite ∧
      (wOut = .zero → getB32 res.1.gateB u = getB32 sp.gateB u ∧
        getB32 res.1.vSp u = getB32 sp.vSp u) ∧
      (wOut ≠ .zero →
        |numerical32 (getB32 res.1.gateB u) -
          (numerical32 (getB32 sp.gateB u) + numerical32 st.2.1)| ≤ 1 / 1000000 ∧
        getB32 res.1.vSp u = st.2.2)) := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hSpLr : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (cfg.baseCfg.etaSparse.div (Binary32.ofUInt64 (max 1 cfg.baseCfg.fanIn).toUInt64)) =
      spLrConst := by
    rw [← hCfgDef, cslu_perc_cfg_base]
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hClamp : ∀ x : Binary32, x.Finite → |numerical32 x| ≤ 10 →
      Acorn.Cslu.defaultCsluOps.clampParam cfg .weight x = x := fun x hx hB => by
    rw [← hCfgDef]
    change (admit32 x).saturate defaultWeightBound.negate defaultWeightBound = x
    rw [admit32_of_finite x hx]
    exact saturate_weightBound_id x hx (hB.trans (by norm_num))
  have hGWPres : ∀ (pu : Nat) (stQ : Binary32) (hStQF : stQ.Finite) (arr : Array Binary32),
      arr.size = 512 →
      (∀ k, (getB32 arr k).Finite ∧
        numerical32 (getB32 arr k) = numerical32 (getB32 cross.gateWMem k)) →
      let out := (foldNatCosted 16 arr fun gwArr i =>
        let idx := pu * 16 + i
        let wNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
          ((getB32 gwArr idx).add (stQ.mul (getB32 pr.prevH i)))
        CostedWith.op .sparseBackprop (setB32 gwArr idx wNew)).val
      out.size = 512 ∧
      (∀ k, (getB32 out k).Finite ∧
        numerical32 (getB32 out k) = numerical32 (getB32 cross.gateWMem k)) := by
    intro pu stQ hStQF arr hSz hArr
    rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    have hL : ∀ rem i (cur : Array Binary32), i + rem = 16 → cur.size = 512 →
        (∀ k, (getB32 cur k).Finite ∧
          numerical32 (getB32 cur k) = numerical32 (getB32 cross.gateWMem k)) →
        let out := foldNatRec rem i cur (fun gwArr j =>
          let idx := pu * 16 + j
          let wNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
            ((getB32 gwArr idx).add (stQ.mul (getB32 pr.prevH j)))
          setB32 gwArr idx wNew)
        out.size = 512 ∧
        (∀ k, (getB32 out k).Finite ∧
          numerical32 (getB32 out k) = numerical32 (getB32 cross.gateWMem k)) := by
      intro rem; induction rem with
      | zero => intro _ cur _ hS hC; exact ⟨hS, hC⟩
      | succ rem ih =>
        intro i cur hSum hS hC
        unfold foldNatRec; dsimp only
        have hSZ := b32_mul_signedZero_eq stQ (getB32 pr.prevH i) hStQF (Or.inl (hPrH i (by omega)))
        have hOld := hC (pu * 16 + i)
        have hOldB : |numerical32 (getB32 cur (pu * 16 + i))| ≤ 1 := by
          rw [hOld.2]; exact (hGWMem _).2
        have hAd := b32_add_signedZero_num (getB32 cur (pu * 16 + i)) _ hOld.1
          (hOldB.trans (by norm_num)) hSZ
        rw [hClamp _ hAd.1 (by rw [hAd.2]; exact hOldB.trans (by norm_num))]
        refine ih (i + 1) _ (by omega) (by rw [setB32_size_eq, hS]) (fun k => ?_)
        by_cases hEq : k = pu * 16 + i
        · subst hEq
          by_cases hLt : pu * 16 + i < cur.size
          · rw [getB32_setB32_eq _ _ _ hLt]; exact ⟨hAd.1, hAd.2.trans hOld.2⟩
          · unfold setB32; rw [dite_eq_right hLt]; exact hC _
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hC k
    exact hL 16 0 arr rfl hSz hArr
  unfold Acorn.Cslu.updateBankBackpropCosted
  dsimp (config := { zetaHave := true }) only
  rw [hSpLr, foldNatCosted_val]; unfold foldNat
  have hBnk : cfg.baseCfg.bankSize = 64 := by rw [← hCfgDef]; rfl
  have hHB : cfg.baseCfg.bankSize / 2 = 32 := by rw [hBnk]
  have hFI : cfg.baseCfg.fanIn = 16 := by rw [← hCfgDef]; rfl
  have hHF : cfg.baseCfg.fanIn / 2 = 8 := by rw [hFI]
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  let stepFn : SparseParams × Acorn.Cslu.CrossExtra → Nat →
      SparseParams × Acorn.Cslu.CrossExtra := fun p k =>
    let wOut := getB32 oldWNl (pr.base.action.val * 64 + k)
    (CostedWith.ite (wOut == Binary32.zero) (fun _ => CostedWith.op R2A2CapSite.scalarOp p)
      (fun _ =>
      let isPool1 := decide (32 ≤ k)
      let isBil := isPool1 || (k % 2 == 0)
      let (stepP, stepQ, vSp') := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td
        wOut (getB32 pr.base.pPre k) (getB32 pr.base.qPre k) spLrConst (getB32 p.1.vSp k) isBil
      CostedWith.ite isPool1
        (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
          p.1 p.2 pr.base.obs pr.prevH k stepP stepQ vSp')
        (fun _ => CostedWith.bind
          (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps cfg
            p.1 pr.base.obs k stepP stepQ vSp')
          fun sp' => CostedWith.op R2A2CapSite.sparseBackprop (sp', p.2)))).val
  have hFnEq : (fun (x : SparseParams × Acorn.Cslu.CrossExtra) (u : Nat) =>
      (match x with
       | (curSp, curCr) =>
         let wOut := getB32 oldWNl (pr.base.action.val * cfg.baseCfg.bankSize + u)
         CostedWith.ite (wOut == Binary32.zero)
           (fun _ => CostedWith.op R2A2CapSite.scalarOp (curSp, curCr))
           (fun _ =>
             let isPool1 := decide (cfg.baseCfg.bankSize / 2 ≤ u)
             let isBil := isPool1 || (u % 2 == 0)
             let (stepP, stepQ, vSp') := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td
               wOut (getB32 pr.base.pPre u) (getB32 pr.base.qPre u) spLrConst
               (getB32 curSp.vSp u) isBil
             CostedWith.ite isPool1
               (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                 curSp curCr pr.base.obs pr.prevH u stepP stepQ vSp')
               (fun _ => CostedWith.bind
                 (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                   curSp pr.base.obs u stepP stepQ vSp')
                 fun sp' => CostedWith.op R2A2CapSite.sparseBackprop (sp', curCr)))).val) =
      stepFn := by
    funext ⟨curSp, curCr⟩ k; dsimp only [stepFn]; rw [hHB, hBnk]
  rw [hFnEq, hBnk]
  have hLoop : ∀ rem u (cur : SparseParams × Acorn.Cslu.CrossExtra), u + rem = 64 →
      cur.1.valW.size = 512 → cur.1.valB = sp.valB → cur.1.gateW = sp.gateW →
      cur.1.gateB.size = 64 → cur.1.vSp.size = 64 →
      cur.2.pool1ValIdx = cross.pool1ValIdx → cur.2.gateWMem.size = 512 →
      (∀ k, getB32 cur.1.valW k = getB32 sp.valW k ∨
        ((getB32 cur.1.valW k).Finite ∧
          numerical32 (getB32 cur.1.valW k) = numerical32 (getB32 sp.valW k))) →
      (∀ v, 32 ≤ v → v < 64 → getB32 cur.1.valW (v * 8) = Binary32.one) →
      (∀ k, (getB32 cur.2.gateWMem k).Finite ∧
        numerical32 (getB32 cur.2.gateWMem k) = numerical32 (getB32 cross.gateWMem k)) →
      (∀ v, u ≤ v → v < 64 → getB32 cur.1.gateB v = getB32 sp.gateB v ∧
        getB32 cur.1.vSp v = getB32 sp.vSp v) →
      (∀ v, v < u → v < 32 → getB32 cur.1.gateB v = .zero ∧ getB32 cur.1.vSp v = getB32 sp.vSp v) →
      (∀ v, v < u → 32 ≤ v → v < 64 → percPool1Support (v - 32) = false →
        getB32 cur.1.gateB v = .zero ∧
        (getB32 cur.1.vSp v).Finite ∧ 0 ≤ numerical32 (getB32 cur.1.vSp v) ∧
        numerical32 (getB32 cur.1.vSp v) ≤ 1) →
      (∀ v, v < u → 32 ≤ v → v < 64 → percPool1Support (v - 32) = true →
        let wOut := getB32 oldWNl (pr.base.action.val * 64 + v)
        let st := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut
          (getB32 pr.base.pPre v) .zero spLrConst (getB32 sp.vSp v) true
        (getB32 cur.1.gateB v).Finite ∧
        (wOut = .zero → getB32 cur.1.gateB v = getB32 sp.gateB v ∧
          getB32 cur.1.vSp v = getB32 sp.vSp v) ∧
        (wOut ≠ .zero →
          |numerical32 (getB32 cur.1.gateB v) -
            (numerical32 (getB32 sp.gateB v) + numerical32 st.2.1)| ≤ 1 / 1000000 ∧
          getB32 cur.1.vSp v = st.2.2)) →
      let res := foldNatRec rem u cur stepFn
      res.1.valW.size = 512 ∧ res.1.valB = sp.valB ∧ res.1.gateW = sp.gateW ∧
      res.1.gateB.size = 64 ∧ res.1.vSp.size = 64 ∧
      res.2.pool1ValIdx = cross.pool1ValIdx ∧ res.2.gateWMem.size = 512 ∧
      (∀ k, getB32 res.1.valW k = getB32 sp.valW k ∨
        ((getB32 res.1.valW k).Finite ∧
          numerical32 (getB32 res.1.valW k) = numerical32 (getB32 sp.valW k))) ∧
      (∀ v, 32 ≤ v → v < 64 → getB32 res.1.valW (v * 8) = Binary32.one) ∧
      (∀ k, (getB32 res.2.gateWMem k).Finite ∧
        numerical32 (getB32 res.2.gateWMem k) = numerical32 (getB32 cross.gateWMem k)) ∧
      (∀ v, v < 32 → getB32 res.1.gateB v = .zero ∧ getB32 res.1.vSp v = getB32 sp.vSp v) ∧
      (∀ v, 32 ≤ v → v < 64 → percPool1Support (v - 32) = false →
        getB32 res.1.gateB v = .zero ∧
        (getB32 res.1.vSp v).Finite ∧ 0 ≤ numerical32 (getB32 res.1.vSp v) ∧
        numerical32 (getB32 res.1.vSp v) ≤ 1) ∧
      (∀ v, 32 ≤ v → v < 64 → percPool1Support (v - 32) = true →
        let wOut := getB32 oldWNl (pr.base.action.val * 64 + v)
        let st := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut
          (getB32 pr.base.pPre v) .zero spLrConst (getB32 sp.vSp v) true
        (getB32 res.1.gateB v).Finite ∧
        (wOut = .zero → getB32 res.1.gateB v = getB32 sp.gateB v ∧
          getB32 res.1.vSp v = getB32 sp.vSp v) ∧
        (wOut ≠ .zero →
          |numerical32 (getB32 res.1.gateB v) -
            (numerical32 (getB32 sp.gateB v) + numerical32 st.2.1)| ≤ 1 / 1000000 ∧
          getB32 res.1.vSp v = st.2.2)) := by
    intro rem; induction rem with
    | zero =>
      intro u cur hSum hS1 hVB hGW hS2 hS3 hP1 hS4 hVW hVW1 hGWM _ hD0 hD1F hD1T
      have hu64 : u = 64 := by omega
      subst hu64
      exact ⟨hS1, hVB, hGW, hS2, hS3, hP1, hS4, hVW, hVW1, hGWM,
        fun v hv => hD0 v (by omega) hv,
        fun v h1 h2 hF => hD1F v h2 h1 h2 hF,
        fun v h1 h2 hT => hD1T v h2 h1 h2 hT⟩
    | succ rem ih =>
      intro u cur hSum hS1 hVB hGW hS2 hS3 hP1 hS4 hVW hVW1 hGWM hRem hD0 hD1F hD1T
      unfold foldNatRec
      have hu64 : u < 64 := by omega
      by_cases hW0 : (getB32 oldWNl (pr.base.action.val * 64 + u) == .zero) = true
      · have hStep0 : stepFn cur u = cur := by
          dsimp only [stepFn]; rw [CostedWith.ite_val, ite_eq_left hW0, CostedWith.op_val]
        rw [hStep0]
        have hW0Eq : getB32 oldWNl (pr.base.action.val * 64 + u) = .zero := beq_iff_eq.mp hW0
        refine ih (u + 1) cur (by omega) hS1 hVB hGW hS2 hS3 hP1 hS4 hVW hVW1 hGWM
          (fun v hv1 hv2 => hRem v (by omega) hv2)
          (fun v hv hv32 => by
            by_cases hEq : v = u
            · subst hEq; rw [(hRem v le_rfl hu64).1, (hRem v le_rfl hu64).2]
              exact ⟨(hGateB v hu64).2.2.1 hv32, rfl⟩
            · exact hD0 v (by omega) hv32)
          (fun v hv h32 hv64 hF => by
            by_cases hEq : v = u
            · subst hEq; rw [(hRem v le_rfl hu64).1, (hRem v le_rfl hu64).2]
              exact ⟨(hGateB v hu64).2.2.2 h32 hF, hVSp v hu64⟩
            · exact hD1F v (by omega) h32 hv64 hF)
          (fun v hv h32 hv64 hT => by
            by_cases hEq : v = u
            · subst hEq; rw [(hRem v le_rfl hu64).1, (hRem v le_rfl hu64).2]
              exact ⟨(hGateB v hu64).1, fun _ => ⟨rfl, rfl⟩, fun hNe => absurd hW0Eq hNe⟩
            · exact hD1T v (by omega) h32 hv64 hT)
      · have hWNe : getB32 oldWNl (pr.base.action.val * 64 + u) ≠ .zero := by
          intro hEq; exact hW0 (beq_iff_eq.mpr hEq)
        have hu32 : 32 ≤ u := by
          by_contra hLt; exact hWNe (hWNlP0 u (by omega))
        have hP1T : decide (32 ≤ u) = true := decide_eq_true hu32
        set wOut := getB32 oldWNl (pr.base.action.val * 64 + u)
        rcases hStEq : Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut
            (getB32 pr.base.pPre u) .zero spLrConst (getB32 sp.vSp u) true with
          ⟨stepP, stepQ, vSp'⟩
        have hPF : (getB32 pr.base.pPre u).Finite := by
          cases hSup : percPool1Support (u - 32)
          · rw [(hPrP u hu32 hu64).1 hSup]; exact b32_zero_fin
          · rcases (hPrP u hu32 hu64).2 hSup with h | h <;> rw [h]
            · exact cPos32_fin
            · exact cNeg32_fin
        have hStU := bankUnitSteps_universal_props td wOut (getB32 pr.base.pPre u) .zero
          (getB32 sp.vSp u) true hTdF hTdB (hWNlP1 u hu32 hu64).1
          ((hWNlP1 u hu32 hu64).2.trans (by norm_num)) hPF b32_zero_fin (hVSp u hu64).1
          (hVSp u hu64).2.1 ((hVSp u hu64).2.2.trans (by norm_num))
        dsimp only at hStU
        rw [hCfgDef, hStEq] at hStU
        have hStP0 : stepP = .zero ∨ stepP = ⟨0x80000000⟩ := hStU.2.2.2.2.2.2.2.2 rfl rfl
        have hVWNew : Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
            ((getB32 cur.1.valW (u * 8)).add (stepP.mul (getB32 pr.base.obs
              (getNat cur.2.pool1ValIdx (u - 32))))) = Binary32.one := by
          rw [hVW1 u hu32 hu64]
          have hSZ := b32_signedZero_mul stepP
            (getB32 pr.base.obs (getNat cur.2.pool1ValIdx (u - 32))) hStP0 (hObsF _)
          have hEq := b32_add_signedZero_exact Binary32.one _ b32_one_fin
            (by rw [b32_one_num]; norm_num) (by rw [b32_one_num]; norm_num) hSZ
          rw [hEq, hClamp _ b32_one_fin (by rw [b32_one_num]; norm_num)]
        have hGWM' := hGWPres (u - 32) stepQ hStU.2.1 cur.2.gateWMem hS4 hGWM
        have hGBOld := hGateB u hu64
        have hGBAdd := b32_add_rel (getB32 sp.gateB u) stepQ hGBOld.1 hStU.2.1 (by
          have := abs_add_le (numerical32 (getB32 sp.gateB u)) (numerical32 stepQ)
          linarith [hGBOld.2.1, hStU.2.2.2.2.1])
        have hGBNewB : |numerical32 ((getB32 sp.gateB u).add stepQ)| ≤ 1 := by
          have h1 := abs_le.mp hGBAdd.2; have h2 := abs_le.mp hGBOld.2.1
          have h3 := abs_le.mp hStU.2.2.2.2.1; rw [abs_le]; constructor <;> linarith
        let nextPair : SparseParams × Acorn.Cslu.CrossExtra :=
          ({ cur.1 with
              valW := setB32 cur.1.valW (u * 8) Binary32.one
              gateB := setB32 cur.1.gateB u ((getB32 sp.gateB u).add stepQ)
              vSp := setB32 cur.1.vSp u vSp' },
           { cur.2 with
              gateWMem := (foldNatCosted 16 cur.2.gateWMem fun gwArr i =>
                let idx := (u - 32) * 16 + i
                let wNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
                  ((getB32 gwArr idx).add (stepQ.mul (getB32 pr.prevH i)))
                CostedWith.op R2A2CapSite.sparseBackprop (setB32 gwArr idx wNew)).val })
        have hStep1 : stepFn cur u = nextPair := by
          dsimp only [stepFn]
          rw [CostedWith.ite_val, ite_eq_right hW0]
          rw [hP1T, Bool.true_or, hPrQ u hu32 hu64, (hRem u le_rfl hu64).2]
          change (let (sP, sQ, vS) := (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td
            wOut (getB32 pr.base.pPre u) .zero spLrConst (getB32 sp.vSp u) true);
            (CostedWith.ite (true = true)
              (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                cur.1 cur.2 pr.base.obs pr.prevH u sP sQ vS)
              (fun _ => (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                cur.1 pr.base.obs u sP sQ vS).bind fun sp' =>
                CostedWith.op R2A2CapSite.sparseBackprop (sp', cur.2))).val) = nextPair
          rw [hStEq]; dsimp only
          rw [CostedWith.ite_val, ite_eq_left rfl]
          unfold Acorn.Cslu.updatePool1BackpropCosted; dsimp only
          rw [hHB, hHF, hMU, costedBind_val, CostedWith.op_val,
            (hRem u le_rfl hu64).1, hVWNew, hClamp _ hGBAdd.1 (hGBNewB.trans (by norm_num))]
        rw [hStep1]
        refine ih (u + 1) nextPair (by omega) (by rw [setB32_size_eq, hS1]) hVB hGW
          (by rw [setB32_size_eq, hS2]) (by rw [setB32_size_eq, hS3]) hP1 hGWM'.1
          (fun k => by
            by_cases hEq : k = u * 8
            · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega), (hValW (u * 8)).2.2 u hu32 hu64]
              exact Or.inl rfl
            · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVW k)
          (fun v h32 hv64 => by
            by_cases hEq : v * 8 = u * 8
            · rw [hEq, getB32_setB32_eq _ _ _ (by omega)]
            · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVW1 v h32 hv64)
          hGWM'.2
          (fun v hv1 hv2 => by
            rw [getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega)]
            exact hRem v (by omega) hv2)
          (fun v hv hv32 => by
            rw [getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega)]
            exact hD0 v (by omega) hv32)
          (fun v hv h32 hv64 hF => by
            by_cases hEq : v = u
            · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega), getB32_setB32_eq _ _ _ (by omega)]
              have hP0 := (hPrP v h32 hv64).1 hF
              have hQ0 := hStU.2.2.2.2.2.2.2.1 hP0
              have hGB0 := hGBOld.2.2.2 h32 hF
              have hZAdd := b32_zero_add_signedZero stepQ hQ0
              have hVLe1 : numerical32 vSp' ≤ 1 := by
                have hV0 : vSp' = Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
                    cfg (getB32 sp.vSp v) .zero) := by
                  have hS0 : vSp' = (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut
                      (getB32 pr.base.pPre v) .zero spLrConst (getB32 sp.vSp v) true).2.2 :=
                    congrArg (fun t => t.2.2) hStEq.symm
                  rw [hS0, hP0]; unfold Acorn.Cslu.bankUnitSteps; dsimp only; simp only [↓reduceIte]
                  have hT0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                      (Portable.tanh .zero) = .zero := by
                    rw [tanh_zero]; unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
                  have hD1 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                      (Binary32.one.sub (Binary32.zero.mul Binary32.zero)) = Binary32.one := by
                    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
                  have hBaseF : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td.mul
                    wOut)).Finite := by
                    have hM := b32_mul_rel td wOut hTdF (hWNlP1 v h32 hv64).1 (by
                      rw [abs_mul]; nlinarith [hTdB, (hWNlP1 v h32 hv64).2,
                        abs_nonneg (numerical32 td)])
                    rw [admitCsluOp_default, admit32_of_finite _ hM.1]; exact hM.1
                  have hZ := b32_mul_signedZero_eq _ .zero hBaseF (Or.inl rfl)
                  have hZ' := b32_signedZero_mul _ Binary32.one hZ b32_one_fin
                  have hAbs0 : abs32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                      (((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td.mul wOut)).mul
                        .zero).mul Binary32.one)) = .zero := by
                    rcases hZ' with h | h <;> rw [h] <;>
                      (unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide)
                  rw [hT0, hD1, hAbs0]; simp only [ite_self]; rfl
                rw [hV0]
                have hScP := slotScaleUpdate32_props cfg (getB32 sp.vSp v) .zero
                rw [(admitNonneg32_props _).2.2.2 hScP.1 hScP.2.1]
                have hScU := slotScaleUpdate32_universal cfg (getB32 sp.vSp v) .zero
                  (by rw [← hCfgDef]; change defaultLambdaV.Finite; decide)
                  (by rw [← hCfgDef]; change 0 ≤ numerical32 defaultLambdaV
                      rw [defaultLambdaV_val]; norm_num)
                  (by rw [← hCfgDef]; change numerical32 defaultLambdaV ≤ 1 / 4
                      rw [defaultLambdaV_val]; norm_num)
                  (by rw [← hCfgDef]; change Acorn.Cslu.defaultEpsSlot.Finite; decide)
                  (by rw [← hCfgDef]; change 1 / 100000 ≤ numerical32 Acorn.Cslu.defaultEpsSlot
                      rw [defaultEpsSlot_val]; norm_num)
                  (by rw [← hCfgDef]; change numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1
                      rw [defaultEpsSlot_val]; norm_num)
                  (hVSp v hu64).1 (hVSp v hu64).2.1 ((hVSp v hu64).2.2.trans (by norm_num))
                  b32_zero_fin (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
                rw [b32_zero_num, max_eq_left (hVSp v hu64).2.1] at hScU
                exact hScU.2.1.trans (hVSp v hu64).2.2
              exact ⟨by rw [hGB0, hZAdd], hStU.2.2.1, hStU.2.2.2.2.2.1, hVLe1⟩
            · rw [getB32_setB32_ne _ _ _ _ hEq, getB32_setB32_ne _ _ _ _ hEq]
              exact hD1F v (by omega) h32 hv64 hF)
          (fun v hv h32 hv64 hT => by
            by_cases hEq : v = u
            · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega), getB32_setB32_eq _ _ _ (by omega)]
              refine ⟨hGBAdd.1, fun h0 => absurd h0 hWNe, fun _ => ?_⟩
              rw [hStEq]; exact ⟨hGBAdd.2.trans (by norm_num), rfl⟩
            · rw [getB32_setB32_ne _ _ _ _ hEq, getB32_setB32_ne _ _ _ _ hEq]
              exact hD1T v (by omega) h32 hv64 hT)
  have hRes := hLoop 64 0 (sp, cross) rfl hSizes.1 rfl rfl hSizes.2.2.1 hSizes.2.2.2.1 rfl
    hSizes.2.2.2.2 (fun _ => Or.inl rfl) (fun v h1 h2 => (hValW 0).2.2 v h1 h2)
    (fun k => ⟨(hGWMem k).1, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))
  exact hRes


end AcornVerif.V2.CsluPerceiving
