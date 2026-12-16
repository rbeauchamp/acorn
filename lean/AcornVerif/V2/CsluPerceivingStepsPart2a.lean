module

public import AcornVerif.V2.CsluZeroObsPart1a
public import AcornVerif.V2.CsluPerceivingDynPart2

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

theorem updateWeightSlice_perc_nl_approx (td : Binary32) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hBase : base = 0 ∨ base = 64) (hSz : ws.size = 128)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 101 / 100)
    (hXsP0 : ∀ u, u < 32 → (getB32 xs u).Finite ∧ |numerical32 (getB32 xs u)| ≤ 1)
    (hWsP0 : ∀ u, u < 32 → getB32 ws (base + u) = .zero)
    (hBetas : ∀ i, i < 128 → getB32 betas i = r2a2BetaLinInitConst) :
    let res := (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td Binary32.one 64 base xs ws betas hs).val
    ∀ u, u < 32 →
      |numerical32 (getB32 res.1 (base + u)) -
        (numerical32 td / 512) * numerical32 (getB32 xs u)| ≤ 1 / 100000 := by
  dsimp only
  have hAiEq : admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul Binary32.one) =
      r2a2AlphaLinInitConst := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hATd := b32_mul_rel r2a2AlphaLinInitConst td r2a2AlphaLinInit_fin hTdF (by
    rw [abs_mul, r2a2AlphaLinInit_num, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512)]
    linarith only [hTdB])
  have hATdE : |numerical32 (r2a2AlphaLinInitConst.mul td) - numerical32 td / 512| ≤
      1 / 4000000 := by
    have h1 := hATd.2; rw [r2a2AlphaLinInit_num] at h1
    have hEq : (1 / 512 : ℚ) * numerical32 td = numerical32 td / 512 := by ring
    rwa [hEq] at h1
  have hATdB : |numerical32 (r2a2AlphaLinInitConst.mul td)| ≤ 101 / 51200 + 1 / 4000000 := by
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (r2a2AlphaLinInitConst.mul td))
      (numerical32 td / 512)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)] at h1
    linarith only [h1, hATdE, hTdB]
  have hStep : ∀ u, u < 32 →
      let wNew := (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u))).saturate
        defaultWeightBound.negate defaultWeightBound
      |numerical32 wNew - (numerical32 td / 512) * numerical32 (getB32 xs u)| ≤ 1 / 100000 := by
    intro u hu; dsimp only
    have hX := hXsP0 u hu
    have hProdB1 : |numerical32 (r2a2AlphaLinInitConst.mul td) *
        numerical32 (getB32 xs u)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hATdB hX.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hMul := b32_mul_rel _ _ hATd.1 hX.1 (hProdB1.trans (by norm_num))
    have hAdd := b32_add_rel .zero _ b32_zero_fin hMul.1 (by
      rw [b32_zero_num, zero_add]
      have h1 := abs_sub_abs_le_abs_sub
        (numerical32 ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)))
        (numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 (getB32 xs u))
      linarith only [h1, hMul.2, hProdB1])
    have hAddE : |numerical32 (Binary32.zero.add
        ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u))) -
        (numerical32 td / 512) * numerical32 (getB32 xs u)| ≤ 1 / 100000 := by
      have hAE := abs_le.mp hAdd.2; rw [b32_zero_num, zero_add] at hAE
      have hME := abs_le.mp hMul.2
      have hDiff : |(numerical32 (r2a2AlphaLinInitConst.mul td) - numerical32 td / 512) *
          numerical32 (getB32 xs u)| ≤ 1 / 4000000 := by
        rw [abs_mul]
        exact (mul_le_mul hATdE hX.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hDE := abs_le.mp hDiff
      rw [abs_le]; constructor <;> linarith only [hAE.1, hAE.2, hME.1, hME.2, hDE.1, hDE.2]
    have hAddB : |numerical32 (Binary32.zero.add
        ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)))| ≤ 512 := by
      have h1 := abs_le.mp hAddE
      have h2 : |(numerical32 td / 512) * numerical32 (getB32 xs u)| ≤ 1 := by
        rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
        have : |numerical32 td| / 512 ≤ 1 := by linarith only [hTdB]
        exact (mul_le_mul this hX.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have h2' := abs_le.mp h2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
    rw [saturate_weightBound_id _ hAdd.1 hAddB]; exact hAddE
  intro u hu
  have hBound : base + 64 ≤ 128 := by rcases hBase with rfl | rfl <;> omega
  have hRec : ∀ (rem i : Nat) (wArr hArr : Array Binary32),
      i + rem = 64 → wArr.size = 128 →
      (∀ k, i ≤ k → k < 64 → getB32 wArr (base + k) = getB32 ws (base + k)) →
      (∀ k, k < i → k < 32 →
        |numerical32 (getB32 wArr (base + k)) -
          (numerical32 td / 512) * numerical32 (getB32 xs k)| ≤ 1 / 100000) →
      let out := foldNatRec rem i (wArr, hArr) fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let ai := admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps (getB32 betas idx)).mul Binary32.one)
        let stp := (ai.mul td).mul xi
        let wNew := ((getB32 p.1 idx).add stp).saturate
          defaultWeightBound.negate defaultWeightBound
        let hDecay := clampNonnegOp defaultR2A2CapOps (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 p.2 idx).mul hDecay).add stp).saturate
          defaultWeightBound.negate defaultWeightBound
        (setB32 p.1 idx wNew, setB32 p.2 idx hNew)
      ∀ k, k < 32 →
        |numerical32 (getB32 out.1 (base + k)) -
          (numerical32 td / 512) * numerical32 (getB32 xs k)| ≤ 1 / 100000 := by
    intro rem; induction rem with
    | zero =>
      intro i wArr hArr hS _ _ hDone
      dsimp only; unfold foldNatRec; intro k hk
      have hi64 : i = 64 := by omega
      subst hi64; exact hDone k (by omega) hk
    | succ rem ih =>
      intro i wArr hArr hS hWSz hRem hDone
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hIdxLt : base + i < 128 := by omega
      rw [hBetas (base + i) hIdxLt, hAiEq, hRem i le_rfl hiLt]
      refine ih (i + 1) _ _ (by omega) (by rw [setB32_size_eq, hWSz])
        (fun k hk1 hk2 => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem k (by omega) hk2)
        (fun k hk1 hk2 => ?_)
      by_cases hE : k = i
      · subst hE
        rw [getB32_setB32_eq _ _ _ (by omega), hWsP0 k hk2]
        exact hStep k hk2
      · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hDone k (by omega) hk2
  unfold updateWeightSliceCosted; rw [foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  exact hRec 64 0 ws hs rfl hSz (fun _ _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) u hu

theorem recAdvance_perc_zero_vh (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) (cPos : Bool)
    (hSizes : rec.traces.eBg.size = 16 ∧ rec.traces.eBv.size = 16 ∧
      rec.traces.eWg.size = 256 ∧ rec.traces.eWv.size = 256)
    (hInIdx : ∀ u k, u < 16 → k < 16 →
      getNat rec.wiring.inIdx (u * 16 + k) = Acorn.Cslu.slotChannel 64 8 u k)
    (hObs : ∀ j, getB32 obs j =
      if 32 ≤ j ∧ j < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ j ∧ j < 52 then cPos32 else .zero)
    (hHCur : ∀ i, i < 16 → getB32 rec.dyn.hCur i = .zero)
    (hFwdG : ∀ i, i < 16 → getB32 fwdG i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
    (hFwdV : ∀ i, i < 16 → getB32 fwdV i = .zero)
    (hEBgZ : ∀ i, i < 16 → IsZero32 (getB32 rec.traces.eBg i))
    (hEWgZ : ∀ idx, idx < 256 → IsZero32 (getB32 rec.traces.eWg idx)) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs fwdG fwdV fwdHNext).val
    out.traces.eBg.size = 16 ∧ out.traces.eBv.size = 16 ∧
    out.traces.eWg.size = 256 ∧ out.traces.eWv.size = 256 ∧
    out.params = rec.params ∧ out.wiring = rec.wiring ∧
    out.traces.vBg = rec.traces.vBg ∧ out.traces.vBv = rec.traces.vBv ∧
    out.traces.vWg = rec.traces.vWg ∧ out.traces.vWv = rec.traces.vWv ∧
    out.dyn.hCur = fwdHNext ∧
    (∀ i, IsZero32 (getB32 out.traces.eBg i)) ∧
    (∀ idx, IsZero32 (getB32 out.traces.eWg idx)) ∧
    (∀ i, i < 16 →
      getB32 out.traces.eBv i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBv i)
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))) ∧
    (∀ u k, u < 16 → k < 16 →
      let g := Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)
      let xk := getB32 obs (Acorn.Cslu.slotChannel 64 8 u k)
      let locV := admit32 (Conversion.narrow ((Conversion.widen g).mul (Conversion.widen xk)))
      getB32 out.traces.eWv (u * 16 + k) =
        Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWv (u * 16 + k)) g locV ∧
      (percSlotKind u k = 0 → IsZero32 locV) ∧
      (percSlotKind u k = 1 → locV.Finite ∧
        |numerical32 locV - cSign cPos * (g0Val u * numerical32 cPos32)| ≤ 1 / 1000000) ∧
      (percSlotKind u k = 2 → locV.Finite ∧
        |numerical32 locV - g0Val u * numerical32 cPos32| ≤ 1 / 1000000)) := by
  dsimp only
  have hAdv := recAdvanceTraces_perc_detail rec obs fwdG fwdV fwdHNext
    hSizes.1 hSizes.2.1 hSizes.2.2.1 hSizes.2.2.2
  dsimp only at hAdv
  have hAd0 : admit32 Binary32.zero = .zero := by decide
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  have hSub0 : PortableTrig.zero64.sub PortableTrig.zero64 = PortableTrig.zero64 := by decide
  have hMul0 : PortableTrig.zero64.mul PortableTrig.zero64 = PortableTrig.zero64 := by decide
  have hOneSub0 : PortableTrig.one64.sub PortableTrig.zero64 = PortableTrig.one64 := by decide
  have hNarrow0 : admit32 (Conversion.narrow PortableTrig.zero64) = .zero := by decide
  have hMul64Left0 : ∀ x : Binary64, x.Finite → IsZero64 (PortableTrig.zero64.mul x) :=
    fun x hx => by
    have hM := binary64_mul_finite_error PortableTrig.zero64 x zero64_finite hx
      (by rw [zero64_val, zero_mul, abs_zero]; norm_num)
    have hR := binary64_mul_roundNearestEven PortableTrig.zero64 x zero64_finite hx hM.1
    rw [zero64_val, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
    exact ⟨hM.1, by simpa using hR⟩
  have hMul64Right0 : ∀ x : Binary64, x.Finite → IsZero64 (x.mul PortableTrig.zero64) := fun x hx =>
    mul64_zero_right hx isZero64_zero
  have hDgDv : ∀ i, i < 16 →
      let g := Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)
      let g64 := Conversion.widen (admit32 g)
      let a64 := PortableTrig.one64.sub g64
      IsZero32 (admit32 (Conversion.narrow (((PortableTrig.zero64.sub PortableTrig.zero64).mul
        g64).mul a64))) ∧
      admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub
        (PortableTrig.zero64.mul PortableTrig.zero64)))) = g := by
    intro i hi; dsimp only
    have hGB := g0Val_all_bounds i hi
    have hGF : (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)).Finite :=
      unitAct32_gate_init_fin i hi
    have hG0 : 0 ≤ g0Val i := by linarith only [hGB.1]
    have hG1 : g0Val i ≤ 1 := by linarith only [hGB.2]
    have hAdG : admit32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) =
        Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) := admit32_of_finite _ hGF
    rw [hAdG]
    set g := Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)
    have hGVal : numerical32 g = g0Val i := rfl
    have hWGF : (Conversion.widen g).Finite := Conversion.widen_finite g hGF
    have hWGV : numerical64 (Conversion.widen g) = numerical32 g := numerical_widen_exact g hGF
    have hA64 := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g)
      one64_finite hWGF (by
        rw [one64_val, hWGV, hGVal, abs_le]; constructor <;> linarith only [hG0, hG1])
    constructor
    · rw [hSub0]
      have hN1 := hMul64Left0 (Conversion.widen g) hWGF
      have hN2 := mul64_zero_left hN1 hA64.1
      have hNZ := narrow_eq_of_val hN2.1 b32_zero_fin (by rw [b32_zero_num, abs_zero]; norm_num)
        (hN2.2.trans b32_zero_num.symm)
      rw [admit32_of_finite _ hNZ.1]; exact ⟨hNZ.1, hNZ.2.trans b32_zero_num⟩
    · rw [hMul0, hOneSub0]
      have hM1 := binary64_mul_finite_error (Conversion.widen g) PortableTrig.one64
        hWGF one64_finite (by
          rw [hWGV, hGVal, one64_val, mul_one, abs_le]; constructor <;> linarith only [hG0, hG1])
      have hM1V : numerical64 ((Conversion.widen g).mul PortableTrig.one64) = numerical32 g := by
        have hR := binary64_mul_roundNearestEven (Conversion.widen g) PortableTrig.one64
          hWGF one64_finite hM1.1
        rw [hWGV, one64_val, Rat.cast_one, mul_one] at hR
        rw [show (numerical32 g : ℝ) = numerical64 (Conversion.widen g) by
          rw [hWGV], roundNearestEven_exact64 _ hWGF, hWGV] at hR
        exact Rat.cast_injective hR
      have hN := narrow_eq_of_val hM1.1 hGF (by
        rw [hGVal, abs_le]; constructor <;> linarith only [hG0, hG1]) hM1V
      rw [admit32_of_finite _ hN.1]
      have hPos : 0 < numerical32 g := by rw [hGVal]; linarith only [hGB.1]
      exact eq_of_numerical32_eq_ne_zero _ _ hN.1 hGF hN.2 (ne_of_gt hPos)
  have hRtrlZ : ∀ (ePrev g dLoc : Binary32),
      IsZero32 ePrev → g.Finite → 0 ≤ numerical32 g → numerical32 g ≤ 1 → IsZero32 dLoc →
      IsZero32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc) := by
    intro ePrev g dLoc hEZ hGF hG0 hG1 hDZ
    have hP := rtrlTrace32_small_props ePrev g dLoc hEZ.1 hGF hDZ.1
      (by rw [hEZ.2, abs_zero]; norm_num) hG0 hG1 (by rw [hDZ.2, abs_zero]; norm_num)
    refine ⟨hP.1, ?_⟩
    unfold Acorn.Cslu.rtrlTrace32; dsimp only
    rw [admit32_of_finite ePrev hEZ.1, admit32_of_finite g hGF, admit32_of_finite dLoc hDZ.1]
    have hWGF : (Conversion.widen g).Finite := Conversion.widen_finite g hGF
    have hWGV : numerical64 (Conversion.widen g) = numerical32 g := numerical_widen_exact g hGF
    have hOm := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g)
      one64_finite hWGF (by rw [one64_val, hWGV, abs_le]; constructor <;> linarith only [hG0, hG1])
    have hMZ := mul64_zero_right hOm.1 (widen_of_isZero32 hEZ)
    have hAZ := add64_zero_right hMZ.1 (widen_of_isZero32 hDZ)
      (by rw [hMZ.2, abs_zero]; norm_num)
    have hNZ := narrow_eq_of_val hAZ.1 b32_zero_fin (by rw [b32_zero_num, abs_zero]; norm_num)
      (hAZ.2.trans (hMZ.2.trans b32_zero_num.symm))
    rw [admit32_of_finite _ hNZ.1]; exact hNZ.2.trans b32_zero_num
  refine ⟨hAdv.1, hAdv.2.1, hAdv.2.2.1, hAdv.2.2.2.1, hAdv.2.2.2.2.1, hAdv.2.2.2.2.2.1,
    hAdv.2.2.2.2.2.2.1, hAdv.2.2.2.2.2.2.2.1, hAdv.2.2.2.2.2.2.2.2.1, hAdv.2.2.2.2.2.2.2.2.2.1,
    hAdv.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < 16
    · have hA := hAdv.2.2.2.2.2.2.2.2.2.2.2 i hi
      rw [hFwdG i hi, hFwdV i hi, hHCur i hi, hAd0, hW0] at hA
      rw [hA.1]
      have hGB := g0Val_all_bounds i hi
      exact hRtrlZ _ _ _ (hEBgZ i hi) (unitAct32_gate_init_fin i hi)
        (by change 0 ≤ g0Val i; linarith only [hGB.1])
        (by change g0Val i ≤ 1; linarith only [hGB.2]) (hDgDv i hi).1
    · unfold getB32; rw [dite_eq_right (by rw [hAdv.1]; omega)]; exact isZero32_zero
  · intro idx
    by_cases hidx : idx < 256
    · have hU : idx / 16 < 16 := by omega
      have hK : idx % 16 < 16 := by omega
      have hEq : (idx / 16) * 16 + idx % 16 = idx := by omega
      have hA := (hAdv.2.2.2.2.2.2.2.2.2.2.2 (idx / 16) hU).2.2 (idx % 16) hK
      rw [hEq, hFwdG _ hU, hFwdV _ hU, hHCur _ hU, hAd0, hW0] at hA
      rw [hA.1]
      have hObsF : (getB32 obs (getNat rec.wiring.inIdx idx)).Finite := by
        rw [hObs]; split
        · cases cPos <;> [exact cNeg32_fin; exact cPos32_fin]
        · split
          · exact cPos32_fin
          · exact b32_zero_fin
      have hLocZ : IsZero32 (admit32 (Conversion.narrow ((Conversion.widen (admit32
          (admit32 (Conversion.narrow (((PortableTrig.zero64.sub PortableTrig.zero64).mul
            (Conversion.widen (admit32 (Acorn.Cslu.unitAct32 .gate
              (Acorn.Cslu.initBgForUnit (idx / 16)))))).mul
            (PortableTrig.one64.sub (Conversion.widen (admit32 (Acorn.Cslu.unitAct32 .gate
              (Acorn.Cslu.initBgForUnit (idx / 16))))))))))).mul
          (Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx))))))) := by
        rw [admit32_of_finite _ hObsF]
        have hDgZ := isZero32_admit32 (hDgDv _ hU).1
        have hMZ := mul64_zero_left (widen_of_isZero32 hDgZ) (Conversion.widen_finite _ hObsF)
        have hNZ := narrow_eq_of_val hMZ.1 b32_zero_fin (by rw [b32_zero_num, abs_zero]; norm_num)
          (hMZ.2.trans b32_zero_num.symm)
        rw [admit32_of_finite _ hNZ.1]; exact ⟨hNZ.1, hNZ.2.trans b32_zero_num⟩
      have hGB := g0Val_all_bounds _ hU
      exact hRtrlZ _ _ _ (hEWgZ idx hidx) (unitAct32_gate_init_fin _ hU)
        (by change 0 ≤ g0Val (idx / 16); linarith only [hGB.1])
        (by change g0Val (idx / 16) ≤ 1; linarith only [hGB.2]) hLocZ
    · unfold getB32; rw [dite_eq_right (by rw [hAdv.2.2.1]; omega)]; exact isZero32_zero
  · intro i hi
    have hA := hAdv.2.2.2.2.2.2.2.2.2.2.2 i hi
    rw [hFwdG i hi, hFwdV i hi, hHCur i hi, hAd0, hW0] at hA
    rw [hA.2.1, (hDgDv i hi).2]
  · intro u k hu hk
    have hA := (hAdv.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2 k hk
    rw [hFwdG u hu, hFwdV u hu, hHCur u hu, hAd0, hW0, hInIdx u k hu hk] at hA
    have hGB := g0Val_all_bounds u hu
    have hGF : (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)).Finite :=
      unitAct32_gate_init_fin u hu
    have hObsF : (getB32 obs (Acorn.Cslu.slotChannel 64 8 u k)).Finite := by
      rw [hObs]; split
      · cases cPos <;> [exact cNeg32_fin; exact cPos32_fin]
      · split
        · exact cPos32_fin
        · exact b32_zero_fin
    have hEqV : getB32 (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs fwdG fwdV
        fwdHNext).val.traces.eWv (u * 16 + k) =
        Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWv (u * 16 + k))
          (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))
          (admit32 (Conversion.narrow ((Conversion.widen
            (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u))).mul
            (Conversion.widen (getB32 obs (Acorn.Cslu.slotChannel 64 8 u k)))))) := by
      rw [hA.2, (hDgDv u hu).2, admit32_of_finite _ hGF, admit32_of_finite _ hObsF]
    refine ⟨hEqV, fun hK0 => ?_, fun hK1 => ?_, fun hK2 => ?_⟩
    · have hCh := (percSlotKind_eq_0_iff u k).mp hK0
      have hX0 : getB32 obs (Acorn.Cslu.slotChannel 64 8 u k) = .zero := by
        rw [hObs, ite_eq_right hCh.1, ite_eq_right hCh.2]
      rw [hX0, hW0]
      have hMZ := hMul64Right0 _ (Conversion.widen_finite _ hGF)
      have hNZ := narrow_eq_of_val hMZ.1 b32_zero_fin (by rw [b32_zero_num, abs_zero]; norm_num)
        (hMZ.2.trans b32_zero_num.symm)
      rw [admit32_of_finite _ hNZ.1]; exact ⟨hNZ.1, hNZ.2.trans b32_zero_num⟩
    · have hCh := (percSlotKind_eq_1_iff u k).mp hK1
      have hX1 : getB32 obs (Acorn.Cslu.slotChannel 64 8 u k) =
          if cPos then cPos32 else cNeg32 := by rw [hObs, ite_eq_left hCh]
      rw [hX1]
      have hXF : (if cPos then cPos32 else cNeg32).Finite := by
        cases cPos <;> [exact cNeg32_fin; exact cPos32_fin]
      have hXV : numerical32 (if cPos then cPos32 else cNeg32) =
          cSign cPos * numerical32 cPos32 := by
        cases cPos
        · simp only [cSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, cNeg32_num, cPos32_num]
        · simp only [cSign, ↓reduceIte, one_mul]
      have hWGF := Conversion.widen_finite _ hGF; have hWGV := numerical_widen_exact _ hGF
      have hWXF := Conversion.widen_finite _ hXF; have hWXV := numerical_widen_exact _ hXF
      have hGVal : numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) =
          g0Val u := rfl
      set p64 := (Conversion.widen (Acorn.Cslu.unitAct32 .gate
        (Acorn.Cslu.initBgForUnit u))).mul (Conversion.widen (if cPos then cPos32 else cNeg32))
      have hMul := binary64_mul_finite_error _ _ hWGF hWXF (by
        rw [hWGV, hWXV, hGVal, hXV, abs_mul, abs_mul]
        have hCs : |cSign cPos| = 1 := by cases cPos <;> norm_num [cSign]
        rw [hCs, one_mul, abs_of_nonneg (by linarith only [hGB.1]), cPos32_num]
        norm_num; linarith only [hGB.2])
      have hMB : |numerical64 p64| ≤ 1 := by
        have hE := abs_le.mp hMul.2; rw [hWGV, hWXV, hGVal, hXV] at hE
        have hP : |g0Val u * (cSign cPos * numerical32 cPos32)| ≤ 4 / 5 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hGB.1])]
          have hCs : |cSign cPos| = 1 := by cases cPos <;> norm_num [cSign]
          rw [hCs, one_mul, cPos32_num]; norm_num; linarith only [hGB.2]
        have hP' := abs_le.mp hP
        rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2]
      have hNar := narrow_finite_and_error p64 hMul.1 (B := 1) (by norm_num) (by
        have h1 := (Rat.cast_le (K := ℝ)).mpr hMB
        simpa only [Rat.cast_abs, Rat.cast_one] using h1)
      have hUlp : ulp _root_.Float.Model.Format.binary32 (numerical64 p64 : ℝ) ≤
          (2 : ℝ) ^ (-23 : Int) := by
        have h := ulp32_le_of_abs_le_zpow (k := 0) (by norm_num) (by
          have h1 := (Rat.cast_le (K := ℝ)).mpr hMB
          simpa only [Rat.cast_abs, Rat.cast_one, zpow_zero] using h1)
        simpa using h
      have hNarQ : |numerical32 (Conversion.narrow p64) - numerical64 p64| ≤ 1 / 2000000 := by
        apply (Rat.cast_le (K := ℝ)).mp; push_cast
        have h2 : ulp _root_.Float.Model.Format.binary32 (numerical64 p64 : ℝ) / 2 ≤
            1 / 2000000 := by
          norm_num at hUlp; linarith only [hUlp]
        exact hNar.2.trans h2
      rw [admit32_of_finite _ hNar.1]
      refine ⟨hNar.1, ?_⟩
      have h1 := abs_le.mp hNarQ; have h2 := abs_le.mp hMul.2; rw [hWGV, hWXV, hGVal, hXV] at h2
      rw [abs_le]; constructor <;>
        linarith only [h1.1, h1.2, h2.1, h2.2,
          show g0Val u * (cSign cPos * numerical32 cPos32) =
            cSign cPos * (g0Val u * numerical32 cPos32) by ring]
    · have hCh := (percSlotKind_eq_2_iff u k).mp hK2
      have hX2 : getB32 obs (Acorn.Cslu.slotChannel 64 8 u k) = cPos32 := by
        rw [hObs, ite_eq_right (by omega), ite_eq_left hCh]
      rw [hX2]
      have hWGF := Conversion.widen_finite _ hGF; have hWGV := numerical_widen_exact _ hGF
      have hWXF := Conversion.widen_finite cPos32 cPos32_fin
      have hWXV := numerical_widen_exact cPos32 cPos32_fin
      have hGVal : numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit u)) =
          g0Val u := rfl
      set p64 := (Conversion.widen (Acorn.Cslu.unitAct32 .gate
        (Acorn.Cslu.initBgForUnit u))).mul (Conversion.widen cPos32)
      have hMul := binary64_mul_finite_error _ _ hWGF hWXF (by
        rw [hWGV, hWXV, hGVal, abs_mul, abs_of_nonneg (by linarith only [hGB.1]), cPos32_num]
        norm_num; linarith only [hGB.2])
      have hMB : |numerical64 p64| ≤ 1 := by
        have hE := abs_le.mp hMul.2; rw [hWGV, hWXV, hGVal] at hE
        have hP : |g0Val u * numerical32 cPos32| ≤ 4 / 5 := by
          rw [abs_mul, abs_of_nonneg (by linarith only [hGB.1]), cPos32_num]
          norm_num; linarith only [hGB.2]
        have hP' := abs_le.mp hP
        rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2]
      have hNar := narrow_finite_and_error p64 hMul.1 (B := 1) (by norm_num) (by
        have h1 := (Rat.cast_le (K := ℝ)).mpr hMB
        simpa only [Rat.cast_abs, Rat.cast_one] using h1)
      have hUlp : ulp _root_.Float.Model.Format.binary32 (numerical64 p64 : ℝ) ≤
          (2 : ℝ) ^ (-23 : Int) := by
        have h := ulp32_le_of_abs_le_zpow (k := 0) (by norm_num) (by
          have h1 := (Rat.cast_le (K := ℝ)).mpr hMB
          simpa only [Rat.cast_abs, Rat.cast_one, zpow_zero] using h1)
        simpa using h
      have hNarQ : |numerical32 (Conversion.narrow p64) - numerical64 p64| ≤ 1 / 2000000 := by
        apply (Rat.cast_le (K := ℝ)).mp; push_cast
        have h2 : ulp _root_.Float.Model.Format.binary32 (numerical64 p64 : ℝ) / 2 ≤
            1 / 2000000 := by
          norm_num at hUlp; linarith only [hUlp]
        exact hNar.2.trans h2
      rw [admit32_of_finite _ hNar.1]
      refine ⟨hNar.1, ?_⟩
      have h1 := abs_le.mp hNarQ; have h2 := abs_le.mp hMul.2; rw [hWGV, hWXV, hGVal] at h2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

private theorem foldNatRec_push3_size (f : Nat → Binary32 × Binary32 × Binary32) :
    ∀ rem start (gs vs hs : Array Binary32),
      gs.size = start → vs.size = start → hs.size = start →
      let out := foldNatRec rem start (gs, vs, hs) fun p k =>
        (p.1.push (f k).1, p.2.1.push (f k).2.1, p.2.2.push (f k).2.2)
      out.1.size = start + rem ∧ out.2.1.size = start + rem ∧ out.2.2.size = start + rem := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  | succ rem ih =>
    intro start gs vs hs h1 h2 h3
    unfold foldNatRec; dsimp only
    have h := ih (start + 1) (gs.push (f start).1) (vs.push (f start).2.1) (hs.push (f start).2.2)
      (by rw [Array.size_push, h1]) (by rw [Array.size_push, h2]) (by rw [Array.size_push, h3])
    dsimp only at h
    exact ⟨by omega, by omega, by omega⟩

theorem recForward_perc_sizes (rec : Acorn.Cslu.RecState) (obs : Array Binary32) :
    let out := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs).val
    out.1.size = 16 ∧ out.2.1.size = 16 ∧ out.2.2.size = 16 := by
  dsimp only
  generalize hCfg : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hMU : cfg.memUnits = 16 := by rw [← hCfg]; rfl
  unfold Acorn.Cslu.recForwardCosted; rw [foldNatCosted_val]; unfold foldNat
  simp only [costedBind_val, CostedWith.op_val]
  have h := foldNatRec_push3_size
    (fun k => (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs k).val)
    cfg.memUnits 0 (Array.mkEmpty cfg.memUnits) (Array.mkEmpty cfg.memUnits)
    (Array.mkEmpty cfg.memUnits) rfl rfl rfl
  simpa only [Nat.zero_add, hMU] using h

theorem forwardPool1Unit_zeroQ_exact (sp : Acorn.R2A2Cap.SparseParams)
    (cross : Acorn.Cslu.CrossExtra) (obs hNext : Array Binary32) (u : Nat)
    (hGateB : getB32 sp.gateB u = .zero) (hHN : ∀ i, i < 16 → getB32 hNext i = .zero) :
    (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) sp cross obs hNext u).val.2.2 =
      .zero := by
  unfold Acorn.Cslu.forwardPool1UnitCosted; dsimp only
  rw [costedBind_val, CostedWith.op_val]
  have hMU : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).memUnits = 16 := rfl
  rw [hMU, hGateB]
  have hAd0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  rw [hAd0]
  have hDot0 : ∀ (rem i : Nat) (acc : Binary64), i + rem = 16 → acc = Conversion.widen .zero →
      foldNatRec rem i acc (fun s j =>
        let wi := getB32 cross.gateWMem ((u - (Acorn.Cslu.Config.forWire
          perceivingProbeWireInterface).baseCfg.bankSize / 2) * 16 + j)
        let xi := getB32 hNext j
        if wi == .zero || xi == .zero then s
        else s.add ((Conversion.widen wi).mul (Conversion.widen xi))) =
        Conversion.widen .zero := by
    intro rem; induction rem with
    | zero => intro _ _ _ hA; exact hA
    | succ rem ih =>
      intro i acc hS hA
      unfold foldNatRec; dsimp only
      rw [hHN i (by omega)]; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
      exact ih (i + 1) acc (by omega) hA
  have hDW : (Acorn.Cslu.dotWideCosted cross.gateWMem hNext 16
      ((u - (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.bankSize / 2) * 16)
      (Conversion.widen .zero)).val = Conversion.widen .zero := by
    unfold Acorn.Cslu.dotWideCosted; rw [foldNatCosted_val]; unfold foldNat
    simp only [CostedWith.op_val]
    exact hDot0 16 0 (Conversion.widen .zero) rfl rfl
  rw [hDW]
  have hFinal : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Conversion.narrow (Conversion.widen Binary32.zero)) = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  exact hFinal


end AcornVerif.V2.CsluPerceivingSteps
