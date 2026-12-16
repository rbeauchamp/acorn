module

public import AcornVerif.V2.CsluPerceivingDynPart3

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

theorem recLearnMat_perc_detail (td : Binary32) (jPrev es vs : Array Binary32)
    (dq0 : Binary64) (B : Nat → ℚ)
    (hVsSz : vs.size = 256)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hDq0F : dq0.Finite) (hDq0B : |numerical64 dq0| ≤ 1)
    (hSumB : ∑ u ∈ Finset.range 16, B u ≤ 2)
    (hB0 : ∀ u, u < 16 → 0 ≤ B u)
    (hJ : ∀ u, u < 16 → (getB32 jPrev u).Finite ∧ |numerical32 (getB32 jPrev u)| ≤ 1 / 5)
    (hAll : ∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      (getB32 es idx).Finite ∧ |numerical32 (getB32 es idx)| ≤ 4 ∧
      (getB32 vs idx).Finite ∧ 0 ≤ numerical32 (getB32 vs idx) ∧
      numerical32 (getB32 vs idx) ≤ 1024 ∧
      (percSlotKind u k = 0 → IsZero32 (getB32 es idx)) ∧
      (percSlotKind u k ≠ 0 →
        |numerical32 (getB32 jPrev u)| * |numerical32 (getB32 es idx)| ≤ B u)) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td
      jPrev es vs dq0).val
    out.1.size = 256 ∧ out.2.1.size = 256 ∧ out.2.2.Finite ∧
    |numerical64 out.2.2 - numerical64 dq0| ≤
      2 * (∑ u ∈ Finset.range 16, B u) * (502 / 10000) + 64 / 100000 ∧
    ∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
        (getB32 jPrev u) (getB32 es idx) (getB32 vs idx)
      getB32 out.1 idx = r.1 ∧ getB32 out.2.1 idx = r.2.1 := by
  dsimp only
  have hGen : ∀ (cfg : Acorn.Cslu.Config),
      cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface →
      let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td
        jPrev es vs dq0).val
      out.1.size = 256 ∧ out.2.1.size = 256 ∧ out.2.2.Finite ∧
      |numerical64 out.2.2 - numerical64 dq0| ≤
        2 * (∑ u ∈ Finset.range 16, B u) * (502 / 10000) + 64 / 100000 ∧
      ∀ u k, u < 16 → k < 16 →
        let idx := u * 16 + k
        let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev u) (getB32 es idx) (getB32 vs idx)
        getB32 out.1 idx = r.1 ∧ getB32 out.2.1 idx = r.2.1 := by
    intro cfg hCfg
    have hSF : cfg.sparseFanIn = 16 := by rw [hCfg]; rfl
    have hNW : cfg.memUnits * cfg.sparseFanIn = 256 := by rw [hCfg]; rfl
    unfold Acorn.Cslu.recLearnMatCosted foldNatCosted; dsimp only
    let termB (idx : Nat) : ℚ :=
      if percSlotKind (idx / 16) (idx % 16) = 0 then 0
      else B (idx / 16) * (502 / 10000) + 2 / 100000
    have hTotTerm : ∑ idx ∈ Finset.range 256, termB idx =
        2 * (∑ u ∈ Finset.range 16, B u) * (502 / 10000) + 64 / 100000 := by
      have h1 := sum_active_slots_256 (fun u => B u * (502 / 10000) + 2 / 100000)
      change ∑ idx ∈ Finset.range 256, termB idx = _ at h1
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      norm_num; ring
    have hTermNN : ∀ idx, idx < 256 → 0 ≤ termB idx := fun idx hidx => by
      dsimp only [termB]; split
      · exact le_rfl
      · have := hB0 (idx / 16) (by omega); linarith
    have hPrefLe : ∀ n, n ≤ 256 → ∑ idx ∈ Finset.range n, termB idx ≤ 1 / 2 := fun n hn => by
      have h1 : ∑ idx ∈ Finset.range n, termB idx ≤ ∑ idx ∈ Finset.range 256, termB idx :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          (fun i hi _ => hTermNN i (Finset.mem_range.mp hi))
      rw [hTotTerm] at h1; linarith only [h1, hSumB]
    have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
        start + rem = 256 → vArr.size = 256 → rsArr.size = start →
        (∀ idx, start ≤ idx → idx < 256 → getB32 vArr idx = getB32 vs idx) →
        (∀ idx, idx < start →
          let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
            (getB32 jPrev (idx / 16)) (getB32 es idx) (getB32 vs idx)
          getB32 vArr idx = r.1 ∧ getB32 rsArr idx = r.2.1) →
        dq.Finite →
        |numerical64 dq - numerical64 dq0| ≤ ∑ idx ∈ Finset.range start, termB idx →
        let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) idx =>
          let ji := getB32 jPrev (idx / cfg.sparseFanIn)
          let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
            ji (getB32 es idx) (getB32 vArr idx)
          CostedWith.op .sparseBackprop (setB32 vArr idx vNew, rsArr.push stp, dq.add dqi)).val
        out.1.size = 256 ∧ out.2.1.size = 256 ∧ out.2.2.Finite ∧
        |numerical64 out.2.2 - numerical64 dq0| ≤ ∑ idx ∈ Finset.range 256, termB idx ∧
        ∀ idx, idx < 256 →
          let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
            (getB32 jPrev (idx / 16)) (getB32 es idx) (getB32 vs idx)
          getB32 out.1 idx = r.1 ∧ getB32 out.2.1 idx = r.2.1 := by
      intro rem; induction rem with
      | zero =>
        intro start vArr rsArr dq hS hVSz hRSz _ hDone hDqF hDqE
        unfold foldNatRecCosted; rw [CostedWith.op_val]
        have : start = 256 := by omega
        subst this; exact ⟨hVSz, hRSz, hDqF, hDqE, hDone⟩
      | succ rem ih =>
        intro start vArr rsArr dq hS hVSz hRSz hRem hDone hDqF hDqE
        unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
        dsimp only
        have hOldEq : getB32 vArr start = getB32 vs start := hRem start le_rfl (by omega)
        have hJiEq : getB32 jPrev (start / cfg.sparseFanIn) = getB32 jPrev (start / 16) := by
          rw [hSF]
        have hU : start / 16 < 16 := by omega
        have hK : start % 16 < 16 := by omega
        have hIdxEq : (start / 16) * 16 + start % 16 = start := by omega
        have hJu := hJ (start / 16) hU
        have hA := hAll (start / 16) (start % 16) hU hK
        dsimp only at hA; rw [hIdxEq] at hA
        have hSt := slotStepUpdate_perc_props td (getB32 jPrev (start / 16)) (getB32 es start)
          (getB32 vs start) hTdF hTdB hJu.1 hJu.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
        rw [← hCfg] at hSt
        rw [hOldEq, hJiEq]
        set r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev (start / 16)) (getB32 es start) (getB32 vs start)
        have hDqB : |numerical64 dq| ≤ 2 := by
          have h1 := abs_le.mp hDqE; have h2 := abs_le.mp hDq0B
          have hP := hPrefLe start (by omega)
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hP]
        have hAddStep : (dq.add r.2.2).Finite ∧
            |numerical64 (dq.add r.2.2) - numerical64 dq0| ≤
              ∑ idx ∈ Finset.range (start + 1), termB idx := by
          rw [Finset.sum_range_succ]
          by_cases h0 : percSlotKind (start / 16) (start % 16) = 0
          · have hZ := hSt.2.2.2.2.2.2.2.1 (Or.inr (hA.2.2.2.2.2.1 h0))
            have hAZ := add64_zero_right hDqF hZ.2.2 (hDqB.trans (by norm_num))
            have hT0 : termB start = 0 := by dsimp only [termB]; rw [ite_eq_left h0]
            rw [hAZ.2, hT0, add_zero]; exact ⟨hAZ.1, hDqE⟩
          · have hAct := hA.2.2.2.2.2.2 h0
            have hDqiB : |numerical64 r.2.2| ≤ B (start / 16) * (502 / 10000) + 1 / 100000 := by
              have h1 : |numerical64 r.2.2| ≤
                  |numerical32 (getB32 jPrev (start / 16))| * |numerical32 (getB32 es start)| *
                    (502 / 10000) + 1 / 100000 := hSt.2.2.2.2.2.2.1
              linarith only [h1, hAct]
            have hBuLe : B (start / 16) ≤ 2 := by
              have hM : B (start / 16) ≤ ∑ u ∈ Finset.range 16, B u :=
                Finset.single_le_sum (fun u hu => hB0 u (Finset.mem_range.mp hu))
                  (Finset.mem_range.mpr hU)
              linarith only [hM, hSumB]
            have hAdd := binary64_add_finite_error dq r.2.2 hDqF hSt.2.2.1 (by
              have hTri := abs_add_le (numerical64 dq) (numerical64 r.2.2)
              linarith only [hTri, hDqB, hDqiB, hBuLe])
            have hT1 : termB start = B (start / 16) * (502 / 10000) + 2 / 100000 := by
              dsimp only [termB]; rw [ite_eq_right h0]
            rw [hT1]
            have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hDqE; have h3 := abs_le.mp hDqiB
            exact ⟨hAdd.1, by
              rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]⟩
        refine ih (start + 1) (setB32 vArr start r.1) (rsArr.push r.2.1) (dq.add r.2.2) (by omega)
          (by rw [setB32_size_eq, hVSz]) (by rw [Array.size_push, hRSz])
          (fun idx h1 h2 => by
            rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem idx (by omega) h2)
          (fun idx hidx => ?_) hAddStep.1 hAddStep.2
        by_cases hE : idx = start
        · subst hE
          refine ⟨by rw [getB32_setB32_eq _ _ _ (by omega)], ?_⟩
          unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          rw [Array.getElem_push, dite_eq_right (by omega)]
          rfl
        · have hLtR : idx < rsArr.size := by omega
          have hDi := hDone idx (by omega)
          refine ⟨by rw [getB32_setB32_ne _ _ _ _ hE]; exact hDi.1, ?_⟩
          unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          simp only [Array.getElem_push, hLtR, ↓reduceDIte]
          have h2 := hDi.2; unfold getB32 at h2; rw [dite_eq_left hLtR] at h2; exact h2
    have hR := hRec (cfg.memUnits * cfg.sparseFanIn) 0 vs
      (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn)) dq0 (by omega) hVsSz rfl (fun _ _ _ => rfl)
      (fun _ h => absurd h (Nat.not_lt_zero _)) hDq0F
      (by rw [sub_self, abs_zero, Finset.sum_range_zero])
    rw [hTotTerm] at hR
    refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, fun u k hu hk => ?_⟩
    have hIdx := hR.2.2.2.2 (u * 16 + k) (by omega)
    have hD : (u * 16 + k) / 16 = u := by omega
    rw [hD] at hIdx; exact hIdx
  exact hGen (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rfl

set_option maxRecDepth 16384 in
theorem sqrt_sixteen_eq_four :
    Portable.sqrt (⟨0x41800000⟩ : Binary32) = ⟨0x40800000⟩ := by decide

theorem l2ProjectMatrix_perc_id (ws : Array Binary32) (maxNorm : Binary32)
    (hMaxF : maxNorm.Finite) (hMaxGe : 5 ≤ numerical32 maxNorm)
    (hWs : ∀ i k, i < 16 → k < 16 →
      (getB32 ws (i * 16 + k)).Finite ∧ |numerical32 (getB32 ws (i * 16 + k))| ≤ 3 / 4 ∧
      (percSlotKind i k = 0 → IsZero32 (getB32 ws (i * 16 + k)))) :
    (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16 maxNorm ws).val = ws := by
  have hRow : ∀ i, i < 16 →
      (Acorn.Cslu.l2ProjectRowCosted Acorn.Cslu.defaultCsluOps 16 (i * 16) maxNorm ws).val =
        ws := by
    intro i hi
    unfold Acorn.Cslu.l2ProjectRowCosted
    rw [costedBind_val, foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    have hLoop : ∀ (rem start : Nat) (sq : Binary64), start + rem = 16 →
        sq.Finite → 0 ≤ numerical64 sq → numerical64 sq ≤ (start : ℚ) * (6 / 10) →
        let out := foldNatRec rem start sq fun s k =>
          let w64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 ws (i * 16 + k)))
          s.add (w64.mul w64)
        out.Finite ∧ 0 ≤ numerical64 out ∧ numerical64 out ≤ 16 * (6 / 10) := by
      intro rem; induction rem with
      | zero =>
        intro start sq hS hF h0 hHi
        unfold foldNatRec; dsimp only
        have : start = 16 := by omega
        subst this; exact ⟨hF, h0, by simpa using hHi⟩
      | succ rem ih =>
        intro start sq hS hF h0 hHi
        unfold foldNatRec; dsimp only
        have hW := hWs i start hi (by omega)
        rw [admitCsluOp_default, admit32_of_finite _ hW.1]
        have hW64 := widen_fin_val _ hW.1
        have hStLe : (start : ℚ) ≤ 16 := by exact_mod_cast (by omega : start ≤ 16)
        set sqi := (Conversion.widen (getB32 ws (i * 16 + start))).mul
          (Conversion.widen (getB32 ws (i * 16 + start)))
        have hSq := binary64_mul_finite_error _ _ hW64.1 hW64.1 (by
          rw [hW64.2, abs_mul]
          nlinarith only [hW.2.1, abs_nonneg (numerical32 (getB32 ws (i * 16 + start)))])
        have hSqNN : 0 ≤ numerical64 sqi := by
          have hR := binary64_mul_roundNearestEven _ _ hW64.1 hW64.1 hSq.1
          rw [hW64.2] at hR
          have hP : (0 : ℝ) ≤ (numerical32 (getB32 ws (i * 16 + start)) : ℝ) *
              (numerical32 (getB32 ws (i * 16 + start)) : ℝ) := mul_self_nonneg _
          exact (Rat.cast_nonneg (K := ℝ)).mp
            (hR ▸ roundNearestEven_nonneg _root_.Float.Model.Format.binary64 hP)
        have hSqHi : numerical64 sqi ≤ 59 / 100 := by
          have h1 := (abs_le.mp hSq.2).2; rw [hW64.2] at h1
          have h2 : numerical32 (getB32 ws (i * 16 + start)) *
              numerical32 (getB32 ws (i * 16 + start)) ≤ 9 / 16 := by
            have := abs_le.mp hW.2.1; nlinarith only [this.1, this.2]
          linarith only [h1, h2]
        have hAdd := binary64_add_finite_error sq sqi hF hSq.1 (by
          rw [abs_of_nonneg (by linarith only [h0, hSqNN])]; linarith only [hHi, hStLe, hSqHi])
        have hAddNN : 0 ≤ numerical64 (sq.add sqi) := by
          have hR := binary64_add_roundNearestEven sq sqi hF hSq.1 hAdd.1
          have hP : (0 : ℝ) ≤ (numerical64 sq : ℝ) + (numerical64 sqi : ℝ) := by
            have hA : (0 : ℝ) ≤ (numerical64 sq : ℝ) := by exact_mod_cast h0
            have hB : (0 : ℝ) ≤ (numerical64 sqi : ℝ) := by exact_mod_cast hSqNN
            linarith
          exact (Rat.cast_nonneg (K := ℝ)).mp
            (hR ▸ roundNearestEven_nonneg _root_.Float.Model.Format.binary64 hP)
        refine ih (start + 1) _ (by omega) hAdd.1 hAddNN ?_
        have h1 := (abs_le.mp hAdd.2).2
        have hCast : ((start + 1 : Nat) : ℚ) = (start : ℚ) + 1 := by push_cast; ring
        rw [hCast]; linarith only [h1, hHi, hSqHi]
    have hL := hLoop 16 0 PortableTrig.zero64 rfl zero64_finite
      (by rw [zero64_val]) (by rw [zero64_val]; norm_num)
    generalize hSqDef : (foldNatRec 16 0 PortableTrig.zero64 fun s k =>
      let w64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 ws (i * 16 + k)))
      s.add (w64.mul w64)) = sq64 at hL ⊢
    have hNar := narrow_err_le sq64 hL.1 5 (1 / 1000) (by decide) (by decide) (by norm_num) (by
      have h32 : (2 : ℚ) ^ (5 : Int) = 32 := by norm_num
      rw [h32, abs_of_nonneg hL.2.1]; linarith only [hL.2.2])
    have hAd1 := admitNonneg32_props (Conversion.narrow sq64)
    have hAd1Le : numerical32 (Acorn.Cslu.admitNonneg32 (Conversion.narrow sq64)) ≤ 16 := by
      unfold Acorn.Cslu.admitNonneg32; split
      · have h1 := (abs_le.mp hNar.2).2; linarith only [h1, hL.2.2]
      · rw [b32_zero_num]; norm_num
    have hSqrt := sqrt_mono (Acorn.Cslu.admitNonneg32 (Conversion.narrow sq64)) ⟨0x41800000⟩
      hAd1.1 (by decide) hAd1.2.1 (by
        have h16 : numerical32 (⟨0x41800000⟩ : Binary32) = 16 := by
          change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; norm_num
        rw [h16]; exact hAd1Le)
    rw [sqrt_sixteen_eq_four] at hSqrt
    have h4 : numerical32 (⟨0x40800000⟩ : Binary32) = 4 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = 4; norm_num
    rw [h4] at hSqrt
    have hSqrtF := sqrt_finite _ hAd1.1 hAd1.2.1
    have hSqrt0 := sqrt_nonneg _ hAd1.1 hAd1.2.1
    have hNrmAd := (admitNonneg32_props (Portable.sqrt (Acorn.Cslu.admitNonneg32
      (Conversion.narrow sq64)))).2.2.2 hSqrtF hSqrt0
    have hNotLt : maxNorm.less (Acorn.Cslu.admitNonneg32 (Portable.sqrt
        (Acorn.Cslu.admitNonneg32 (Conversion.narrow sq64)))) = false := by
      rw [numerical32_less _ _ hMaxF (admitNonneg32_props _).1, hNrmAd,
        decide_eq_false_iff_not]
      linarith only [hMaxGe, hSqrt]
    rw [CostedWith.ite_val, hNotLt, Bool.false_and, ite_eq_right Bool.false_ne_true,
      CostedWith.op_val]
  unfold Acorn.Cslu.l2ProjectMatrixCosted
  rw [foldNatCosted_val]; unfold foldNat
  have hRec : ∀ rem start, start + rem = 16 →
      foldNatRec rem start ws (fun arr i =>
        (Acorn.Cslu.l2ProjectRowCosted Acorn.Cslu.defaultCsluOps 16 (i * 16) maxNorm arr).val) =
      ws := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro start hS; unfold foldNatRec; dsimp only
      rw [hRow start (by omega)]; exact ih (start + 1) (by omega)
  exact hRec 16 0 rfl

theorem zero64_add_negZero64 :
    PortableTrig.zero64.add (PortableTrig.one64.mul (Conversion.widen (⟨0x80000000⟩ : Binary32))) =
      PortableTrig.zero64 := by decide

theorem applyParamSlice_weight_one (th rs : Array Binary32)
    (hThSz : th.size = 256)
    (hTh : ∀ idx, idx < 256 → (getB32 th idx).Finite ∧ |numerical32 (getB32 th idx)| ≤ 1 / 2)
    (hRs : ∀ idx, idx < 256 →
      (getB32 rs idx).Finite ∧ |numerical32 (getB32 rs idx)| ≤ 501 / 10000) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
      .weight Binary32.one 256 th rs).val
    out.size = 256 ∧
    ∀ idx, idx < 256 →
      (getB32 out idx).Finite ∧
      |numerical32 (getB32 out idx) - (numerical32 (getB32 th idx) + numerical32 (getB32 rs idx))| ≤
        1 / 1000000 ∧
      (IsZero32 (getB32 rs idx) → numerical32 (getB32 out idx) = numerical32 (getB32 th idx)) ∧
      (getB32 th idx = .zero → IsZero32 (getB32 rs idx) → getB32 out idx = .zero) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hAd1 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.one = Binary32.one := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hW1 : Conversion.widen Binary32.one = PortableTrig.one64 := by decide
  have hClamp : ∀ x : Binary32, x.Finite → |numerical32 x| ≤ 10 →
      Acorn.Cslu.defaultCsluOps.clampParam cfg .weight x = x := fun x hx hB => by
    change (admit32 x).saturate defaultWeightBound.negate defaultWeightBound = x
    rw [admit32_of_finite x hx]
    exact saturate_weightBound_id x hx (hB.trans (by norm_num))
  unfold Acorn.Cslu.applyParamSliceCosted
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  rw [hAd1, hW1]
  have hRec : ∀ rem start (arr : Array Binary32), start + rem = 256 → arr.size = 256 →
      (∀ idx, start ≤ idx → idx < 256 → getB32 arr idx = getB32 th idx) →
      (∀ idx, idx < start →
        (getB32 arr idx).Finite ∧
        |numerical32 (getB32 arr idx) -
          (numerical32 (getB32 th idx) + numerical32 (getB32 rs idx))| ≤ 1 / 1000000 ∧
        (IsZero32 (getB32 rs idx) → numerical32 (getB32 arr idx) = numerical32 (getB32 th idx)) ∧
        (getB32 th idx = .zero → IsZero32 (getB32 rs idx) → getB32 arr idx = .zero)) →
      let out := foldNatRec rem start arr fun a idx =>
        let r := getB32 rs idx
        if r == .zero then a
        else
          let cur := Conversion.widen
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 a idx))
          let upd := Conversion.narrow
            (cur.add (PortableTrig.one64.mul (Conversion.widen
              (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
          setB32 a idx (Acorn.Cslu.defaultCsluOps.clampParam cfg .weight upd)
      out.size = 256 ∧
      ∀ idx, idx < 256 →
        (getB32 out idx).Finite ∧
        |numerical32 (getB32 out idx) -
          (numerical32 (getB32 th idx) + numerical32 (getB32 rs idx))| ≤ 1 / 1000000 ∧
        (IsZero32 (getB32 rs idx) → numerical32 (getB32 out idx) = numerical32 (getB32 th idx)) ∧
        (getB32 th idx = .zero → IsZero32 (getB32 rs idx) → getB32 out idx = .zero) := by
    intro rem; induction rem with
    | zero =>
      intro start arr hS hSz _ hDone
      unfold foldNatRec; dsimp only
      have : start = 256 := by omega
      subst this; exact ⟨hSz, hDone⟩
    | succ rem ih =>
      intro start arr hS hSz hRem hDone
      unfold foldNatRec; dsimp only
      have hOldEq := hRem start le_rfl (by omega)
      have hT := hTh start (by omega)
      have hR := hRs start (by omega)
      by_cases hR0 : (getB32 rs start == .zero) = true
      · rw [ite_eq_left hR0]
        have hR0Eq : getB32 rs start = .zero := beq_iff_eq.mp hR0
        refine ih (start + 1) arr (by omega) hSz
          (fun idx h1 h2 => hRem idx (by omega) h2) (fun idx hidx => ?_)
        by_cases hE : idx = start
        · subst hE; rw [hOldEq, hR0Eq, b32_zero_num, add_zero]
          exact ⟨hT.1, by simp, fun _ => rfl, fun h0 _ => h0⟩
        · exact hDone idx (by omega)
      · rw [ite_eq_right hR0, hOldEq, admitCsluOp_default, admitCsluOp_default,
          admit32_of_finite _ hT.1, admit32_of_finite _ hR.1]
        have hWT := widen_fin_val _ hT.1
        have hWR := widen_fin_val _ hR.1
        have hMul := binary64_mul_finite_error PortableTrig.one64 _ one64_finite hWR.1 (by
          rw [one64_val, one_mul, hWR.2]; linarith only [hR.2])
        have hMulV : numerical64 (PortableTrig.one64.mul (Conversion.widen (getB32 rs start))) =
            numerical32 (getB32 rs start) := by
          have hRd := binary64_mul_roundNearestEven PortableTrig.one64 _ one64_finite hWR.1 hMul.1
          rw [one64_val, Rat.cast_one, one_mul, roundNearestEven_exact64 _ hWR.1, hWR.2] at hRd
          exact Rat.cast_injective hRd
        have hAdd := binary64_add_finite_error _ _ hWT.1 hMul.1 (by
          rw [hWT.2, hMulV]
          have hTri := abs_add_le (numerical32 (getB32 th start)) (numerical32 (getB32 rs start))
          linarith only [hTri, hT.2, hR.2])
        have hAddB : |numerical64 ((Conversion.widen (getB32 th start)).add
            (PortableTrig.one64.mul (Conversion.widen (getB32 rs start))))| ≤ 1 := by
          have h1 := abs_le.mp hAdd.2; rw [hWT.2, hMulV] at h1
          have h2 := abs_le.mp hT.2; have h3 := abs_le.mp hR.2
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
        set upd := Conversion.narrow ((Conversion.widen (getB32 th start)).add
          (PortableTrig.one64.mul (Conversion.widen (getB32 rs start))))
        have hNar := narrow_err_le _ hAdd.1 0 (1 / 2000000) (by decide) (by decide) (by norm_num)
          (by simpa using hAddB)
        have hNarB : |numerical32 upd| ≤ 2 := by
          have h1 := abs_le.mp hNar.2; have h2 := abs_le.mp hAddB
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
        rw [hClamp upd hNar.1 (hNarB.trans (by norm_num))]
        refine ih (start + 1) _ (by omega) (by rw [setB32_size_eq, hSz])
          (fun idx h1 h2 => by
            rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem idx (by omega) h2)
          (fun idx hidx => ?_)
        by_cases hE : idx = start
        · subst hE; rw [getB32_setB32_eq _ _ _ (by omega)]
          refine ⟨hNar.1, ?_, fun hRZ => ?_, fun hTZ hRZ => ?_⟩
          · have h1 := abs_le.mp hNar.2; have h2 := abs_le.mp hAdd.2; rw [hWT.2, hMulV] at h2
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
          · have hMZ : IsZero64 (PortableTrig.one64.mul (Conversion.widen (getB32 rs idx))) :=
              ⟨hMul.1, hMulV.trans hRZ.2⟩
            have hAZ := add64_zero_right hWT.1 hMZ (by rw [hWT.2]; linarith only [hT.2])
            exact (narrow_eq_of_val hAZ.1 hT.1 (hT.2.trans (by norm_num)) (hAZ.2.trans hWT.2)).2
          · dsimp only [upd]; rw [hTZ]
            rcases isZero32_cases hRZ with hZ | hZ
            · exfalso; rw [hZ] at hR0; simp at hR0
            · rw [hZ]
              have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
              rw [hW0, zero64_add_negZero64]; decide
        · rw [getB32_setB32_ne _ _ _ _ hE]; exact hDone idx (by omega)
  exact hRec 256 0 th rfl hThSz (fun _ _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _))

end AcornVerif.V2.CsluPerceiving
