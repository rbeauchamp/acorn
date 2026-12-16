module

public import AcornVerif.Intent.CsluImplScale
public import AcornVerif.V2.CsluZeroObsPart1c

@[expose] public section

namespace AcornVerif.V2.CsluStream

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.PortableErrorBase
open AcornVerif.Intent.CsluImplementation (unitAct32_props csluStep32_props
  capScale32_props slotNormStep32_props)
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite admit32_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs

theorem cslu_fin2_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

theorem csluSeed0_noExplore2_rs : seedExploresAt 2 csluSeedToRng 0 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_0]; decide

theorem csluSeed0_noExplore4 : seedExploresAt 4 csluSeedToRng 0 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_0]; decide

theorem csluSeed0_noExplore6 : seedExploresAt 6 csluSeedToRng 0 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_0]; decide

theorem csluSeed0_noExplore6_rs : seedExploresAt 6 csluSeedToRng 0 = false :=
  csluSeed0_noExplore6

theorem csluSeed0_noExplore9_rs : seedExploresAt 9 csluSeedToRng 0 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_0]; decide

theorem perc_exp_502 : Real.exp ((502 / 10000 : ℚ) : ℝ) ≤ (106 / 100 : ℚ) := by
  push_cast; exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

theorem perc_exp_1004 : Real.exp ((1004 / 10000 : ℚ) : ℝ) ≤ (112 / 100 : ℚ) := by
  push_cast; exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

theorem perc_exp_1506 : Real.exp ((1506 / 10000 : ℚ) : ℝ) ≤ (118 / 100 : ℚ) := by
  push_cast; exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

theorem rs_exp_2008 : Real.exp ((2008 / 10000 : ℚ) : ℝ) ≤ ((124 / 100 : ℚ) : ℝ) := by
  have h := (exp_shift_bounds (y := (2008 / 10000 : ℝ)) (by norm_num) (by norm_num)).2
  push_cast; exact h.trans (by norm_num)

theorem rs_exp_2510 : Real.exp ((2510 / 10000 : ℚ) : ℝ) ≤ ((130 / 100 : ℚ) : ℝ) := by
  have h := (exp_shift_bounds (y := (2510 / 10000 : ℝ)) (by norm_num) (by norm_num)).2
  push_cast; exact h.trans (by norm_num)

theorem rs_exp_3012 : Real.exp ((3012 / 10000 : ℚ) : ℝ) ≤ ((137 / 100 : ℚ) : ℝ) := by
  have h := (exp_shift_bounds (y := (3012 / 10000 : ℝ)) (by norm_num) (by norm_num)).2
  push_cast; exact h.trans (by norm_num)

theorem rs_exp_3514 : Real.exp ((3514 / 10000 : ℚ) : ℝ) ≤ ((144 / 100 : ℚ) : ℝ) := by
  have h := (exp_shift_bounds (y := (1757 / 10000 : ℝ)) (by norm_num) (by norm_num)).2
  have h1 : Real.exp (1757 / 10000 : ℝ) ≤ 12 / 10 := h.trans (by norm_num)
  have h2 : Real.exp (3514 / 10000 : ℝ) = Real.exp (1757 / 10000 : ℝ) *
      Real.exp (1757 / 10000 : ℝ) := by rw [← Real.exp_add]; norm_num
  push_cast; rw [h2]; nlinarith [Real.exp_pos (1757 / 10000 : ℝ)]

theorem cslu_bBias_init_val :
    numerical32 r2a2BetaBiasInitConst = -(11629080 / 4194304) := by
  change (-1 : ℚ) * 11629080 * (2 : ℚ) ^ (-22 : Int) = -(11629080 / 4194304); norm_num

theorem cslu_bBias_init_bounds :
    -28 / 10 ≤ numerical32 r2a2BetaBiasInitConst ∧
    numerical32 r2a2BetaBiasInitConst ≤ -27 / 10 := by
  rw [cslu_bBias_init_val]; constructor <;> norm_num

theorem cslu_bBias_max_bounds :
    numerical32 r2a2BetaBiasInitConst ≤ numerical32 r2a2BetaBiasMaxConst ∧
    numerical32 r2a2BetaBiasMaxConst ≤ -25 / 10 := by
  have h1 : r2a2BetaBiasInitConst.less r2a2BetaBiasMaxConst = true := by decide
  have h2 : r2a2BetaBiasMaxConst.less ⟨0xc0200000⟩ = true := by decide
  have hV : numerical32 (⟨0xc0200000⟩ : Binary32) = -5 / 2 := by
    change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-22 : Int) = -5 / 2; norm_num
  rw [numerical32_less _ _ (by decide) (by decide), decide_eq_true_eq] at h1
  rw [numerical32_less _ _ (by decide) (by decide), hV, decide_eq_true_eq] at h2
  exact ⟨le_of_lt h1, by linarith⟩

private theorem cslu_recLearn_bg_step_bound (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hBgSz : rec.params.bg.size = 16)
    (hBgB : ∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      -6 ≤ numerical32 (getB32 rec.params.bg i) ∧ numerical32 (getB32 rec.params.bg i) ≤ 4) :
    let rec' := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec jPrev td).val
    ∀ i, i < 16 →
      (getB32 rec'.params.bg i).Finite ∧
      |numerical32 (getB32 rec'.params.bg i) - numerical32 (getB32 rec.params.bg i)| ≤
        502 / 10000 := by
  intro rec' i hi
  dsimp only [rec']
  unfold Acorn.Cslu.recLearnCosted
  rw [CostedWith.ite_val]
  by_cases hTd : (td == .zero) = true
  · rw [ite_eq_left hTd, CostedWith.op_val]
    exact ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; norm_num⟩
  · rw [ite_eq_right hTd, costedBind_val, CostedWith.ite_val]
    by_cases hJ : (Acorn.Cslu.anyNonZeroCosted jPrev
        (Acorn.Cslu.Config.forWire w).memUnits).val = true
    · rw [ite_eq_left hJ, recLearnCoreCosted_val]
      dsimp only
      have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
      have hArB : numerical32 Acorn.Cslu.defaultAlphaRec ≤ 501 / 10000 := by
        rw [defaultAlphaRec_val]; norm_num
      have hBgRs : ∀ j, j < 16 →
          let rs := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
            (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg
            PortableTrig.zero64).val.2.1
          (getB32 rs j).Finite ∧ |numerical32 (getB32 rs j)| ≤ 501 / 10000 := by
        unfold Acorn.Cslu.recLearnBiasVecCosted foldNatCosted
        rw [hCfgM]
        have hLoop : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
            start + rem = 16 → rsArr.size = start →
            (∀ k, k < start → (getB32 rsArr k).Finite ∧ |numerical32 (getB32 rsArr k)| ≤
              501 / 10000) →
            ∀ j, j < 16 →
              let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) k =>
                let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
                  (Acorn.Cslu.Config.forWire w) td (getB32 jPrev k) (getB32 rec.traces.eBg k)
                  (getB32 vArr k)
                CostedWith.op .sparseBackprop (setB32 vArr k vNew, rsArr.push stp, dq.add dqi)).val
              (getB32 out.2.1 j).Finite ∧ |numerical32 (getB32 out.2.1 j)| ≤ 501 / 10000 := by
          intro rem; induction rem with
          | zero =>
            intro start vArr rsArr dq hSum _ hPre j hj
            unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hPre j (by omega)
          | succ rem ih =>
            intro start vArr rsArr dq hSum hSz hPre j hj
            unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
            set r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire w) td (getB32 jPrev start)
              (getB32 rec.traces.eBg start) (getB32 vArr start)
            have hRB : r.2.1.Finite ∧ |numerical32 r.2.1| ≤ 501 / 10000 := by
              unfold r Acorn.Cslu.slotStepUpdate; dsimp only; split
              · exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩
              · set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
                  ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                    (getB32 jPrev start))).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
                    Acorn.Cslu.defaultCsluOps (getB32 rec.traces.eBg start)))))
                set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
                  ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
                    (Conversion.widen ph)))
                set vNew := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
                  (Acorn.Cslu.Config.forWire w) (getB32 vArr start) (abs32 gp))
                have hS := slotNormStep32_props w gp vNew
                change (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w)
                    gp vNew).Finite ∧
                  |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w)
                    gp vNew)| ≤ 501 / 10000
                exact ⟨hS.1, abs_le.mpr ⟨by linarith [hS.2.1, hArB], by linarith [hS.2.2.1, hArB]⟩⟩
            refine ih (start + 1) _ (rsArr.push r.2.1) _ (by omega)
              (by rw [Array.size_push, hSz]) (fun k hk => ?_) j hj
            by_cases hLt : k < start
            · unfold getB32
              have hP : k < (rsArr.push r.2.1).size := by rw [Array.size_push, hSz]; omega
              rw [dite_eq_left hP, Array.getElem_push_lt (by omega)]
              have hp := hPre k hLt; unfold getB32 at hp; rwa [dite_eq_left (by omega)] at hp
            · have hEq : k = start := by omega
              subst hEq; unfold getB32
              have hP : k < (rsArr.push r.2.1).size := by rw [Array.size_push, hSz]; omega
              have hGet : (rsArr.push r.2.1)[k]'hP = r.2.1 := by
                have h := Array.getElem_push_eq (xs := rsArr) (x := r.2.1)
                simpa [hSz] using h
              rw [dite_eq_left hP, hGet]; exact hRB
        exact hLoop 16 0 rec.traces.vBg #[] PortableTrig.zero64 rfl rfl
          (fun _ h => absurd h (Nat.not_lt_zero _))
      have hEtaPos : 0 < numerical32 Acorn.Cslu.defaultEtaRec := by
        have hL : Binary32.zero.less Acorn.Cslu.defaultEtaRec = true := by decide
        rw [numerical32_less _ _ zero32_finite (by decide), zero32_val, decide_eq_true_eq] at hL
        exact hL
      set bgRes := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg
        PortableTrig.zero64).val
      set bvRes := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBv rec.traces.vBv
        bgRes.2.2).val
      set wgRes := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eWg rec.traces.vWg
        bvRes.2.2).val
      set wvRes := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eWv rec.traces.vWv
        wgRes.2.2).val
      set effRec := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (wvRes.2.2.div
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))
      set sc := Acorn.Cslu.capScale32 effRec Acorn.Cslu.defaultEtaRec
      have hScP := capScale32_props effRec Acorn.Cslu.defaultEtaRec
      have hScB : sc.Finite ∧ 0 ≤ numerical32 sc ∧ numerical32 sc ≤ 1 := by
        have hSub := hScP.2.1 (admit32_finite _) (by decide) hEtaPos
        refine ⟨hScP.1, ?_, ?_⟩
        · dsimp only [sc]
          by_cases hLe : numerical32 effRec ≤ numerical32 Acorn.Cslu.defaultEtaRec
          · rw [hSub.1 hLe, one32_val]; norm_num
          · push Not at hLe; exact (hSub.2 hLe).1
        · dsimp only [sc]
          by_cases hLe : numerical32 effRec ≤ numerical32 Acorn.Cslu.defaultEtaRec
          · rw [hSub.1 hLe, one32_val]
          · push Not at hLe; exact (hSub.2 hLe).2.1
      rw [hCfgM]
      have hAp := applyParamSlice_gateBias_bound w sc hScB.1 hScB.2.1 hScB.2.2
        rec.params.bg bgRes.2.1 hBgSz hBgB hBgRs i hi
      exact ⟨hAp.1, hAp.2.1⟩
    · rw [ite_eq_right hJ, CostedWith.op_val]
      exact ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; norm_num⟩

theorem cslu_recLearn_bg_step_abs (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32) {b b' : ℚ}
    (hBgSz : rec.params.bg.size = 16) (hbHi : b ≤ 1) (hbStep : b + 502 / 10000 ≤ b')
    (hBgAbs : ∀ j, j < 16 → (getB32 rec.params.bg j).Finite ∧
      |numerical32 (getB32 rec.params.bg j) - numerical32 (Acorn.Cslu.initBgForUnit j)| ≤ b)
    (i : Nat) (hi : i < 16) :
    let newBg := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec jPrev td).val.params.bg
    (getB32 newBg i).Finite ∧
      |numerical32 (getB32 newBg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ b' := by
  have h1 := cslu_recLearn_bg_step_bound w rec jPrev td hBgSz (fun j hj => by
    have h0 := hBgAbs j hj; have hB := initBgForUnit_finite_bounds j hj
    have hA := abs_le.mp h0.2
    exact ⟨h0.1, by linarith [hA.1, hB.2.1], by linarith [hA.2, hB.2.2]⟩) i hi
  have hA1 := abs_le.mp h1.2; have hA0 := abs_le.mp (hBgAbs i hi).2
  exact ⟨h1.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end AcornVerif.V2.CsluStream
