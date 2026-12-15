module

public import AcornVerif.V2.CsluBridgePart2a
public import AcornVerif.V2.CsluZeroObsPart3b

@[expose] public section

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

theorem evalQValuesCslu_zeroObs2_approx {w : WireInterface}
    (s : Acorn.Cslu.CsluState w) (obs feats hNext : Array Binary32)
    (hInv : CsluZeroObsInv w s)
    (hObs : ∀ j, IsZero32 (getB32 obs j))
    (hFeats : ∀ j, IsZero32 (getB32 feats j))
    (hBiasB : ∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 s.head.wBias a.val).Finite ∧ |numerical32 (getB32 s.head.wBias a.val)| ≤ 10)
    (hWMemB : ∀ idx, |numerical32 (getB32 s.memHead.wMem idx)| ≤ 1)
    (hHNextF : ∀ i, i < 16 → (getB32 hNext i).Finite ∧ |numerical32 (getB32 hNext i)| ≤ 1)
    (hHNextOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 hNext i))
    (a : Fin w.iface.maxActions.word.toNat) :
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs feats hNext).val
    (getB32 qVals a.val).Finite ∧
    |numerical32 (getB32 qVals a.val) - (numerical32 (getB32 s.head.wBias a.val) +
      ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
          numerical32 (getB32 hNext (2 * k)))| ≤ 1 / 10000 := by
  have hE := evalQValuesCslu_zeroObs s obs feats hNext hInv hObs hFeats
    (fun b => ⟨(hBiasB b).1, (hBiasB b).2.trans (by norm_num)⟩) a
  dsimp only at hE ⊢
  rw [hE.1]
  have hCfgM : s.cfg.memUnits = 16 := by rw [hInv.cfg_eq]; rfl
  rw [hCfgM]
  set q2 := (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
    (a.val * s.cfg.baseCfg.bankSize)
    (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim (a.val * s.cfg.baseCfg.obsDim)
      (Conversion.widen (admit32 (getB32 s.head.wBias a.val)))).val).val
  have hDot := dotWide_even_sum_approx s.memHead.wMem hNext (a.val * 16) q2 hE.2.1
    (by rw [hE.2.2]; exact (hBiasB a).2) hHNextOdd
    (fun i _ => hInv.wMem_finite _)
    (fun i _ _ => ⟨hInv.wMem_finite _, hWMemB _⟩)
    (fun i hi _ => hHNextF i hi)
  set q3 := (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext 16 (a.val * 16) q2).val
  have hSumB : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
        numerical32 (getB32 hNext (2 * k))| ≤ 8 := by
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8,
            |numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
              numerical32 (getB32 hNext (2 * k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8, (1 : ℚ) := Finset.sum_le_sum fun k hk => by
          have hk8 := Finset.mem_range.mp hk
          rw [abs_mul]
          nlinarith [hWMemB (a.val * 16 + 2 * k), (hHNextF (2 * k) (by omega)).2,
            abs_nonneg (numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)))]
      _ = 8 := by simp
  have hQ3B : |numerical64 q3| ≤ 20 := by
    have h1 := abs_le.mp hDot.2; rw [hE.2.2] at h1
    have h2 := abs_le.mp (hBiasB a).2; have h3 := abs_le.mp hSumB
    rw [abs_le]; constructor <;> linarith
  have hNar := narrow_finite_and_error q3 hDot.1 (B := 32) (by norm_num) (by
    have := cast_abs_le_real hQ3B; push_cast at this; linarith)
  have hUlp : ulp Format.binary32 (numerical64 q3 : ℝ) ≤ (2 : ℝ) ^ (-18 : Int) :=
    ulp32_le_of_abs_le_zpow (k := 5) (by norm_num) (by
      have := cast_abs_le_real hQ3B; push_cast at this
      simpa only [show (2 : ℝ) ^ (5 : Int) = 32 by norm_num] using
        (by linarith : |(numerical64 q3 : ℝ)| ≤ 32))
  rw [admit32_of_finite _ hNar.1]
  refine ⟨hNar.1, ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  have h1 := abs_le.mp hNar.2
  have h2 := abs_le.mp (cast_abs_le_real hDot.2); rw [hE.2.2] at h2; push_cast at h2
  norm_num at hUlp
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, hUlp, h2.1, h2.2]

def seedExploresAt2Or7 (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  seedExploresAt 2 seedToRng seed || seedExploresAt 7 seedToRng seed

theorem v2Seed0_noExplore27 : seedExploresAt2Or7 csluSeedToRng 0 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_0]; decide

theorem v2Seed1_noExplore27 : seedExploresAt2Or7 csluSeedToRng 1 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_1]; decide
theorem v2Seed2_noExplore27 : seedExploresAt2Or7 csluSeedToRng 2 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_2]; decide
theorem v2Seed3_noExplore27 : seedExploresAt2Or7 csluSeedToRng 3 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_3]; decide
theorem v2Seed4_noExplore27 : seedExploresAt2Or7 csluSeedToRng 4 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_4]; decide
theorem v2Seed5_noExplore27 : seedExploresAt2Or7 csluSeedToRng 5 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_5]; decide
theorem v2Seed6_noExplore27 : seedExploresAt2Or7 csluSeedToRng 6 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_6]; decide
theorem v2Seed8_noExplore27 : seedExploresAt2Or7 csluSeedToRng 8 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_8]; decide
theorem v2Seed9_noExplore27 : seedExploresAt2Or7 csluSeedToRng 9 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [csluSeedToRng_9]; decide

theorem defaultProbeSeedList_v2_count27_le :
    csluDefaultProbeSeedList.countP (fun s => seedExploresAt2Or7 csluSeedToRng s) ≤ 2 := by
  unfold csluDefaultProbeSeedList
  simp only [List.countP_cons, List.countP_nil,
    v2Seed0_noExplore27, v2Seed1_noExplore27, v2Seed2_noExplore27, v2Seed3_noExplore27,
    v2Seed4_noExplore27, v2Seed5_noExplore27, v2Seed6_noExplore27, v2Seed8_noExplore27,
    v2Seed9_noExplore27, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  cases seedExploresAt2Or7 csluSeedToRng 7 <;> decide

theorem q_zero_le_tenth : (0 : ℚ) ≤ 1 / 10 := by norm_num
theorem q_two_mul_tenth_le_quarter : (2 : ℚ) * (1 / 10) ≤ 1 / 4 := by norm_num
theorem q_0_lt_quarter : (0 : ℚ) < 1 / 4 := by norm_num
theorem q_quarter_lt_half : (1 / 4 : ℚ) < 1 / 2 := by norm_num

theorem rsSeedList_sum_eq (p : UInt64 → Bool) :
    ∀ xs : List UInt64,
      (xs.map fun s => if p s = true then (1 : ℚ) / 10 else 0).sum =
        (xs.countP p : ℚ) * (1 / 10)
  | [] => by simp only [List.map_nil, List.sum_nil, List.countP_nil, Nat.cast_zero, zero_mul]
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, rsSeedList_sum_eq p rest]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.add_zero]
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

theorem defaultProbeSeedDist_v2_failProb27_le :
    csluDefaultProbeSeedDist.failProb
      (fun s => seedExploresAt2Or7 csluSeedToRng s = true) ≤ 1 / 4 := by
  have hSupp : csluDefaultProbeSeedSupport = csluDefaultProbeSeedList.toFinset := by decide
  have hNodup : csluDefaultProbeSeedList.Nodup := by decide
  rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
  have hCongr : (∑ a ∈ csluDefaultProbeSeedDist.support,
      @ite ℚ (seedExploresAt2Or7 csluSeedToRng a = true) (Classical.propDecidable _)
        (csluDefaultProbeSeedDist.weight a) 0) =
      ∑ a ∈ csluDefaultProbeSeedSupport,
        if seedExploresAt2Or7 csluSeedToRng a = true then (1 : ℚ) / 10 else 0 :=
    Finset.sum_congr rfl fun s _ => by
      dsimp only [csluDefaultProbeSeedDist]
      by_cases h : seedExploresAt2Or7 csluSeedToRng s = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  refine le_trans (le_of_eq hCongr) ?_
  rw [hSupp, List.sum_toFinset _ hNodup, rsSeedList_sum_eq]
  have hCntQ : ((csluDefaultProbeSeedList.countP
      (fun s => seedExploresAt2Or7 csluSeedToRng s) : Nat) : ℚ) ≤ 2 :=
    Nat.cast_le.mpr defaultProbeSeedList_v2_count27_le
  exact (mul_le_mul_of_nonneg_right hCntQ q_zero_le_tenth).trans q_two_mul_tenth_le_quarter

theorem defaultProbeSeedDist_v2_expect27_le :
    csluDefaultProbeSeedDist.expect
      (fun s => if seedExploresAt2Or7 csluSeedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 := by
  have hEq : csluDefaultProbeSeedDist.expect
      (fun s => if seedExploresAt2Or7 csluSeedToRng s then (1 : ℚ) else 0) =
      csluDefaultProbeSeedDist.failProb (fun s => seedExploresAt2Or7 csluSeedToRng s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
    dsimp only
    by_cases h : seedExploresAt2Or7 csluSeedToRng s = true
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hEq]; exact defaultProbeSeedDist_v2_failProb27_le

theorem permuteActionMask_all {n : Word.Count} (π : ActionPerm n.word.toNat) :
    permuteActionMask π (ActionMask.all n) = ActionMask.all n := by
  cases h : permuteActionMask π (ActionMask.all n) with
  | mk allowed _ =>
    have hEq : allowed = (ActionMask.all n).allowed := by
      apply Vector.ext; intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      dsimp only [permuteActionMask] at hGet
      rw [← hGet, Vector.getElem_ofFn]
      exact (Vector.getElem_replicate (π.invFun ⟨i, hi⟩).isLt).trans
        (Vector.getElem_replicate hi).symm
    subst hEq; rfl

theorem permute_relabel_rs_all
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (r : Binary32) :
    permutePolyPercept π (relabelPolyPercept σ
      (csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) r)) =
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) r := by
  rw [relabelPolyPercept_csluRegimeShift]
  unfold permutePolyPercept csluRegimeShiftPercept; dsimp only
  rw [permuteActionMask_all]

theorem permute_relabel_rs_singleton
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (a : Fin 2) (r : Binary32) :
    permutePolyPercept π (relabelPolyPercept σ (csluRegimeShiftPercept (singletonMask2 a) r)) =
      csluRegimeShiftPercept (singletonMask2 (π.toFun a)) r := by
  rw [relabelPolyPercept_csluRegimeShift]
  unfold permutePolyPercept csluRegimeShiftPercept; dsimp only
  rw [permuteActionMask_singletonMask2]

theorem perm_otherFin2 (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (a : Fin 2) : π.toFun (otherFin2 (π.invFun a)) = otherFin2 a := by
  have hNe : π.toFun (otherFin2 (π.invFun a)) ≠ a := fun hEq =>
    otherFin2_ne (π.invFun a) (by
      have h1 := congrArg π.invFun hEq
      exact (π.left_inv (otherFin2 (π.invFun a))).symm.trans h1)
  exact (fin2_eq_or_eq_other a _).resolve_left hNe

theorem select_singleton2_cslu (w : WireInterface) (hAct2 : w.iface.maxActions.word.toNat = 2)
    (cfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (a : Fin w.iface.maxActions.word.toNat) (rng : Rng.Xoshiro256)
    (mask : ActionMask w.iface.maxActions)
    (hMask : ∀ x : Fin w.iface.maxActions.word.toNat, mask.allowed[x] = true ↔ x = a) :
    (selectActionRawCosted (w := w) defaultR2A2CapOps cfg qVals mask rng).val.1 = a :=
  selectActionRaw_singleton w cfg qVals mask a hMask rng

theorem select_singleton2_bin (cfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (a : Fin 2) (rng : Rng.Xoshiro256) :
    (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps cfg qVals
      (singletonMask2 a) rng).val.1 = a :=
  selectActionRaw_singleton binaryProbeWireInterface cfg qVals (singletonMask2 a) a
    (fun x =>
      let x' : Fin 2 := x
      (congrArg (· = true) (singletonMask2_allowed a x')).to_iff.trans decide_eq_true_iff) rng

theorem noExp_of_seedExploresAt_cslu {w : WireInterface} {step : Nat} {seed : UInt64}
    (st : Acorn.Cslu.CsluState w)
    (hCfg : st.cfg = Acorn.Cslu.Config.forWire w)
    (hRng : st.actRng = Rng.advance (2 * step) (csluSeedToRng seed))
    (hF : seedExploresAt step csluSeedToRng seed = false) :
    st.actRng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps st.cfg.baseCfg.epsilon)) = false := by
  rw [hRng, hCfg]
  change (Rng.advance (2 * step) (csluSeedToRng seed)).nextF64.1.less
    (Conversion.widen (admitOp defaultR2A2CapOps defaultEpsilon)) = false
  have hAdEps : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
    unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
  rw [hAdEps]
  unfold seedExploresAt at hF
  exact hF

theorem select_unique_arm_cslu (w : WireInterface) (hAct2 : w.iface.maxActions.word.toNat = 2)
    (target : Fin w.iface.maxActions.word.toNat)
    (st : Acorn.Cslu.CsluState w) (qVals : Array Binary32)
    (hCfg : st.cfg = Acorn.Cslu.Config.forWire w)
    (hNoExp : st.actRng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps st.cfg.baseCfg.epsilon)) = false)
    (hFinAll : ∀ a : Fin w.iface.maxActions.word.toNat, (getB32 qVals a.val).Finite)
    (hGap : ∀ a : Fin w.iface.maxActions.word.toNat, a ≠ target →
      1 / 1000 ≤ numerical32 (getB32 qVals target.val) - numerical32 (getB32 qVals a.val) ∧
      |numerical32 (getB32 qVals target.val)| ≤ 16 ∧
      |numerical32 (getB32 qVals a.val)| ≤ 16) :
    (selectActionRawCosted (w := w) defaultR2A2CapOps st.cfg.baseCfg qVals
      (ActionMask.all w.iface.maxActions) st.actRng).val.1 = target := by
  have hHiF := hFinAll target
  refine selectActionRaw_picks_unique_argmax w st.cfg.baseCfg qVals
    (ActionMask.all w.iface.maxActions) target st.actRng hNoExp
    (Vector.getElem_replicate target.isLt) ?_ ?_ ?_
  · rw [hCfg]
    change selectTie32 (Acorn.R2A2Cap.Config.forWire w) (getB32 qVals target.val)
      (getB32 qVals target.val) = true
    have hOth : ∃ b : Fin w.iface.maxActions.word.toNat, b ≠ target := by
      refine ⟨⟨(target.val + 1) % 2, by omega⟩, fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega⟩
    obtain ⟨b, hbNe⟩ := hOth
    have hG := hGap b hbNe
    exact (b32_sep_of_numerical w (hFinAll b) hHiF hG.2.2 hG.2.1 (by linarith [hG.1])).2.2.2.1
  · rw [numerical32_less _ _ hHiF hHiF, decide_eq_false_iff_not]; exact lt_irrefl _
  · intro a _ hNe
    rw [hCfg]
    have hG := hGap a hNe
    have hSep := b32_sep_of_numerical w (hFinAll a) hHiF hG.2.2 hG.2.1 (by linarith [hG.1])
    exact ⟨hSep.1, hSep.2.1, hSep.2.2.2.2⟩

theorem loop_step_eq {I : PolyInterface} (W : PolyWorld I) (A : PolyAgent I)
    (s0 : W.State) (t : Nat) (st : W.State) (m : A.Memory)
    (hL : PolyKernel.loop W A s0 t = (st, m)) (p : PolyPercept I) (hP : W.percept st = p) :
    PolyKernel.perceptAt W A s0 t = p ∧
    PolyKernel.actionAt W A s0 t = (A.act m p).1 ∧
    PolyKernel.loop W A s0 (t + 1) = (W.step st (A.act m p).1, (A.act m p).2) := by
  have hSt : PolyKernel.stateAt W A s0 t = st := congrArg Prod.fst hL
  have hMem : PolyKernel.memoryAt W A s0 t = m := congrArg Prod.snd hL
  have hPer : PolyKernel.perceptAt W A s0 t = p := by
    unfold PolyKernel.perceptAt; rw [hSt, hP]
  have hAct : PolyKernel.actionAt W A s0 t = (A.act m p).1 := by
    unfold PolyKernel.actionAt; rw [hMem, hPer]
  have hNext : PolyKernel.loop W A s0 (t + 1) = (W.step st (A.act m p).1, (A.act m p).2) := by
    change PolyKernel.interact W A (PolyKernel.loop W A s0 t) = _
    rw [hL]
    unfold PolyKernel.interact
    rw [hP]
  exact ⟨hPer, hAct, hNext⟩

theorem anyNonZero_true_of_ne_zero (arr : Array Binary32)
    (hEx : ∃ i, i < 16 ∧ numerical32 (getB32 arr i) ≠ 0) :
    (Acorn.Cslu.anyNonZeroCosted arr 16).val = true := by
  unfold Acorn.Cslu.anyNonZeroCosted foldNatCosted
  have hKeep : ∀ rem start (b : Bool), b = true →
      (foldNatRecCosted rem start b fun found i =>
        CostedWith.op .read (found || getB32 arr i != .zero)).val = true := by
    intro rem; induction rem with
    | zero => intro _ _ hb; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hb
    | succ rem ih =>
      intro start b hb; unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      exact ih (start + 1) _ (by rw [hb]; rfl)
  have hFind : ∀ rem start (b : Bool), start + rem = 16 →
      (∃ i, start ≤ i ∧ i < 16 ∧ numerical32 (getB32 arr i) ≠ 0) →
      (foldNatRecCosted rem start b fun found i =>
        CostedWith.op .read (found || getB32 arr i != .zero)).val = true := by
    intro rem; induction rem with
    | zero => intro start _ hSum ⟨i, h1, h2, _⟩; omega
    | succ rem ih =>
      intro start b hSum ⟨i, h1, h2, hNz⟩
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      by_cases hEq : i = start
      · subst hEq
        have hNeZ : (getB32 arr i != .zero) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hZ; rw [hZ, zero32_val] at hNz; exact hNz rfl
        exact hKeep rem (i + 1) _ (by rw [hNeZ, Bool.or_true])
      · exact ih (start + 1) _ (by omega) ⟨i, by omega, h2, hNz⟩
  obtain ⟨i, hi, hNz⟩ := hEx
  exact hFind 16 0 false rfl ⟨i, Nat.zero_le i, hi, hNz⟩

theorem sum_initGateUpper : ∑ k ∈ Finset.range 8, initGateUpper (2 * k) = 145 / 128 := by
  simp [Finset.sum_range_succ, initGateUpper]; norm_num

end AcornVerif.V2.CsluZeroObs
