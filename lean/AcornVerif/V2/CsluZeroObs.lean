module

public import AcornVerif.V2.CsluBridgePart2
public import AcornVerif.V2.CsluZeroObsPart1b
public import AcornVerif.V2.CsluZeroObsPart1c
public import AcornVerif.V2.CsluZeroObsPart3a
public import AcornVerif.V2.CsluZeroObsPart3b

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

private theorem recLearn_zeroObs_slot_gp (td ji eVal : Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hJF : ji.Finite) (hJB : |numerical32 ji| ≤ 1 / 10)
    (hEF : eVal.Finite) (hE0 : 0 ≤ numerical32 eVal) (hEHi : numerical32 eVal ≤ 4) :
    let ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen ji).mul (Conversion.widen eVal)))
    let gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen td).mul (Conversion.widen ph)))
    ph.Finite ∧ gp.Finite ∧
    |numerical32 ph - numerical32 ji * numerical32 eVal| ≤ 1 / 5000000 ∧
    |numerical32 gp - numerical32 td * numerical32 ji * numerical32 eVal| ≤ 1 / 1000000 ∧
    (0 ≤ numerical32 td * numerical32 ji → 0 ≤ numerical32 gp) ∧
    (numerical32 td * numerical32 ji ≤ 0 → numerical32 gp ≤ 0) ∧
    |numerical32 gp| ≤ 1 := by
  have hM1 := binary64_mul_finite_error (Conversion.widen ji) (Conversion.widen eVal)
    (Conversion.widen_finite _ hJF) (Conversion.widen_finite _ hEF) (by
      rw [numerical_widen_exact _ hJF, numerical_widen_exact _ hEF, abs_mul, abs_of_nonneg hE0]
      nlinarith only [hJB, hE0, hEHi, abs_nonneg (numerical32 ji)])
  set ph64 := (Conversion.widen ji).mul (Conversion.widen eVal)
  have hPh64E : |numerical64 ph64 - numerical32 ji * numerical32 eVal| ≤ 1 / 10 ^ 10 := by
    have h1 := hM1.2
    rw [numerical_widen_exact _ hJF, numerical_widen_exact _ hEF] at h1
    exact h1.trans (by norm_num)
  have hPh64B : |numerical64 ph64| ≤ 1 / 2 := by
    have h1 := abs_le.mp hPh64E
    have hP : |numerical32 ji * numerical32 eVal| ≤ 4 / 10 := by
      rw [abs_mul, abs_of_nonneg hE0]
      nlinarith only [hJB, hE0, hEHi, abs_nonneg (numerical32 ji)]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hPh1 : |numerical64 ph64| ≤ 1 := hPh64B.trans (by norm_num)
  have hN1 := narrow_finite_and_error ph64 hM1.1 (B := 1) (by norm_num)
    (by simpa using cast_abs_le_real hPh1)
  have hU1 := ulp32_le_m23 (by simpa using cast_abs_le_real hPh1)
  set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow ph64)
  have hPhEq : ph = Conversion.narrow ph64 := admit32_of_finite _ hN1.1
  have hPhF : ph.Finite := by rw [hPhEq]; exact hN1.1
  have hPhE : |numerical32 ph - numerical32 ji * numerical32 eVal| ≤ 1 / 5000000 := by
    rw [hPhEq]; apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hN1.2; have h2 := abs_le.mp (cast_abs_le_real hPh64E); push_cast at h2
    norm_num at hU1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hU1, h2.1, h2.2]
  have hPhB : |numerical32 ph| ≤ 41 / 100 := by
    have h1 := abs_le.mp hPhE
    have hP : |numerical32 ji * numerical32 eVal| ≤ 4 / 10 := by
      rw [abs_mul, abs_of_nonneg hE0]
      nlinarith only [hJB, hE0, hEHi, abs_nonneg (numerical32 ji)]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hM2 := binary64_mul_finite_error (Conversion.widen td) (Conversion.widen ph)
    (Conversion.widen_finite _ hTdF) (Conversion.widen_finite _ hPhF) (by
      rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF, abs_mul]
      nlinarith only [hTdB, hPhB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)])
  set gp64 := (Conversion.widen td).mul (Conversion.widen ph)
  have hGp64E : |numerical64 gp64 - numerical32 td * numerical32 ph| ≤ 1 / 10 ^ 10 := by
    have h1 := hM2.2
    rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF] at h1
    exact h1.trans (by norm_num)
  have hGp64B : |numerical64 gp64| ≤ 1 := by
    have h1 := abs_le.mp hGp64E
    have hP : |numerical32 td * numerical32 ph| ≤ 82 / 100 := by
      rw [abs_mul]
      nlinarith only [hTdB, hPhB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hN2 := narrow_finite_and_error gp64 hM2.1 (B := 1) (by norm_num)
    (by simpa using cast_abs_le_real hGp64B)
  have hU2 := ulp32_le_m23 (by simpa using cast_abs_le_real hGp64B)
  set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow gp64)
  have hGpEq : gp = Conversion.narrow gp64 := admit32_of_finite _ hN2.1
  have hGpF : gp.Finite := by rw [hGpEq]; exact hN2.1
  have hGpE : |numerical32 gp - numerical32 td * numerical32 ji * numerical32 eVal| ≤
      1 / 1000000 := by
    rw [hGpEq]; apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hN2.2; have h2 := abs_le.mp (cast_abs_le_real hGp64E); push_cast at h2
    have h3 : |(numerical32 td : ℝ) * ((numerical32 ph : ℝ) -
        (numerical32 ji : ℝ) * (numerical32 eVal : ℝ))| ≤ 2 / 5000000 := by
      rw [abs_mul]; have ht := cast_abs_le_real hTdB; have hp := cast_abs_le_real hPhE
      push_cast at ht hp; nlinarith only [ht, hp, abs_nonneg (numerical32 td : ℝ)]
    have h3' := abs_le.mp h3
    have hId : (numerical32 td : ℝ) * (numerical32 ph : ℝ) -
        (numerical32 td : ℝ) * (numerical32 ji : ℝ) * (numerical32 eVal : ℝ) =
        (numerical32 td : ℝ) * ((numerical32 ph : ℝ) -
          (numerical32 ji : ℝ) * (numerical32 eVal : ℝ)) := by ring
    norm_num at hU2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hU2, h2.1, h2.2, h3'.1, h3'.2, hId]
  have hSignPh : (0 ≤ numerical32 ji → 0 ≤ numerical32 ph) ∧
      (numerical32 ji ≤ 0 → numerical32 ph ≤ 0) := by
    constructor
    · intro h0
      have hP0 : 0 ≤ numerical64 ph64 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hJF)
          (Conversion.widen_finite _ hEF) hM1.1]
        exact roundNearestEven_nonneg Format.binary64 (mul_nonneg
          (by rw [numerical_widen_exact _ hJF]; simpa using (Rat.cast_le (K := ℝ)).mpr h0)
          (by rw [numerical_widen_exact _ hEF]; simpa using (Rat.cast_le (K := ℝ)).mpr hE0))
      rw [hPhEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven ph64 hM1.1 hN1.1]
      exact roundNearestEven_nonneg Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hP0)
    · intro h0
      have hP0 : numerical64 ph64 ≤ 0 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hJF)
          (Conversion.widen_finite _ hEF) hM1.1]
        exact (roundNearestEven_mono Format.binary64 (mul_nonpos_of_nonpos_of_nonneg
          (by rw [numerical_widen_exact _ hJF]; simpa using (Rat.cast_le (K := ℝ)).mpr h0)
          (by rw [numerical_widen_exact _ hEF]
              simpa using (Rat.cast_le (K := ℝ)).mpr hE0))).trans_eq
          (roundNearestEven_zero Format.binary64)
      rw [hPhEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven ph64 hM1.1 hN1.1]
      exact (roundNearestEven_mono Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hP0)).trans_eq
        (roundNearestEven_zero Format.binary32)
  have hSignGp : (0 ≤ numerical32 td * numerical32 ji → 0 ≤ numerical32 gp) ∧
      (numerical32 td * numerical32 ji ≤ 0 → numerical32 gp ≤ 0) := by
    constructor
    · intro h0
      have hProd : 0 ≤ numerical32 td * numerical32 ph := by
        rcases le_total 0 (numerical32 td) with ht | ht
        · rcases le_total 0 (numerical32 ji) with hj | hj
          · exact mul_nonneg ht (hSignPh.1 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htPos : 0 < numerical32 td := lt_of_le_of_ne ht (Ne.symm ht0)
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htPos, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 hj) (hSignPh.1 (by linarith only [hj0]))
              rw [hP0, mul_zero]
        · rcases le_total (numerical32 ji) 0 with hj | hj
          · exact mul_nonneg_of_nonpos_of_nonpos ht (hSignPh.2 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htNeg : numerical32 td < 0 := lt_of_le_of_ne ht ht0
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htNeg, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 (by linarith only [hj0])) (hSignPh.1 hj)
              rw [hP0, mul_zero]
      have hG0 : 0 ≤ numerical64 gp64 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hTdF)
          (Conversion.widen_finite _ hPhF) hM2.1]
        exact roundNearestEven_nonneg Format.binary64 (by
          rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF]
          simpa using (Rat.cast_le (K := ℝ)).mpr hProd)
      rw [hGpEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven gp64 hM2.1 hN2.1]
      exact roundNearestEven_nonneg Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hG0)
    · intro h0
      have hProd : numerical32 td * numerical32 ph ≤ 0 := by
        rcases le_total 0 (numerical32 td) with ht | ht
        · rcases le_total (numerical32 ji) 0 with hj | hj
          · exact mul_nonpos_of_nonneg_of_nonpos ht (hSignPh.2 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htPos : 0 < numerical32 td := lt_of_le_of_ne ht (Ne.symm ht0)
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htPos, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 (by linarith only [hj0])) (hSignPh.1 hj)
              rw [hP0, mul_zero]
        · rcases le_total 0 (numerical32 ji) with hj | hj
          · exact mul_nonpos_of_nonpos_of_nonneg ht (hSignPh.1 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htNeg : numerical32 td < 0 := lt_of_le_of_ne ht ht0
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htNeg, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 hj) (hSignPh.1 (by linarith only [hj0]))
              rw [hP0, mul_zero]
      have hG0 : numerical64 gp64 ≤ 0 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hTdF)
          (Conversion.widen_finite _ hPhF) hM2.1]
        exact (roundNearestEven_mono Format.binary64 (by
          rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF]
          simpa using (Rat.cast_le (K := ℝ)).mpr hProd)).trans_eq
          (roundNearestEven_zero Format.binary64)
      rw [hGpEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven gp64 hM2.1 hN2.1]
      exact (roundNearestEven_mono Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hG0)).trans_eq
        (roundNearestEven_zero Format.binary32)
  exact ⟨hPhF, hGpF, hPhE, hGpE, hSignGp.1, hSignGp.2, by
    have h1 := abs_le.mp hGpE
    have hP : |numerical32 td * numerical32 ji * numerical32 eVal| ≤ 8 / 10 := by
      have h12 : |numerical32 td| * |numerical32 ji| ≤ 2 / 10 := by
        nlinarith only [hTdB, hJB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ji)]
      rw [abs_mul, abs_mul, abs_of_nonneg hE0]
      nlinarith only [h12, hE0, hEHi,
        mul_nonneg (abs_nonneg (numerical32 td)) (abs_nonneg (numerical32 ji))]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]⟩

theorem recLearn_zeroObs_step_detail (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hBvSz : rec.params.bv.size = 16) (hBgSz : rec.params.bg.size = 16)
    (hVBgSz : rec.traces.vBg.size = 16) (hVBvSz : rec.traces.vBv.size = 16)
    (hVWgSz : rec.traces.vWg.size = 256) (hVWvSz : rec.traces.vWv.size = 256)
    (hEWgZ : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hEWvZ : ∀ idx, IsZero32 (getB32 rec.traces.eWv idx))
    (hVWgZ : ∀ idx, IsZero32 (getB32 rec.traces.vWg idx))
    (hVWvZ : ∀ idx, IsZero32 (getB32 rec.traces.vWv idx))
    (hJPOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jPrev i))
    (hJPB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ 1 / 10)
    (hEBgB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.eBg i).Finite ∧ |numerical32 (getB32 rec.traces.eBg i)| ≤ 2)
    (hEBvB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.eBv i) ∧
      numerical32 (getB32 rec.traces.eBv i) ≤ 4)
    (hVBvB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBv i) ∧
      numerical32 (getB32 rec.traces.vBv i) ≤ 1024)
    (hBvB : ∀ i, i < 16 → (getB32 rec.params.bv i).Finite ∧
      |numerical32 (getB32 rec.params.bv i)| ≤ 3)
    (hBgB : ∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      -55 / 10 ≤ numerical32 (getB32 rec.params.bg i) ∧
      numerical32 (getB32 rec.params.bg i) ≤ 35 / 10)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2) :
    let cfg := Acorn.Cslu.Config.forWire w
    let rec' := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val
    ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec'.params.bg i).Finite ∧
      |numerical32 (getB32 rec'.params.bg i) -
        numerical32 (getB32 rec.params.bg i)| ≤ 502 / 10000 ∧
      (getB32 rec'.params.bv i).Finite ∧
      |numerical32 (getB32 rec'.params.bv i) -
        numerical32 (getB32 rec.params.bv i)| ≤ 502 / 10000 ∧
      (getB32 rec'.traces.vBv i).Finite ∧
      0 ≤ numerical32 (getB32 rec'.traces.vBv i) ∧
      numerical32 (getB32 rec'.traces.vBv i) ≤ 1024 ∧
      (0 ≤ numerical32 td * numerical32 (getB32 jPrev i) →
        numerical32 (getB32 rec.params.bv i) ≤ numerical32 (getB32 rec'.params.bv i)) ∧
      (numerical32 td * numerical32 (getB32 jPrev i) ≤ 0 →
        numerical32 (getB32 rec'.params.bv i) ≤ numerical32 (getB32 rec.params.bv i)) ∧
      (let ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen (getB32 jPrev i)).mul (Conversion.widen (getB32 rec.traces.eBv i))))
       let gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen td).mul (Conversion.widen ph)))
       (numerical32 td ≠ 0 → 1 / 1000000 ≤ |numerical32 (getB32 jPrev i) *
           numerical32 (getB32 rec.traces.eBv i)| →
         gp.Finite ∧
         |numerical32 gp - numerical32 td * numerical32 (getB32 jPrev i) *
           numerical32 (getB32 rec.traces.eBv i)| ≤ 1 / 1000000 ∧
         getB32 rec'.traces.vBv i =
           Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg
             (getB32 rec.traces.vBv i) (abs32 gp)) ∧
         |numerical32 (getB32 rec'.params.bv i) - numerical32 (getB32 rec.params.bv i)| ≤
           |numerical32 (Acorn.Cslu.slotNormStep32 cfg gp (getB32 rec'.traces.vBv i))| +
             1 / 100000 ∧
         ((9 / 10 ≤ |numerical32 td| ∧
           (∀ j, j < 16 → j % 2 = 0 → |numerical32 (getB32 rec.traces.eBg j)| ≤ 1 / 10) ∧
           (∀ j, j < 16 → j % 2 = 0 → numerical32 (getB32 rec.traces.eBv j) ≤ 2)) →
           |numerical32 (getB32 rec'.params.bv i) - (numerical32 (getB32 rec.params.bv i) +
             numerical32 (Acorn.Cslu.slotNormStep32 cfg gp (getB32 rec'.traces.vBv i)))| ≤
             1 / 100000))) := by
  intro cfg rec' i hi hEv
  dsimp only [rec']
  unfold Acorn.Cslu.recLearnCosted
  rw [CostedWith.ite_val]
  by_cases hTdZ : (td == .zero) = true
  · rw [ite_eq_left hTdZ, CostedWith.op_val]
    have hTd0 : numerical32 td = 0 := by rw [beq_iff_eq.mp hTdZ, zero32_val]
    exact ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; norm_num,
      (hBvB i hi).1, by rw [sub_self, abs_zero]; norm_num,
      (hVBvB i hi hEv).1, (hVBvB i hi hEv).2.1, (hVBvB i hi hEv).2.2,
      fun _ => le_rfl, fun _ => le_rfl, fun hNz => absurd hTd0 hNz⟩
  · rw [ite_eq_right hTdZ, costedBind_val, CostedWith.ite_val]
    by_cases hHasJ : (Acorn.Cslu.anyNonZeroCosted jPrev cfg.memUnits).val = true
    · rw [ite_eq_left hHasJ]
      generalize hOutEq : (Acorn.Cslu.recLearnCoreCosted Acorn.Cslu.defaultCsluOps cfg rec
        jPrev td).val = rOut
      rw [AcornVerif.V2.CsluBridge.recLearnCoreCosted_val] at hOutEq
      dsimp only at hOutEq
      have hC1 : cfg.memUnits = 16 := rfl
      have hC3 : cfg.etaRec = Acorn.Cslu.defaultEtaRec := rfl
      have hCapEq : Acorn.Cslu.defaultCsluOps.capScale = Acorn.Cslu.capScale32 := rfl
      rw [hC1, hC3, hCapEq] at hOutEq
      generalize hBgRes : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = bgRes at hOutEq
      have hBgD := recLearnBiasVec_detail w td jPrev rec.traces.eBg rec.traces.vBg hVBgSz
        PortableTrig.zero64 zero64_finite (M := 0) le_rfl (by rw [zero64_val, abs_zero])
        hJPOdd (J := 1 / 10) (E := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hJPB hEBgB (by norm_num)
      rw [hBgRes] at hBgD
      generalize hBvRes : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBv rec.traces.vBv bgRes.2.2).val = bvRes at hOutEq
      have hBvD := recLearnBiasVec_detail w td jPrev rec.traces.eBv rec.traces.vBv hVBvSz
        bgRes.2.2 hBgD.2.1 (M := 1) (by norm_num) (hBgD.2.2.1.trans (by norm_num))
        hJPOdd (J := 1 / 10) (E := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hJPB (fun j hj hJEv => ⟨(hEBvB j hj hJEv).1,
          by rw [abs_of_nonneg (hEBvB j hj hJEv).2.1]; exact (hEBvB j hj hJEv).2.2⟩) (by norm_num)
      rw [hBvRes] at hBvD
      generalize hWgRes : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWg rec.traces.vWg bvRes.2.2).val = wgRes at hOutEq
      generalize hWvRes : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWv rec.traces.vWv wgRes.2.2).val = wvRes at hOutEq
      generalize hEffEq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        (wvRes.2.2.div (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)))) =
        eff at hOutEq
      generalize hScEq : Acorn.Cslu.capScale32 eff Acorn.Cslu.defaultEtaRec = sc at hOutEq
      have hEffFin : eff.Finite := by rw [← hEffEq]; exact admit32_finite _
      have hScP := capScale32_props eff Acorn.Cslu.defaultEtaRec
      rw [hScEq] at hScP
      have hSc01 : 0 ≤ numerical32 sc ∧ numerical32 sc ≤ 1 := by
        have hP2 := hScP.2.1 hEffFin (by decide) (by rw [defaultEtaRec_val]; norm_num)
        rcases le_or_gt (numerical32 eff) (numerical32 Acorn.Cslu.defaultEtaRec) with hLe | hGt
        · rw [show sc = Binary32.one from hP2.1 hLe, one32_val]; norm_num
        · exact ⟨(hP2.2 hGt).1, (hP2.2 hGt).2.1⟩
      have hBgAp := applyParamSlice_gateBias_bound w sc hScP.1 hSc01.1 hSc01.2
        rec.params.bg bgRes.2.1 hBgSz
        (fun j hj => ⟨(hBgB j hj).1, by linarith only [(hBgB j hj).2.1],
          (hBgB j hj).2.2.trans (by norm_num)⟩)
        (fun j hj => ⟨(hBgD.2.2.2 j hj).2.2.1, (hBgD.2.2.2 j hj).2.2.2⟩)
      have hBvAp := applyParamSlice_valBias_detail w sc hScP.1 hSc01.1 hSc01.2
        rec.params.bv bvRes.2.1
        hBvSz hBvB (fun j hj => ⟨(hBvD.2.2.2 j hj).2.2.1, (hBvD.2.2.2 j hj).2.2.2⟩)
      have hBgI := hBgAp i hi
      have hBvI := hBvAp i hi
      have hSlotI := hBvD.2.2.2 i hi
      have hAdJ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 jPrev i) =
          getB32 jPrev i := admit32_of_finite _ (hJPB i hi hEv).1
      have hAdE : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rec.traces.eBv i) =
          getB32 rec.traces.eBv i := admit32_of_finite _ (hEBvB i hi hEv).1
      have hAdTd : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td = td :=
        admit32_of_finite _ hTdF
      have hGP := recLearn_zeroObs_slot_gp td (getB32 jPrev i) (getB32 rec.traces.eBv i)
        hTdF hTdB (hJPB i hi hEv).1 (hJPB i hi hEv).2 (hEBvB i hi hEv).1 (hEBvB i hi hEv).2.1
        (hEBvB i hi hEv).2.2
      dsimp only at hGP
      set gpVal := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen td).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
          Acorn.Cslu.defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32 jPrev i)).mul
            (Conversion.widen (getB32 rec.traces.eBv i))))))))
      have hAbsGp := abs32_finite_and_val gpVal hGP.2.1
      have hOpsS : Acorn.Cslu.defaultCsluOps.slotScaleUpdate =
          Acorn.Cslu.slotScaleUpdate32 := rfl
      have hOpsN : Acorn.Cslu.defaultCsluOps.slotNormStep = Acorn.Cslu.slotNormStep32 := rfl
      set vNewVal := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg
        (getB32 rec.traces.vBv i) (abs32 gpVal))
      have hVNewP : vNewVal.Finite ∧ 0 ≤ numerical32 vNewVal ∧
          numerical32 vNewVal ≤ 1024 := by
        have hU := slotScaleUpdate32_universal cfg (getB32 rec.traces.vBv i) (abs32 gpVal)
          (by change defaultLambdaV.Finite; decide)
          (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
          (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
          (by change defaultEpsSlot.Finite; decide)
          (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
          (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
          (hVBvB i hi hEv).1 (hVBvB i hi hEv).2.1 (hVBvB i hi hEv).2.2
          hAbsGp.1 (by rw [hAbsGp.2]; exact abs_nonneg _)
          (by rw [hAbsGp.2]; exact hGP.2.2.2.2.2.2.trans (by norm_num))
        have hAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg
          (getB32 rec.traces.vBv i) (abs32 gpVal))
        have hP := slotScaleUpdate32_props cfg (getB32 rec.traces.vBv i) (abs32 gpVal)
        refine ⟨hAd.1, hAd.2.1, ?_⟩
        dsimp only [vNewVal]
        rw [hAd.2.2.2 hP.1 hP.2.1]
        refine hU.2.1.trans (max_le (hVBvB i hi hEv).2.2 ?_)
        rw [hAbsGp.2]
        exact hGP.2.2.2.2.2.2.trans (by norm_num)
      have hVBvP : (getB32 bvRes.1 i).Finite ∧ 0 ≤ numerical32 (getB32 bvRes.1 i) ∧
          numerical32 (getB32 bvRes.1 i) ≤ 1024 := by
        rw [hSlotI.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
        rw [hOpsS, hAdJ, hAdE, hAdTd]
        split
        · exact hVBvB i hi hEv
        · exact hVNewP
      rw [← hOutEq]
      refine ⟨hBgI.1, hBgI.2.1, hBvI.1, hBvI.2.1, hVBvP.1, hVBvP.2.1, hVBvP.2.2, ?_, ?_, ?_⟩
      · intro hPos
        refine hBvI.2.2.1 ?_
        rw [hSlotI.2.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
        rw [hOpsN, hOpsS, hAdJ, hAdE, hAdTd]
        split
        · rw [zero32_val]
        · exact (slotNormStep32_sign w gpVal vNewVal hGP.2.1 hGP.2.2.2.2.2.2
            hVNewP.1 hVNewP.2.1 hVNewP.2.2).1 (hGP.2.2.2.2.1 hPos)
      · intro hNeg
        refine hBvI.2.2.2.1 ?_
        rw [hSlotI.2.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
        rw [hOpsN, hOpsS, hAdJ, hAdE, hAdTd]
        split
        · rw [zero32_val]
        · exact (slotNormStep32_sign w gpVal vNewVal hGP.2.1 hGP.2.2.2.2.2.2
            hVNewP.1 hVNewP.2.1 hVNewP.2.2).2 (hGP.2.2.2.2.2.1 hNeg)
      · intro _ hPhBig
        have hPhE := hGP.2.2.1
        have hPhNeZ : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (getB32 jPrev i)).mul
              (Conversion.widen (getB32 rec.traces.eBv i)))) == .zero) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hEq
          have hV : numerical32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
              ((Conversion.widen (getB32 jPrev i)).mul
                (Conversion.widen (getB32 rec.traces.eBv i))))) = 0 := by rw [hEq, zero32_val]
          rw [hV, zero_sub, abs_neg] at hPhE
          linarith only [hPhE, hPhBig]
        have hVBvEq : getB32 bvRes.1 i =
            Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg
              (getB32 rec.traces.vBv i) (abs32 gpVal)) := by
          rw [hSlotI.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
          rw [hOpsS, hAdJ, hAdE, hAdTd, ite_eq_right (by rw [hPhNeZ]; decide)]
        have hStpEq : getB32 bvRes.2.1 i =
            Acorn.Cslu.slotNormStep32 cfg gpVal (getB32 bvRes.1 i) := by
          rw [hSlotI.2.1, hVBvEq]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
          rw [hOpsN, hOpsS, hAdJ, hAdE, hAdTd, ite_eq_right (by rw [hPhNeZ]; decide)]
        refine ⟨hGP.2.1, hGP.2.2.2.1, hVBvEq, by rw [← hStpEq]; exact hBvI.2.2.2.2.1,
          fun ⟨hTd9, hEBg10, hEBv2⟩ => ?_⟩
        have hScOne : sc = Binary32.one := by
          rw [← hScEq, ← hEffEq, ← hWvRes, ← hWgRes, ← hBvRes, ← hBgRes]
          exact recLearnCore_sc_eq_one w rec jPrev td
            hVBgSz hVBvSz hVWgSz hVWvSz hEWgZ hEWvZ hVWgZ hVWvZ hJPOdd hJPB
            (fun j hj hJEv => ⟨(hEBgB j hj hJEv).1, hEBg10 j hj hJEv⟩)
            (fun j hj hJEv => ⟨(hEBvB j hj hJEv).1,
              by rw [abs_of_nonneg (hEBvB j hj hJEv).2.1]; exact hEBv2 j hj hJEv⟩)
            hTdF hTd9 (hTdB.trans (by norm_num))
        have hAp1 := hBvI.2.2.2.2.2 hScOne
        rwa [hStpEq] at hAp1
    · rw [ite_eq_right hHasJ, CostedWith.op_val]
      refine ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; norm_num,
        (hBvB i hi).1, by rw [sub_self, abs_zero]; norm_num,
        (hVBvB i hi hEv).1, (hVBvB i hi hEv).2.1, (hVBvB i hi hEv).2.2,
        fun _ => le_rfl, fun _ => le_rfl, fun _ hPhBig => ?_⟩
      exfalso
      have hJNz : numerical32 (getB32 jPrev i) ≠ 0 := by
        intro h0; rw [h0, zero_mul, abs_zero] at hPhBig; norm_num at hPhBig
      exact hHasJ (anyNonZero_true_of_ne_zero jPrev ⟨i, hi, hJNz⟩)

theorem recLearn_zeroObs_odd_bg_eq (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hBgSz : rec.params.bg.size = 16) (hVBgSz : rec.traces.vBg.size = 16)
    (hJPOdd : ∀ j, j < 16 → j % 2 = 1 → IsZero32 (getB32 jPrev j))
    (hJPB : ∀ j, j < 16 → j % 2 = 0 →
      (getB32 jPrev j).Finite ∧ |numerical32 (getB32 jPrev j)| ≤ 1 / 10)
    (hEBgB : ∀ j, j < 16 → j % 2 = 0 →
      (getB32 rec.traces.eBg j).Finite ∧ |numerical32 (getB32 rec.traces.eBg j)| ≤ 2)
    (hBgB : ∀ j, j < 16 →
      (getB32 rec.params.bg j).Finite ∧ -6 ≤ numerical32 (getB32 rec.params.bg j) ∧
      numerical32 (getB32 rec.params.bg j) ≤ 4)
    (i : Nat) (hi : i < 16) (hOdd : i % 2 = 1)
    (hvBgOdd : IsZero32 (getB32 rec.traces.vBg i)) :
    numerical32 (getB32 (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec jPrev td).val.params.bg i) =
      numerical32 (getB32 rec.params.bg i) := by
  unfold Acorn.Cslu.recLearnCosted
  rw [CostedWith.ite_val]; split
  · rw [CostedWith.op_val]
  · rw [costedBind_val, CostedWith.ite_val]; split
    · rw [AcornVerif.V2.CsluBridge.recLearnCoreCosted_val]; dsimp only
      have hC1 : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
      have hC3 : (Acorn.Cslu.Config.forWire w).etaRec = Acorn.Cslu.defaultEtaRec := rfl
      have hCapEq : Acorn.Cslu.defaultCsluOps.capScale = Acorn.Cslu.capScale32 := rfl
      rw [hC1, hC3, hCapEq]
      have hBgD := recLearnBiasVec_detail w td jPrev rec.traces.eBg rec.traces.vBg hVBgSz
        PortableTrig.zero64 zero64_finite (M := 0) le_rfl (by rw [zero64_val, abs_zero])
        hJPOdd (J := 1 / 10) (E := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hJPB hEBgB (by norm_num)
      have hOddR : IsZero32 (getB32 (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg
          PortableTrig.zero64).val.2.1 i) := by
        rw [(hBgD.2.2.2 i hi).2.1]
        unfold Acorn.Cslu.slotStepUpdate; dsimp only
        have hPh0 : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 jPrev i))).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (getB32 rec.traces.eBg i)))))) :=
          narrow_of_isZero64 (mul64_zero_left
            (widen_of_isZero32 (isZero32_admit32 (hJPOdd i hi hOdd)))
            (Conversion.widen_finite _ (admit32_finite (getB32 rec.traces.eBg i))))
        split
        · exact isZero32_zero
        · set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 jPrev i))).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (getB32 rec.traces.eBg i)))))
          set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
              (Conversion.widen ph)))
          have hGp : IsZero32 gp :=
            narrow_of_isZero64 (mul64_zero_right
              (Conversion.widen_finite _ (admit32_finite _)) (widen_of_isZero32 hPh0))
          have hAg : abs32 gp = .zero := abs32_of_isZero32 hGp
          have hVNew : Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
              (Acorn.Cslu.Config.forWire w) (getB32 rec.traces.vBg i) (abs32 gp)) = .zero := by
            rw [hAg]
            change Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
              (Acorn.Cslu.Config.forWire w) (getB32 rec.traces.vBg i) .zero) = .zero
            have hLv : (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := rfl
            have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = Acorn.Cslu.defaultEpsSlot := rfl
            unfold Acorn.Cslu.slotScaleUpdate32; dsimp only; rw [hLv, hEps]
            rcases isZero32_cases hvBgOdd with h | h <;> rw [h] <;> decide
          have hOpsN : Acorn.Cslu.defaultCsluOps.slotNormStep = Acorn.Cslu.slotNormStep32 := rfl
          rw [hOpsN, hVNew]
          have hAr : (Acorn.Cslu.Config.forWire w).alphaRec = Acorn.Cslu.defaultAlphaRec := rfl
          have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = Acorn.Cslu.defaultEpsSlot := rfl
          rcases isZero32_cases hGp with h | h
          · rw [h]; unfold Acorn.Cslu.slotNormStep32; dsimp only; rw [hAr, hEps]
            have hZ : admit32 ((admitNonneg32 Acorn.Cslu.defaultAlphaRec).mul
                ((Conversion.narrow ((Conversion.widen (admit32 .zero)).div
                  ((Conversion.widen (admitNonneg32 .zero)).add
                    (Conversion.widen (admitNonneg32 Acorn.Cslu.defaultEpsSlot))))).saturate
                  Binary32.one.negate Binary32.one)) = .zero := by decide
            rw [hZ]; exact isZero32_zero
          · rw [h]; unfold Acorn.Cslu.slotNormStep32; dsimp only; rw [hAr, hEps]
            have hZ : admit32 ((admitNonneg32 Acorn.Cslu.defaultAlphaRec).mul
                ((Conversion.narrow ((Conversion.widen (admit32 ⟨0x80000000⟩)).div
                  ((Conversion.widen (admitNonneg32 .zero)).add
                    (Conversion.widen (admitNonneg32 Acorn.Cslu.defaultEpsSlot))))).saturate
                  Binary32.one.negate Binary32.one)) = ⟨0x80000000⟩ := by decide
            rw [hZ]; exact ⟨by decide, by decide⟩
      set eff := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
          td jPrev rec.traces.eWv rec.traces.vWv
          (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
            td jPrev rec.traces.eWg rec.traces.vWg
            (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBv rec.traces.vBv
              (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
                (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg
                PortableTrig.zero64).val.2.2).val.2.2).val.2.2).val.2.2.div
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))
      set sc := Acorn.Cslu.capScale32 eff Acorn.Cslu.defaultEtaRec
      have hScP := capScale32_props eff Acorn.Cslu.defaultEtaRec
      have hSc01 : 0 ≤ numerical32 sc ∧ numerical32 sc ≤ 1 := by
        have hP2 := hScP.2.1 (admit32_finite _) (by decide) (by rw [defaultEtaRec_val]; norm_num)
        rcases le_or_gt (numerical32 eff) (numerical32 Acorn.Cslu.defaultEtaRec) with hLe | hGt
        · rw [show sc = Binary32.one from hP2.1 hLe, one32_val]; norm_num
        · exact ⟨(hP2.2 hGt).1, (hP2.2 hGt).2.1⟩
      have hBgAp := applyParamSlice_gateBias_bound w sc hScP.1 hSc01.1 hSc01.2
        rec.params.bg _ hBgSz hBgB
        (fun j hj => ⟨(hBgD.2.2.2 j hj).2.2.1, (hBgD.2.2.2 j hj).2.2.2⟩)
      exact (hBgAp i hi).2.2 hOddR
    · rw [CostedWith.op_val]

private theorem recAdvance_zeroObs_dg_bound (gB vB hB : Binary32)
    (hgF : gB.Finite) (hg0 : 0 ≤ numerical32 gB) (hg1 : numerical32 gB ≤ 1)
    (hvF : vB.Finite) (hvB : |numerical32 vB| ≤ 1)
    (hhF : hB.Finite) (hhB : |numerical32 hB| ≤ 1) :
    let g64 := Conversion.widen gB
    let dg64 := (((Conversion.widen vB).sub (Conversion.widen hB)).mul g64).mul
      (PortableTrig.one64.sub g64)
    let dg := admit32 (Conversion.narrow dg64)
    dg.Finite ∧ |numerical32 dg| ≤
      numerical32 gB * (|numerical32 vB| + |numerical32 hB|) + 1 / 1000000 := by
  dsimp only
  set g64 := Conversion.widen gB; set v64 := Conversion.widen vB; set h64 := Conversion.widen hB
  have hg64F := Conversion.widen_finite gB hgF
  have hv64F := Conversion.widen_finite vB hvF
  have hh64F := Conversion.widen_finite hB hhF
  have hg64V := numerical_widen_exact gB hgF
  have hv64V := numerical_widen_exact vB hvF
  have hh64V := numerical_widen_exact hB hhF
  have hA64 := binary64_sub_finite_error PortableTrig.one64 g64 one64_finite hg64F
    (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith only [hg0, hg1])
  have hA64B : 0 ≤ numerical64 (PortableTrig.one64.sub g64) ∧
      numerical64 (PortableTrig.one64.sub g64) ≤ 1 := by
    constructor
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_sub_roundNearestEven PortableTrig.one64 g64 one64_finite hg64F
        hA64.1]
      exact roundNearestEven_nonneg Format.binary64 (by
        rw [one64_val, hg64V]; push_cast
        have hG1R := (Rat.cast_le (K := ℝ)).mpr hg1; norm_num at hG1R; linarith only [hG1R])
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_one, binary64_sub_roundNearestEven PortableTrig.one64 g64 one64_finite hg64F
        hA64.1]
      have h1 : (numerical64 PortableTrig.one64 : ℝ) - (numerical64 g64 : ℝ) ≤
          (numerical64 PortableTrig.one64 : ℝ) := by
        rw [hg64V]
        have hG0R : (0 : ℝ) ≤ (numerical32 gB : ℝ) := by
          simpa using (Rat.cast_le (K := ℝ)).mpr hg0
        linarith only [hG0R]
      exact (roundNearestEven_mono Format.binary64 h1).trans_eq
        (by rw [roundNearestEven_exact64 PortableTrig.one64 one64_finite, one64_val]; norm_num)
  have hVH := binary64_sub_finite_error v64 h64 hv64F hh64F (by
    rw [hv64V, hh64V]; have hv := abs_le.mp hvB; have hh := abs_le.mp hhB
    rw [abs_le]; constructor <;> linarith only [hv.1, hv.2, hh.1, hh.2])
  have hVHB : |numerical64 (v64.sub h64)| ≤
      |numerical32 vB| + |numerical32 hB| + 1 / 10000000 := by
    have hE := abs_le.mp hVH.2; rw [hv64V, hh64V] at hE
    have hT' := abs_le.mp (abs_sub (numerical32 vB) (numerical32 hB))
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hT'.1, hT'.2]
  have hVHG := binary64_mul_finite_error (v64.sub h64) g64 hVH.1 hg64F (by
    rw [hg64V, abs_mul, abs_of_nonneg hg0]
    have h1 : |numerical64 (v64.sub h64)| ≤ 3 := by linarith only [hVHB, hvB, hhB]
    nlinarith only [h1, hg0, hg1])
  have hVHGB : |numerical64 ((v64.sub h64).mul g64)| ≤
      numerical32 gB * (|numerical32 vB| + |numerical32 hB|) + 2 / 10000000 := by
    have hE := abs_le.mp hVHG.2; rw [hg64V] at hE
    have hP : |numerical64 (v64.sub h64) * numerical32 gB| ≤
        (|numerical32 vB| + |numerical32 hB| + 1 / 10000000) * numerical32 gB := by
      rw [abs_mul, abs_of_nonneg hg0]; exact mul_le_mul_of_nonneg_right hVHB hg0
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> nlinarith only [hE.1, hE.2, hP'.1, hP'.2, hg0, hg1]
  have hDg64 := binary64_mul_finite_error ((v64.sub h64).mul g64) (PortableTrig.one64.sub g64)
    hVHG.1 hA64.1 (by
      rw [abs_mul, abs_of_nonneg hA64B.1]
      have h1 : |numerical64 ((v64.sub h64).mul g64)| ≤ 3 := by
        nlinarith only [hVHGB, hvB, hhB, hg0, hg1]
      nlinarith only [h1, hA64B.1, hA64B.2])
  set dg64 := ((v64.sub h64).mul g64).mul (PortableTrig.one64.sub g64)
  have hDg64B : |numerical64 dg64| ≤
      numerical32 gB * (|numerical32 vB| + |numerical32 hB|) + 3 / 10000000 := by
    have hE := abs_le.mp hDg64.2
    have hP : |numerical64 ((v64.sub h64).mul g64) * numerical64 (PortableTrig.one64.sub g64)| ≤
        |numerical64 ((v64.sub h64).mul g64)| := by
      rw [abs_mul, abs_of_nonneg hA64B.1]
      nlinarith only [hA64B.2, abs_nonneg (numerical64 ((v64.sub h64).mul g64))]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2, hVHGB]
  have hDg4 : |numerical64 dg64| ≤ 4 := by nlinarith only [hDg64B, hvB, hhB, hg0, hg1]
  have hDg4R : |(numerical64 dg64 : ℝ)| ≤ 4 := by simpa using cast_abs_le_real hDg4
  have hDgNar := narrow_finite_and_error dg64 hDg64.1 (B := 4) (by norm_num) hDg4R
  have hDgUlp : ulp Format.binary32 (numerical64 dg64 : ℝ) ≤ (2 : ℝ) ^ (-21 : Int) :=
    ulp32_le_of_abs_le_zpow (k := 2) (by norm_num) (by norm_num; exact hDg4R)
  norm_num at hDgUlp
  rw [admit32_of_finite _ hDgNar.1]
  refine ⟨hDgNar.1, ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  have h1 := abs_le.mp hDgNar.2
  have h2 := abs_le.mp (cast_abs_le_real hDg64B); push_cast at h2
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hDgUlp, h2.1, h2.2]

private theorem recAdvance_zeroObs_dv_bound (gB vB : Binary32)
    (hgF : gB.Finite) (hg0 : 0 ≤ numerical32 gB) (hg1 : numerical32 gB ≤ 1)
    (hvF : vB.Finite) (hvB : |numerical32 vB| ≤ 1) :
    let v64 := Conversion.widen vB
    let dv64 := (Conversion.widen gB).mul (PortableTrig.one64.sub (v64.mul v64))
    let dv := admit32 (Conversion.narrow dv64)
    dv.Finite ∧ 0 ≤ numerical32 dv ∧
    |numerical32 dv - numerical32 gB * (1 - numerical32 vB * numerical32 vB)| ≤ 1 / 1000000 := by
  dsimp only
  set g64 := Conversion.widen gB; set v64 := Conversion.widen vB
  have hg64F := Conversion.widen_finite gB hgF
  have hv64F := Conversion.widen_finite vB hvF
  have hg64V := numerical_widen_exact gB hgF
  have hv64V := numerical_widen_exact vB hvF
  have hV2 := binary64_mul_finite_error v64 v64 hv64F hv64F (by
    rw [hv64V, abs_mul]; nlinarith only [hvB, abs_nonneg (numerical32 vB)])
  have hV2B : 0 ≤ numerical64 (v64.mul v64) ∧ numerical64 (v64.mul v64) ≤ 1 := by
    constructor
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_mul_roundNearestEven v64 v64 hv64F hv64F hV2.1]
      exact roundNearestEven_nonneg Format.binary64 (mul_self_nonneg _)
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_one, binary64_mul_roundNearestEven v64 v64 hv64F hv64F hV2.1]
      have h1 : (numerical64 v64 : ℝ) * (numerical64 v64 : ℝ) ≤ 1 := by
        rw [hv64V]; have hB := abs_le.mp (cast_abs_le_real hvB); push_cast at hB
        nlinarith only [hB.1, hB.2]
      exact (roundNearestEven_mono Format.binary64 h1).trans_eq (by
        have hEx := roundNearestEven_exact64 PortableTrig.one64 one64_finite
        rw [one64_val] at hEx; norm_num at hEx; exact hEx)
  have hOmV2 := binary64_sub_finite_error PortableTrig.one64 (v64.mul v64) one64_finite hV2.1
    (by rw [one64_val, abs_le]; constructor <;> linarith only [hV2B.1, hV2B.2])
  have hOmV2Nn : 0 ≤ numerical64 (PortableTrig.one64.sub (v64.mul v64)) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary64_sub_roundNearestEven PortableTrig.one64 _ one64_finite hV2.1
      hOmV2.1]
    exact roundNearestEven_nonneg Format.binary64 (by
      rw [one64_val]; push_cast
      have hV2R := (Rat.cast_le (K := ℝ)).mpr hV2B.2; norm_num at hV2R; linarith only [hV2R])
  have hOmV2E : |numerical64 (PortableTrig.one64.sub (v64.mul v64)) -
      (1 - numerical32 vB * numerical32 vB)| ≤ 1 / 10000000000 := by
    have h1 := abs_le.mp hOmV2.2; rw [one64_val] at h1
    have h2 := abs_le.mp hV2.2; rw [hv64V] at h2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hDv64 := binary64_mul_finite_error g64 (PortableTrig.one64.sub (v64.mul v64)) hg64F hOmV2.1
    (by
      rw [hg64V, abs_mul, abs_of_nonneg hg0, abs_of_nonneg hOmV2Nn]
      have h1 := abs_le.mp hOmV2E; have h2 := abs_le.mp hvB
      have hvSq : 0 ≤ numerical32 vB * numerical32 vB := mul_self_nonneg _
      nlinarith only [h1.1, h1.2, h2.1, h2.2, hvSq, hg0, hg1])
  set dv64 := g64.mul (PortableTrig.one64.sub (v64.mul v64))
  have hDv64Nn : 0 ≤ numerical64 dv64 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary64_mul_roundNearestEven g64 _ hg64F hOmV2.1 hDv64.1]
    exact roundNearestEven_nonneg Format.binary64 (mul_nonneg
      (by rw [hg64V]; simpa using (Rat.cast_le (K := ℝ)).mpr hg0)
      (by simpa using (Rat.cast_le (K := ℝ)).mpr hOmV2Nn))
  have hDv64E : |numerical64 dv64 - numerical32 gB * (1 - numerical32 vB * numerical32 vB)| ≤
      2 / 10000000000 := by
    have h1 := abs_le.mp hDv64.2; rw [hg64V] at h1
    have h2 := abs_le.mp hOmV2E
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hg0, hg1]
  have hDv64B : |numerical64 dv64| ≤ 2 := by
    have h1 := abs_le.mp hDv64E; have h2 := abs_le.mp hvB
    have hvSq : 0 ≤ numerical32 vB * numerical32 vB ∧ numerical32 vB * numerical32 vB ≤ 1 :=
      ⟨mul_self_nonneg _, by nlinarith only [h2.1, h2.2]⟩
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hvSq.1, hvSq.2, hg0, hg1]
  have hDvNar := narrow_finite_and_error dv64 hDv64.1 (B := 2) (by norm_num)
    (cast_abs_le_real hDv64B)
  have hDvUlp : ulp Format.binary32 (numerical64 dv64 : ℝ) ≤ (2 : ℝ) ^ (-22 : Int) := by
    have h1R := cast_abs_le_real hDv64B; norm_num at h1R
    exact ulp32_le_of_abs_le_zpow (k := 1) (by norm_num) (by norm_num; exact h1R)
  norm_num at hDvUlp
  rw [admit32_of_finite _ hDvNar.1]
  refine ⟨hDvNar.1, ?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, narrow_roundNearestEven dv64 hDv64.1 hDvNar.1]
    exact roundNearestEven_nonneg Format.binary32
      (by simpa using (Rat.cast_le (K := ℝ)).mpr hDv64Nn)
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hDvNar.2
    have h2 := abs_le.mp (cast_abs_le_real hDv64E); push_cast at h2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hDvUlp, h2.1, h2.2]

theorem recAdvance_zeroObs_trace_step_le4 (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hEBgSz : rec.traces.eBg.size = 16) (hEBvSz : rec.traces.eBv.size = 16)
    (i : Nat) (hi : i < 16)
    (hgF : (getB32 fwdG i).Finite) (hg0 : 0 ≤ numerical32 (getB32 fwdG i))
    (hg1 : numerical32 (getB32 fwdG i) ≤ 1)
    (hvF : (getB32 fwdV i).Finite) (hvB : |numerical32 (getB32 fwdV i)| ≤ 1)
    (hhF : (getB32 rec.dyn.hCur i).Finite) (hhB : |numerical32 (getB32 rec.dyn.hCur i)| ≤ 1)
    (heBgF : (getB32 rec.traces.eBg i).Finite)
    (heBgB : |numerical32 (getB32 rec.traces.eBg i)| ≤ 2)
    (heBvF : (getB32 rec.traces.eBv i).Finite) (heBv0 : 0 ≤ numerical32 (getB32 rec.traces.eBv i))
    (heBvHi : numerical32 (getB32 rec.traces.eBv i) ≤ 4) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec obs fwdG fwdV fwdHNext).val
    let g := numerical32 (getB32 fwdG i)
    let v := numerical32 (getB32 fwdV i)
    let h := numerical32 (getB32 rec.dyn.hCur i)
    out.traces.eBg.size = 16 ∧ out.traces.eBv.size = 16 ∧
    (getB32 out.traces.eBg i).Finite ∧
    |numerical32 (getB32 out.traces.eBg i)| ≤
      (1 - g) * |numerical32 (getB32 rec.traces.eBg i)| + g * (|v| + |h|) + 2 / 100000 ∧
    (getB32 out.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 out.traces.eBv i) ∧
    |numerical32 (getB32 out.traces.eBv i) -
      ((1 - g) * numerical32 (getB32 rec.traces.eBv i) + g * (1 - v * v))| ≤ 2 / 100000 := by
  have hDet := recAdvanceTraces_zeroObs_detail w rec obs fwdG fwdV fwdHNext hObs hEBgSz hEBvSz i hi
  dsimp only at hDet ⊢
  set gB := getB32 fwdG i; set vB := getB32 fwdV i; set hB := getB32 rec.dyn.hCur i
  have hgAd : admit32 gB = gB := admit32_of_finite gB hgF
  have hvAd : admit32 vB = vB := admit32_of_finite vB hvF
  have hhAd : admit32 hB = hB := admit32_of_finite hB hhF
  have hDgP := recAdvance_zeroObs_dg_bound gB vB hB hgF hg0 hg1 hvF hvB hhF hhB
  have hDvP := recAdvance_zeroObs_dv_bound gB vB hgF hg0 hg1 hvF hvB
  dsimp only at hDgP hDvP
  have hDgLe4 : |numerical32 (admit32 (Conversion.narrow
      ((((Conversion.widen vB).sub (Conversion.widen hB)).mul (Conversion.widen gB)).mul
        (PortableTrig.one64.sub (Conversion.widen gB)))))| ≤ 4 := by
    nlinarith only [hDgP.2, hvB, hhB, hg0, hg1]
  have hDvLe4 : |numerical32 (admit32 (Conversion.narrow
      ((Conversion.widen gB).mul (PortableTrig.one64.sub
        ((Conversion.widen vB).mul (Conversion.widen vB))))))| ≤ 4 := by
    have h1 := abs_le.mp hDvP.2.2; have h2 := abs_le.mp hvB
    have hvSq : 0 ≤ numerical32 vB * numerical32 vB ∧ numerical32 vB * numerical32 vB ≤ 1 :=
      ⟨mul_self_nonneg _, by nlinarith only [h2.1, h2.2]⟩
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hvSq.1, hvSq.2, hg0, hg1]
  have hTrBg := rtrlTrace32_small_props (getB32 rec.traces.eBg i) gB _ heBgF hgF hDgP.1
    (heBgB.trans (by norm_num)) hg0 hg1 hDgLe4
  have hTrBv := rtrlTrace32_small_props (getB32 rec.traces.eBv i) gB _ heBvF hgF hDvP.1
    (by rw [abs_of_nonneg heBv0]; linarith only [heBvHi]) hg0 hg1 hDvLe4
  rw [hDet.2.2.1, hDet.2.2.2, hgAd, hvAd, hhAd]
  refine ⟨hDet.1, hDet.2.1, hTrBg.1, ?_, hTrBv.1, hTrBv.2.2 heBv0 hDvP.2.1, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hTrBg.2.1
    have h2 : |(1 - (numerical32 gB : ℝ)) * (numerical32 (getB32 rec.traces.eBg i) : ℝ)| =
        (1 - (numerical32 gB : ℝ)) * |(numerical32 (getB32 rec.traces.eBg i) : ℝ)| := by
      have hg1R : (numerical32 gB : ℝ) ≤ 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr hg1
      rw [abs_mul, abs_of_nonneg (by linarith only [hg1R])]
    have h3 := abs_le.mp (cast_abs_le_real hDgP.2); push_cast at h3
    have hT' := abs_le.mp (le_of_eq h2)
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h3.1, h3.2, hT'.1, hT'.2]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hTrBv.2.1
    have h2 := abs_le.mp (cast_abs_le_real hDvP.2.2); push_cast at h2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem recAdvance_zeroObs_trace_step (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hEBgSz : rec.traces.eBg.size = 16) (hEBvSz : rec.traces.eBv.size = 16)
    (i : Nat) (hi : i < 16)
    (hgF : (getB32 fwdG i).Finite) (hg0 : 0 ≤ numerical32 (getB32 fwdG i))
    (hg1 : numerical32 (getB32 fwdG i) ≤ 1)
    (hvF : (getB32 fwdV i).Finite) (hvB : |numerical32 (getB32 fwdV i)| ≤ 1)
    (hhF : (getB32 rec.dyn.hCur i).Finite) (hhB : |numerical32 (getB32 rec.dyn.hCur i)| ≤ 1)
    (heBgF : (getB32 rec.traces.eBg i).Finite)
    (heBgB : |numerical32 (getB32 rec.traces.eBg i)| ≤ 2)
    (heBvF : (getB32 rec.traces.eBv i).Finite) (heBv0 : 0 ≤ numerical32 (getB32 rec.traces.eBv i))
    (heBvHi : numerical32 (getB32 rec.traces.eBv i) ≤ 3) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec obs fwdG fwdV fwdHNext).val
    let g := numerical32 (getB32 fwdG i)
    let v := numerical32 (getB32 fwdV i)
    let h := numerical32 (getB32 rec.dyn.hCur i)
    out.traces.eBg.size = 16 ∧ out.traces.eBv.size = 16 ∧
    (getB32 out.traces.eBg i).Finite ∧
    |numerical32 (getB32 out.traces.eBg i)| ≤
      (1 - g) * |numerical32 (getB32 rec.traces.eBg i)| + g * (|v| + |h|) + 2 / 100000 ∧
    (getB32 out.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 out.traces.eBv i) ∧
    |numerical32 (getB32 out.traces.eBv i) -
      ((1 - g) * numerical32 (getB32 rec.traces.eBv i) + g * (1 - v * v))| ≤ 2 / 100000 :=
  recAdvance_zeroObs_trace_step_le4 w rec obs fwdG fwdV fwdHNext hObs hEBgSz hEBvSz i hi
    hgF hg0 hg1 hvF hvB hhF hhB heBgF heBgB heBvF heBv0 (heBvHi.trans (by norm_num))

theorem sum_initGateUpper : ∑ k ∈ Finset.range 8, initGateUpper (2 * k) = 145 / 128 := by
  simp [Finset.sum_range_succ, initGateUpper]; norm_num

theorem slotNormStep32_cancel_and_small (w : WireInterface) :
    (∀ (s0 : ℚ), (s0 = 1 ∨ s0 = -1) →
      ∀ (gp1 gp3 v2 v4 : Binary32),
        gp1.Finite → |numerical32 gp1| ≤ 1 → gp3.Finite → |numerical32 gp3| ≤ 1 →
        v2.Finite → numerical32 v2 = |numerical32 gp1| →
        v4.Finite → numerical32 v4 = |numerical32 gp3| →
        |numerical32 gp1| ≤ |numerical32 gp3| →
        0 ≤ s0 * numerical32 gp1 → s0 * numerical32 gp3 ≤ 0 →
        s0 * (numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp1 v2) +
              numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp3 v4)) ≤
          3 / 100000) ∧
    (∀ (gp v : Binary32) (c : ℚ),
      gp.Finite → |numerical32 gp| ≤ 1 → v.Finite →
      0 ≤ numerical32 v → numerical32 v ≤ 1024 →
      0 ≤ c → c ≤ 1 → |numerical32 gp| ≤ c * (numerical32 v + 9 / 100000) →
      |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp v)| ≤
        (501 / 10000) * c + 2 / 100000) := by
  constructor
  · intro s0 hs0 gp1 gp3 v2 v4 h1F h1B h3F h3B hv2F hv2E hv4F hv4E hLe hPos1 hNeg3
    have hU1 := (slotNormStep32_universal w gp1 v2 h1F (h1B.trans (by norm_num)) hv2F
      (by rw [hv2E]; exact abs_nonneg _) (by rw [hv2E]; exact h1B.trans (by norm_num))).2.2
    have hU3 := (slotNormStep32_universal w gp3 v4 h3F (h3B.trans (by norm_num)) hv4F
      (by rw [hv4E]; exact abs_nonneg _) (by rw [hv4E]; exact h3B.trans (by norm_num))).2.2
    set eR : ℝ := (numerical32 defaultEpsSlot : ℝ)
    set arR : ℝ := (numerical32 defaultAlphaRec : ℝ)
    have hePos : 0 < eR := by dsimp only [eR]; rw [defaultEpsSlot_val]; norm_num
    have harPos : 0 ≤ arR := by dsimp only [arR]; rw [defaultAlphaRec_val]; norm_num
    set a1 : ℝ := |(numerical32 gp1 : ℝ)|
    set a3 : ℝ := |(numerical32 gp3 : ℝ)|
    have hv2R : (numerical32 v2 : ℝ) = a1 := by
      have := congrArg (Rat.cast (K := ℝ)) hv2E; simpa [a1] using this
    have hv4R : (numerical32 v4 : ℝ) = a3 := by
      have := congrArg (Rat.cast (K := ℝ)) hv4E; simpa [a3] using this
    have hDen1 : 0 < a1 + eR := by linarith [abs_nonneg (numerical32 gp1 : ℝ)]
    have hDen3 : 0 < a3 + eR := by linarith [abs_nonneg (numerical32 gp3 : ℝ)]
    have h1Le : a1 / (a1 + eR) ≤ 1 := (div_le_one hDen1).mpr (by linarith)
    have h3Le : a3 / (a3 + eR) ≤ 1 := (div_le_one hDen3).mpr (by linarith)
    have h1Ge0 : 0 ≤ a1 / (a1 + eR) := div_nonneg (abs_nonneg _) hDen1.le
    have h3Ge0 : 0 ≤ a3 / (a3 + eR) := div_nonneg (abs_nonneg _) hDen3.le
    have hMono : a1 / (a1 + eR) ≤ a3 / (a3 + eR) := by
      rw [div_le_div_iff₀ hDen1 hDen3]
      have hA13 : a1 ≤ a3 := by simpa [a1, a3] using (Rat.cast_le (K := ℝ)).mpr hLe
      nlinarith
    have hS1 : (s0 : ℝ) * (numerical32 gp1 : ℝ) = a1 := by
      have h0 : 0 ≤ (s0 : ℝ) * (numerical32 gp1 : ℝ) := by exact_mod_cast hPos1
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at h0 ⊢; exact (abs_of_nonneg h0).symm
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at h0 ⊢
        exact (abs_of_nonpos (by linarith)).symm
    have hS3 : (s0 : ℝ) * (numerical32 gp3 : ℝ) = -a3 := by
      have h0 : (s0 : ℝ) * (numerical32 gp3 : ℝ) ≤ 0 := by exact_mod_cast hNeg3
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at h0 ⊢
        dsimp only [a3]; rw [abs_of_nonpos h0, neg_neg]
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at h0 ⊢
        dsimp only [a3]; rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (numerical32 gp3 : ℝ))]
    have hR1 : (s0 : ℝ) *
        max (-1) (min 1 ((numerical32 gp1 : ℝ) / ((numerical32 v2 : ℝ) + eR))) =
        a1 / (a1 + eR) := by
      rw [hv2R]
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at hS1 ⊢
        rw [hS1, min_eq_right h1Le, max_eq_right (by linarith)]
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hS1 ⊢
        have hg1 : (numerical32 gp1 : ℝ) = -a1 := by linarith
        rw [hg1, neg_div, min_eq_right (by linarith), max_eq_right (by linarith), neg_neg]
    have hR3 : (s0 : ℝ) *
        max (-1) (min 1 ((numerical32 gp3 : ℝ) / ((numerical32 v4 : ℝ) + eR))) =
        -(a3 / (a3 + eR)) := by
      rw [hv4R]
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at hS3 ⊢
        rw [hS3, neg_div, min_eq_right (by linarith), max_eq_right (by linarith)]
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hS3 ⊢
        have hg3 : (numerical32 gp3 : ℝ) = a3 := by linarith
        rw [hg3, min_eq_right h3Le, max_eq_right (by linarith)]
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hE1 := abs_le.mp hU1; have hE3 := abs_le.mp hU3
    have hDiff : arR * (a1 / (a1 + eR)) + arR * (-(a3 / (a3 + eR))) ≤ 0 := by nlinarith
    rcases hs0 with rfl | rfl
    · simp only [Rat.cast_one, one_mul] at hR1 hR3 ⊢
      rw [hR1] at hE1; rw [hR3] at hE3; linarith
    · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hR1 hR3 ⊢
      have hM1 : max (-1) (min 1 ((numerical32 gp1 : ℝ) / ((numerical32 v2 : ℝ) + eR))) =
          -(a1 / (a1 + eR)) := by linarith
      have hM3 : max (-1) (min 1 ((numerical32 gp3 : ℝ) / ((numerical32 v4 : ℝ) + eR))) =
          a3 / (a3 + eR) := by linarith
      rw [hM1] at hE1; rw [hM3] at hE3; linarith
  · intro gp v c hgpF hgpB hvF hv0 hvHi hc0 hc1 hLe
    have hU := (slotNormStep32_universal w gp v hgpF (hgpB.trans (by norm_num)) hvF
      hv0 hvHi).2.2
    set eR : ℝ := (numerical32 defaultEpsSlot : ℝ)
    set arR : ℝ := (numerical32 defaultAlphaRec : ℝ)
    have heGe : (9 / 100000 : ℝ) ≤ eR := by dsimp only [eR]; rw [defaultEpsSlot_val]; norm_num
    have harB : 0 ≤ arR ∧ arR ≤ 501 / 10000 := by
      dsimp only [arR]; rw [defaultAlphaRec_val]; norm_num
    have hvR : (0 : ℝ) ≤ (numerical32 v : ℝ) := by exact_mod_cast hv0
    have hDen : 0 < (numerical32 v : ℝ) + eR := by linarith
    have hQ : |(numerical32 gp : ℝ) / ((numerical32 v : ℝ) + eR)| ≤ (c : ℝ) := by
      rw [abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
      have h1 : |(numerical32 gp : ℝ)| ≤ (c : ℝ) * ((numerical32 v : ℝ) + 9 / 100000) := by
        simpa using cast_abs_le_real hLe
      have h2 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
      nlinarith
    have hClip : |max (-1 : ℝ)
        (min 1 ((numerical32 gp : ℝ) / ((numerical32 v : ℝ) + eR)))| ≤
        (c : ℝ) := by
      have hC1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc1
      have hQ' := abs_le.mp hQ
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; exact hQ
    have hProd : |arR * max (-1 : ℝ)
        (min 1 ((numerical32 gp : ℝ) / ((numerical32 v : ℝ) + eR)))| ≤
        (501 / 10000 : ℝ) * (c : ℝ) := by
      rw [abs_mul, abs_of_nonneg harB.1]
      exact mul_le_mul harB.2 hClip (abs_nonneg _) (by norm_num)
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hE := abs_le.mp hU; have hP := abs_le.mp hProd
    rw [abs_le]; constructor <;> linarith

end AcornVerif.V2.CsluZeroObs
