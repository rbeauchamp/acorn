module

public import AcornAgentV2.Step
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2Frame2Float
public import AcornVerif.Intent.Frame2Implementation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2Bridge

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.CompactTrunk
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.Intent.Frame2Implementation AcornVerif.Intent.Frame2.Linkage
open Float.Model (Format)

private theorem vec_get_replicate {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt

private theorem vec_get_set_self {α : Type} {n : Nat} (v : Vector α n) (a : α) (i : Fin n) :
    (v.set i.val a i.isLt).get i = a := Vector.getElem_set_self i.isLt

private theorem vec_get_set_ne {α : Type} {n : Nat} (v : Vector α n) (a : α)
    {i j : Fin n} (h : i.val ≠ j.val) :
    (v.set i.val a i.isLt).get j = v.get j := Vector.getElem_set_ne i.isLt j.isLt h

private theorem vec_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (k : Nat) → α → k < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt

private theorem b32_eq_one_of_num (x : Binary32) (hF : x.Finite) (h1 : numerical32 x = 1) :
    x = Binary32.one := by
  have hO : Binary32.one.Finite := binary32_one_finite
  have hO1 : numerical32 Binary32.one = 1 := binary32_one_numerical
  have hLe : x.key ≤ Binary32.one.key := (numerical32_order x .one hF hO).mp (by rw [h1, hO1])
  have hGe : Binary32.one.key ≤ x.key := (numerical32_order .one x hO hF).mp (by rw [h1, hO1])
  have hK : x.key = Binary32.one.key := by omega
  have hOK : Binary32.one.key = 0x3f800000 := by decide
  rw [Binary32.key_eq_negative, hOK] at hK
  have hNeg : x.negative = false := by
    cases hN : x.negative <;> simp only [hN, ↓reduceIte, Bool.false_eq_true] at hK
    · rfl
    · have h0 : (0 : Int) ≤ x.magnitude := Int.natCast_nonneg _
      omega
  rw [hNeg] at hK; simp only [Bool.false_eq_true, ↓reduceIte] at hK
  have hMag : x.magnitude = 0x3f800000 := by omega
  unfold Binary32.magnitude at hMag
  have hMod : x.bits.toNat % 2 ^ 31 = 0x3f800000 := by
    have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
    exact hMag
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0x3f800000 ∨ x.bits.toNat = 2 ^ 31 + 0x3f800000 := by omega
  rcases hCases with hC | hC
  · cases x; congr; exact UInt32.toNat_inj.mp (hC.trans (by decide))
  · exfalso
    have hEq : x = ⟨0xbf800000⟩ := by
      cases x; congr; exact UInt32.toNat_inj.mp (hC.trans (by decide))
    rw [hEq] at hNeg
    exact absurd hNeg (by decide)

private def ZeroLatentPlannerZero
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2) : Prop :=
  (∀ a : Fin 2, p.transitions.get a = TransitionSlice.initial probeCfg.latentDim) ∧
  (∀ opt : Fin probeCfg.optionCount,
    p.smdpOptions.get opt =
      SmdpOptionModel.initial probeCfg.latentDim 2 probeCfg.plannerConfig.gamma) ∧
  numerical32 p.stateValue.bias.value = 0 ∧
  (∀ a : Fin 2, numerical32 (p.actionValues.get a).bias.value = 0) ∧
  p.queries.PopulatedSatisfies (fun q => q.latent = probeZeroLatent ∧ q.action = a0)

private def ZeroLatentPlannerSigned (p : SmdpPlannerState probeCfg.plannerConfig)
    (a0 : Fin 2) (hit : Bool) : Prop :=
  (∀ i : Fin probeCfg.latentDim, numerical32 ((p.transitions.get a0).bias.get i).value = 0) ∧
  0 ≤ hitSign hit * numerical32 (p.transitions.get a0).rewardBias.value ∧
  (∀ (opt : Fin probeCfg.optionCount) (a : Fin 2),
    0 ≤ hitSign hit * numerical32 ((p.smdpOptions.get opt).slices.get a).rewardBias.value ∧
    ∀ i : Fin probeCfg.latentDim,
      numerical32 (((p.smdpOptions.get opt).slices.get a).outcomeBias.get i).value = 0) ∧
  0 ≤ hitSign hit * numerical32 p.stateValue.bias.value ∧
  0 ≤ hitSign hit * numerical32 (p.actionValues.get a0).bias.value ∧
  numerical32 (p.actionValues.get (otherFin2 a0)).bias.value = 0 ∧
  p.queries.PopulatedSatisfies (fun q => q.latent = probeZeroLatent ∧ q.action = a0)

private theorem smdpDynaBackupStep_preserves_signed
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2) (hit : Bool)
    (hInv : ZeroLatentPlannerSigned p a0 hit) :
    ZeroLatentPlannerSigned (smdpDynaBackupStep p (v2OptionPolicy probeCfg)) a0 hit := by
  unfold smdpDynaBackupStep smdpDynaBackupStepCosted
  rw [CostedWith.dite_val]
  split_ifs with hPop
  · simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    rcases hInv with ⟨hTrB, hTrRB, hOptS, hV, hQA0, hQOther, hQSat⟩
    have hPull := QuerySet.nextPopulatedQuery_satisfies p.queries hPop _ hQSat
    set pulled := p.queries.nextPopulatedQuery hPop
    have hLatEq : pulled.2.1.latent = probeZeroLatent := hPull.1.1
    have hActEq : pulled.2.1.action = a0 := hPull.1.2
    have hZ0 : ZeroLatentVec pulled.2.1.latent := hLatEq ▸ probeZeroLatent_zero
    let primPred :=
      ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val
    let primTarget := bellmanTarget probeCfg.plannerConfig.gamma primPred.reward
      (p.stateValue.evalCosted primPred.nextLatent).val
    let optOut := (smdpOptionBackupCosted p (v2OptionPolicy probeCfg) pulled.2.1.latent).val
    let jointTarget := if optOut.2.2 then maxValueScalar primTarget optOut.1 else primTarget
    have hPrim := transitionSlice_predict_signed (p.transitions.get pulled.2.1.action)
      pulled.2.1.latent hZ0 hit (hActEq ▸ hTrB) (hActEq ▸ hTrRB)
    have hVNextN := linearHead_eval_zeroLatent p.stateValue primPred.nextLatent hPrim.1
    have hPrimTgt : 0 ≤ hitSign hit * numerical32 primTarget.value :=
      bellmanTarget_sign_pres _ _ _ hit hPrim.2 (by
        change 0 ≤ hitSign hit * numerical32 (p.stateValue.eval primPred.nextLatent).value
        rw [hVNextN]; exact hV)
    have hQUpd : 0 ≤ hitSign hit * numerical32
        (((p.actionValues.get pulled.2.1.action).updateCosted
          probeCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget).val.bias.value) := by
      have hBiasEq := LinearHead.update_bias_eq (p.actionValues.get pulled.2.1.action)
        probeCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget
      change 0 ≤ hitSign hit *
        numerical32 ((p.actionValues.get pulled.2.1.action).update _ _ _).bias.value
      rw [hBiasEq]
      exact updateBias64_sign_pres hit (p.actionValues.get pulled.2.1.action).bias _ _
        ((p.actionValues.get pulled.2.1.action).eval pulled.2.1.latent).legal.1
        primTarget.legal.1 (linearHead_eval_zeroLatent _ _ hZ0)
        (valueScalar_abs_le _) (hActEq ▸ hQA0) hPrimTgt
    have hOptRes : 0 ≤ hitSign hit * numerical32 optOut.1.value := by
      dsimp only [optOut]
      unfold smdpOptionBackupCosted
      rw [CostedWith.dite_val]
      have hOptPos : 0 < probeCfg.plannerConfig.model.optionCount := by decide
      rw [dite_eq_left hOptPos]
      simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
      let opt : Fin probeCfg.optionCount :=
        ⟨p.totalBackups.toNat % probeCfg.plannerConfig.model.optionCount, Nat.mod_lt _ hOptPos⟩
      have hPol : (CostedWith.op SmdpSite.expectedBootstrap
          (v2OptionPolicy probeCfg opt pulled.2.1.latent)).val =
          v2OptionPolicy probeCfg opt pulled.2.1.latent := CostedWith.op_val _ _
      have hExp := smdpOptionModel_expectedPredict_signed (p.smdpOptions.get opt) opt
        pulled.2.1.latent hZ0 hit (fun a => (hOptS opt a).1) (fun a => (hOptS opt a).2)
      exact (congrArg (fun pol => 0 ≤ hitSign hit * numerical32
          (smdpBellmanTargetCosted p.stateValue
            ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent pol).val).val.value)
          hPol).mpr (smdpBellmanTarget_sign_pres p.stateValue
        ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent
          (v2OptionPolicy probeCfg opt pulled.2.1.latent)).val
        hit hExp.2 hExp.1 hV)
    have hJoint : 0 ≤ hitSign hit * numerical32 jointTarget.value := by
      dsimp only [jointTarget]
      split
      · exact maxValueScalar_sign_pres _ _ hit hPrimTgt hOptRes
      · exact hPrimTgt
    have hVUpd : 0 ≤ hitSign hit * numerical32
        ((p.stateValue.updateCosted probeCfg.plannerConfig.planStepSize
          pulled.2.1.latent jointTarget).val.bias.value) := by
      have hBiasEq := LinearHead.update_bias_eq p.stateValue
        probeCfg.plannerConfig.planStepSize pulled.2.1.latent jointTarget
      change 0 ≤ hitSign hit * numerical32 (p.stateValue.update _ _ _).bias.value
      rw [hBiasEq]
      exact updateBias64_sign_pres hit p.stateValue.bias _ _
        (p.stateValue.eval pulled.2.1.latent).legal.1 jointTarget.legal.1
        (linearHead_eval_zeroLatent _ _ hZ0) (valueScalar_abs_le _) hV hJoint
    refine ⟨hTrB, hTrRB, hOptS, hVUpd, ?_, ?_, hPull.2⟩
    · have hIdx : pulled.2.1.action = a0 := hActEq
      have hSet : (p.actionValues.set pulled.2.1.action.val
          ((p.actionValues.get pulled.2.1.action).updateCosted
            probeCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget).val
          pulled.2.1.action.isLt).get a0 =
          ((p.actionValues.get pulled.2.1.action).updateCosted
            probeCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget).val := by
        rw [← hIdx]; exact vec_get_set_self _ _ _
      rw [hSet]; exact hQUpd
    · have hNe : pulled.2.1.action.val ≠ (otherFin2 a0).val := by
        rw [hActEq]; intro hE; exact otherFin2_ne a0 (Fin.ext hE.symm)
      rw [vec_get_set_ne _ _ hNe]
      exact hQOther
  · simp only [CostedWith.op_val]; exact hInv

private theorem runSmdpBackups_preserves_signed (budget : Nat)
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2) (hit : Bool)
    (hInv : ZeroLatentPlannerSigned p a0 hit) :
    ZeroLatentPlannerSigned (runSmdpBackups budget p (v2OptionPolicy probeCfg)).1 a0 hit := by
  unfold runSmdpBackups runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hFold : ∀ (steps : List Nat) (s : SmdpPlannerState probeCfg.plannerConfig) (done : Nat),
      ZeroLatentPlannerSigned s a0 hit →
      ZeroLatentPlannerSigned (steps.foldl
        (fun (acc : SmdpPlannerState probeCfg.plannerConfig × Nat) (_ : Nat) =>
          (CostedWith.dite (0 < acc.1.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted acc.1 (v2OptionPolicy probeCfg)
              CostedWith.pure (next, acc.2 + 1))
            (fun _ => CostedWith.pure acc)).val) (s, done)).1 a0 hit := by
    intro steps
    induction steps with
    | nil => intro s done h; exact h
    | cons _ rest ih =>
      intro s done h
      rw [List.foldl_cons]
      by_cases hP : 0 < s.queries.populatedCount
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val =
          (smdpDynaBackupStep s (v2OptionPolicy probeCfg), done + 1) := by
          rw [CostedWith.dite_val, dite_eq_left hP, CostedWith.bind_val, CostedWith.pure_val]; rfl
        rw [hStep]
        exact ih _ _ (smdpDynaBackupStep_preserves_signed s a0 hit h)
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val = (s, done) := by
          rw [CostedWith.dite_val, dite_eq_right hP, CostedWith.pure_val]
        rw [hStep]
        exact ih _ _ h
  exact hFold (List.range budget) p 0 hInv

private theorem zeroLatentPlannerZero_to_signed (p : SmdpPlannerState probeCfg.plannerConfig)
    (a0 : Fin 2) (hit : Bool) (hZ : ZeroLatentPlannerZero p a0) :
    ZeroLatentPlannerSigned p a0 hit := by
  rcases hZ with ⟨hTr, hOpt, hV, hQ, hSat⟩
  refine ⟨fun i => ?_, ?_, fun opt a => ⟨?_, fun i => ?_⟩, ?_, ?_, hQ (otherFin2 a0), hSat⟩
  · rw [hTr a0, (TransitionSlice.initial_bias_eq probeCfg.latentDim).1]
    change numerical32 ((Vector.replicate probeCfg.latentDim zeroWeight).get i).value = 0
    rw [vec_get_replicate]; exact binary32_zero_numerical
  · rw [hTr a0, (TransitionSlice.initial_bias_eq probeCfg.latentDim).2]
    change 0 ≤ hitSign hit * numerical32 Binary32.zero
    rw [binary32_zero_numerical, mul_zero]
  · rw [hOpt opt]
    change 0 ≤ hitSign hit *
      numerical32 ((Vector.replicate 2 (SmdpOptionSlice.initial _)).get a).rewardBias.value
    rw [vec_get_replicate]
    change 0 ≤ hitSign hit * numerical32 Binary32.zero
    rw [binary32_zero_numerical, mul_zero]
  · rw [hOpt opt]
    change numerical32
      (((Vector.replicate 2 (SmdpOptionSlice.initial _)).get a).outcomeBias.get i).value = 0
    rw [vec_get_replicate]
    change numerical32
      ((Vector.replicate probeCfg.latentDim zeroWeight).get i).value = 0
    rw [vec_get_replicate]
    exact binary32_zero_numerical
  · rw [hV, mul_zero]
  · rw [hQ a0, mul_zero]

private theorem smdpDynaBackupStep_preserves_zero
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2)
    (hZ : ZeroLatentPlannerZero p a0) :
    ZeroLatentPlannerZero (smdpDynaBackupStep p (v2OptionPolicy probeCfg)) a0 := by
  have hP := smdpDynaBackupStep_preserves_signed p a0 true
    (zeroLatentPlannerZero_to_signed p a0 true hZ)
  have hN := smdpDynaBackupStep_preserves_signed p a0 false
    (zeroLatentPlannerZero_to_signed p a0 false hZ)
  have hTrEq : (smdpDynaBackupStep p (v2OptionPolicy probeCfg)).transitions = p.transitions := by
    unfold smdpDynaBackupStep smdpDynaBackupStepCosted
    rw [CostedWith.dite_val]
    split <;> simp [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hOptEq : (smdpDynaBackupStep p (v2OptionPolicy probeCfg)).smdpOptions = p.smdpOptions := by
    unfold smdpDynaBackupStep smdpDynaBackupStepCosted
    rw [CostedWith.dite_val]
    split <;> simp [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hVp := hP.2.2.2.1; have hVn := hN.2.2.2.1
  have hQp := hP.2.2.2.2.1; have hQn := hN.2.2.2.2.1
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hVp hVn hQp hQn
  refine ⟨fun a => hTrEq ▸ hZ.1 a, fun opt => hOptEq ▸ hZ.2.1 opt, by linarith,
    fun a => ?_, hP.2.2.2.2.2.2⟩
  rcases fin2_eq_or_eq_other a0 a with rfl | rfl
  · linarith
  · exact hP.2.2.2.2.2.1

private theorem runSmdpBackups_preserves_zero (budget : Nat)
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2)
    (hZ : ZeroLatentPlannerZero p a0) :
    ZeroLatentPlannerZero (runSmdpBackups budget p (v2OptionPolicy probeCfg)).1 a0 := by
  unfold runSmdpBackups runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hFold : ∀ (steps : List Nat) (s : SmdpPlannerState probeCfg.plannerConfig) (done : Nat),
      ZeroLatentPlannerZero s a0 →
      ZeroLatentPlannerZero (steps.foldl
        (fun (acc : SmdpPlannerState probeCfg.plannerConfig × Nat) (_ : Nat) =>
          (CostedWith.dite (0 < acc.1.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted acc.1 (v2OptionPolicy probeCfg)
              CostedWith.pure (next, acc.2 + 1))
            (fun _ => CostedWith.pure acc)).val) (s, done)).1 a0 := by
    intro steps
    induction steps with
    | nil => intro s done h; exact h
    | cons _ rest ih =>
      intro s done h
      rw [List.foldl_cons]
      by_cases hP : 0 < s.queries.populatedCount
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val =
          (smdpDynaBackupStep s (v2OptionPolicy probeCfg), done + 1) := by
          rw [CostedWith.dite_val, dite_eq_left hP, CostedWith.bind_val, CostedWith.pure_val]; rfl
        rw [hStep]
        exact ih _ _ (smdpDynaBackupStep_preserves_zero s a0 h)
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val = (s, done) := by
          rw [CostedWith.dite_val, dite_eq_right hP, CostedWith.pure_val]
        rw [hStep]
        exact ih _ _ h
  exact hFold (List.range budget) p 0 hZ

private theorem probeReward_val (hit : Bool) :
    let r := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
    r.value = (if hit then Binary32.one else Binary32.one.negate) ∧
      numerical32 r.value = hitSign hit := by
  intro r
  cases hit
  · have hEq : r.value = Binary32.one.negate := by decide
    refine ⟨hEq, ?_⟩
    rw [hEq]; change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  · have hEq : r.value = Binary32.one := by decide
    refine ⟨hEq, ?_⟩
    rw [hEq]; exact binary32_one_numerical

private theorem smdpOptionModel_update_initial_signed
    (opt : Fin probeCfg.optionCount) (a0 : Fin 2) (hit : Bool) (piProb muProb : UnitProb) :
    let m0 := SmdpOptionModel.initial probeCfg.latentDim 2 probeCfg.plannerConfig.gamma
    let rew := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
    let m1 := (m0.updateCosted probeCfg.plannerTraceMode probeCfg.plannerLambda
      probeCfg.plannerStepSize piProb muProb defaultOptionTermProb
      (v2OptionPolicy probeCfg opt probeZeroLatent) probeZeroLatent probeZeroLatent a0 rew).val
    ∀ a : Fin 2,
      0 ≤ hitSign hit * numerical32 (m1.slices.get a).rewardBias.value ∧
      ∀ i : Fin probeCfg.latentDim,
        numerical32 ((m1.slices.get a).outcomeBias.get i).value = 0 := by
  intro m0 rew m1 a
  have hM0RB : ∀ b : Fin 2, numerical32 (m0.slices.get b).rewardBias.value = 0 := fun b => by
    change numerical32
      ((Vector.replicate 2 (SmdpOptionSlice.initial _)).get b).rewardBias.value = 0
    rw [vec_get_replicate]; exact binary32_zero_numerical
  have hM0OB : ∀ (b : Fin 2) (i : Fin probeCfg.latentDim),
      numerical32 ((m0.slices.get b).outcomeBias.get i).value = 0 := fun b i => by
    change numerical32
      (((Vector.replicate 2 (SmdpOptionSlice.initial _)).get b).outcomeBias.get i).value = 0
    rw [vec_get_replicate]
    change numerical32 ((Vector.replicate probeCfg.latentDim zeroWeight).get i).value = 0
    rw [vec_get_replicate]; exact binary32_zero_numerical
  let curPred := (m0.predictCosted probeZeroLatent a0).val
  let expPred :=
    (m0.expectedPredictCosted probeZeroLatent (v2OptionPolicy probeCfg opt probeZeroLatent)).val
  have hCurEq : curPred = ((m0.slices.get a0).predictCosted m0.gamma probeZeroLatent).val := by
    simp [curPred, SmdpOptionModel.predictCosted]
  have hPrev : numerical32 curPred.reward.value = 0 ∧ ZeroLatentVec curPred.discountedLatent := by
    rw [hCurEq]
    exact smdpOptionSlice_predict_zero (m0.slices.get a0) m0.gamma probeZeroLatent
      probeZeroLatent_zero (hM0RB a0) (hM0OB a0)
  have hNext : numerical32 expPred.reward.value = 0 ∧ ZeroLatentVec expPred.discountedLatent :=
    smdpOptionModel_expectedPredict_zero m0 opt probeZeroLatent probeZeroLatent_zero hM0RB hM0OB
  have hRew := probeReward_val hit
  have hContF :
      (binary64One.sub (Conversion.widen defaultOptionTermProb.value)).Finite := by decide
  have hEffF : ((Conversion.widen m0.gamma.value).mul
      (binary64One.sub (Conversion.widen defaultOptionTermProb.value))).Finite := by decide
  let tgtRew64 := smdpRewardTarget64 m0.gamma defaultOptionTermProb rew expPred.reward
  let dRew64 := tgtRew64.sub (Conversion.widen curPred.reward.value)
  let tgtGt := smdpGammaTauTarget m0.gamma defaultOptionTermProb expPred.gammaTau
  let dGt64 := (Conversion.widen tgtGt.value).sub (Conversion.widen curPred.gammaTau.value)
  let dLat64 : Vector Binary64 probeCfg.latentDim := Vector.ofFn fun idx =>
    (smdpOutcomeCoordTarget64 m0.gamma defaultOptionTermProb (probeZeroLatent.get idx)
      (expPred.discountedLatent.get idx)).sub
      (Conversion.widen (curPred.discountedLatent.get idx).value)
  have hTgtRew : tgtRew64.Finite ∧ numerical64 tgtRew64 = hitSign hit := by
    dsimp only [tgtRew64]; unfold smdpRewardTarget64
    have hNR := Conversion.widen_finite _ expPred.reward.legal.1
    have hNR0 : numerical64 (Conversion.widen expPred.reward.value) = 0 := by
      rw [numerical_widen_exact _ expPred.reward.legal.1, hNext.1]
    have hMul := b64_mul_zero_r _ _ hEffF hNR hNR0
    have hWR := Conversion.widen_finite rew.value rew.legal.1
    have hWRN : numerical64 (Conversion.widen rew.value) = hitSign hit := by
      rw [numerical_widen_exact _ rew.legal.1, hRew.2]
    have hAdd := b64_add_zero_r _ _ hWR hMul.1 hMul.2
      (by rw [hWRN]; cases hit <;> simp [hitSign])
    exact ⟨hAdd.1, hAdd.2.trans hWRN⟩
  have hDeltaRew : dRew64.Finite ∧ numerical64 dRew64 = hitSign hit := by
    dsimp only [dRew64]
    have hPR := Conversion.widen_finite _ curPred.reward.legal.1
    have hPR0 : numerical64 (Conversion.widen curPred.reward.value) = 0 := by
      rw [numerical_widen_exact _ curPred.reward.legal.1, hPrev.1]
    have hSubF := (binary64_sub_finite_error _ _ hTgtRew.1 hPR
      (by rw [hTgtRew.2, hPR0, sub_zero]; cases hit <;> simp [hitSign])).1
    have hSubR := binary64_sub_roundNearestEven _ _ hTgtRew.1 hPR hSubF
    rw [hPR0, Rat.cast_zero, sub_zero, roundNearestEven_exact64 _ hTgtRew.1] at hSubR
    exact ⟨hSubF, (by exact_mod_cast hSubR : numerical64 _ = numerical64 _).trans hTgtRew.2⟩
  have hDeltaLat : ∀ i : Fin probeCfg.latentDim,
      (dLat64.get i).Finite ∧ numerical64 (dLat64.get i) = 0 := fun i => by
    dsimp only [dLat64]; rw [vec_get_ofFn]
    have hGB : ((Conversion.widen m0.gamma.value).mul
        (Conversion.widen defaultOptionTermProb.value)).Finite := by decide
    have hT1 := b64_mul_zero_r _ _ hGB (Conversion.widen_finite _ (probeZeroLatent.get i).legal.1)
      (by rw [numerical_widen_exact _ (probeZeroLatent.get i).legal.1, probeZeroLatent_zero i])
    have hT2 := b64_mul_zero_r _ _ hEffF
      (Conversion.widen_finite _ (expPred.discountedLatent.get i).legal.1)
      (by rw [numerical_widen_exact _ (expPred.discountedLatent.get i).legal.1, hNext.2 i])
    have hTgt := b64_add_zero_l _ _ hT1.1 hT2.1 hT1.2 (by rw [hT2.2, abs_zero]; norm_num)
    have hPL := Conversion.widen_finite _ (curPred.discountedLatent.get i).legal.1
    have hPL0 : numerical64 (Conversion.widen (curPred.discountedLatent.get i).value) = 0 := by
      rw [numerical_widen_exact _ (curPred.discountedLatent.get i).legal.1, hPrev.2 i]
    have hSubF := (binary64_sub_finite_error _ _ hTgt.1 hPL
      (by rw [hTgt.2, hT2.2, hPL0]; norm_num)).1
    have hSubR := binary64_sub_roundNearestEven _ _ hTgt.1 hPL hSubF
    rw [hTgt.2, hT2.2, hPL0, Rat.cast_zero, sub_zero, roundNearestEven_zero] at hSubR
    exact ⟨hSubF, by exact_mod_cast hSubR⟩
  set tc := offPolicyTraceWeight probeCfg.plannerTraceMode probeCfg.plannerLambda piProb muProb
  have hSliceEq : m1.slices.get a = ((m0.slices.get a).applyTdCosted m0.gamma
      probeCfg.plannerStepSize tc defaultOptionTermProb probeZeroLatent
      (a.val == a0.val) dRew64 dGt64 dLat64).val := by
    simp only [m1, SmdpOptionModel.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val, vec_get_mapFinIdx]
    rfl
  have hSlInit : m0.slices.get a = SmdpOptionSlice.initial probeCfg.latentDim :=
    vec_get_replicate _ a
  have hActBias :
      ((a.val == a0.val) = true →
        activateBiasTrace tc zeroTrace (a.val == a0.val) = ⟨Binary32.one, by decide⟩) ∧
      ((a.val == a0.val) = false →
        (activateBiasTrace tc zeroTrace (a.val == a0.val)).value.magnitudeEq 0 = true) := by
    constructor
    · intro hT; rw [hT]; unfold activateBiasTrace activateTraceEntry
      simp only [↓reduceIte]
      split
      · have hMul := b64_mul_zero_r (Conversion.widen tc.value) (Conversion.widen zeroTrace.value)
          (Conversion.widen_finite _ tc.legal.1) (by decide) (by decide)
        have hW1 : Conversion.widen oneLatent.value = binary64One := by decide
        rw [hW1]
        have hAdd := b64_add_zero_l _ binary64One hMul.1 b64_one_fin hMul.2
          (by rw [b64_one_num]; norm_num)
        have hNar := narrow_finite_of_abs_le _ hAdd.1 (by rw [hAdd.2, b64_one_num]; norm_num)
        have hNarR := narrow_roundNearestEven _ hAdd.1 hNar
        rw [hAdd.2, b64_one_num, Rat.cast_one, roundNearestEven_binary32_one] at hNarR
        have hNarEq : Conversion.narrow _ = Binary32.one :=
          b32_eq_one_of_num _ hNar (by exact_mod_cast hNarR)
        rw [hNarEq]; decide
      · decide
    · intro hF; rw [hF]; unfold activateBiasTrace activateTraceEntry
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · have hMul := b64_mul_zero_r (Conversion.widen tc.value) (Conversion.widen zeroTrace.value)
          (Conversion.widen_finite _ tc.legal.1) (by decide) (by decide)
        have hNar := narrow_zero_of_num64 _ hMul.1 hMul.2
        have hTR : numerical32 traceRange.lower = -64 ∧ numerical32 traceRange.upper = 64 :=
          rewardRange_bounds
        have hZ0 := project_zero_of_num traceRange (by linarith [hTR.1]) (by linarith [hTR.2]) _
          hNar.1 hNar.2
        have hFin := (Bounded32.project traceRange
          (Conversion.narrow ((Conversion.widen tc.value).mul
            (Conversion.widen zeroTrace.value)))).legal.1
        rcases b32_eq_zero_or_negZero _ hFin hZ0 with hEq | hEq <;> rw [hEq] <;> decide
      · decide
  rw [hSliceEq, hSlInit]
  simp only [SmdpOptionSlice.applyTdCosted, activateSliceTracesCosted, updateSliceScalarHeadCosted,
    updateSliceOutcomeCosted, storeSliceTracesCosted, SmdpOptionSlice.initial,
    CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
  refine ⟨?_, fun i => ?_⟩
  · cases hEq : (a.val == a0.val)
    · unfold safeUpdateWeight64
      have hB := hActBias.2 hEq; rw [hEq] at hB
      rw [hB]; simp only [↓reduceIte]
      change 0 ≤ hitSign hit * numerical32 Binary32.zero
      rw [binary32_zero_numerical, mul_zero]
    · have hB := hActBias.1 hEq; rw [hEq] at hB
      rw [hB]; unfold safeUpdateWeight64
      have hM1 : Binary32.one.magnitudeEq 0 = false := by decide
      simp only [hM1, Bool.false_eq_true, ↓reduceIte]
      rw [updateWeight64_eq]
      have hW1 : Conversion.widen Binary32.one = binary64One := by decide
      rw [hW1]
      have hSt := defaultPlannerStepSize_bounds
      have hWS := Conversion.widen_finite defaultPlannerStepSize.value
        defaultPlannerStepSize.legal.1
      have hWSN := numerical_widen_exact defaultPlannerStepSize.value
        defaultPlannerStepSize.legal.1
      have hM1B := b64_mul_nonneg_sign_pres hit _ dRew64 hWS hDeltaRew.1 (by rw [hWSN]; linarith)
        (by rw [hWSN, hDeltaRew.2, abs_mul, abs_of_pos hSt.1]
            cases hit <;> simp [hitSign] <;> linarith)
        (by rw [hDeltaRew.2]; cases hit <;> simp [hitSign])
      have hM1Err := binary64_mul_finite_error _ dRew64 hWS hDeltaRew.1
        (by rw [hWSN, hDeltaRew.2, abs_mul, abs_of_pos hSt.1]
            cases hit <;> simp [hitSign] <;> linarith)
      have hM1Abs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul dRew64)| ≤
          10 := by
        have hProdB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
            numerical64 dRew64| ≤ 1 := by
          rw [hWSN, hDeltaRew.2, abs_mul, abs_of_pos hSt.1]
          cases hit <;> simp [hitSign] <;> linarith
        have hTri := abs_sub_abs_le_abs_sub
          (numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul dRew64))
          (numerical64 (Conversion.widen defaultPlannerStepSize.value) * numerical64 dRew64)
        linarith [hM1Err.2]
      have hMulOne := binary64_mul_finite_error _ binary64One hM1B.1 b64_one_fin
        (by rw [b64_one_num, mul_one]; linarith)
      have hMulOneR := binary64_mul_roundNearestEven _ binary64One hM1B.1 b64_one_fin hMulOne.1
      rw [b64_one_num, Rat.cast_one, mul_one, roundNearestEven_exact64 _ hM1B.1] at hMulOneR
      have hMulOneN : numerical64
          (((Conversion.widen defaultPlannerStepSize.value).mul dRew64).mul binary64One) =
          numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul dRew64) := by
        exact_mod_cast hMulOneR
      have hAdd := b64_add_zero_l (Conversion.widen zeroWeight.value) _ (by decide) hMulOne.1
        (by decide) (by rw [hMulOneN]; linarith)
      have hNar := b64_sign_pres_narrow hit _ hAdd.1 (by rw [hAdd.2, hMulOneN]; linarith)
        (by rw [hAdd.2, hMulOneN]; exact hM1B.2)
      rcases weightRange_bounds with ⟨hWL, hWU⟩
      exact project_sign_pres weightRange (by linarith) (by linarith) hit _ hNar.1 hNar.2
  · rw [vec_get_ofFn, vec_get_replicate]
    cases hEq : (a.val == a0.val)
    · unfold safeUpdateWeight64
      have hB := hActBias.2 hEq; rw [hEq] at hB
      rw [hB]; simp only [↓reduceIte]
      exact binary32_zero_numerical
    · have hB := hActBias.1 hEq; rw [hEq] at hB
      rw [hB]; unfold safeUpdateWeight64
      have hM1 : Binary32.one.magnitudeEq 0 = false := by decide
      simp only [hM1, Bool.false_eq_true, ↓reduceIte]
      rw [updateWeight64_eq]
      have hDL := hDeltaLat i
      have hM1 := b64_mul_zero_r _ (dLat64.get i)
        (Conversion.widen_finite _ probeCfg.plannerStepSize.legal.1) hDL.1 hDL.2
      have hM2 := b64_mul_zero_l
        ((Conversion.widen probeCfg.plannerStepSize.value).mul (dLat64.get i))
        (Conversion.widen Binary32.one) hM1.1 (by decide) hM1.2
      have hA := b64_add_zero_l (Conversion.widen zeroWeight.value)
        (((Conversion.widen probeCfg.plannerStepSize.value).mul (dLat64.get i)).mul
          (Conversion.widen Binary32.one))
        (by decide) hM2.1 (by decide) (by rw [hM2.2, abs_zero]; norm_num)
      have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans hM2.2)
      rcases weightRange_bounds with ⟨hWL, hWU⟩
      exact project_zero_of_num weightRange (by linarith) (by linarith) _ hN.1 hN.2

private theorem smdpLearnAndPlan_step1_signed (p : SmdpPlannerState probeCfg.plannerConfig)
    (a0 : Fin 2) (hit : Bool) (hZ : ZeroLatentPlannerZero p a0)
    (behaviorProb : UnitProb) (optionTargetProbs : Vector UnitProb probeCfg.optionCount)
    (gvfTargetProbs : Vector UnitProb probeCfg.gvfCount)
    (extCum : Vector LatentScalar probeCfg.gvfCount)
    (trEv : TrackEvent probeCfg.optionCount) :
    let inp : SmdpTransitionInput probeCfg.modelConfig :=
      { prevLatent := probeZeroLatent
        action := a0
        reward := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
        nextLatent := probeZeroLatent
        behaviorProb := behaviorProb
        optionTargetProbs := optionTargetProbs
        optionTermProbs := v2OptionTermProbs probeCfg
        optionNextPolicies := v2OptionNextPolicies probeCfg probeZeroLatent
        gvfTargetProbs := gvfTargetProbs
        externalCumulants := extCum
        trackEvent := trEv }
    ZeroLatentPlannerSigned (smdpLearnAndPlan p (v2OptionPolicy probeCfg) inp).1 a0 hit := by
  intro inp
  unfold smdpLearnAndPlan smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  apply runSmdpBackups_preserves_signed probeCfg.plannerConfig.planBudget _ a0 hit
  generalize hLearned : (smdpModelLearnCosted p inp).val = learned
  let vNextReal := (learned.stateValue.evalCosted inp.nextLatent).val
  let realTarget := bellmanTarget probeCfg.plannerConfig.gamma inp.reward vNextReal
  let updatedQ := ((learned.actionValues.get inp.action).updateCosted
    probeCfg.plannerConfig.planStepSize inp.prevLatent realTarget).val
  let updatedV := (learned.stateValue.updateCosted
    probeCfg.plannerConfig.planStepSize inp.prevLatent realTarget).val
  have hLearnedTr : learned.transitions.get a0 =
      ((TransitionSlice.initial probeCfg.latentDim).updateCosted probeCfg.plannerStepSize
        probeZeroLatent probeZeroLatent inp.reward).val := by
    rw [← hLearned]
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
    rw [vec_get_set_self, hZ.1 a0]; rfl
  have hTrInitB : ∀ i : Fin probeCfg.latentDim,
      numerical32 ((TransitionSlice.initial probeCfg.latentDim).bias.get i).value = 0 := by
    intro i
    rw [(TransitionSlice.initial_bias_eq probeCfg.latentDim).1, vec_get_replicate]
    exact binary32_zero_numerical
  have hTrInitRB :
      numerical32 (TransitionSlice.initial probeCfg.latentDim).rewardBias.value = 0 := by
    rw [(TransitionSlice.initial_bias_eq probeCfg.latentDim).2]; exact binary32_zero_numerical
  have hTrPred := transitionSlice_predict_zero (TransitionSlice.initial probeCfg.latentDim)
    probeZeroLatent probeZeroLatent_zero hTrInitB hTrInitRB
  have hTrUpd := TransitionSlice.updateCosted_bias_eq (TransitionSlice.initial probeCfg.latentDim)
    probeCfg.plannerStepSize probeZeroLatent probeZeroLatent inp.reward
  dsimp only at hTrUpd
  have hRew := probeReward_val hit
  have hTrBias : ∀ i : Fin probeCfg.latentDim,
      numerical32 ((learned.transitions.get a0).bias.get i).value = 0 := fun i => by
    have hGet : (learned.transitions.get a0).bias.get i =
        updateBias64 probeCfg.plannerStepSize
          ((Conversion.widen (probeZeroLatent.get i).value).sub
            (Conversion.widen
              ((((TransitionSlice.initial probeCfg.latentDim).predictCosted
                probeZeroLatent).val.nextLatent).get i).value))
          ((TransitionSlice.initial probeCfg.latentDim).bias.get i) := by
      have h1 : (learned.transitions.get a0).bias =
          ((TransitionSlice.initial probeCfg.latentDim).updateCosted probeCfg.plannerStepSize
            probeZeroLatent probeZeroLatent inp.reward).val.bias :=
        congrArg TransitionSlice.bias hLearnedTr
      rw [h1, hTrUpd.1]
      exact vec_get_ofFn _ i
    rw [hGet]
    let pNext :=
      ((TransitionSlice.initial probeCfg.latentDim).predictCosted probeZeroLatent).val.nextLatent
    have hW0 := Conversion.widen_finite _ (probeZeroLatent.get i).legal.1
    have hWp := Conversion.widen_finite _ (pNext.get i).legal.1
    have hSubF := (binary64_sub_finite_error _ _ hW0 hWp
      (by rw [numerical_widen_exact _ (probeZeroLatent.get i).legal.1,
            numerical_widen_exact _ (pNext.get i).legal.1,
            probeZeroLatent_zero i, hTrPred.1 i]; norm_num)).1
    have hSubR := binary64_sub_roundNearestEven _ _ hW0 hWp hSubF
    rw [numerical_widen_exact _ (probeZeroLatent.get i).legal.1,
      numerical_widen_exact _ (pNext.get i).legal.1,
      probeZeroLatent_zero i, hTrPred.1 i, Rat.cast_zero, sub_zero,
      roundNearestEven_zero] at hSubR
    exact updateBias64_zero_of_zero _ _ _ hSubF (by exact_mod_cast hSubR) (hTrInitB i)
  have hTrRB :
      0 ≤ hitSign hit * numerical32 (learned.transitions.get a0).rewardBias.value := by
    rw [hLearnedTr, hTrUpd.2]
    let pRew :=
      ((TransitionSlice.initial probeCfg.latentDim).predictCosted probeZeroLatent).val.reward
    have hWR := Conversion.widen_finite inp.reward.value inp.reward.legal.1
    have hWP := Conversion.widen_finite pRew.value pRew.legal.1
    have hWRN : numerical64 (Conversion.widen inp.reward.value) = hitSign hit := by
      rw [numerical_widen_exact _ inp.reward.legal.1]; exact hRew.2
    have hWPN : numerical64 (Conversion.widen pRew.value) = 0 := by
      rw [numerical_widen_exact _ pRew.legal.1]; exact hTrPred.2
    have hSubF := (binary64_sub_finite_error _ _ hWR hWP
      (by rw [hWRN, hWPN, sub_zero]; cases hit <;> simp [hitSign])).1
    have hSubR := binary64_sub_roundNearestEven _ _ hWR hWP hSubF
    rw [hWPN, Rat.cast_zero, sub_zero, roundNearestEven_exact64 _ hWR] at hSubR
    have hSubN : numerical64 _ = hitSign hit :=
      (by exact_mod_cast hSubR : numerical64 _ = numerical64 _).trans hWRN
    exact updateBias64_from_zero_sign hit _ _ hSubF
      (by rw [hSubN]; cases hit <;> simp [hitSign])
      (by rw [hSubN]; cases hit <;> simp [hitSign]) hTrInitRB
  have hOptInv : ∀ (opt : Fin probeCfg.optionCount) (a : Fin 2),
      0 ≤ hitSign hit *
        numerical32 ((learned.smdpOptions.get opt).slices.get a).rewardBias.value ∧
      ∀ i : Fin probeCfg.latentDim,
        numerical32 (((learned.smdpOptions.get opt).slices.get a).outcomeBias.get i).value =
          0 := fun opt a => by
    have hOptGet : learned.smdpOptions.get opt =
        ((SmdpOptionModel.initial probeCfg.latentDim 2 probeCfg.plannerConfig.gamma).updateCosted
          probeCfg.plannerTraceMode probeCfg.plannerLambda probeCfg.plannerStepSize
          (optionTargetProbs.get opt) behaviorProb defaultOptionTermProb
          (v2OptionPolicy probeCfg opt probeZeroLatent) probeZeroLatent probeZeroLatent a0
          inp.reward).val := by
      rw [← hLearned]
      simp only [smdpModelLearnCosted, CostedWith.bind_val,
        CostedWith.mapSite_val, CostedWith.op_val, CostedWith.attach_val,
        CostedWith.mapFinIdx_val]
      have hGet := vec_get_mapFinIdx (n := probeCfg.plannerConfig.model.optionCount)
        p.smdpOptions
        (fun idx optModel bound =>
          (optModel.updateCosted probeCfg.plannerConfig.model.traceMode
            probeCfg.plannerConfig.model.lambda probeCfg.plannerConfig.model.stepSize
            (inp.optionTargetProbs.get ⟨idx, bound⟩) inp.behaviorProb
            (inp.optionTermProbs.get ⟨idx, bound⟩) (inp.optionNextPolicies.get ⟨idx, bound⟩)
            inp.prevLatent inp.nextLatent inp.action inp.reward).val)
        opt
      refine hGet.trans ?_
      have hG : p.smdpOptions.get opt =
          SmdpOptionModel.initial probeCfg.latentDim 2 probeCfg.plannerConfig.gamma :=
        hZ.2.1 opt
      have hTp : (v2OptionTermProbs probeCfg).get opt = defaultOptionTermProb :=
        vec_get_replicate _ opt
      have hNp : (v2OptionNextPolicies probeCfg probeZeroLatent).get opt =
          v2OptionPolicy probeCfg opt probeZeroLatent := vec_get_ofFn _ opt
      change ((p.smdpOptions.get opt).updateCosted _ _ _ _ _
        ((v2OptionTermProbs probeCfg).get opt)
        ((v2OptionNextPolicies probeCfg probeZeroLatent).get opt) _ _ _ _).val = _
      rw [hG, hTp, hNp]; rfl
    rw [hOptGet]
    exact smdpOptionModel_update_initial_signed opt a0 hit
      (optionTargetProbs.get opt) behaviorProb a
  have hLearnedSV : learned.stateValue = p.stateValue := by
    rw [← hLearned]
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hLearnedAV : learned.actionValues = p.actionValues := by
    rw [← hLearned]
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hLearnedQ : learned.queries = p.queries := by
    rw [← hLearned]
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hVN0 : numerical32 vNextReal.value = 0 := by
    have hEv := linearHead_eval_zeroLatent (d := probeCfg.latentDim)
      learned.stateValue probeZeroLatent probeZeroLatent_zero
    exact hEv.trans (by rw [hLearnedSV]; exact hZ.2.2.1)
  have hRTgt : 0 ≤ hitSign hit * numerical32 realTarget.value :=
    bellmanTarget_sign_pres _ _ _ hit
      (by rw [hRew.2]; cases hit <;> simp [hitSign]) (by rw [hVN0, mul_zero])
  have hVUpd : 0 ≤ hitSign hit * numerical32 updatedV.bias.value := by
    have hBiasEq := LinearHead.update_bias_eq learned.stateValue
      probeCfg.plannerConfig.planStepSize probeZeroLatent realTarget
    change 0 ≤ hitSign hit * numerical32 (learned.stateValue.update _ _ _).bias.value
    rw [hBiasEq]
    exact updateBias64_sign_pres hit learned.stateValue.bias _ _
      (learned.stateValue.eval _).legal.1 realTarget.legal.1
      (linearHead_eval_zeroLatent (d := probeCfg.latentDim)
        learned.stateValue probeZeroLatent probeZeroLatent_zero)
      (valueScalar_abs_le _) (by rw [hLearnedSV, hZ.2.2.1, mul_zero]) hRTgt
  have hQUpd : 0 ≤ hitSign hit * numerical32 updatedQ.bias.value := by
    have hBiasEq := LinearHead.update_bias_eq (learned.actionValues.get a0)
      probeCfg.plannerConfig.planStepSize probeZeroLatent realTarget
    change 0 ≤ hitSign hit * numerical32 ((learned.actionValues.get a0).update _ _ _).bias.value
    rw [hBiasEq]
    exact updateBias64_sign_pres hit (learned.actionValues.get a0).bias _ _
      ((learned.actionValues.get a0).eval _).legal.1 realTarget.legal.1
      (linearHead_eval_zeroLatent (d := probeCfg.latentDim)
        (learned.actionValues.get a0) probeZeroLatent probeZeroLatent_zero)
      (valueScalar_abs_le _) (by rw [hLearnedAV, hZ.2.2.2.1 a0, mul_zero]) hRTgt
  refine ⟨hTrBias, hTrRB, hOptInv, hVUpd, ?_, ?_, ?_⟩
  · dsimp only [inp]
    rw [vec_get_set_self (n := probeCfg.plannerConfig.model.actionCount)
      learned.actionValues updatedQ a0]
    exact hQUpd
  · dsimp only [inp]
    rw [vec_get_set_ne (n := probeCfg.plannerConfig.model.actionCount)
      learned.actionValues updatedQ
      (i := a0) (j := otherFin2 a0) (fun hE => otherFin2_ne a0 (Fin.ext hE.symm)),
      hLearnedAV]
    exact hZ.2.2.2.1 (otherFin2 a0)
  · dsimp only [inp]
    rw [hLearnedQ]
    exact QuerySet.push_populatedSatisfies p.queries probeCfg.plannerConfig.queryCapacityPos
      ⟨probeZeroLatent, a0⟩ _ hZ.2.2.2.2 ⟨rfl, rfl⟩

private theorem traceWord_zero_of_zero_or_neg (g : Binary32)
    (hg : g = Binary32.zero ∨ g = Binary32.zero.negate) :
    Acorn.CompactTrunk.updateTraceWord (Conversion.widen probeCfg.trunkCfg.traceDecay.value)
      Acorn.CompactTrunk.zeroWeight (Conversion.widen g) = Acorn.CompactTrunk.zeroWeight := by
  rcases hg with rfl | rfl <;> decide

private theorem b64_add_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.add y).Finite ∧ numerical64 (x.add y) = 0 := by
  have hF := (binary64_add_finite_error x y hx hy (by rw [hx0, hy0]; norm_num)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, zero_add, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem tanhDeriv_finite (h : Binary32) (hF : h.Finite) (hB : |numerical32 h| ≤ 1) :
    (Acorn.CompactTrunk.Activation.tanh.derivativeOfOutput h).Finite := by
  unfold Acorn.CompactTrunk.Activation.derivativeOfOutput
  have hWF := Conversion.widen_finite h hF
  have hWN := numerical_widen_exact h hF
  have hSq := binary64_mul_finite_error _ _ hWF hWF (by
    rw [hWN, abs_mul]
    have hM := mul_le_mul hB hB (abs_nonneg _) (by norm_num)
    linarith)
  have hSqB : |numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 2 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
      (numerical32 h * numerical32 h)
    have h2 := hSq.2; rw [hWN] at h2
    rw [abs_mul] at hT
    have hM := mul_le_mul hB hB (abs_nonneg _) (by norm_num)
    linarith
  have hOneF : Acorn.CompactTrunk.one64.Finite := by decide
  have hOneV : numerical64 Acorn.CompactTrunk.one64 = 1 := by
    have hEq : Acorn.CompactTrunk.one64 = PortableTrig.one64 := by decide
    rw [hEq]; change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
  have hSub := binary64_sub_finite_error _ _ hOneF hSq.1 (by
    rw [hOneV]; have hT := abs_sub (1 : ℚ)
      (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    rw [abs_one] at hT; linarith)
  have hSubB : |numerical64 (Acorn.CompactTrunk.one64.sub
      ((Conversion.widen h).mul (Conversion.widen h)))| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 (Acorn.CompactTrunk.one64.sub ((Conversion.widen h).mul (Conversion.widen h))))
      (numerical64 Acorn.CompactTrunk.one64 -
        numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    have hT2 := abs_sub (1 : ℚ) (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    have hSub2 := hSub.2
    rw [hOneV] at hT hSub2
    rw [abs_one] at hT2
    linarith
  exact narrow_finite_of_abs_lt _ hSub.1 (by
    have hR : ((|numerical64 (Acorn.CompactTrunk.one64.sub
        ((Conversion.widen h).mul (Conversion.widen h)))| : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ) := by
      exact_mod_cast hSubB
    push_cast at hR
    have hLim : (4 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
    linarith)

private theorem trunk_step1_zeroBias (state : State probeCfg) (prev : PrevStep probeCfg)
    (tdError : Binary32) (hZero : TrunkZeroBias state.trunk)
    (hW : ∀ k : Fin probeCfg.latentDim,
      let w := ((state.control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.value
      w = Binary32.zero ∨ w = Binary32.zero.negate)
    (hZ : prev.latent = probeZeroLatent) :
    TrunkZeroBias (updateTrunkAndRtuCosted probeCfg state prev tdError).val.2 := by
  rw [updateTrunkAndRtu_trunk_eq]
  let dOut : Vector Binary32 probeCfg.trunkShape.outputDim :=
    (prevControlOutputGradCosted probeCfg state.control prev).val
  have hGrad : ∀ k : Fin probeCfg.trunkShape.outputDim,
      dOut[k] = Binary32.zero ∨ dOut[k] = Binary32.zero.negate := fun k =>
    prevControlOutputGrad_zero_or_negZero probeCfg state.control prev hW hZ ⟨k.val, k.isLt⟩
  have hXFin : ∀ j : Fin probeCfg.trunkShape.inputDim,
      ((finiteRtuFeatsToBinary32 prev.rtuFeats)[j]).Finite := fun j => by
    have hj : j.val < probeCfg.rtuFeatureDim := j.isLt
    exact (Vector.getElem_ofFn hj).symm ▸ (prev.rtuFeats.get ⟨j.val, hj⟩).finite
  have hHidFin := (compactTrunk_forwardWithCache_finite probeCfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) hXFin).2.1
  have hZ64F : Acorn.CompactTrunk.zero64.Finite := by decide
  have hZ640 : numerical64 Acorn.CompactTrunk.zero64 = 0 := by
    have hEq : Acorn.CompactTrunk.zero64 = PortableTrig.zero64 := by decide
    rw [hEq]; decide
  refine Acorn.CompactTrunk.step_preserves_zeroBias_of probeCfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) dOut
    tdError hZero
    (fun k => traceWord_zero_of_zero_or_neg _ (hGrad k))
    (fun i => ?_)
    (fun eIn eB eOut eOB => ?_)
  · have hFold : ∀ (items : List (Fin probeCfg.trunkShape.outputDim)) (acc : Binary64),
        acc.Finite → numerical64 acc = 0 →
        let out := items.foldl (fun a k => a.add
          ((Conversion.widen dOut[k]).mul
            (Conversion.widen state.trunk.wOut[k][i].value))) acc
        out.Finite ∧ numerical64 out = 0 := by
      intro items; induction items with
      | nil => intro acc hF h0; exact ⟨hF, h0⟩
      | cons k rest ih =>
        intro acc hF h0
        rw [List.foldl_cons]
        have hg := hGrad k
        have hGF : (Conversion.widen dOut[k]).Finite := by
          rcases hg with h | h <;> rw [h] <;> decide
        have hG0 : numerical64 (Conversion.widen dOut[k]) = 0 := by
          rcases hg with h | h <;> rw [h] <;> decide
        have hM := b64_mul_zero_l _ (Conversion.widen state.trunk.wOut[k][i].value) hGF
          (Conversion.widen_finite _ state.trunk.wOut[k][i].legal.1) hG0
        have hA := b64_add_zero_zero acc _ hF hM.1 h0 hM.2
        exact ih _ hA.1 hA.2
    have hSum := hFold (List.finRange probeCfg.trunkShape.outputDim)
      Acorn.CompactTrunk.zero64 hZ64F hZ640
    have hAct : probeCfg.trunkCfg.activation = .tanh := rfl
    have hDF : (Conversion.widen (probeCfg.trunkCfg.activation.derivativeOfOutput
        (Acorn.CompactTrunk.forwardWithCache probeCfg.trunkCfg state.trunk
          (finiteRtuFeatsToBinary32 prev.rtuFeats)).hidden[i])).Finite := by
      rw [hAct]
      exact Conversion.widen_finite _ (tanhDeriv_finite _ (hHidFin i).1 (hHidFin i).2)
    have hMul := b64_mul_zero_l _ _ hSum.1 hDF hSum.2
    rcases b64_eq_zero_or_negZero _ hMul.1 hMul.2 with h0 | h0 <;> rw [h0] <;> decide
  · have hTr := tracesL1_finite_and_nonneg eIn eB eOut eOB
    have hScF := obgdSignedScale64_finite (alpha := probeCfg.trunkCfg.stepSize)
      (kappa := probeCfg.trunkCfg.obgdKappa) (delta := tdError)
      (traceL1 := Acorn.CompactTrunk.tracesL1 eIn eB eOut eOB) hTr.1 hTr.2.1 hTr.2.2
    have hM := b64_mul_zero_r _ (Conversion.widen Acorn.CompactTrunk.zeroWeight.value) hScF
      (by decide) (by decide)
    unfold Acorn.CompactTrunk.updateWeightWord
    rcases b64_eq_zero_or_negZero _ hM.1 hM.2 with h0 | h0 <;> rw [h0] <;> decide

private theorem sarsa_step_epsilon_eq {cfg : RealSwiftSarsaConfig} {d : Nat} {maxA : Word.Count}
    (s : RealSwiftSarsaState cfg d maxA) (inp : ControlStepInput d maxA) :
    (s.step inp).1.epsilon = s.epsilon := by
  simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
    CostedWith.bind_val, CostedWith.op_val]

def v2ValProj (m : WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) : Vector Binary32 2 :=
  let fwd := (encodeAndForwardCosted probeCfg m p.obs).val
  let sarsaVals := (m.control.predictAllCosted fwd.controlFeats).val
  let planVals := (plannerActionValuesCosted probeCfg m.planner fwd.zLatent).val
  (blendActionValuesCosted sarsaVals planVals none).val

private theorem v2WireFactory_probe2_separated_of (seed : UInt64) (hit : Bool)
    (m0 : WireState binaryProbeWireInterface)
    (hm0 : m0 = State.initial probeCfg seed)
    (p0 : PolyPercept binaryProbeWireInterface.iface)
    (hp0Obs : p0.obs = emptyObs 0 0)
    (hp0Rew : p0.reward = Binary32.zero)
    (step0 : PolyAction binaryProbeInterface × WireState binaryProbeWireInterface)
    (hs0 : step0 = v2WireStep binaryProbeWireInterface m0 p0)
    (p1 : PolyPercept binaryProbeWireInterface.iface)
    (hp1Obs : p1.obs = emptyObs 0 0)
    (hp1Rew : p1.reward = if hit then Binary32.one else Binary32.one.negate)
    (step1 : PolyAction binaryProbeInterface × WireState binaryProbeWireInterface)
    (hs1 : step1 = v2WireStep binaryProbeWireInterface step0.2 p1)
    (vals2 : Vector Binary32 2)
    (hv2 : vals2 = v2ValProj step1.2 p0)
    (fwd0 : ForwardOutput probeCfg)
    (hFwd0Eq : (encodeAndForwardCosted probeCfg m0 p0.obs).val = fwd0)
    (sarsa0 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hSarsa0 : (m0.control.predictAllCosted fwd0.controlFeats).val = sarsa0)
    (plan0 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hPlan0 : (plannerActionValuesCosted probeCfg m0.planner fwd0.zLatent).val = plan0)
    (blend0 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hBlend0 : (blendActionValuesCosted sarsa0 plan0 none).val = blend0)
    (sel0 : Acorn.RealSwiftTd.ActionSelection probeCfg.maxActions × Acorn.Rng.Xoshiro256)
    (hSel0 : Acorn.RealSwiftTd.selectMaskedAction blend0 p0.available
      m0.control.epsilon probeCfg.sarsaCfg.targetEpsilon m0.controlRng.val = sel0)
    (tgt0 : UnitProb)
    (hTgt0 : (sarsaTargetProbRawCosted sarsa0 p0.available
      probeCfg.sarsaCfg.targetEpsilon sel0.1.action).val = tgt0)
    (fwd1 : ForwardOutput probeCfg)
    (hFwd1Eq : (encodeAndForwardCosted probeCfg step0.2 p1.obs).val = fwd1)
    (sarsa1 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hSarsa1 : (step0.2.control.predictAllCosted fwd1.controlFeats).val = sarsa1)
    (plan1 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hPlan1 : (plannerActionValuesCosted probeCfg step0.2.planner fwd1.zLatent).val = plan1)
    (blend1 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hBlend1 : (blendActionValuesCosted sarsa1 plan1 none).val = blend1)
    (sel1 : Acorn.RealSwiftTd.ActionSelection probeCfg.maxActions × Acorn.Rng.Xoshiro256)
    (hSel1 : Acorn.RealSwiftTd.selectMaskedAction blend1 p1.available
      step0.2.control.epsilon probeCfg.sarsaCfg.targetEpsilon step0.2.controlRng.val = sel1)
    (tgt1 : UnitProb)
    (hTgt1 : (sarsaTargetProbRawCosted sarsa1 p1.available
      probeCfg.sarsaCfg.targetEpsilon sel1.1.action).val = tgt1) :
    (vals2.get (otherFin2 step0.1)).Finite ∧
      numerical32 (vals2.get (otherFin2 step0.1)) = 0 ∧
      (vals2.get step0.1).Finite ∧
      |numerical32 (vals2.get step0.1)| ≤ 16 ∧
      (1 : ℚ) / 200000 ≤ (if hit then 1 else -1) * numerical32 (vals2.get step0.1) ∧
      numerical32 step1.2.control.epsilon.value ≤
        numerical32 defaultSarsaConfig.initialEpsilon.value := by
  have hs0Step : step0 =
      let r := Acorn.V2.Agent.step probeCfg m0 p0.obs p0.reward p0.available p0.signals
      (r.1, r.2.1) := hs0.trans (v2WireStep_eq_step binaryProbeWireInterface m0 p0)
  have hs1Step : step1 =
      let r := Acorn.V2.Agent.step probeCfg step0.2 p1.obs p1.reward p1.available p1.signals
      (r.1, r.2.1) := hs1.trans (v2WireStep_eq_step binaryProbeWireInterface step0.2 p1)
  have hInitZ : TrunkZeroBias m0.trunk := hm0 ▸ State.initial_trunkZeroBias probeCfg seed
  have hInitR : RtuZeroHidden m0.rtuState := hm0 ▸ State.initial_rtuZeroHidden probeCfg seed
  have hFwd0 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    probeCfg rfl m0 hInitR hInitZ p0.obs hp0Obs
  rw [hFwd0Eq] at hFwd0
  have hProj0 := step_uniform_projection_of probeCfg m0 p0.obs p0.reward p0.available p0.signals
    fwd0 hFwd0Eq sarsa0 hSarsa0 plan0 hPlan0 blend0 hBlend0 sel0 hSel0 tgt0 hTgt0
  have hPhi0B : BiasBoundedFeatures probeCfg.latentDim 0 (zeroBiasFeatures probeCfg) :=
    ⟨fun j => by
      have h0 : (zeroBiasFeatures probeCfg).get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
          Binary32.zero := zeroBiasFeatures_latent_zero probeCfg j
      refine ⟨h0.symm ▸ (by decide : Binary32.zero.Finite), ?_⟩
      change |numerical32 ((zeroBiasFeatures probeCfg).get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)| ≤ 0
      rw [h0, binary32_zero_numerical, abs_zero],
     zeroBiasFeatures_bias_one probeCfg⟩
  have hA0 : step0.1 = sel0.1.action :=
    (congrArg Prod.fst hs0Step).trans hProj0.2.2.1
  have hC0 : step0.2.control = (m0.control.step
      { features := fwd0.controlFeats, mask := p0.available, action := sel0.1.action,
        reward := p0.reward, gamma := probeCfg.sarsaCfg.td.gamma.value,
        targetProb := tgt0.value, behaviorProb := sel0.1.behaviorProb.value }).1 :=
    (congrArg (fun x => x.2.control) hs0Step).trans hProj0.2.2.2.1
  have hStep0Ctrl : Step0Inv probeCfg.latentDim 0 step0.1 step0.2.control := by
    have hM0Ctrl : m0.control =
        RealSwiftSarsaState.initial defaultSarsaConfig probeCfg.controlDim probeCfg.maxActions :=
      hm0 ▸ State.initial_control probeCfg seed
    change Step0Inv probeCfg.latentDim 0 step0.1 step0.2.control
    rw [hC0, hFwd0.2.1, ← hA0, hp0Rew, hM0Ctrl]
    exact realSwiftSarsa_step0_holds (d := probeCfg.latentDim) (B := 0) (by decide) le_rfl
      (by norm_num) (by norm_num) (zeroBiasFeatures probeCfg) hPhi0B p0.available step0.1 _ _ _
  have hStep0W : ∀ k : Fin probeCfg.latentDim,
      let w := ((step0.2.control.heads.get step0.1).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; exact Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w = Binary32.zero ∨ w = Binary32.zero.negate := fun k => by
    have hk : k.val < probeCfg.controlDim := by
      unfold AgentConfig.controlDim; exact Nat.lt_succ_of_lt k.isLt
    let idx : Fin (probeCfg.latentDim + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    exact b32_eq_zero_or_negZero _
      ((step0.2.control.heads.get step0.1).slots.get ⟨k.val, hk⟩).weight.legal.1
      (hStep0Ctrl.2.2.2.1 idx)
  have hM0Prev : m0.prevStep = none := hm0 ▸ State.initial_prevStep probeCfg seed
  have hStep0Trunk : TrunkZeroBias step0.2.trunk := by
    have hT : step0.2.trunk = m0.trunk :=
      (congrArg (fun x => x.2.trunk) hs0Step).trans (hProj0.2.2.2.2.2.2.2 hM0Prev)
    exact hT.symm ▸ hInitZ
  have hStep0Rtu : RtuZeroHidden step0.2.rtuState := by
    have hR : step0.2.rtuState = fwd0.nextRtuState :=
      (congrArg (fun x => x.2.rtuState) hs0Step).trans
        ((step_rtuState_eq probeCfg m0 p0.obs p0.reward p0.available p0.signals).trans
          (congrArg ForwardOutput.nextRtuState hFwd0Eq))
    exact hR.symm ▸ hFwd0.2.2
  have hStep0Plan : ZeroLatentPlannerZero step0.2.planner step0.1 := by
    obtain ⟨tr, hTr, hPl⟩ := step_planner_none probeCfg m0 hM0Prev
      p0.obs p0.reward p0.available p0.signals
    have hPlEq : step0.2.planner = _ := (congrArg (fun x => x.2.planner) hs0Step).trans hPl
    have hActEq : step0.1 =
        (Acorn.V2.Agent.step probeCfg m0 p0.obs p0.reward p0.available p0.signals).1 :=
      congrArg Prod.fst hs0Step
    rw [hPlEq, hFwd0Eq, hFwd0.1, ← hActEq]
    apply runSmdpBackups_preserves_zero
    have hM0Pl : m0.planner = SmdpPlannerState.initial probeCfg.plannerConfig :=
      hm0 ▸ State.initial_planner probeCfg seed
    refine ⟨fun a => ?_, fun opt => ?_, ?_, fun a => ?_, ?_⟩
    · rw [hM0Pl]; exact vec_get_replicate _ a
    · rw [hM0Pl]; exact vec_get_replicate _ opt
    · rw [hM0Pl]; change numerical32 (LinearHead.initial _).bias.value = 0
      rw [LinearHead.initial_bias]; exact binary32_zero_numerical
    · rw [hM0Pl]
      change numerical32 ((Vector.replicate 2 (LinearHead.initial _)).get a).bias.value = 0
      rw [vec_get_replicate, LinearHead.initial_bias]; exact binary32_zero_numerical
    · rw [hM0Pl]
      exact QuerySet.push_populatedSatisfies _ probeCfg.plannerConfig.queryCapacityPos _ _
        (QuerySet.initial_populatedSatisfies probeCfg.plannerConfig.model.actionCountPos
          probeCfg.plannerConfig.queryCapacityPos _)
        ⟨rfl, rfl⟩
  have hStep0Prev : step0.2.prevStep =
      some ⟨fwd0.rtuFeatsFinite, probeZeroLatent, step0.1, sel0.1.behaviorProb, tgt0,
        v2OptionTargetProbs probeCfg step0.1⟩ := by
    have hP := (congrArg (fun x => x.2.prevStep) hs0Step).trans hProj0.2.2.2.2.2.1
    rw [hFwd0.1, ← hA0] at hP
    exact hP
  have hFwd1 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    probeCfg rfl step0.2 hStep0Rtu hStep0Trunk p1.obs hp1Obs
  rw [hFwd1Eq] at hFwd1
  have hProj1 := step_uniform_projection_of probeCfg step0.2 p1.obs p1.reward
    p1.available p1.signals fwd1 hFwd1Eq sarsa1 hSarsa1 plan1 hPlan1
    blend1 hBlend1 sel1 hSel1 tgt1 hTgt1
  have hC1 : step1.2.control = (step0.2.control.step
      { features := fwd1.controlFeats, mask := p1.available, action := sel1.1.action,
        reward := p1.reward, gamma := probeCfg.sarsaCfg.td.gamma.value,
        targetProb := tgt1.value, behaviorProb := sel1.1.behaviorProb.value }).1 :=
    (congrArg (fun x => x.2.control) hs1Step).trans hProj1.2.2.2.1
  have hStep1Ctrl : Step1Inv probeCfg.latentDim 0 step0.1 hit step1.2.control := by
    rw [hC1, hFwd1.2.1, hp1Rew]
    exact realSwiftSarsa_step1_holds le_rfl (by norm_num) step0.1 hit step0.2.control hStep0Ctrl
      (zeroBiasFeatures probeCfg) hPhi0B.allFinite p1.available _ _ _ _
  have hStep1Trans := step_some_transitions probeCfg step0.2 _ hStep0Prev p1.obs p1.reward
    p1.available p1.signals
  dsimp only at hStep1Trans
  have hStep1Trunk : TrunkZeroBias step1.2.trunk := by
    have hTrEq : step1.2.trunk = _ := (congrArg (fun x => x.2.trunk) hs1Step).trans hStep1Trans.1
    rw [hTrEq]
    exact trunk_step1_zeroBias step0.2 _ _ hStep0Trunk hStep0W rfl
  have hStep1Rtu : RtuZeroHidden step1.2.rtuState := by
    have hR : step1.2.rtuState = fwd1.nextRtuState :=
      (congrArg (fun x => x.2.rtuState) hs1Step).trans
        ((step_rtuState_eq probeCfg step0.2 p1.obs p1.reward p1.available p1.signals).trans
          (congrArg ForwardOutput.nextRtuState hFwd1Eq))
    exact hR.symm ▸ hFwd1.2.2
  have hStep1Plan : ZeroLatentPlannerSigned step1.2.planner step0.1 hit := by
    obtain ⟨trEv, hPlEq⟩ := hStep1Trans.2
    have hP1 : step1.2.planner = _ := (congrArg (fun x => x.2.planner) hs1Step).trans hPlEq
    rw [hP1, hFwd1Eq, hFwd1.1, hp1Rew]
    exact smdpLearnAndPlan_step1_signed step0.2.planner step0.1 hit hStep0Plan _ _ _ _ trEv
  let p0i : PolyPercept binaryProbeInterface := p0
  have hFwd2 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    probeCfg rfl step1.2 hStep1Rtu hStep1Trunk p0i.obs hp0Obs
  dsimp only at hFwd2
  have hQS := realSwiftSarsa_step2_qBounds (d := probeCfg.latentDim) (B := 0) (by decide)
    le_rfl (by norm_num) (by norm_num) step0.1 hit step1.2.control hStep1Ctrl
    (zeroBiasFeatures probeCfg) hPhi0B
  have hPOEq := plannerActionValues_get probeCfg step1.2.planner probeZeroLatent
    (otherFin2 step0.1)
  have hPA0Eq := plannerActionValues_get probeCfg step1.2.planner probeZeroLatent step0.1
  have hPlanOther : numerical32
      ((plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val.get
        (otherFin2 step0.1)) = 0 :=
    (congrArg numerical32 hPOEq).trans
      ((linearHead_eval_zeroLatent (d := probeCfg.latentDim)
        (step1.2.planner.actionValues.get (otherFin2 step0.1)) probeZeroLatent
        probeZeroLatent_zero).trans hStep1Plan.2.2.2.2.2.1)
  have hPlanOtherF :
      ((plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val.get
        (otherFin2 step0.1)).Finite :=
    hPOEq.symm ▸ ((step1.2.planner.actionValues.get (otherFin2 step0.1)).eval _).legal.1
  have hPlanA0 : 0 ≤ hitSign hit * numerical32
      ((plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val.get step0.1) := by
    have hEq := (congrArg numerical32 hPA0Eq).trans
      (linearHead_eval_zeroLatent (d := probeCfg.latentDim)
        (step1.2.planner.actionValues.get step0.1) probeZeroLatent probeZeroLatent_zero)
    exact (congrArg (fun x => 0 ≤ hitSign hit * x) hEq).mpr hStep1Plan.2.2.2.2.1
  have hPlanA0F :
      ((plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val.get
        step0.1).Finite :=
    hPA0Eq.symm ▸ ((step1.2.planner.actionValues.get step0.1).eval _).legal.1
  have hPlanA0Abs : |numerical32
      ((plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val.get
        step0.1)| ≤ 16 := by
    have hEq := (congrArg numerical32 hPA0Eq).trans
      (linearHead_eval_zeroLatent (d := probeCfg.latentDim)
        (step1.2.planner.actionValues.get step0.1) probeZeroLatent probeZeroLatent_zero)
    exact (congrArg (fun x => |x| ≤ 16) hEq).mpr (modelWeight_abs_le _)
  have hOtherBlend := blended64_halfSum_zero _ _ hQS.1 hPlanOtherF hQS.2.1 hPlanOther
  have hA0Blend := blended64_halfSum_sign_gap _ _ hit hQS.2.2.1 hPlanA0F hQS.2.2.2.1 hPlanA0Abs
    (le_trans (by norm_num) hQS.2.2.2.2) hPlanA0
  have hEps2 : step1.2.control.epsilon = defaultSarsaConfig.initialEpsilon := by
    have hM0Ctrl : m0.control =
        RealSwiftSarsaState.initial defaultSarsaConfig probeCfg.controlDim probeCfg.maxActions :=
      hm0 ▸ State.initial_control probeCfg seed
    rw [hC1, sarsa_step_epsilon_eq, hC0, sarsa_step_epsilon_eq, hM0Ctrl]; rfl
  have hV2Eq : vals2 =
      (blendActionValuesCosted
        (step1.2.control.predictAllCosted (zeroBiasFeatures probeCfg)).val
        (plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val
        none).val := by
    rw [hv2]; unfold v2ValProj; dsimp only
    rw [hFwd2.1, hFwd2.2.1]
  have hV2Other : vals2.get (otherFin2 step0.1) =
      Conversion.narrow (half64.mul
        ((Conversion.widen
            ((step1.2.control.predictAllCosted (zeroBiasFeatures probeCfg)).val.get
              (otherFin2 step0.1))).add
          (Conversion.widen
            ((plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val.get
              (otherFin2 step0.1))))) :=
    (congrArg (fun v => v.get (otherFin2 step0.1)) hV2Eq).trans
      (blendActionValues_none_get _ _ (otherFin2 step0.1))
  have hV2A0 : vals2.get step0.1 =
      Conversion.narrow (half64.mul
        ((Conversion.widen
            ((step1.2.control.predictAllCosted (zeroBiasFeatures probeCfg)).val.get step0.1)).add
          (Conversion.widen
            ((plannerActionValuesCosted probeCfg step1.2.planner probeZeroLatent).val.get
              step0.1)))) :=
    (congrArg (fun v => v.get step0.1) hV2Eq).trans
      (blendActionValues_none_get _ _ step0.1)
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hEps2]⟩
  · exact hV2Other.symm ▸ hOtherBlend.1
  · exact (congrArg numerical32 hV2Other).trans hOtherBlend.2
  · exact hV2A0.symm ▸ hA0Blend.1
  · exact (congrArg (fun x => |numerical32 x| ≤ 16) hV2A0).mpr hA0Blend.2.1
  · exact (congrArg (fun x => (1 : ℚ) / 200000 ≤ hitSign hit * numerical32 x) hV2A0).mpr
      hA0Blend.2.2

theorem v2WireFactory_probe2_separated (seed : UInt64) (hit : Bool) :
    let m0 := v2WireFactory.init binaryProbeWireInterface seed
    let p0 := binaryProbePercept Binary32.zero
    let step0 := v2WireFactory.step binaryProbeWireInterface m0 p0
    let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := v2WireFactory.step binaryProbeWireInterface step0.2 p1
    let vals2 := v2ValProj step1.2 p0
    (vals2.get (otherFin2 step0.1)).Finite ∧
      numerical32 (vals2.get (otherFin2 step0.1)) = 0 ∧
      (vals2.get step0.1).Finite ∧
      |numerical32 (vals2.get step0.1)| ≤ 16 ∧
      (1 : ℚ) / 200000 ≤ (if hit then 1 else -1) * numerical32 (vals2.get step0.1) ∧
      numerical32 step1.2.control.epsilon.value ≤
        numerical32 defaultSarsaConfig.initialEpsilon.value :=
  v2WireFactory_probe2_separated_of seed hit
    _ (v2WireFactory_init_eq binaryProbeWireInterface seed)
    _ rfl rfl
    _ (v2WireFactory_step_eq binaryProbeWireInterface _ _)
    _ rfl rfl
    _ (v2WireFactory_step_eq binaryProbeWireInterface _ _)
    _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

def v2WireFactory_blendedSeam : BlendedMaskedControlSeam v2WireFactory where
  seedToRng := v2SeedToRng
  rngProj m := m.controlRng.val
  valProj := v2ValProj
  epsProj m := m.control.epsilon
  targetEps := defaultSarsaConfig.targetEpsilon
  init_rng seed := by
    rw [v2WireFactory_init_eq]
    exact State.initial_controlRng probeCfg seed
  step_legal m p := v2WireFactory_legal binaryProbeWireInterface m p
  step_select m p := by
    have hStep : v2WireFactory.step binaryProbeWireInterface m p =
        v2WireStep binaryProbeWireInterface m p :=
      v2WireFactory_step_eq binaryProbeWireInterface m p
    have hP := v2WireStep_uniform_projection binaryProbeWireInterface m p
    rw [hStep]
    exact ⟨hP.2.2.1, hP.2.2.2.2.1⟩
  probe2_separated := v2WireFactory_probe2_separated

def v2ProbeStepCosted (m : WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    AgentCosted (PolyAction binaryProbeInterface × WireState binaryProbeWireInterface) := do
  let res ← stepCosted probeCfg m p.obs p.reward p.available p.signals
  CostedWith.pure (res.1, res.2.1)

theorem v2ProbeStepCosted_matches (m : WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    (v2ProbeStepCosted m p).val = v2WireFactory.step binaryProbeWireInterface m p := by
  unfold v2ProbeStepCosted
  rw [CostedWith.bind_val, CostedWith.pure_val]
  have h1 : v2WireFactory.step binaryProbeWireInterface m p =
      v2WireStep binaryProbeWireInterface m p :=
    v2WireFactory_step_eq binaryProbeWireInterface m p
  have h2 := v2WireStep_eq_step binaryProbeWireInterface m p
  have h3 := step_eq_stepCosted_val (AgentConfig.forWire binaryProbeWireInterface) m
    p.obs p.reward p.available p.signals
  exact (congrArg (fun r => (r.1, r.2.1)) h3.symm).trans (h1.trans h2).symm

theorem v2ProbeStepCosted_within (κ : CostsOf AgentSite)
    (m : WireState binaryProbeWireInterface) (p : PolyPercept binaryProbeInterface) :
    (v2ProbeStepCosted m p).Within κ (v2StepWork probeCfg 0 0 κ) := by
  change (v2ProbeStepCosted m p).Within κ
    (v2StepWork probeCfg binaryProbeInterface.maxTokens binaryProbeInterface.maxScalars κ)
  unfold v2ProbeStepCosted
  exact (CostedWith.bind_within_all
    (v2StepCosted_within probeCfg m p.obs p.reward p.available p.signals κ)
    fun _ => CostedWith.pure_within _ κ).mono (by omega)

def v2WireProbeEnvelope : AcornVerif.Intent.Frame2.ResourceEnvelope where
  maxBytes := max xoshiroLocalBounds.maxBytes
    (stateFormat_boundedExact probeCfg).bounds.maxBytes
  maxEncodeWork := max xoshiroLocalBounds.maxEncodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxEncodeSteps
  maxDecodeWork := max xoshiroLocalBounds.maxDecodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxDecodeSteps
  maxMemoryBytes := max xoshiroLocalBounds.maxHeapBytes
    (stateFormat_boundedExact probeCfg).bounds.maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat

private theorem v2WireProbe_work_le_env :
    v2StepWork probeCfg 0 0 (fun _ => 1) ≤
      (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear probeCfg 0 0

theorem v2WireFactory_meets_frame2_det :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryDetView WireState v2WireProbeEnvelope 0 v2WireFactory) :=
  wireFactoryDetView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope 0
    v2Seed0_noExplore (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg 0 0)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

theorem v2WireFactory_meets_frame2_highProb :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryHighProbView WireState v2WireProbeEnvelope defaultProbeIntentSeedDist (1 / 4)
        v2WireFactory) :=
  wireFactoryHighProbView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope
    defaultProbeIntentSeedDist (by norm_num) (by norm_num)
    (by rw [← toFrame2SeedDist_failProb, toFrame2SeedDist_defaultProbeIntentSeedDist]
        exact defaultProbeSeedDist_v2_failProb_le)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg 0 0)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

theorem v2WireFactory_meets_frame2_expectedRegret :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryExpectedRegretView WireState v2WireProbeEnvelope defaultProbeIntentSeedDist
        (1 / 4) v2WireFactory) :=
  wireFactoryExpectedRegretView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope
    defaultProbeIntentSeedDist (by norm_num)
    (by rw [← toFrame2SeedDist_expect, toFrame2SeedDist_defaultProbeIntentSeedDist]
        exact defaultProbeSeedDist_v2_expect_le)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg 0 0)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

end AcornVerif.V2.AgentV2Frame2Bridge
