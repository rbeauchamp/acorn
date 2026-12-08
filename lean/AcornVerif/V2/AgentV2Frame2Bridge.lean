module

public import AcornAgentV2.Step
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2Frame2Float
public import AcornVerif.Intent.Frame2Implementation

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

private theorem q_nat_le (a b : Nat) (h : Nat.ble a b = true) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_neg_nat_le_zero (a : Nat) : -(a : ℚ) ≤ 0 :=
  neg_nonpos.mpr (Nat.cast_nonneg a)

private theorem q_hitSign_abs (hit : Bool) : |hitSign hit| = 1 := by
  cases hit <;> simp only [hitSign, ↓reduceIte, Bool.false_eq_true, abs_one, abs_neg]

private theorem q_hitSign_sq (hit : Bool) : hitSign hit * hitSign hit = 1 := by
  cases hit <;> simp only [hitSign, ↓reduceIte, Bool.false_eq_true, mul_one, neg_mul, one_mul,
    neg_neg]

private theorem q_zero_of_le_and_neg_le {x : ℚ} (h1 : 0 ≤ x) (h2 : 0 ≤ -x) : x = 0 :=
  le_antisymm (neg_nonneg.mp h2) h1

private theorem q_nat_add_le (a b c : Nat) (h : Nat.ble (a + b) c = true) :
    (a : ℚ) + (b : ℚ) ≤ (c : ℚ) := by
  rw [← Nat.cast_add]; exact q_nat_le (a + b) c h

private theorem q_half_mul_128_le_100 : ((1 : ℚ) / 2) * 128 ≤ 100 := by
  have h : ((1 : ℚ) / 2) * 128 = 64 := by
    rw [show (128 : ℚ) = 2 * 64 by
      change ((128 : Int) : ℚ) = (2 : Int) * (64 : Int); rw [← Int.cast_mul]; rfl,
      ← mul_assoc, one_div_mul_cancel (by decide : (2 : ℚ) ≠ 0), one_mul]
  rw [h]; exact q_nat_le 64 100 rfl

private theorem q_abs_le_of_sub_le {a b c d : ℚ} (h1 : |a - b| ≤ c) (h2 : |b| ≤ d) :
    |a| ≤ d + c := by
  have hTri := abs_sub_abs_le_abs_sub a b
  exact sub_le_iff_le_add'.mp (hTri.trans h1) |>.trans (add_le_add h2 le_rfl)

private theorem q_quarter_pos : (0 : ℚ) < 1 / 4 := div_pos zero_lt_one (by decide : (0 : ℚ) < 4)

private theorem q_quarter_lt_half : (1 / 4 : ℚ) < 1 / 2 :=
  one_div_lt_one_div_of_lt (by decide : (0 : ℚ) < 2) (by decide : (2 : ℚ) < 4)

private theorem q_zero_sq_le_quarter {d : Nat} : (d : ℚ) * (0 : ℚ) ^ 2 ≤ 1 / 4 := by
  rw [zero_pow (by decide), mul_zero]; exact le_of_lt q_quarter_pos

private theorem b64_sub_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) (hxB : |numerical64 x| ≤ 65536) :
    (x.sub y).Finite ∧ numerical64 (x.sub y) = numerical64 x := by
  have hSubF := (binary64_sub_finite_error x y hx hy (by rw [hy0, sub_zero]; exact hxB)).1
  have hSubR := binary64_sub_roundNearestEven x y hx hy hSubF
  rw [hy0, Rat.cast_zero, sub_zero, roundNearestEven_exact64 x hx] at hSubR
  exact ⟨hSubF, Rat.cast_inj (α := ℝ) |>.mp hSubR⟩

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
  have hK : x.key = Binary32.one.key := le_antisymm hLe hGe
  have hOK : Binary32.one.key = 0x3f800000 := by decide
  rw [Binary32.key_eq_negative, hOK] at hK
  have hNeg : x.negative = false := by
    cases hN : x.negative
    · rfl
    · rw [hN, ite_eq_left rfl] at hK
      have hLt0 : -(x.magnitude : Int) - 1 < 0 :=
        Int.lt_of_le_of_lt
          (Int.sub_le_sub_right (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) 1)
          (by decide)
      rw [hK] at hLt0
      exact absurd hLt0 (by decide)
  rw [hNeg, ite_eq_right Bool.false_ne_true] at hK
  have hMag : x.magnitude = 0x3f800000 := Int.ofNat.inj hK
  unfold Binary32.magnitude at hMag
  have hMod : x.bits.toNat % 2 ^ 31 = 0x3f800000 := by
    have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
    exact hMag
  have hLt := x.bits.toNat_lt
  have hDivLt : x.bits.toNat / 2 ^ 31 < 2 :=
    Nat.div_lt_of_lt_mul (show x.bits.toNat < 2 ^ 31 * 2 from hLt)
  have hRecon : 2 ^ 31 * (x.bits.toNat / 2 ^ 31) + 0x3f800000 = x.bits.toNat := by
    rw [← hMod]; exact Nat.div_add_mod x.bits.toNat (2 ^ 31)
  have hCases : x.bits.toNat = 0x3f800000 ∨ x.bits.toNat = 2 ^ 31 + 0x3f800000 := by
    match hD : x.bits.toNat / 2 ^ 31, hDivLt with
    | 0, _ => rw [hD, Nat.mul_zero, Nat.zero_add] at hRecon; exact Or.inl hRecon.symm
    | 1, _ => rw [hD, Nat.mul_one] at hRecon; exact Or.inr hRecon.symm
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
  p.stateValueTrace = LinearTrace.zero probeCfg.latentDim ∧
  (∀ a : Fin 2, numerical32 (p.actionValues.get a).bias.value = 0) ∧
  (∀ a : Fin 2, p.actionValueTraces.get a = LinearTrace.zero probeCfg.latentDim) ∧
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

private theorem smdpDynaBackupStep_preserves_signed_core
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2) (hit : Bool)
    (hInv : ZeroLatentPlannerSigned p a0 hit)
    (q : LatentQuery probeCfg.latentDim 2)
    (qNext : QuerySet probeCfg.latentDim 2 probeCfg.plannerConfig.queryCapacity)
    (hLatEq : q.latent = probeZeroLatent) (hActEq : q.action = a0)
    (hQNext : qNext.PopulatedSatisfies (fun e => e.latent = probeZeroLatent ∧ e.action = a0))
    (primTarget : ValueScalar) (hPrimTgt : 0 ≤ hitSign hit * numerical32 primTarget.value)
    (jointTarget : ValueScalar) (hJoint : 0 ≤ hitSign hit * numerical32 jointTarget.value) :
    let nextStateValue :=
      (p.stateValue.updateCosted probeCfg.plannerConfig.planStepSize q.latent jointTarget).val
    let nextActionHead :=
      ((p.actionValues.get q.action).updateCosted probeCfg.plannerConfig.planStepSize
        q.latent primTarget).val
    ZeroLatentPlannerSigned
      { p with
        stateValue := nextStateValue
        actionValues := p.actionValues.set q.action.val nextActionHead q.action.isLt
        queries := qNext
        totalBackups := p.totalBackups + 1 }
      a0 hit := by
  rcases hInv with ⟨hTrB, hTrRB, hOptS, hV, hQA0, hQOther, _⟩
  have hZ0 : ZeroLatentVec q.latent := hLatEq ▸ probeZeroLatent_zero
  have hQUpd : 0 ≤ hitSign hit * numerical32
      (((p.actionValues.get q.action).updateCosted
        probeCfg.plannerConfig.planStepSize q.latent primTarget).val.bias.value) := by
    have hBiasEq := LinearHead.update_bias_eq (p.actionValues.get q.action)
      probeCfg.plannerConfig.planStepSize q.latent primTarget
    change 0 ≤ hitSign hit * numerical32 ((p.actionValues.get q.action).update _ _ _).bias.value
    rw [hBiasEq]
    exact updateBias64_sign_pres hit (p.actionValues.get q.action).bias _ _
      ((p.actionValues.get q.action).eval q.latent).legal.1
      primTarget.legal.1 (linearHead_eval_zeroLatent _ _ hZ0)
      (valueScalar_abs_le _) (hActEq ▸ hQA0) hPrimTgt
  have hVUpd : 0 ≤ hitSign hit * numerical32
      ((p.stateValue.updateCosted probeCfg.plannerConfig.planStepSize
        q.latent jointTarget).val.bias.value) := by
    have hBiasEq := LinearHead.update_bias_eq p.stateValue
      probeCfg.plannerConfig.planStepSize q.latent jointTarget
    change 0 ≤ hitSign hit * numerical32 (p.stateValue.update _ _ _).bias.value
    rw [hBiasEq]
    exact updateBias64_sign_pres hit p.stateValue.bias _ _
      (p.stateValue.eval q.latent).legal.1 jointTarget.legal.1
      (linearHead_eval_zeroLatent _ _ hZ0) (valueScalar_abs_le _) hV hJoint
  refine ⟨hTrB, hTrRB, hOptS, hVUpd, ?_, ?_, hQNext⟩
  · have hSet : (p.actionValues.set q.action.val
        ((p.actionValues.get q.action).updateCosted
          probeCfg.plannerConfig.planStepSize q.latent primTarget).val q.action.isLt).get a0 =
        ((p.actionValues.get q.action).updateCosted
          probeCfg.plannerConfig.planStepSize q.latent primTarget).val := by
      rw [← hActEq]; exact vec_get_set_self _ _ _
    rw [hSet]; exact hQUpd
  · dsimp only
    have hNe : q.action.val ≠ (otherFin2 a0).val := by
      rw [hActEq]; intro hE; exact otherFin2_ne a0 (Fin.ext hE.symm)
    have hSet : (p.actionValues.set q.action.val
        ((p.actionValues.get q.action).updateCosted
          probeCfg.plannerConfig.planStepSize q.latent primTarget).val q.action.isLt).get
        (otherFin2 a0) = p.actionValues.get (otherFin2 a0) :=
      Vector.getElem_set_ne q.action.isLt (otherFin2 a0).isLt hNe
    rw [hSet]
    exact hQOther

private theorem smdpDynaBackupStep_preserves_signed
    (mask : ActionMask probeCfg.maxActions)
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2) (hit : Bool)
    (hInv : ZeroLatentPlannerSigned p a0 hit) :
    ZeroLatentPlannerSigned (smdpDynaBackupStep p (v2OptionPolicy probeCfg mask)) a0 hit := by
  unfold smdpDynaBackupStep smdpDynaBackupStepCosted
  rw [CostedWith.dite_val]
  by_cases hPop : 0 < p.queries.populatedCount
  · rw [dite_eq_left hPop]
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    have hPull := QuerySet.nextPopulatedQuery_satisfies p.queries hPop _ hInv.2.2.2.2.2.2
    let pulled := p.queries.nextPopulatedQuery hPop
    have hLatEq : pulled.2.1.latent = probeZeroLatent := hPull.1.1
    have hActEq : pulled.2.1.action = a0 := hPull.1.2
    have hZ0 : ZeroLatentVec pulled.2.1.latent := hLatEq ▸ probeZeroLatent_zero
    let primPred := ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val
    let primTarget := bellmanTarget probeCfg.plannerConfig.gamma primPred.reward
      (p.stateValue.evalCosted primPred.nextLatent).val
    let optOut := (smdpOptionBackupCosted p (v2OptionPolicy probeCfg mask) pulled.2.1.latent).val
    let jointTarget := if optOut.2.2 then maxValueScalar primTarget optOut.1 else primTarget
    have hPrim := transitionSlice_predict_signed (p.transitions.get pulled.2.1.action)
      pulled.2.1.latent hZ0 hit (hActEq ▸ hInv.1) (hActEq ▸ hInv.2.1)
    have hVNextN := linearHead_eval_zeroLatent p.stateValue primPred.nextLatent hPrim.1
    have hPrimTgt : 0 ≤ hitSign hit * numerical32 primTarget.value :=
      bellmanTarget_sign_pres _ _ _ hit hPrim.2 (by
        change 0 ≤ hitSign hit * numerical32 (p.stateValue.eval primPred.nextLatent).value
        rw [hVNextN]; exact hInv.2.2.2.1)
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
          (v2OptionPolicy probeCfg mask opt pulled.2.1.latent)).val =
          v2OptionPolicy probeCfg mask opt pulled.2.1.latent := CostedWith.op_val _ _
      have hExp := smdpOptionModel_expectedPredict_signed (p.smdpOptions.get opt) mask opt
        pulled.2.1.latent hZ0 hit (fun a => (hInv.2.2.1 opt a).1) (fun a => (hInv.2.2.1 opt a).2)
      exact (congrArg (fun pol => 0 ≤ hitSign hit * numerical32
          (smdpBellmanTargetCosted p.stateValue
            ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent pol).val).val.value)
          hPol).mpr (smdpBellmanTarget_sign_pres p.stateValue
        ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent
          (v2OptionPolicy probeCfg mask opt pulled.2.1.latent)).val
        hit hExp.2 hExp.1 hInv.2.2.2.1)
    have hJoint : 0 ≤ hitSign hit * numerical32 jointTarget.value := by
      dsimp only [jointTarget]
      cases optOut.2.2
      · exact hPrimTgt
      · exact maxValueScalar_sign_pres _ _ hit hPrimTgt hOptRes
    exact smdpDynaBackupStep_preserves_signed_core p a0 hit hInv pulled.2.1 pulled.2.2
      hLatEq hActEq hPull.2 primTarget hPrimTgt jointTarget hJoint
  · rw [dite_eq_right hPop]; simp only [CostedWith.op_val]; exact hInv

private theorem runSmdpBackups_preserves_signed (budget : Nat)
    (mask : ActionMask probeCfg.maxActions)
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2) (hit : Bool)
    (hInv : ZeroLatentPlannerSigned p a0 hit) :
    ZeroLatentPlannerSigned (runSmdpBackups budget p (v2OptionPolicy probeCfg mask)).1 a0 hit := by
  unfold runSmdpBackups runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hFold : ∀ (steps : List Nat) (s : SmdpPlannerState probeCfg.plannerConfig) (done : Nat),
      ZeroLatentPlannerSigned s a0 hit →
      ZeroLatentPlannerSigned (steps.foldl
        (fun (acc : SmdpPlannerState probeCfg.plannerConfig × Nat) (_ : Nat) =>
          (CostedWith.dite (0 < acc.1.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted acc.1 (v2OptionPolicy probeCfg mask)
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
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg mask)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val =
          (smdpDynaBackupStep s (v2OptionPolicy probeCfg mask), done + 1) := by
          rw [CostedWith.dite_val, dite_eq_left hP, CostedWith.bind_val, CostedWith.pure_val]; rfl
        rw [hStep]
        exact ih _ _ (smdpDynaBackupStep_preserves_signed mask s a0 hit h)
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg mask)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val = (s, done) := by
          rw [CostedWith.dite_val, dite_eq_right hP, CostedWith.pure_val]
        rw [hStep]
        exact ih _ _ h
  exact hFold (List.range budget) p 0 hInv

private theorem zeroLatentPlannerZero_to_signed (p : SmdpPlannerState probeCfg.plannerConfig)
    (a0 : Fin 2) (hit : Bool) (hZ : ZeroLatentPlannerZero p a0) :
    ZeroLatentPlannerSigned p a0 hit := by
  rcases hZ with ⟨hTr, hOpt, hV, _, hQ, _, hSat⟩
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
    (mask : ActionMask probeCfg.maxActions)
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2)
    (hZ : ZeroLatentPlannerZero p a0) :
    ZeroLatentPlannerZero (smdpDynaBackupStep p (v2OptionPolicy probeCfg mask)) a0 := by
  have hP := smdpDynaBackupStep_preserves_signed mask p a0 true
    (zeroLatentPlannerZero_to_signed p a0 true hZ)
  have hN := smdpDynaBackupStep_preserves_signed mask p a0 false
    (zeroLatentPlannerZero_to_signed p a0 false hZ)
  have hFields :
      (smdpDynaBackupStep p (v2OptionPolicy probeCfg mask)).transitions = p.transitions ∧
      (smdpDynaBackupStep p (v2OptionPolicy probeCfg mask)).smdpOptions = p.smdpOptions ∧
      (smdpDynaBackupStep p (v2OptionPolicy probeCfg mask)).stateValueTrace = p.stateValueTrace ∧
      (smdpDynaBackupStep p (v2OptionPolicy probeCfg mask)).actionValueTraces =
        p.actionValueTraces := by
    unfold smdpDynaBackupStep smdpDynaBackupStepCosted
    rw [CostedWith.dite_val]
    by_cases hPop : 0 < p.queries.populatedCount
    · rw [dite_eq_left hPop]
      simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val, and_self]
    · rw [dite_eq_right hPop]; simp only [CostedWith.op_val, and_self]
  have hVp := hP.2.2.2.1; have hVn := hN.2.2.2.1
  have hQp := hP.2.2.2.2.1; have hQn := hN.2.2.2.2.1
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hVp hVn hQp hQn
  refine ⟨fun a => hFields.1 ▸ hZ.1 a, fun opt => hFields.2.1 ▸ hZ.2.1 opt,
    q_zero_of_le_and_neg_le hVp hVn, hFields.2.2.1 ▸ hZ.2.2.2.1, fun a => ?_,
    fun a => hFields.2.2.2 ▸ hZ.2.2.2.2.2.1 a, hP.2.2.2.2.2.2⟩
  rcases fin2_eq_or_eq_other a0 a with rfl | rfl
  · exact q_zero_of_le_and_neg_le hQp hQn
  · exact hP.2.2.2.2.2.1

private theorem runSmdpBackups_preserves_zero (budget : Nat)
    (mask : ActionMask probeCfg.maxActions)
    (p : SmdpPlannerState probeCfg.plannerConfig) (a0 : Fin 2)
    (hZ : ZeroLatentPlannerZero p a0) :
    ZeroLatentPlannerZero (runSmdpBackups budget p (v2OptionPolicy probeCfg mask)).1 a0 := by
  unfold runSmdpBackups runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hFold : ∀ (steps : List Nat) (s : SmdpPlannerState probeCfg.plannerConfig) (done : Nat),
      ZeroLatentPlannerZero s a0 →
      ZeroLatentPlannerZero (steps.foldl
        (fun (acc : SmdpPlannerState probeCfg.plannerConfig × Nat) (_ : Nat) =>
          (CostedWith.dite (0 < acc.1.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted acc.1 (v2OptionPolicy probeCfg mask)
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
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg mask)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val =
          (smdpDynaBackupStep s (v2OptionPolicy probeCfg mask), done + 1) := by
          rw [CostedWith.dite_val, dite_eq_left hP, CostedWith.bind_val, CostedWith.pure_val]; rfl
        rw [hStep]
        exact ih _ _ (smdpDynaBackupStep_preserves_zero mask s a0 h)
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy probeCfg mask)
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
    rw [hEq]
    change (-1 : ℚ) * ((2 ^ 23 : Nat) : ℚ) * (2 : ℚ) ^ (-23 : Int) = -1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc, ← zpow_add₀ two_ne_zero]
    exact mul_one (-1)
  · have hEq : r.value = Binary32.one := by decide
    refine ⟨hEq, ?_⟩
    rw [hEq]; exact binary32_one_numerical

private theorem safeUpdateWeight64_zero_of_zeroErr (stepSize : UnitProb)
    (err64 : Binary64) (tr : ModelTrace) (hEF : err64.Finite)
    (hE0 : numerical64 err64 = 0) :
    numerical32 (safeUpdateWeight64 stepSize err64 zeroWeight tr).value = 0 := by
  unfold safeUpdateWeight64
  split
  · exact binary32_zero_numerical
  · rw [updateWeight64_eq]
    have hM1 := b64_mul_zero_r _ err64
      (Conversion.widen_finite _ stepSize.legal.1) hEF hE0
    have hM2 := b64_mul_zero_l _ (Conversion.widen tr.value)
      hM1.1 (Conversion.widen_finite _ tr.legal.1) hM1.2
    have hA := b64_add_zero_l (Conversion.widen zeroWeight.value) _
      (by decide) hM2.1 (by decide) (by rw [hM2.2, abs_zero]; exact Nat.cast_nonneg _)
    have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans hM2.2)
    rcases weightRange_bounds with ⟨hWL, hWU⟩
    exact project_zero_of_num weightRange (hWL.le.trans (q_neg_nat_le_zero 16))
      ((Nat.cast_nonneg 16).trans hWU.symm.le) _ hN.1 hN.2

private theorem b64_mul_right_nonneg_sign (hit : Bool) (x c : Binary64)
    (hx : x.Finite) (hc : c.Finite) (hc0 : 0 ≤ numerical64 c)
    (hB : |numerical64 x * numerical64 c| ≤ 1000) (hSx : 0 ≤ hitSign hit * numerical64 x) :
    (x.mul c).Finite ∧ 0 ≤ hitSign hit * numerical64 (x.mul c) := by
  have hF := (binary64_mul_finite_error x c hx hc (hB.trans (q_nat_le 1000 1000000 rfl))).1
  have hR := binary64_mul_roundNearestEven x c hx hc hF
  rw [← Rat.cast_mul] at hR
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSx ⊢
    have hM := roundNearestEven_mono Format.binary64
      ((Rat.cast_le (K := ℝ)).mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hSx) hc0))
    rw [← hR, Rat.cast_zero, roundNearestEven_zero] at hM
    exact neg_nonneg.mpr ((Rat.cast_nonpos (K := ℝ)).mp hM)
  · simp only [hitSign, ↓reduceIte, one_mul] at hSx ⊢
    have hM := roundNearestEven_mono Format.binary64
      ((Rat.cast_le (K := ℝ)).mpr (mul_nonneg hSx hc0))
    rw [← hR, Rat.cast_zero, roundNearestEven_zero] at hM
    exact (Rat.cast_nonneg (K := ℝ)).mp hM

private theorem safeUpdateWeight64_from_zero_nonneg_trace (hit : Bool) (err64 : Binary64)
    (b : ModelWeight) (tr : ModelTrace) (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 128)
    (hES : 0 ≤ hitSign hit * numerical64 err64) (hB0 : numerical32 b.value = 0)
    (hTr0 : 0 ≤ numerical32 tr.value) (hTr1 : numerical32 tr.value ≤ 1) :
    0 ≤ hitSign hit * numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 b tr).value := by
  unfold safeUpdateWeight64
  split
  · rw [hB0, mul_zero]
  · rw [updateWeight64_eq]
    have hSt := defaultPlannerStepSize_bounds
    have hWS := Conversion.widen_finite defaultPlannerStepSize.value
      defaultPlannerStepSize.legal.1
    have hWSN := numerical_widen_exact defaultPlannerStepSize.value
      defaultPlannerStepSize.legal.1
    have hMulB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
        numerical64 err64| ≤ 100 := by
      rw [hWSN, abs_mul, abs_of_pos hSt.1]
      exact (mul_le_mul hSt.2 hEB (abs_nonneg _)
        (div_nonneg zero_le_one zero_le_two)).trans q_half_mul_128_le_100
    have hM1 := b64_mul_nonneg_sign_pres hit _ err64 hWS hEF
      (by rw [hWSN]; exact le_of_lt hSt.1) (hMulB.trans (q_nat_le 100 1000 rfl)) hES
    have hM1Err := binary64_mul_finite_error _ err64 hWS hEF
      (hMulB.trans (q_nat_le 100 1000000 rfl))
    have hM1Abs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64)| ≤
        110 := by
      have hStep : (100 : ℚ) + 1 / 137438953472 ≤ 110 :=
        (add_le_add le_rfl (div_le_one_of_le₀ (q_nat_le 1 137438953472 rfl)
          (Nat.cast_nonneg _))).trans (q_nat_add_le 100 1 110 rfl)
      exact (q_abs_le_of_sub_le hM1Err.2 hMulB).trans hStep
    have hWTr := Conversion.widen_finite tr.value tr.legal.1
    have hWTrN := numerical_widen_exact tr.value tr.legal.1
    have hM2B : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64) *
        numerical64 (Conversion.widen tr.value)| ≤ 110 := by
      rw [hWTrN, abs_mul, abs_of_nonneg hTr0]
      simpa only [mul_one] using mul_le_mul hM1Abs hTr1 hTr0 (Nat.cast_nonneg 110)
    have hM2 := b64_mul_right_nonneg_sign hit _ _ hM1.1 hWTr (by rw [hWTrN]; exact hTr0)
      (hM2B.trans (q_nat_le 110 1000 rfl)) hM1.2
    have hM2Err := binary64_mul_finite_error _ _ hM1.1 hWTr
      (hM2B.trans (q_nat_le 110 1000000 rfl))
    have hM2Abs : |numerical64 (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul
        (Conversion.widen tr.value))| ≤ 120 := by
      have hStep : (110 : ℚ) + 1 / 137438953472 ≤ 120 :=
        (add_le_add le_rfl (div_le_one_of_le₀ (q_nat_le 1 137438953472 rfl)
          (Nat.cast_nonneg _))).trans (q_nat_add_le 110 1 120 rfl)
      exact (q_abs_le_of_sub_le hM2Err.2 hM2B).trans hStep
    have hWB := Conversion.widen_finite b.value b.legal.1
    have hWB0 : numerical64 (Conversion.widen b.value) = 0 := by
      rw [numerical_widen_exact _ b.legal.1, hB0]
    have hA := b64_add_zero_l _ _ hWB hM2.1 hWB0 (hM2Abs.trans (q_nat_le 120 1000000 rfl))
    have hNar := b64_sign_pres_narrow hit _ hA.1
      (by rw [hA.2]; exact hM2Abs.trans (q_nat_le 120 1000000 rfl)) (by rw [hA.2]; exact hM2.2)
    rcases weightRange_bounds with ⟨hWL, hWU⟩
    exact project_sign_pres weightRange (hWL.le.trans (q_neg_nat_le_zero 16))
      ((Nat.cast_nonneg 16).trans hWU.symm.le) hit _ hNar.1 hNar.2

private theorem unitProb_num_bounds (u : UnitProb) :
    0 ≤ numerical32 u.value ∧ numerical32 u.value ≤ 1 := by
  have hZ : Binary32.zero.Finite := by decide
  have hO : Binary32.one.Finite := binary32_one_finite
  have hLo := (numerical32_order .zero u.value hZ u.legal.1).mpr u.legal.2.1
  have hHi := (numerical32_order u.value .one u.legal.1 hO).mpr u.legal.2.2
  rw [binary32_zero_numerical] at hLo
  rw [binary32_one_numerical] at hHi
  exact ⟨hLo, hHi⟩

private theorem updateStateTraceEntry_zero_one_bounds (gamma : StrictDiscount)
    (tc rho : UnitProb) :
    let tr := updateStateTraceEntry gamma tc rho zeroTrace oneLatent
    0 ≤ numerical32 tr.value ∧ numerical32 tr.value ≤ 1 := by
  intro tr; dsimp only [tr]; unfold updateStateTraceEntry
  split
  · have hGB := strictDiscount_bounds gamma
    have hTCB := unitProb_num_bounds tc
    have hRhoB := unitProb_num_bounds rho
    have hWG := Conversion.widen_finite gamma.value gamma.legal.1
    have hWGN := numerical_widen_exact gamma.value gamma.legal.1
    have hWTC := Conversion.widen_finite tc.value tc.legal.1
    have hWTCN := numerical_widen_exact tc.value tc.legal.1
    have hDecB : |numerical64 (Conversion.widen gamma.value) *
        numerical64 (Conversion.widen tc.value)| ≤ 1 := by
      rw [hWGN, hWTCN, abs_mul, abs_of_nonneg hGB.1, abs_of_nonneg hTCB.1]
      simpa only [mul_one] using mul_le_mul hGB.2 hTCB.2 hTCB.1 zero_le_one
    have hDecF :=
      (binary64_mul_finite_error _ _ hWG hWTC (hDecB.trans (q_nat_le 1 1000000 rfl))).1
    have hZ0 := b64_mul_zero_r _ (Conversion.widen zeroTrace.value) hDecF (by decide) (by decide)
    have hWR := Conversion.widen_finite rho.value rho.legal.1
    have hWRN := numerical_widen_exact rho.value rho.legal.1
    have hW1 : Conversion.widen oneLatent.value = binary64One := by decide
    rw [hW1]
    have hCurF := (binary64_mul_finite_error _ binary64One hWR b64_one_fin
      (by rw [hWRN, b64_one_num, mul_one, abs_of_nonneg hRhoB.1]
          exact hRhoB.2.trans (q_nat_le 1 1000000 rfl))).1
    have hCurR := binary64_mul_roundNearestEven _ binary64One hWR b64_one_fin hCurF
    rw [b64_one_num, Rat.cast_one, mul_one, roundNearestEven_exact64 _ hWR] at hCurR
    have hCurN : numerical64 ((Conversion.widen rho.value).mul binary64One) =
        numerical32 rho.value :=
      (Rat.cast_inj (α := ℝ) |>.mp hCurR).trans hWRN
    have hAdd := b64_add_zero_l _ _ hZ0.1 hCurF hZ0.2
      (by rw [hCurN, abs_of_nonneg hRhoB.1]; exact hRhoB.2.trans (q_nat_le 1 1000000 rfl))
    have hNarF := narrow_finite_of_abs_le _ hAdd.1
      (by rw [hAdd.2, hCurN, abs_of_nonneg hRhoB.1]; exact hRhoB.2.trans (q_nat_le 1 1000000 rfl))
    have hNarR := narrow_roundNearestEven _ hAdd.1 hNarF
    rw [hAdd.2, hCurN, roundNearestEven_exact32 rho.value rho.legal.1] at hNarR
    have hNarN : numerical32 (Conversion.narrow _) = numerical32 rho.value :=
      Rat.cast_inj.mp hNarR
    rcases rewardRange_bounds with ⟨hTL, hTU⟩
    have hC : traceRange.Contains (Conversion.narrow _) :=
      ⟨hNarF,
        (numerical32_order _ _ traceRange.lowerFinite hNarF).mp
          (by rw [show traceRange.lower = rewardRange.lower from rfl, hTL, hNarN]
              exact (q_neg_nat_le_zero 64).trans hRhoB.1),
        (numerical32_order _ _ hNarF traceRange.upperFinite).mp
          (by rw [show traceRange.upper = rewardRange.upper from rfl, hTU, hNarN]
              exact hRhoB.2.trans (q_nat_le 1 64 rfl))⟩
    rw [project_eq_of_contains traceRange _ hC, hNarN]
    exact hRhoB
  · rw [show zeroTrace.value = Binary32.zero from rfl, binary32_zero_numerical]
    exact ⟨le_rfl, zero_le_one⟩

private theorem b64_widen_zeroTrace_fin : (Conversion.widen zeroTrace.value).Finite := by decide
private theorem b64_widen_zeroTrace_num : numerical64 (Conversion.widen zeroTrace.value) = 0 := by
  decide
private theorem b64_widen_oneLatent_eq : Conversion.widen oneLatent.value = binary64One := by decide
private theorem proj_traceRange_one_eq :
    Bounded32.project traceRange Binary32.one = ⟨Binary32.one, by decide⟩ := by decide

private theorem trace_add_one_of_zero64 (z : Binary64) (hZF : z.Finite) (hZ0 : numerical64 z = 0) :
    Bounded32.project traceRange (Conversion.narrow (z.add (Conversion.widen oneLatent.value))) =
      ⟨Binary32.one, by decide⟩ := by
  rw [b64_widen_oneLatent_eq]
  have hAdd := b64_add_zero_l z binary64One hZF b64_one_fin hZ0
    (by rw [b64_one_num, abs_one]; exact q_nat_le 1 1000000 rfl)
  have hNar := narrow_finite_of_abs_le _ hAdd.1
    (by rw [hAdd.2, b64_one_num, abs_one]; exact q_nat_le 1 1000000 rfl)
  have hNarR := narrow_roundNearestEven _ hAdd.1 hNar
  rw [hAdd.2, b64_one_num, Rat.cast_one, roundNearestEven_binary32_one] at hNarR
  have hNarEq : Conversion.narrow _ = Binary32.one :=
    b32_eq_one_of_num _ hNar (Rat.cast_inj (α := ℝ) |>.mp (hNarR.trans Rat.cast_one.symm))
  rw [hNarEq]; exact proj_traceRange_one_eq

private theorem trace_proj_mag_zero_of_zero64 (z : Binary64) (hZF : z.Finite)
    (hZ0 : numerical64 z = 0) :
    (Bounded32.project traceRange (Conversion.narrow z)).value.magnitudeEq 0 = true := by
  have hNar := narrow_zero_of_num64 z hZF hZ0
  have hTR : numerical32 traceRange.lower = -64 ∧ numerical32 traceRange.upper = 64 :=
    rewardRange_bounds
  have hP0 := project_zero_of_num traceRange (hTR.1.le.trans (q_neg_nat_le_zero 64))
    ((Nat.cast_nonneg 64).trans hTR.2.symm.le) _ hNar.1 hNar.2
  have hFin := (Bounded32.project traceRange (Conversion.narrow z)).legal.1
  rcases b32_eq_zero_or_negZero _ hFin hP0 with hEq | hEq <;> rw [hEq] <;> decide

private theorem updateActionTraceEntry_zero_one (gamma : StrictDiscount) (tc : UnitProb) :
    updateActionTraceEntry gamma tc zeroTrace oneLatent true = ⟨Binary32.one, by decide⟩ ∧
    (updateActionTraceEntry gamma tc zeroTrace oneLatent false).value.magnitudeEq 0 = true := by
  have hGB := strictDiscount_bounds gamma
  have hTCB := unitProb_num_bounds tc
  have hWG := Conversion.widen_finite gamma.value gamma.legal.1
  have hWGN := numerical_widen_exact gamma.value gamma.legal.1
  have hWTC := Conversion.widen_finite tc.value tc.legal.1
  have hWTCN := numerical_widen_exact tc.value tc.legal.1
  have hDecB : |numerical64 (Conversion.widen gamma.value) *
      numerical64 (Conversion.widen tc.value)| ≤ 1 := by
    rw [hWGN, hWTCN, abs_mul, abs_of_nonneg hGB.1, abs_of_nonneg hTCB.1]
    simpa only [mul_one] using mul_le_mul hGB.2 hTCB.2 hTCB.1 zero_le_one
  have hDecF := (binary64_mul_finite_error _ _ hWG hWTC (hDecB.trans (q_nat_le 1 1000000 rfl))).1
  have hZ0 := b64_mul_zero_r _ (Conversion.widen zeroTrace.value) hDecF
    b64_widen_zeroTrace_fin b64_widen_zeroTrace_num
  constructor
  · unfold updateActionTraceEntry; simp only [↓reduceIte]; split
    · exact trace_add_one_of_zero64 _ hZ0.1 hZ0.2
    · exact proj_traceRange_one_eq
  · unfold updateActionTraceEntry; simp only [Bool.false_eq_true, ↓reduceIte]; split
    · exact trace_proj_mag_zero_of_zero64 _ hZ0.1 hZ0.2
    · decide

private theorem smdp_eff_gamma_fin :
    ((Conversion.widen probeCfg.plannerConfig.gamma.value).mul
      (binary64One.sub (Conversion.widen defaultOptionTermProb.value))).Finite := by decide +kernel

private theorem smdp_gamma_term_fin :
    ((Conversion.widen probeCfg.plannerConfig.gamma.value).mul
      (Conversion.widen defaultOptionTermProb.value)).Finite := by decide +kernel

private theorem smdpOptionSlice_applyTd_biases {d : Nat} (gamma : StrictDiscount)
    (stepSize tc termProb : UnitProb) (prevLatent : LatentVec d) (actMatch : Bool)
    (gtJac : UnitProb) (outJacs : Vector UnitProb d) (dRew64 dGt64 : Binary64)
    (dLat64 : Vector Binary64 d) :
    let res := ((SmdpOptionSlice.initial d).applyTdCosted gamma stepSize tc termProb
      prevLatent actMatch gtJac outJacs dRew64 dGt64 dLat64).val
    res.rewardBias = safeUpdateWeight64 stepSize dRew64 zeroWeight
      (activateBiasTrace tc zeroTrace actMatch) ∧
    ∀ i : Fin d, res.outcomeBias.get i =
      safeUpdateWeight64 stepSize (dLat64.get i) zeroWeight
        (activateWeightedBiasTrace tc zeroTrace (outJacs.get i) actMatch) := by
  simp only [SmdpOptionSlice.applyTdCosted, activateSliceTracesCosted, updateSliceScalarHeadCosted,
    updateSliceOutcomeCosted, storeSliceTracesCosted, SmdpOptionSlice.initial,
    CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
  refine ⟨trivial, fun i => ?_⟩
  rw [vec_get_ofFn, vec_get_ofFn, vec_get_replicate, vec_get_replicate]

private theorem smdpOptionModel_update_initial_signed
    (mask : ActionMask probeCfg.maxActions)
    (opt : Fin probeCfg.optionCount) (a0 : Fin 2) (hit : Bool) (piProb muProb : UnitProb) :
    let m0 := SmdpOptionModel.initial probeCfg.latentDim 2 probeCfg.plannerConfig.gamma
    let rew := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
    let m1 := (m0.updateCosted probeCfg.plannerTraceMode probeCfg.plannerLambda
      probeCfg.plannerStepSize piProb muProb defaultOptionTermProb
      (v2OptionPolicy probeCfg mask opt probeZeroLatent) probeZeroLatent probeZeroLatent a0 rew).val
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
  let curPredWithJac := ((m0.slices.get a0).predictWithJacCosted m0.gamma probeZeroLatent).val
  let curPred := curPredWithJac.pred
  let expPred := (m0.expectedPredictCosted probeZeroLatent
    (v2OptionPolicy probeCfg mask opt probeZeroLatent)).val
  have hCurEq : curPred = ((m0.slices.get a0).predictCosted m0.gamma probeZeroLatent).val :=
    (m0.slices.get a0).predictWithJacCosted_pred_eq m0.gamma probeZeroLatent
  have hPrev : numerical32 curPred.reward.value = 0 ∧ ZeroLatentVec curPred.discountedLatent := by
    rw [hCurEq]
    exact smdpOptionSlice_predict_zero (m0.slices.get a0) m0.gamma probeZeroLatent
      probeZeroLatent_zero (hM0RB a0) (hM0OB a0)
  have hNext : numerical32 expPred.reward.value = 0 ∧ ZeroLatentVec expPred.discountedLatent :=
    smdpOptionModel_expectedPredict_zero m0 mask opt probeZeroLatent probeZeroLatent_zero
      hM0RB hM0OB
  have hRew := probeReward_val hit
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
    have hMul := b64_mul_zero_r _ _ smdp_eff_gamma_fin hNR hNR0
    have hWR := Conversion.widen_finite rew.value rew.legal.1
    have hWRN : numerical64 (Conversion.widen rew.value) = hitSign hit := by
      rw [numerical_widen_exact _ rew.legal.1, hRew.2]
    have hAdd := b64_add_zero_r _ _ hWR hMul.1 hMul.2
      (by rw [hWRN, q_hitSign_abs]; exact q_nat_le 1 65536 rfl)
    exact ⟨hAdd.1, hAdd.2.trans hWRN⟩
  have hDeltaRew : dRew64.Finite ∧ numerical64 dRew64 = hitSign hit := by
    have hSub := b64_sub_zero_r tgtRew64 (Conversion.widen curPred.reward.value) hTgtRew.1
      (Conversion.widen_finite _ curPred.reward.legal.1)
      ((numerical_widen_exact _ curPred.reward.legal.1).trans hPrev.1)
      (by rw [hTgtRew.2, q_hitSign_abs]; exact q_nat_le 1 65536 rfl)
    exact ⟨hSub.1, hSub.2.trans hTgtRew.2⟩
  have hDeltaLat : ∀ i : Fin probeCfg.latentDim,
      (dLat64.get i).Finite ∧ numerical64 (dLat64.get i) = 0 := fun i => by
    dsimp only [dLat64]; rw [vec_get_ofFn]
    have hT1 := b64_mul_zero_r _ _ smdp_gamma_term_fin
      (Conversion.widen_finite _ (probeZeroLatent.get i).legal.1)
      ((numerical_widen_exact _ (probeZeroLatent.get i).legal.1).trans (probeZeroLatent_zero i))
    have hT2 := b64_mul_zero_r _ _ smdp_eff_gamma_fin
      (Conversion.widen_finite _ (expPred.discountedLatent.get i).legal.1)
      ((numerical_widen_exact _ (expPred.discountedLatent.get i).legal.1).trans (hNext.2 i))
    have hTgt := b64_add_zero_l _ _ hT1.1 hT2.1 hT1.2
      (by rw [hT2.2, abs_zero]; exact Nat.cast_nonneg _)
    have hSub := b64_sub_zero_r _ (Conversion.widen (curPred.discountedLatent.get i).value)
      hTgt.1 (Conversion.widen_finite _ (curPred.discountedLatent.get i).legal.1)
      ((numerical_widen_exact _ (curPred.discountedLatent.get i).legal.1).trans (hPrev.2 i))
      (by rw [hTgt.2, hT2.2, abs_zero]; exact Nat.cast_nonneg _)
    exact ⟨hSub.1, hSub.2.trans (hTgt.2.trans hT2.2)⟩
  let tc := offPolicyTraceWeight probeCfg.plannerTraceMode probeCfg.plannerLambda piProb muProb
  let outJacs := (CostedWith.mapVector
    (fun j : OptionDiscount curPred.gammaTau.toStrictDiscount =>
      CostedWith.op SmdpSite.smdpTarget j.toUnitProb)
    curPredWithJac.outcomeJacs).val
  have hSliceEq : m1.slices.get a = ((m0.slices.get a).applyTdCosted m0.gamma
      probeCfg.plannerStepSize tc defaultOptionTermProb probeZeroLatent
      (a.val == a0.val) curPredWithJac.gammaTauJac.toUnitProb outJacs dRew64 dGt64 dLat64).val := by
    simp only [m1, SmdpOptionModel.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val, vec_get_mapFinIdx]
    rfl
  have hSlInit : m0.slices.get a = SmdpOptionSlice.initial probeCfg.latentDim :=
    vec_get_replicate _ a
  have hMulZero := b64_mul_zero_r (Conversion.widen tc.value) (Conversion.widen zeroTrace.value)
    (Conversion.widen_finite _ tc.legal.1) b64_widen_zeroTrace_fin b64_widen_zeroTrace_num
  have hActBias :
      ((a.val == a0.val) = true →
        activateBiasTrace tc zeroTrace (a.val == a0.val) = ⟨Binary32.one, by decide⟩) ∧
      ((a.val == a0.val) = false →
        (activateBiasTrace tc zeroTrace (a.val == a0.val)).value.magnitudeEq 0 = true) := by
    constructor
    · intro hT; rw [hT]; unfold activateBiasTrace activateTraceEntry
      simp only [↓reduceIte]; split
      · exact trace_add_one_of_zero64 _ hMulZero.1 hMulZero.2
      · exact proj_traceRange_one_eq
    · intro hF; rw [hF]; unfold activateBiasTrace activateTraceEntry
      simp only [Bool.false_eq_true, ↓reduceIte]; split
      · exact trace_proj_mag_zero_of_zero64 _ hMulZero.1 hMulZero.2
      · decide
  have hBiases := smdpOptionSlice_applyTd_biases m0.gamma probeCfg.plannerStepSize tc
    defaultOptionTermProb probeZeroLatent (a.val == a0.val)
    curPredWithJac.gammaTauJac.toUnitProb outJacs dRew64 dGt64 dLat64
  rw [hSliceEq, hSlInit]
  refine ⟨?_, fun i => ?_⟩
  · rw [hBiases.1]
    cases hEq : (a.val == a0.val)
    · unfold safeUpdateWeight64
      have hB := hActBias.2 hEq; rw [hEq] at hB
      rw [hB, ite_eq_left rfl]
      change 0 ≤ hitSign hit * numerical32 Binary32.zero
      rw [binary32_zero_numerical, mul_zero]
    · have hB := hActBias.1 hEq; rw [hEq] at hB
      rw [hB]
      exact safeUpdateWeight64_from_zero_nonneg_trace hit dRew64 zeroWeight
        ⟨Binary32.one, by decide⟩ hDeltaRew.1
        (by rw [hDeltaRew.2, q_hitSign_abs]; exact q_nat_le 1 128 rfl)
        (by rw [hDeltaRew.2, q_hitSign_sq]; exact zero_le_one)
        binary32_zero_numerical
        (by rw [binary32_one_numerical]; exact zero_le_one)
        (by rw [binary32_one_numerical])
  · rw [hBiases.2 i]
    exact safeUpdateWeight64_zero_of_zeroErr probeCfg.plannerStepSize (dLat64.get i) _
      (hDeltaLat i).1 (hDeltaLat i).2

private theorem updateRealStateValue_bias {d : Nat} (gamma : StrictDiscount)
    (stepSize traceCoeff rho : UnitProb) (head : LinearHead d) (trace : LinearTrace d)
    (prevLatent : LatentVec d) (target : ValueScalar) :
    (updateRealStateValueCosted gamma stepSize traceCoeff rho head trace prevLatent
      target).val.1.bias =
      safeUpdateWeight64 stepSize
        ((Conversion.widen target.value).sub
          (Conversion.widen (head.evalCosted prevLatent).val.value))
        head.bias
        (updateStateTraceEntry gamma traceCoeff rho trace.bias oneLatent) := by
  simp only [updateRealStateValueCosted, updateSliceScalarHeadCosted,
    CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.ofFn_val,
    CostedWith.op_val, CostedWith.pure_val]

private theorem updateRealActionValues_get_bias {d actionCount : Nat} (gamma : StrictDiscount)
    (stepSize traceCoeff : UnitProb) (heads : Vector (LinearHead d) actionCount)
    (traces : Vector (LinearTrace d) actionCount) (prevLatent : LatentVec d)
    (action : Fin actionCount) (target : ValueScalar) (a : Fin actionCount) :
    ((updateRealActionValuesCosted gamma stepSize traceCoeff heads traces prevLatent action
      target).val.1.get a).bias =
      safeUpdateWeight64 stepSize
        ((Conversion.widen target.value).sub
          (Conversion.widen ((heads.get action).evalCosted prevLatent).val.value))
        (heads.get a).bias
        (updateActionTraceEntry gamma traceCoeff (traces.get a).bias oneLatent
          (a.val == action.val)) := by
  unfold updateRealActionValuesCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.mapFinIdx_val,
    CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
  rw [vec_get_map, vec_get_mapFinIdx]
  simp only [updateRealActionSliceCosted, updateSliceScalarHeadCosted,
    CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]

private theorem smdpModelLearn_fields (p : SmdpPlannerState probeCfg.plannerConfig)
    (inp : SmdpTransitionInput probeCfg.plannerConfig.model) :
    let learned := (smdpModelLearnCosted p inp).val
    learned.transitions.get inp.action =
      ((p.transitions.get inp.action).updateCosted probeCfg.plannerStepSize
        inp.prevLatent inp.nextLatent inp.reward).val ∧
    (∀ opt : Fin probeCfg.optionCount, learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted probeCfg.plannerConfig.model.traceMode
        probeCfg.plannerConfig.model.lambda probeCfg.plannerConfig.model.stepSize
        (inp.optionTargetProbs.get opt) inp.behaviorProb
        (inp.optionTermProbs.get opt) (inp.optionNextPolicies.get opt)
        inp.prevLatent inp.nextLatent inp.action inp.reward).val) ∧
    learned.stateValue = p.stateValue ∧
    learned.stateValueTrace = p.stateValueTrace ∧
    learned.actionValues = p.actionValues ∧
    learned.actionValueTraces = p.actionValueTraces ∧
    learned.queries = p.queries := by
  simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
    CostedWith.op_val, CostedWith.attach_val, CostedWith.mapFinIdx_val]
  refine ⟨vec_get_set_self _ _ _, fun opt => vec_get_mapFinIdx _ _ opt,
    trivial, trivial, trivial, trivial, trivial⟩

private theorem smdpLearnAndPlan_step1_signed (mask : ActionMask probeCfg.maxActions)
    (p : SmdpPlannerState probeCfg.plannerConfig)
    (a0 : Fin 2) (hit : Bool) (hZ : ZeroLatentPlannerZero p a0)
    (behaviorProb targetProb : UnitProb)
    (optionTargetProbs : Vector UnitProb probeCfg.optionCount)
    (gvfTargetProbs : Vector UnitProb probeCfg.gvfCount)
    (extCum : Vector LatentScalar probeCfg.gvfCount)
    (trEv : TrackEvent probeCfg.optionCount) :
    let inp : SmdpTransitionInput probeCfg.plannerConfig.model :=
      { prevLatent := probeZeroLatent
        action := a0
        reward := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
        nextLatent := probeZeroLatent
        behaviorProb := behaviorProb
        targetProb := targetProb
        optionTargetProbs := optionTargetProbs
        optionTermProbs := v2OptionTermProbs probeCfg
        optionNextPolicies := v2OptionNextPolicies probeCfg mask probeZeroLatent
        gvfTargetProbs := gvfTargetProbs
        externalCumulants := extCum
        trackEvent := trEv }
    ZeroLatentPlannerSigned (smdpLearnAndPlan p (v2OptionPolicy probeCfg mask) inp).1 a0 hit := by
  intro inp
  unfold smdpLearnAndPlan smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  apply runSmdpBackups_preserves_signed probeCfg.plannerConfig.planBudget mask _ a0 hit
  have hLF := smdpModelLearn_fields p inp
  generalize hLearned : (smdpModelLearnCosted p inp).val = learned at hLF ⊢
  let vNextReal := (learned.stateValue.evalCosted inp.nextLatent).val
  let realTarget := bellmanTarget probeCfg.plannerConfig.gamma inp.reward vNextReal
  let realRho := realTransitionWeight probeCfg.plannerConfig.model.traceMode
    inp.targetProb inp.behaviorProb
  let realTraceCoeff := offPolicyTraceWeight probeCfg.plannerConfig.model.traceMode
    probeCfg.plannerConfig.model.lambda inp.targetProb inp.behaviorProb
  have hLearnedTr : learned.transitions.get a0 =
      ((TransitionSlice.initial probeCfg.latentDim).updateCosted probeCfg.plannerStepSize
        probeZeroLatent probeZeroLatent inp.reward).val := by
    have h1 := hLF.1; rw [hZ.1 a0] at h1; exact h1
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
    have hW0N : numerical64 (Conversion.widen (probeZeroLatent.get i).value) = 0 :=
      (numerical_widen_exact _ (probeZeroLatent.get i).legal.1).trans (probeZeroLatent_zero i)
    have hSub := b64_sub_zero_r (Conversion.widen (probeZeroLatent.get i).value)
      (Conversion.widen (pNext.get i).value)
      (Conversion.widen_finite _ (probeZeroLatent.get i).legal.1)
      (Conversion.widen_finite _ (pNext.get i).legal.1)
      ((numerical_widen_exact _ (pNext.get i).legal.1).trans (hTrPred.1 i))
      (by rw [hW0N, abs_zero]; exact Nat.cast_nonneg _)
    exact updateBias64_zero_of_zero _ _ _ hSub.1 (hSub.2.trans hW0N) (hTrInitB i)
  have hTrRB :
      0 ≤ hitSign hit * numerical32 (learned.transitions.get a0).rewardBias.value := by
    rw [hLearnedTr, hTrUpd.2]
    let pRew :=
      ((TransitionSlice.initial probeCfg.latentDim).predictCosted probeZeroLatent).val.reward
    have hWRN : numerical64 (Conversion.widen inp.reward.value) = hitSign hit :=
      (numerical_widen_exact _ inp.reward.legal.1).trans hRew.2
    have hSub := b64_sub_zero_r (Conversion.widen inp.reward.value) (Conversion.widen pRew.value)
      (Conversion.widen_finite inp.reward.value inp.reward.legal.1)
      (Conversion.widen_finite pRew.value pRew.legal.1)
      ((numerical_widen_exact _ pRew.legal.1).trans hTrPred.2)
      (by rw [hWRN, q_hitSign_abs]; exact q_nat_le 1 65536 rfl)
    have hSubN : numerical64 _ = hitSign hit := hSub.2.trans hWRN
    exact updateBias64_from_zero_sign hit _ _ hSub.1
      (by rw [hSubN, q_hitSign_abs]; exact q_nat_le 1 128 rfl)
      (by rw [hSubN, q_hitSign_sq]; exact zero_le_one) hTrInitRB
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
          (v2OptionPolicy probeCfg mask opt probeZeroLatent) probeZeroLatent probeZeroLatent a0
          inp.reward).val := by
      refine (hLF.2.1 opt).trans ?_
      have hG := hZ.2.1 opt
      have hTp : (v2OptionTermProbs probeCfg).get opt = defaultOptionTermProb :=
        vec_get_replicate _ opt
      have hNp : (v2OptionNextPolicies probeCfg mask probeZeroLatent).get opt =
          v2OptionPolicy probeCfg mask opt probeZeroLatent := vec_get_ofFn _ opt
      change ((p.smdpOptions.get opt).updateCosted _ _ _ _ _
        ((v2OptionTermProbs probeCfg).get opt)
        ((v2OptionNextPolicies probeCfg mask probeZeroLatent).get opt) _ _ _ _).val = _
      rw [hG, hTp, hNp]; rfl
    rw [hOptGet]
    exact smdpOptionModel_update_initial_signed mask opt a0 hit
      (optionTargetProbs.get opt) behaviorProb a
  have hLearnedSV := hLF.2.2.1
  have hLearnedSVTr := hLF.2.2.2.1
  have hLearnedAV := hLF.2.2.2.2.1
  have hLearnedAVTr := hLF.2.2.2.2.2.1
  have hLearnedQ := hLF.2.2.2.2.2.2
  have hVN0 : numerical32 vNextReal.value = 0 := by
    have hEv := linearHead_eval_zeroLatent (d := probeCfg.latentDim)
      learned.stateValue probeZeroLatent probeZeroLatent_zero
    exact hEv.trans (by rw [hLearnedSV]; exact hZ.2.2.1)
  have hRTgt : 0 ≤ hitSign hit * numerical32 realTarget.value :=
    bellmanTarget_sign_pres _ _ _ hit
      (by rw [hRew.2, q_hitSign_sq]; exact zero_le_one) (by rw [hVN0, mul_zero])
  have hRTgtAbs : |numerical32 realTarget.value| ≤ 64 := valueScalar_abs_le realTarget
  have hSubErr0 : ∀ (pred : ValueScalar), numerical32 pred.value = 0 →
      let err64 := (Conversion.widen realTarget.value).sub (Conversion.widen pred.value)
      err64.Finite ∧ |numerical64 err64| ≤ 128 ∧ 0 ≤ hitSign hit * numerical64 err64 := by
    intro pred hP0 err64
    have hWTN := numerical_widen_exact realTarget.value realTarget.legal.1
    have hSub := b64_sub_zero_r (Conversion.widen realTarget.value) (Conversion.widen pred.value)
      (Conversion.widen_finite realTarget.value realTarget.legal.1)
      (Conversion.widen_finite pred.value pred.legal.1)
      ((numerical_widen_exact pred.value pred.legal.1).trans hP0)
      (by rw [hWTN]; exact hRTgtAbs.trans (q_nat_le 64 65536 rfl))
    have hSubN : numerical64 err64 = numerical32 realTarget.value := hSub.2.trans hWTN
    exact ⟨hSub.1, by rw [hSubN]; exact hRTgtAbs.trans (q_nat_le 64 128 rfl),
      by rw [hSubN]; exact hRTgt⟩
  have hVUpd : 0 ≤ hitSign hit * numerical32
      (updateRealStateValueCosted probeCfg.plannerConfig.gamma probeCfg.plannerConfig.planStepSize
        realTraceCoeff realRho learned.stateValue learned.stateValueTrace inp.prevLatent
        realTarget).val.1.bias.value := by
    rw [updateRealStateValue_bias]
    have hTr0 : learned.stateValueTrace.bias = zeroTrace := by
      rw [hLearnedSVTr, hZ.2.2.2.1]; rfl
    rw [hTr0]
    have hErr := hSubErr0 (learned.stateValue.evalCosted inp.prevLatent).val
      ((linearHead_eval_zeroLatent (d := probeCfg.latentDim)
        learned.stateValue probeZeroLatent probeZeroLatent_zero).trans
        (by rw [hLearnedSV]; exact hZ.2.2.1))
    have hTrB := updateStateTraceEntry_zero_one_bounds probeCfg.plannerConfig.gamma
      realTraceCoeff realRho
    exact safeUpdateWeight64_from_zero_nonneg_trace hit _ learned.stateValue.bias _
      hErr.1 hErr.2.1 hErr.2.2 (by rw [hLearnedSV]; exact hZ.2.2.1) hTrB.1 hTrB.2
  have hQPred0 : numerical32 ((learned.actionValues.get a0).evalCosted inp.prevLatent).val.value =
      0 :=
    (linearHead_eval_zeroLatent (d := probeCfg.latentDim)
      (learned.actionValues.get a0) probeZeroLatent probeZeroLatent_zero).trans
      (by rw [hLearnedAV]; exact hZ.2.2.2.2.1 a0)
  have hQErr := hSubErr0 ((learned.actionValues.get a0).evalCosted inp.prevLatent).val hQPred0
  have hQTrAct := updateActionTraceEntry_zero_one probeCfg.plannerConfig.gamma realTraceCoeff
  have hQA0Upd : 0 ≤ hitSign hit * numerical32
      ((updateRealActionValuesCosted probeCfg.plannerConfig.gamma
        probeCfg.plannerConfig.planStepSize realTraceCoeff learned.actionValues
        learned.actionValueTraces inp.prevLatent inp.action realTarget).val.1.get
        a0).bias.value := by
    have hBias := updateRealActionValues_get_bias probeCfg.plannerConfig.gamma
      probeCfg.plannerConfig.planStepSize realTraceCoeff learned.actionValues
      learned.actionValueTraces inp.prevLatent inp.action realTarget a0
    rw [hBias]
    have hSelf : (a0.val == inp.action.val) = true := beq_self_eq_true a0.val
    have hTrZ : (learned.actionValueTraces.get a0).bias = zeroTrace := by
      rw [hLearnedAVTr, hZ.2.2.2.2.2.1 a0]; rfl
    rw [hSelf, hTrZ, hQTrAct.1]
    exact safeUpdateWeight64_from_zero_nonneg_trace hit _ (learned.actionValues.get a0).bias
      ⟨Binary32.one, by decide⟩ hQErr.1 hQErr.2.1 hQErr.2.2
      (by rw [hLearnedAV]; exact hZ.2.2.2.2.1 a0)
      (by rw [binary32_one_numerical]; exact zero_le_one) (by rw [binary32_one_numerical])
  have hQOtherUpd : numerical32
      ((updateRealActionValuesCosted probeCfg.plannerConfig.gamma
        probeCfg.plannerConfig.planStepSize realTraceCoeff learned.actionValues
        learned.actionValueTraces inp.prevLatent inp.action realTarget).val.1.get
        (otherFin2 a0)).bias.value = 0 := by
    have hBias := updateRealActionValues_get_bias probeCfg.plannerConfig.gamma
      probeCfg.plannerConfig.planStepSize realTraceCoeff learned.actionValues
      learned.actionValueTraces inp.prevLatent inp.action realTarget (otherFin2 a0)
    rw [hBias]
    have hNe : ((otherFin2 a0).val == inp.action.val) = false :=
      beq_false_of_ne (fun hE => otherFin2_ne a0 (Fin.ext hE))
    have hTrZ : (learned.actionValueTraces.get (otherFin2 a0)).bias = zeroTrace := by
      rw [hLearnedAVTr, hZ.2.2.2.2.2.1 (otherFin2 a0)]; rfl
    rw [hNe, hTrZ]
    unfold safeUpdateWeight64
    rw [hQTrAct.2, ite_eq_left rfl, hLearnedAV]
    exact hZ.2.2.2.2.1 (otherFin2 a0)
  refine ⟨hTrBias, hTrRB, hOptInv, hVUpd, hQA0Upd, hQOtherUpd, ?_⟩
  dsimp only [inp]
  rw [hLearnedQ]
  exact QuerySet.push_populatedSatisfies p.queries probeCfg.plannerConfig.queryCapacityPos
    ⟨probeZeroLatent, a0⟩ _ hZ.2.2.2.2.2.2 ⟨rfl, rfl⟩

private theorem widen_trunkZeroWeight :
    Conversion.widen Acorn.CompactTrunk.zeroWeight.value = binary64Zero := by decide
private theorem b64_zero_add_zero_or_neg (d : Binary64)
    (hd : d = binary64Zero ∨ d = binary64Zero.negate) :
    binary64Zero.add d = binary64Zero := by
  rcases hd with rfl | rfl <;> decide
private theorem narrow_b64_zero : Conversion.narrow binary64Zero = Binary32.zero := by decide
private theorem projSym_trunk_zero :
    Bounded32.projectSymmetric Acorn.CompactTrunk.weightDomain Binary32.zero =
      Acorn.CompactTrunk.zeroWeight := by decide
private theorem decay_mul_b64_zero :
    (Conversion.widen probeCfg.trunkCfg.traceDecay.value).mul binary64Zero = binary64Zero := by
  decide
private theorem widen_b32_zero_eq : Conversion.widen Binary32.zero = binary64Zero := by decide
private theorem widen_b32_negZero_eq :
    Conversion.widen Binary32.zero.negate = binary64Zero.negate := by decide
private theorem b64_zero_fin : binary64Zero.Finite := by decide
private theorem b64_zero_num : numerical64 binary64Zero = 0 := by decide
private theorem b64_negZero_fin : binary64Zero.negate.Finite := by decide
private theorem b64_negZero_num : numerical64 binary64Zero.negate = 0 := by decide

private theorem traceWord64_zero_of_zero_or_neg (g : Binary64)
    (hg : g = binary64Zero ∨ g = binary64Zero.negate) :
    Acorn.CompactTrunk.updateTraceWord (Conversion.widen probeCfg.trunkCfg.traceDecay.value)
      Acorn.CompactTrunk.zeroWeight g = Acorn.CompactTrunk.zeroWeight := by
  unfold Acorn.CompactTrunk.updateTraceWord
  dsimp only
  rw [widen_trunkZeroWeight, decay_mul_b64_zero, b64_zero_add_zero_or_neg g hg,
    narrow_b64_zero, projSym_trunk_zero]

private theorem traceWord_zero_of_zero_or_neg (g : Binary32)
    (hg : g = Binary32.zero ∨ g = Binary32.zero.negate) :
    Acorn.CompactTrunk.updateTraceWord (Conversion.widen probeCfg.trunkCfg.traceDecay.value)
      Acorn.CompactTrunk.zeroWeight (Conversion.widen g) = Acorn.CompactTrunk.zeroWeight :=
  traceWord64_zero_of_zero_or_neg (Conversion.widen g) (by
    rcases hg with rfl | rfl
    · exact Or.inl widen_b32_zero_eq
    · exact Or.inr widen_b32_negZero_eq)

private theorem b64_add_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.add y).Finite ∧ numerical64 (x.add y) = 0 := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hx0, hy0, add_zero, abs_zero]; exact Nat.cast_nonneg _)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, zero_add, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_inj (α := ℝ) |>.mp (hR.trans Rat.cast_zero.symm)⟩

private theorem tanhDeriv_finite (h : Binary32) (hF : h.Finite) (hB : |numerical32 h| ≤ 1) :
    (Acorn.CompactTrunk.Activation.tanh.derivativeOfOutput h).Finite := by
  unfold Acorn.CompactTrunk.Activation.derivativeOfOutput
  have hWF := Conversion.widen_finite h hF
  have hWN := numerical_widen_exact h hF
  have hMul1 : |numerical32 h * numerical32 h| ≤ 1 := by
    rw [abs_mul]; simpa only [mul_one] using mul_le_mul hB hB (abs_nonneg _) zero_le_one
  have hSq := binary64_mul_finite_error _ _ hWF hWF
    (by rw [hWN]; exact hMul1.trans (q_nat_le 1 1000000 rfl))
  have hEpsLe1 : (1 / 137438953472 : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (q_nat_le 1 137438953472 rfl) (Nat.cast_nonneg _)
  have hSqB : |numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 2 := by
    have h2 := hSq.2; rw [hWN] at h2
    exact (q_abs_le_of_sub_le h2 hMul1).trans
      ((add_le_add le_rfl hEpsLe1).trans (by rw [one_add_one_eq_two]))
  have hOneEq : Acorn.CompactTrunk.one64 = binary64One := rfl
  have hSubAbs : |(1 : ℚ) - numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 3 := by
    have hT := abs_sub (1 : ℚ) (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    rw [abs_one] at hT
    exact hT.trans ((add_le_add le_rfl hSqB).trans (q_nat_add_le 1 2 3 rfl))
  have hSub := binary64_sub_finite_error _ _ (hOneEq ▸ b64_one_fin) hSq.1
    (by rw [hOneEq, b64_one_num]; exact hSubAbs.trans (q_nat_le 3 1000000 rfl))
  have hSubB : |numerical64 (Acorn.CompactTrunk.one64.sub
      ((Conversion.widen h).mul (Conversion.widen h)))| ≤ 4 := by
    have hSub2 := hSub.2; rw [hOneEq, b64_one_num] at hSub2
    exact (q_abs_le_of_sub_le hSub2 hSubAbs).trans
      ((add_le_add le_rfl hEpsLe1).trans (q_nat_add_le 3 1 4 rfl))
  exact narrow_finite_of_abs_le _ hSub.1 (hSubB.trans (q_nat_le 4 1000000 rfl))

private theorem trunk_step1_zeroBias (state : State probeCfg) (prev : PrevStep probeCfg)
    (tdError : Binary32) (hZero : TrunkZeroBias state.trunk)
    (hW : ∀ k : Fin probeCfg.latentDim,
      let w := ((state.control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; exact Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w = Binary32.zero ∨ w = Binary32.zero.negate)
    (hZ : prev.latent = probeZeroLatent) :
    TrunkZeroBias (updateTrunkAndRtuCosted probeCfg state prev tdError).val.2 := by
  rw [updateTrunkAndRtu_trunk_eq]
  let dOut : Vector Binary32 probeCfg.trunkShape.outputDim :=
    (prevControlOutputGradCosted probeCfg state.control prev).val
  have hGrad : ∀ k : Fin probeCfg.trunkShape.outputDim,
      dOut[k.val]'k.isLt = Binary32.zero ∨ dOut[k.val]'k.isLt = Binary32.zero.negate := fun k =>
    prevControlOutputGrad_zero_or_negZero probeCfg state.control prev hW hZ ⟨k.val, k.isLt⟩
  have hXFin : ∀ j : Fin probeCfg.trunkShape.inputDim,
      ((finiteRtuFeatsToBinary32 prev.rtuFeats)[j.val]'j.isLt).Finite := fun j => by
    have hj : j.val < probeCfg.rtuFeatureDim := j.isLt
    exact (Vector.getElem_ofFn hj).symm ▸ (prev.rtuFeats.get ⟨j.val, hj⟩).finite
  have hHidFin := (compactTrunk_forwardWithCache_finite probeCfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) hXFin).2.1
  refine Acorn.CompactTrunk.step_preserves_zeroBias_of probeCfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) dOut
    tdError hZero
    (fun k => traceWord_zero_of_zero_or_neg _ (hGrad k))
    (fun i => ?_)
    (fun eIn eB eOut eOB => ?_)
  · have hFold : ∀ (items : List (Fin probeCfg.trunkShape.outputDim)) (acc : Binary64),
        acc.Finite → numerical64 acc = 0 →
        let out := items.foldl (fun a k => a.add
          ((Conversion.widen (dOut[k.val]'k.isLt)).mul
            (Conversion.widen ((state.trunk.wOut[k.val]'k.isLt)[i.val]'i.isLt).value))) acc
        out.Finite ∧ numerical64 out = 0 := by
      intro items; induction items with
      | nil => intro acc hF h0; exact ⟨hF, h0⟩
      | cons k rest ih =>
        intro acc hF h0
        rw [List.foldl_cons]
        have hg := hGrad k
        have hG : (Conversion.widen (dOut[k.val]'k.isLt)).Finite ∧
            numerical64 (Conversion.widen (dOut[k.val]'k.isLt)) = 0 := by
          rcases hg with h | h <;> rw [h]
          · rw [widen_b32_zero_eq]; exact ⟨b64_zero_fin, b64_zero_num⟩
          · rw [widen_b32_negZero_eq]; exact ⟨b64_negZero_fin, b64_negZero_num⟩
        have hM := b64_mul_zero_l _
          (Conversion.widen ((state.trunk.wOut[k.val]'k.isLt)[i.val]'i.isLt).value) hG.1
          (Conversion.widen_finite _ ((state.trunk.wOut[k.val]'k.isLt)[i.val]'i.isLt).legal.1) hG.2
        have hA := b64_add_zero_zero acc _ hF hM.1 h0 hM.2
        exact ih _ hA.1 hA.2
    have hSum := hFold (List.finRange probeCfg.trunkShape.outputDim)
      Acorn.CompactTrunk.zero64 b64_zero_fin b64_zero_num
    have hAct : probeCfg.trunkCfg.activation = .tanh := rfl
    have hDF : (Conversion.widen (probeCfg.trunkCfg.activation.derivativeOfOutput
        ((Acorn.CompactTrunk.forwardWithCache probeCfg.trunkCfg state.trunk
          (finiteRtuFeatsToBinary32 prev.rtuFeats)).hidden[i.val]'i.isLt))).Finite := by
      rw [hAct]
      exact Conversion.widen_finite _ (tanhDeriv_finite _ (hHidFin i).1 (hHidFin i).2)
    have hMul := b64_mul_zero_l _ _ hSum.1 hDF hSum.2
    exact traceWord64_zero_of_zero_or_neg _ (b64_eq_zero_or_negZero _ hMul.1 hMul.2)
  · have hTr := tracesL1_finite_and_nonneg eIn eB eOut eOB
    have hScF := obgdSignedScale64_finite (alpha := probeCfg.trunkCfg.stepSize)
      (kappa := probeCfg.trunkCfg.obgdKappa) (delta := tdError)
      (traceL1 := Acorn.CompactTrunk.tracesL1 eIn eB eOut eOB) hTr.1 hTr.2.1 hTr.2.2
    have hM := b64_mul_zero_r _ binary64Zero hScF b64_zero_fin b64_zero_num
    unfold Acorn.CompactTrunk.updateWeightWord
    dsimp only
    rw [widen_trunkZeroWeight, b64_zero_add_zero_or_neg _ (b64_eq_zero_or_negZero _ hM.1 hM.2),
      narrow_b64_zero, projSym_trunk_zero]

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
  let hookVals := (defaultActionBonusCosted probeCfg m.planner fwd.zLatent p.available).val
  (blendActionValuesCosted sarsaVals planVals hookVals).val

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
    (hook0 : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
    (hHook0 : (defaultActionBonusCosted probeCfg m0.planner fwd0.zLatent p0.available).val = hook0)
    (sarsa0 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hSarsa0 : (m0.control.predictAllCosted fwd0.controlFeats).val = sarsa0)
    (plan0 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hPlan0 : (plannerActionValuesCosted probeCfg m0.planner fwd0.zLatent).val = plan0)
    (blend0 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hBlend0 : (blendActionValuesCosted sarsa0 plan0 hook0).val = blend0)
    (sel0 : Acorn.RealSwiftTd.ActionSelection probeCfg.maxActions × Acorn.Rng.Xoshiro256)
    (hSel0 : Acorn.RealSwiftTd.selectMaskedAction blend0 p0.available
      m0.control.epsilon probeCfg.sarsaCfg.targetEpsilon m0.controlRng.val = sel0)
    (tgt0 : UnitProb)
    (hTgt0 : (sarsaTargetProbRawCosted sarsa0 p0.available
      probeCfg.sarsaCfg.targetEpsilon sel0.1.action).val = tgt0)
    (fwd1 : ForwardOutput probeCfg)
    (hFwd1Eq : (encodeAndForwardCosted probeCfg step0.2 p1.obs).val = fwd1)
    (hook1 : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
    (hHook1 :
      (defaultActionBonusCosted probeCfg step0.2.planner fwd1.zLatent p1.available).val = hook1)
    (sarsa1 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hSarsa1 : (step0.2.control.predictAllCosted fwd1.controlFeats).val = sarsa1)
    (plan1 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hPlan1 : (plannerActionValuesCosted probeCfg step0.2.planner fwd1.zLatent).val = plan1)
    (blend1 : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hBlend1 : (blendActionValuesCosted sarsa1 plan1 hook1).val = blend1)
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
    fwd0 hFwd0Eq hook0 hHook0 sarsa0 hSarsa0 plan0 hPlan0 blend0 hBlend0 sel0 hSel0 tgt0 hTgt0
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
      zero_le_one q_zero_sq_le_quarter
      (zeroBiasFeatures probeCfg) hPhi0B p0.available step0.1 _ _ _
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
    refine ⟨fun a => ?_, fun opt => ?_, ?_, ?_, fun a => ?_, fun a => ?_, ?_⟩
    · rw [hM0Pl]; exact vec_get_replicate _ a
    · rw [hM0Pl]; exact vec_get_replicate _ opt
    · rw [hM0Pl]; change numerical32 (LinearHead.initial _).bias.value = 0
      rw [LinearHead.initial_bias]; exact binary32_zero_numerical
    · rw [hM0Pl]; rfl
    · rw [hM0Pl]
      change numerical32 ((Vector.replicate 2 (LinearHead.initial _)).get a).bias.value = 0
      rw [vec_get_replicate, LinearHead.initial_bias]; exact binary32_zero_numerical
    · rw [hM0Pl]; exact vec_get_replicate _ a
    · rw [hM0Pl]
      exact QuerySet.push_populatedSatisfies _ probeCfg.plannerConfig.queryCapacityPos _ _
        (QuerySet.initial_populatedSatisfies probeCfg.plannerConfig.model.actionCountPos
          probeCfg.plannerConfig.queryCapacityPos _)
        ⟨rfl, rfl⟩
  have hStep0Prev : step0.2.prevStep =
      some ⟨fwd0.rtuFeatsFinite, probeZeroLatent, step0.1, sel0.1.behaviorProb, tgt0,
        v2OptionTargetProbs probeCfg p0.available step0.1⟩ := by
    have hP := (congrArg (fun x => x.2.prevStep) hs0Step).trans hProj0.2.2.2.2.2.1
    rw [hFwd0.1, ← hA0] at hP
    exact hP
  have hStep0Track :
      ∃ opt : Fin probeCfg.optionCount, step0.2.planner.track = .executing opt.val := by
    have hTrEq : step0.2.planner.track = _ := (congrArg (fun x => x.2.planner.track) hs0Step).trans
      (step_planner_track probeCfg m0 p0.obs p0.reward p0.available p0.signals)
    have hM0Tr : m0.planner.track = .idle := by
      rw [hm0, State.initial_planner probeCfg seed]; rfl
    have hEv := defaultTrackEvent_idle probeCfg m0.planner
      (encodeAndForwardCosted probeCfg m0 p0.obs).val.zLatent (by decide) hM0Tr
    obtain ⟨opt, hOptEv⟩ := hEv
    refine ⟨opt, ?_⟩
    rw [hTrEq, hM0Tr, hOptEv]
    rfl
  have hFwd1 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    probeCfg rfl step0.2 hStep0Rtu hStep0Trunk p1.obs hp1Obs
  rw [hFwd1Eq] at hFwd1
  have hProj1 := step_uniform_projection_of probeCfg step0.2 p1.obs p1.reward
    p1.available p1.signals fwd1 hFwd1Eq hook1 hHook1 sarsa1 hSarsa1 plan1 hPlan1
    blend1 hBlend1 sel1 hSel1 tgt1 hTgt1
  have hC1 : step1.2.control = (step0.2.control.step
      { features := fwd1.controlFeats, mask := p1.available, action := sel1.1.action,
        reward := p1.reward, gamma := probeCfg.sarsaCfg.td.gamma.value,
        targetProb := tgt1.value, behaviorProb := sel1.1.behaviorProb.value }).1 :=
    (congrArg (fun x => x.2.control) hs1Step).trans hProj1.2.2.2.1
  have hStep1Ctrl : Step1Inv probeCfg.latentDim 0 step0.1 hit step1.2.control := by
    rw [hC1, hFwd1.2.1, hp1Rew]
    exact realSwiftSarsa_step1_holds le_rfl zero_le_one step0.1 hit step0.2.control hStep0Ctrl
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
    exact smdpLearnAndPlan_step1_signed p1.available step0.2.planner step0.1 hit hStep0Plan
      _ _ _ _ _ trEv
  have hStep1Track : step1.2.planner.track = .idle := by
    obtain ⟨opt0, hTr0⟩ := hStep0Track
    have hTrEq : step1.2.planner.track = _ := (congrArg (fun x => x.2.planner.track) hs1Step).trans
      (step_planner_track probeCfg step0.2 p1.obs p1.reward p1.available p1.signals)
    have hEv := defaultTrackEvent_not_idle probeCfg step0.2.planner
      (encodeAndForwardCosted probeCfg step0.2 p1.obs).val.zLatent (by decide)
      (by rw [hTr0]; rfl)
    rw [hTrEq, hTr0, hEv]
    unfold advanceTrack
    split <;> rfl
  let p0i : PolyPercept binaryProbeInterface := p0
  have hFwd2 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    probeCfg rfl step1.2 hStep1Rtu hStep1Trunk p0i.obs hp0Obs
  dsimp only at hFwd2
  have hQS := realSwiftSarsa_step2_qBounds (d := probeCfg.latentDim) (B := 0) (by decide)
    le_rfl zero_le_one q_zero_sq_le_quarter
    step0.1 hit step1.2.control hStep1Ctrl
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
    hQS.2.2.2.2 hPlanA0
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
    have hBonusNone :
        (defaultActionBonusCosted probeCfg step1.2.planner probeZeroLatent p0i.available).val =
          none :=
      defaultActionBonus_idle probeCfg step1.2.planner probeZeroLatent p0i.available hStep1Track
    rw [hv2]; unfold v2ValProj; dsimp only
    rw [hFwd2.1, hFwd2.2.1]
    exact congrArg (fun h => (blendActionValuesCosted _ _ h).val) hBonusNone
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
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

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
    fun _ => CostedWith.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _))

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
    defaultProbeIntentSeedDist q_quarter_pos q_quarter_lt_half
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
    defaultProbeIntentSeedDist q_quarter_lt_half
    (by rw [← toFrame2SeedDist_expect, toFrame2SeedDist_defaultProbeIntentSeedDist]
        exact defaultProbeSeedDist_v2_expect_le)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg 0 0)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

end AcornVerif.V2.AgentV2Frame2Bridge
