module

public import AcornAgentV2.Step
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2Frame2Float
public import AcornVerif.V2.AgentV2CapacityMemory
public import AcornVerif.V2.AgentV2CapacityTenDoorSarsa
public import AcornVerif.V2.AgentV2CapacityTenDoorPlanner

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityTenDoorCore

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.CompactTrunk
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2CapacityMemory AcornVerif.V2.AgentV2CapacityTenDoorSarsa
open AcornVerif.V2.AgentV2CapacityTenDoorPlanner
open Float.Model (Format)

def v2SeedToRng10 (seed : UInt64) : Rng.Xoshiro256 :=
  Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt)

private theorem traceWord_zero10 (g : Binary32)
    (hg : g = Binary32.zero ∨ g = Binary32.zero.negate) :
    Acorn.CompactTrunk.updateTraceWord (Conversion.widen tenDoorCfg.trunkCfg.traceDecay.value)
      Acorn.CompactTrunk.zeroWeight (Conversion.widen g) = Acorn.CompactTrunk.zeroWeight := by
  rcases hg with rfl | rfl <;> decide

private theorem one64_fin10 : Acorn.CompactTrunk.one64.Finite := by decide +kernel
private theorem one64_val10 : numerical64 Acorn.CompactTrunk.one64 = 1 := by
  change (1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int) = 1
  rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  exact zpow_zero 2
private theorem zero64_fin10 : Acorn.CompactTrunk.zero64.Finite := by decide +kernel
private theorem zero64_val10 : numerical64 Acorn.CompactTrunk.zero64 = 0 := by decide +kernel
private theorem eps_le_one10 : (1 / 137438953472 : ℚ) ≤ 1 := by decide +kernel
private theorem updateTraceWord_zero_b64 (g : Binary64) (hg : g.Finite) (hg0 : numerical64 g = 0) :
    Acorn.CompactTrunk.updateTraceWord (Conversion.widen tenDoorCfg.trunkCfg.traceDecay.value)
      Acorn.CompactTrunk.zeroWeight g = Acorn.CompactTrunk.zeroWeight := by
  rcases b64_eq_zero_or_negZero g hg hg0 with rfl | rfl <;> decide +kernel

private theorem tanhDeriv_finite10 (h : Binary32) (hF : h.Finite) (hB : |numerical32 h| ≤ 1) :
    (Acorn.CompactTrunk.Activation.tanh.derivativeOfOutput h).Finite := by
  unfold Acorn.CompactTrunk.Activation.derivativeOfOutput
  have hWF := Conversion.widen_finite h hF
  have hWN := numerical_widen_exact h hF
  have hMul1 : |numerical32 h * numerical32 h| ≤ 1 := by
    rw [abs_mul]; simpa only [mul_one] using mul_le_mul hB hB (abs_nonneg _) zero_le_one
  have hSq := binary64_mul_finite_error _ _ hWF hWF
    (by rw [hWN]; exact hMul1.trans (q_nat_le10 1 1000000 rfl))
  have hSqB : |numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 2 := by
    have h2 := hSq.2; rw [hWN] at h2
    exact (q_abs_le_of_sub_le10 h2 hMul1).trans
      ((add_le_add le_rfl eps_le_one10).trans (by rw [one_add_one_eq_two]))
  have hSubAbs :
      |(1 : ℚ) - numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 3 := by
    have hT := abs_sub (1 : ℚ) (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    rw [abs_one] at hT
    exact hT.trans ((add_le_add le_rfl hSqB).trans (q_nat_add_le10 1 2 3 rfl))
  have hSub := binary64_sub_finite_error _ _ one64_fin10 hSq.1
    (by rw [one64_val10]; exact hSubAbs.trans (q_nat_le10 3 1000000 rfl))
  have hSubB : |numerical64 (Acorn.CompactTrunk.one64.sub
      ((Conversion.widen h).mul (Conversion.widen h)))| ≤ 4 := by
    have hSub2 := hSub.2; rw [one64_val10] at hSub2
    exact (q_abs_le_of_sub_le10 hSub2 hSubAbs).trans
      ((add_le_add le_rfl eps_le_one10).trans (q_nat_add_le10 3 1 4 rfl))
  exact narrow_finite_of_abs_le _ hSub.1 (hSubB.trans (q_nat_le10 4 1000000 rfl))

private theorem trunk10_step1_zeroBias (state : State tenDoorCfg) (prev : PrevStep tenDoorCfg)
    (tdError : Binary32) (hZero : TrunkZeroBias state.trunk)
    (hW : ∀ k : Fin tenDoorCfg.latentDim,
      let w := ((state.control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.value
      w = Binary32.zero ∨ w = Binary32.zero.negate)
    (hZ : prev.latent = probeZeroLatent) :
    TrunkZeroBias (updateTrunkAndRtuCosted tenDoorCfg state prev tdError).val.2 := by
  rw [updateTrunkAndRtu_trunk_eq]
  let dOut : Vector Binary32 tenDoorCfg.trunkShape.outputDim :=
    (prevControlOutputGradCosted tenDoorCfg state.control prev).val
  have hGrad : ∀ k : Fin tenDoorCfg.trunkShape.outputDim,
      dOut[k.val]'k.isLt = Binary32.zero ∨ dOut[k.val]'k.isLt = Binary32.zero.negate := fun k =>
    prevControlOutputGrad_zero_or_negZero tenDoorCfg state.control prev hW hZ ⟨k.val, k.isLt⟩
  have hXFin : ∀ j : Fin tenDoorCfg.trunkShape.inputDim,
      ((finiteRtuFeatsToBinary32 prev.rtuFeats)[j.val]'j.isLt).Finite := fun j => by
    have hj : j.val < tenDoorCfg.rtuFeatureDim := j.isLt
    exact (Vector.getElem_ofFn hj).symm ▸ (prev.rtuFeats.get ⟨j.val, hj⟩).finite
  have hHidFin := (compactTrunk_forwardWithCache_finite tenDoorCfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) hXFin).2.1
  refine Acorn.CompactTrunk.step_preserves_zeroBias_of tenDoorCfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) dOut tdError hZero
    (fun k => traceWord_zero10 _ (hGrad k)) (fun i => ?_) (fun eIn eB eOut eOB => ?_)
  · have hFold : ∀ (items : List (Fin tenDoorCfg.trunkShape.outputDim)) (acc : Binary64),
        acc.Finite → numerical64 acc = 0 →
        let out := items.foldl (fun a k => a.add
          ((Conversion.widen (dOut[k.val]'k.isLt)).mul
            (Conversion.widen ((state.trunk.wOut[k.val]'k.isLt)[i.val]'i.isLt).value))) acc
        out.Finite ∧ numerical64 out = 0 := by
      intro items; induction items with
      | nil => intro acc hF h0; exact ⟨hF, h0⟩
      | cons k rest ih =>
        intro acc hF h0; rw [List.foldl_cons]
        have hg := hGrad k
        let dk := dOut[k.val]'k.isLt
        let wki := (state.trunk.wOut[k.val]'k.isLt)[i.val]'i.isLt
        have hGF : (Conversion.widen dk).Finite := by
          rcases hg with h | h
          · exact (congrArg (fun x => (Conversion.widen x).Finite) h).mpr (by decide +kernel)
          · exact (congrArg (fun x => (Conversion.widen x).Finite) h).mpr (by decide +kernel)
        have hG0 : numerical64 (Conversion.widen dk) = 0 := by
          rcases hg with h | h <;>
            exact (congrArg (fun x => numerical64 (Conversion.widen x)) h).trans (by decide +kernel)
        have hM := b64_mul_zero_l _ (Conversion.widen wki.value) hGF
          (Conversion.widen_finite _ wki.legal.1) hG0
        have hA := b64_add_zero_zero10 acc _ hF hM.1 h0 hM.2
        exact ih _ hA.1 hA.2
    have hSum := hFold (List.finRange tenDoorCfg.trunkShape.outputDim)
      Acorn.CompactTrunk.zero64 zero64_fin10 zero64_val10
    have hAct : tenDoorCfg.trunkCfg.activation = .tanh := rfl
    have hDF : (Conversion.widen (tenDoorCfg.trunkCfg.activation.derivativeOfOutput
        ((Acorn.CompactTrunk.forwardWithCache tenDoorCfg.trunkCfg state.trunk
          (finiteRtuFeatsToBinary32 prev.rtuFeats)).hidden[i.val]'i.isLt))).Finite := by
      rw [hAct]
      exact Conversion.widen_finite _ (tanhDeriv_finite10 _ (hHidFin i).1 (hHidFin i).2)
    have hMul := b64_mul_zero_l _ _ hSum.1 hDF hSum.2
    exact updateTraceWord_zero_b64 _ hMul.1 hMul.2
  · have hTr := tracesL1_finite_and_nonneg eIn eB eOut eOB
    have hScF := obgdSignedScale64_finite (alpha := tenDoorCfg.trunkCfg.stepSize)
      (kappa := tenDoorCfg.trunkCfg.obgdKappa) (delta := tdError)
      (traceL1 := Acorn.CompactTrunk.tracesL1 eIn eB eOut eOB) hTr.1 hTr.2.1 hTr.2.2
    have hM := b64_mul_zero_r _ (Conversion.widen Acorn.CompactTrunk.zeroWeight.value) hScF
      (by decide +kernel) (by decide +kernel)
    unfold Acorn.CompactTrunk.updateWeightWord
    rcases b64_eq_zero_or_negZero _ hM.1 hM.2 with h0 | h0 <;> rw [h0] <;> decide +kernel

private theorem sarsa_step_epsilon_eq10 {cfg : RealSwiftSarsaConfig} {d : Nat} {maxA : Word.Count}
    (s : RealSwiftSarsaState cfg d maxA) (inp : ControlStepInput d maxA) :
    (s.step inp).1.epsilon = s.epsilon := by
  simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
    CostedWith.bind_val, CostedWith.op_val]

private theorem pad_rng_advance10 {maxActions : Word.Count} :
    ∀ (spare : List Nat) (chosen : Fin maxActions.word.toNat × Rng.Xoshiro256),
      (spare.foldl (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2)) chosen).2 =
        Rng.advance spare.length chosen.2
  | [], _ => rfl
  | _ :: rest, chosen => by
    simp only [List.foldl_cons, List.length_cons, Rng.advance]
    exact (pad_rng_advance10 rest _).trans (by rw [Rng.nextBelow_transition])

theorem selectMaskedAction_rng_advance10
    (values : Vector Binary32 tenDoorPolyInterface.maxActions.word.toNat)
    (mask : ActionMask tenDoorPolyInterface.maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).2 = Rng.advance 11 rng := by
  unfold selectMaskedAction selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.range_val,
    CostedWith.foldl_val]
  let pool : List (Fin tenDoorPolyInterface.maxActions.word.toNat) :=
    if rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true then legalActions mask
    else (maskedCandidatesCosted values (legalActions mask)).val
  have hLegalLe : (legalActions mask).length ≤ 10 := by
    rw [legalActions_def]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; decide)
  have hPoolLe : pool.length ≤ 10 := by
    dsimp only [pool]
    by_cases hE : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true
    · simp only [hE, ↓reduceIte]; exact hLegalLe
    · rw [Bool.eq_false_iff.mpr hE]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold maskedCandidatesCosted
      simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val]
      split <;> [exact hLegalLe; exact le_trans (List.length_filter_le _ _) hLegalLe]
  let chosen : Fin tenDoorPolyInterface.maxActions.word.toNat × Rng.Xoshiro256 :=
    reservoir pool 0 (firstOfLegal (legalActions mask)) rng.nextF64.2
  have hPad := pad_rng_advance10 (maxActions := tenDoorPolyInterface.maxActions)
    (List.range (10 - pool.length)) chosen
  change ((List.range (10 - pool.length)).foldl
    (fun drawn _ => (drawn.1, (drawn.2.nextBelow tenDoorPolyInterface.maxActions).2)) chosen).2 =
    Rng.advance 11 rng
  rw [hPad, List.length_range]; dsimp only [chosen]
  rw [reservoir_rng_advance, Rng.nextF64_transition, ← Rng.advance_add]
  have hStep : Rng.advance (pool.length + (10 - pool.length)) rng.next.2 =
      Rng.advance (1 + (pool.length + (10 - pool.length))) rng :=
    (Rng.advance_add 1 (pool.length + (10 - pool.length)) rng).symm
  rw [hStep]; congr 1; omega

def v2ValProj10 (m : WireState tenDoorWireInterface)
    (p : PolyPercept tenDoorPolyInterface) :
    Vector Binary32 tenDoorPolyInterface.maxActions.word.toNat :=
  let fwd := (encodeAndForwardCosted tenDoorCfg m p.obs).val
  let sarsaVals := (m.control.predictAllCosted fwd.controlFeats).val
  let planVals := (plannerActionValuesCosted tenDoorCfg m.planner fwd.zLatent).val
  let hookVals := (defaultActionBonusCosted tenDoorCfg m.planner fwd.zLatent p.available).val
  (blendActionValuesCosted sarsaVals planVals hookVals).val

private theorem v2WireFactory_tenDoor_separated_of (seed : UInt64) (hit : Bool)
    (m0 : WireState tenDoorWireInterface)
    (hm0 : m0 = State.initial tenDoorCfg seed)
    (p0 : PolyPercept tenDoorWireInterface.iface)
    (hp0 : p0 = AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero)
    (step0 : PolyAction tenDoorPolyInterface × WireState tenDoorWireInterface)
    (hs0 : step0 = v2WireStep tenDoorWireInterface m0 p0)
    (p1 : PolyPercept tenDoorWireInterface.iface)
    (hp1 : p1 =
      AgentV2CapacityMemory.tenDoorPolyPercept
        (if hit then Binary32.one else Binary32.one.negate))
    (step1 : PolyAction tenDoorPolyInterface × WireState tenDoorWireInterface)
    (hs1 : step1 = v2WireStep tenDoorWireInterface step0.2 p1)
    (vals2 : Vector Binary32 tenDoorPolyInterface.maxActions.word.toNat)
    (hv2 : vals2 = v2ValProj10 step1.2 p0)
    (fwd0 : ForwardOutput tenDoorCfg)
    (hFwd0Eq : (encodeAndForwardCosted tenDoorCfg m0 p0.obs).val = fwd0)
    (hook0 : Option (Vector Binary32 tenDoorCfg.maxActions.word.toNat))
    (hHook0 :
      (defaultActionBonusCosted tenDoorCfg m0.planner fwd0.zLatent p0.available).val = hook0)
    (sarsa0 : Vector Binary32 tenDoorCfg.maxActions.word.toNat)
    (hSarsa0 : (m0.control.predictAllCosted fwd0.controlFeats).val = sarsa0)
    (plan0 : Vector Binary32 tenDoorCfg.maxActions.word.toNat)
    (hPlan0 : (plannerActionValuesCosted tenDoorCfg m0.planner fwd0.zLatent).val = plan0)
    (blend0 : Vector Binary32 tenDoorCfg.maxActions.word.toNat)
    (hBlend0 : (blendActionValuesCosted sarsa0 plan0 hook0).val = blend0)
    (sel0 : Acorn.RealSwiftTd.ActionSelection tenDoorCfg.maxActions × Acorn.Rng.Xoshiro256)
    (hSel0 : Acorn.RealSwiftTd.selectMaskedAction blend0 p0.available
      m0.control.epsilon tenDoorCfg.sarsaCfg.targetEpsilon m0.controlRng.val = sel0)
    (tgt0 : UnitProb)
    (hTgt0 : (sarsaTargetProbRawCosted sarsa0 p0.available
      tenDoorCfg.sarsaCfg.targetEpsilon sel0.1.action).val = tgt0)
    (fwd1 : ForwardOutput tenDoorCfg)
    (hFwd1Eq : (encodeAndForwardCosted tenDoorCfg step0.2 p1.obs).val = fwd1)
    (hook1 : Option (Vector Binary32 tenDoorCfg.maxActions.word.toNat))
    (hHook1 :
      (defaultActionBonusCosted tenDoorCfg step0.2.planner fwd1.zLatent p1.available).val = hook1)
    (sarsa1 : Vector Binary32 tenDoorCfg.maxActions.word.toNat)
    (hSarsa1 : (step0.2.control.predictAllCosted fwd1.controlFeats).val = sarsa1)
    (plan1 : Vector Binary32 tenDoorCfg.maxActions.word.toNat)
    (hPlan1 : (plannerActionValuesCosted tenDoorCfg step0.2.planner fwd1.zLatent).val = plan1)
    (blend1 : Vector Binary32 tenDoorCfg.maxActions.word.toNat)
    (hBlend1 : (blendActionValuesCosted sarsa1 plan1 hook1).val = blend1)
    (sel1 : Acorn.RealSwiftTd.ActionSelection tenDoorCfg.maxActions × Acorn.Rng.Xoshiro256)
    (hSel1 : Acorn.RealSwiftTd.selectMaskedAction blend1 p1.available
      step0.2.control.epsilon tenDoorCfg.sarsaCfg.targetEpsilon step0.2.controlRng.val = sel1)
    (tgt1 : UnitProb)
    (hTgt1 : (sarsaTargetProbRawCosted sarsa1 p1.available
      tenDoorCfg.sarsaCfg.targetEpsilon sel1.1.action).val = tgt1) :
    (∀ b : Fin 10, b ≠ step0.1 → (vals2.get b).Finite ∧ numerical32 (vals2.get b) = 0) ∧
      (vals2.get step0.1).Finite ∧
      |numerical32 (vals2.get step0.1)| ≤ 16 ∧
      (1 : ℚ) / 200000 ≤ (if hit then 1 else -1) * numerical32 (vals2.get step0.1) ∧
      step1.2.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      step1.2.controlRng.val = Rng.advance 22 (v2SeedToRng10 seed) ∧
      (v2WireStep tenDoorWireInterface step1.2 p0).1 =
        (selectMaskedAction vals2 (ActionMask.all tenDoorPolyInterface.maxActions)
          defaultSarsaConfig.initialEpsilon tenDoorCfg.sarsaCfg.targetEpsilon
          (Rng.advance 22 (v2SeedToRng10 seed))).1.action := by
  have hp0Obs : p0.obs = emptyObs 0 0 := by rw [hp0]; rfl
  have hp0Rew : p0.reward = Binary32.zero := by rw [hp0]; rfl
  have hp0Av : p0.available = ActionMask.all tenDoorPolyInterface.maxActions := by rw [hp0]; rfl
  have hp1Obs : p1.obs = emptyObs 0 0 := by rw [hp1]; rfl
  have hp1Rew : p1.reward = if hit then Binary32.one else Binary32.one.negate := by rw [hp1]; rfl
  have hp1Av : p1.available = ActionMask.all tenDoorPolyInterface.maxActions := by rw [hp1]; rfl
  have hs0Step : step0 =
      let r := Acorn.V2.Agent.step tenDoorCfg m0 p0.obs p0.reward p0.available p0.signals
      (r.1, r.2.1) := hs0.trans (v2WireStep_eq_step tenDoorWireInterface m0 p0)
  have hs1Step : step1 =
      let r := Acorn.V2.Agent.step tenDoorCfg step0.2 p1.obs p1.reward p1.available p1.signals
      (r.1, r.2.1) := hs1.trans (v2WireStep_eq_step tenDoorWireInterface step0.2 p1)
  have hInitZ : TrunkZeroBias m0.trunk := hm0 ▸ State.initial_trunkZeroBias tenDoorCfg seed
  have hInitR : RtuZeroHidden m0.rtuState := hm0 ▸ State.initial_rtuZeroHidden tenDoorCfg seed
  have hFwd0 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    tenDoorCfg rfl m0 hInitR hInitZ p0.obs hp0Obs
  rw [hFwd0Eq] at hFwd0
  have hProj0 := step_uniform_projection_of tenDoorCfg m0 p0.obs p0.reward p0.available p0.signals
    fwd0 hFwd0Eq hook0 hHook0 sarsa0 hSarsa0 plan0 hPlan0 blend0 hBlend0 sel0 hSel0 tgt0 hTgt0
  have hA0 : step0.1 = sel0.1.action := (congrArg Prod.fst hs0Step).trans hProj0.2.2.1
  have hC0 : step0.2.control = (m0.control.step
      { features := fwd0.controlFeats, mask := p0.available, action := sel0.1.action,
        reward := p0.reward, gamma := tenDoorCfg.sarsaCfg.td.gamma.value,
        targetProb := tgt0.value, behaviorProb := sel0.1.behaviorProb.value }).1 :=
    (congrArg (fun x => x.2.control) hs0Step).trans hProj0.2.2.2.1
  have hM0Ctrl : m0.control =
      RealSwiftSarsaState.initial defaultSarsaConfig tenDoorCfg.controlDim tenDoorCfg.maxActions :=
    hm0 ▸ State.initial_control tenDoorCfg seed
  have hSim0 := realSwiftSarsa_tenDoor_step0_sim step0.1 tenDoorCfg.sarsaCfg.td.gamma.value
    tgt0.value sel0.1.behaviorProb.value
  have hC0Eq : step0.2.control = ((RealSwiftSarsaState.initial defaultSarsaConfig
      (tenDoorCfg.latentDim + 1) tenDoorPolyInterface.maxActions).step
      ⟨zeroBiasFeatures tenDoorCfg, ActionMask.all tenDoorPolyInterface.maxActions,
        step0.1, Binary32.zero, tenDoorCfg.sarsaCfg.td.gamma.value,
        tgt0.value, sel0.1.behaviorProb.value⟩).1 := by
    rw [hC0, hM0Ctrl, hFwd0.2.1, hp0Av, ← hA0, hp0Rew]; rfl
  have hPhiB : BiasBoundedFeatures tenDoorCfg.latentDim 0 (zeroBiasFeatures tenDoorCfg) :=
    ⟨fun j => by
      have h0 : (zeroBiasFeatures tenDoorCfg).get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
          Binary32.zero := zeroBiasFeatures_latent_zero tenDoorCfg j
      refine ⟨h0.symm ▸ binary32_zero_finite, ?_⟩
      change |numerical32
        ((zeroBiasFeatures tenDoorCfg).get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)| ≤ 0
      rw [h0, binary32_zero_numerical, abs_zero],
     zeroBiasFeatures_bias_one tenDoorCfg⟩
  have hInv0_2 := realSwiftSarsa_step0_holds (d := tenDoorCfg.latentDim) (B := 0) (by decide)
    le_rfl zero_le_one
    (by rw [zero_pow (by decide), mul_zero]; exact (q_div_pos10 1 4 rfl rfl).le)
    (zeroBiasFeatures tenDoorCfg) hPhiB (ActionMask.all binaryProbeInterface.maxActions)
    ⟨0, by decide⟩ tenDoorCfg.sarsaCfg.td.gamma.value tgt0.value sel0.1.behaviorProb.value
  have hStep0W : ∀ k : Fin tenDoorCfg.latentDim,
      let w := ((step0.2.control.heads.get step0.1).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; exact Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w = Binary32.zero ∨ w = Binary32.zero.negate := fun k => by
    have hk : k.val < tenDoorCfg.controlDim := by
      unfold AgentConfig.controlDim; exact Nat.lt_succ_of_lt k.isLt
    let idx : Fin (tenDoorCfg.latentDim + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hHeadEq : step0.2.control.heads.get step0.1 =
        ((RealSwiftSarsaState.initial defaultSarsaConfig
          (tenDoorCfg.latentDim + 1) binaryProbeInterface.maxActions).step
          ⟨zeroBiasFeatures tenDoorCfg, ActionMask.all binaryProbeInterface.maxActions,
            ⟨0, by decide⟩, Binary32.zero, tenDoorCfg.sarsaCfg.td.gamma.value,
            tgt0.value, sel0.1.behaviorProb.value⟩).1.heads.get ⟨0, by decide⟩ :=
      (congrArg (fun c => c.heads.get step0.1) hC0Eq).trans hSim0.2.2.1
    have hNum :
        numerical32 ((step0.2.control.heads.get step0.1).slots.get idx).weight.value = 0 := by
      rw [hHeadEq]; exact hInv0_2.2.2.2.1 idx
    exact b32_eq_zero_or_negZero _
      ((step0.2.control.heads.get step0.1).slots.get ⟨k.val, hk⟩).weight.legal.1 hNum
  have hM0Prev : m0.prevStep = none := hm0 ▸ State.initial_prevStep tenDoorCfg seed
  have hStep0Trunk : TrunkZeroBias step0.2.trunk := by
    have hT : step0.2.trunk = m0.trunk :=
      (congrArg (fun x => x.2.trunk) hs0Step).trans (hProj0.2.2.2.2.2.2.2 hM0Prev)
    exact hT.symm ▸ hInitZ
  have hStep0Rtu : RtuZeroHidden step0.2.rtuState := by
    have hR : step0.2.rtuState = fwd0.nextRtuState :=
      (congrArg (fun x => x.2.rtuState) hs0Step).trans
        ((step_rtuState_eq tenDoorCfg m0 p0.obs p0.reward p0.available p0.signals).trans
          (congrArg ForwardOutput.nextRtuState hFwd0Eq))
    exact hR.symm ▸ hFwd0.2.2
  have hStep0Plan : ZeroLatentPlannerZero10 step0.2.planner step0.1 := by
    obtain ⟨tr, hTr, hPl⟩ := step_planner_none tenDoorCfg m0 hM0Prev
      p0.obs p0.reward p0.available p0.signals
    have hPlEq : step0.2.planner = _ := (congrArg (fun x => x.2.planner) hs0Step).trans hPl
    have hActEq : step0.1 =
        (Acorn.V2.Agent.step tenDoorCfg m0 p0.obs p0.reward p0.available p0.signals).1 :=
      congrArg Prod.fst hs0Step
    rw [hPlEq, hFwd0Eq, hFwd0.1, ← hActEq]
    apply runSmdpBackups10_preserves_zero
    have hM0Pl : m0.planner = SmdpPlannerState.initial tenDoorCfg.plannerConfig :=
      hm0 ▸ State.initial_planner tenDoorCfg seed
    rw [hM0Pl]
    refine ⟨fun a => vec_get_replicate10 _ a, fun opt => vec_get_replicate10 _ opt, ?_, rfl,
      fun a => ?_, fun a => vec_get_replicate10 _ a,
      QuerySet.push_populatedSatisfies _ tenDoorCfg.plannerConfig.queryCapacityPos _ _
        (QuerySet.initial_populatedSatisfies tenDoorCfg.plannerConfig.model.actionCountPos
          tenDoorCfg.plannerConfig.queryCapacityPos _)
        ⟨rfl, rfl⟩⟩
    · change numerical32 (LinearHead.initial _).bias.value = 0
      rw [LinearHead.initial_bias]; exact binary32_zero_numerical
    · change numerical32 ((Vector.replicate 10 (LinearHead.initial _)).get a).bias.value = 0
      rw [vec_get_replicate10, LinearHead.initial_bias]; exact binary32_zero_numerical
  have hStep0Prev : step0.2.prevStep =
      some ⟨fwd0.rtuFeatsFinite, probeZeroLatent, step0.1, sel0.1.behaviorProb, tgt0,
        v2OptionTargetProbs tenDoorCfg p0.available step0.1⟩ := by
    have hP := (congrArg (fun x => x.2.prevStep) hs0Step).trans hProj0.2.2.2.2.2.1
    rw [hFwd0.1, ← hA0] at hP; exact hP
  have hStep0Track :
      ∃ opt : Fin tenDoorCfg.optionCount, step0.2.planner.track = .executing opt.val := by
    have hTrEq : step0.2.planner.track = _ :=
      (congrArg (fun x => x.2.planner.track) hs0Step).trans
        (step_planner_track tenDoorCfg m0 p0.obs p0.reward p0.available p0.signals)
    have hM0Tr : m0.planner.track = .idle := by
      rw [hm0, State.initial_planner tenDoorCfg seed]; rfl
    have hEv := defaultTrackEvent_idle tenDoorCfg m0.planner
      (encodeAndForwardCosted tenDoorCfg m0 p0.obs).val.zLatent (by decide) hM0Tr
    obtain ⟨opt, hOptEv⟩ := hEv
    refine ⟨opt, ?_⟩; rw [hTrEq, hM0Tr, hOptEv]; rfl
  have hRng0 : step0.2.controlRng.val = Rng.advance 11 (v2SeedToRng10 seed) := by
    have hR : step0.2.controlRng.val = sel0.2 :=
      (congrArg (fun x => x.2.controlRng.val) hs0Step).trans hProj0.2.2.2.2.1
    have hAdv : sel0.2 = Rng.advance 11 m0.controlRng.val :=
      (congrArg Prod.snd hSel0).symm.trans
        (selectMaskedAction_rng_advance10 blend0 p0.available
          m0.control.epsilon tenDoorCfg.sarsaCfg.targetEpsilon m0.controlRng.val)
    rw [hR, hAdv, hm0, State.initial_controlRng]; rfl
  have hFwd1 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    tenDoorCfg rfl step0.2 hStep0Rtu hStep0Trunk p1.obs hp1Obs
  rw [hFwd1Eq] at hFwd1
  have hProj1 := step_uniform_projection_of tenDoorCfg step0.2 p1.obs p1.reward
    p1.available p1.signals fwd1 hFwd1Eq hook1 hHook1 sarsa1 hSarsa1 plan1 hPlan1
    blend1 hBlend1 sel1 hSel1 tgt1 hTgt1
  have hC1 : step1.2.control = (step0.2.control.step
      { features := fwd1.controlFeats, mask := p1.available, action := sel1.1.action,
        reward := p1.reward, gamma := tenDoorCfg.sarsaCfg.td.gamma.value,
        targetProb := tgt1.value, behaviorProb := sel1.1.behaviorProb.value }).1 :=
    (congrArg (fun x => x.2.control) hs1Step).trans hProj1.2.2.2.1
  have hRng1 : step1.2.controlRng.val = Rng.advance 22 (v2SeedToRng10 seed) := by
    have hR : step1.2.controlRng.val = sel1.2 :=
      (congrArg (fun x => x.2.controlRng.val) hs1Step).trans hProj1.2.2.2.2.1
    have hAdv : sel1.2 = Rng.advance 11 step0.2.controlRng.val :=
      (congrArg Prod.snd hSel1).symm.trans
        (selectMaskedAction_rng_advance10 blend1 p1.available
          step0.2.control.epsilon tenDoorCfg.sarsaCfg.targetEpsilon step0.2.controlRng.val)
    rw [hR, hAdv, hRng0, ← Rng.advance_add]
  have hStep1Trans := step_some_transitions tenDoorCfg step0.2 _ hStep0Prev p1.obs p1.reward
    p1.available p1.signals
  dsimp only at hStep1Trans
  have hStep1Trunk : TrunkZeroBias step1.2.trunk := by
    have hTrEq : step1.2.trunk = _ := (congrArg (fun x => x.2.trunk) hs1Step).trans hStep1Trans.1
    rw [hTrEq]; exact trunk10_step1_zeroBias step0.2 _ _ hStep0Trunk hStep0W rfl
  have hStep1Rtu : RtuZeroHidden step1.2.rtuState := by
    have hR : step1.2.rtuState = fwd1.nextRtuState :=
      (congrArg (fun x => x.2.rtuState) hs1Step).trans
        ((step_rtuState_eq tenDoorCfg step0.2 p1.obs p1.reward p1.available p1.signals).trans
          (congrArg ForwardOutput.nextRtuState hFwd1Eq))
    exact hR.symm ▸ hFwd1.2.2
  have hStep1Plan : ZeroLatentPlannerSigned10 step1.2.planner step0.1 hit := by
    obtain ⟨trEv, hPlEq⟩ := hStep1Trans.2
    have hP1 : step1.2.planner = _ := (congrArg (fun x => x.2.planner) hs1Step).trans hPlEq
    rw [hP1, hFwd1Eq, hFwd1.1, hp1Rew]
    exact smdpLearnAndPlan10_step1_signed p1.available step0.2.planner step0.1 hit hStep0Plan
      _ _ _ _ _ trEv
  have hStep1Track : step1.2.planner.track = .idle := by
    obtain ⟨opt0, hTr0⟩ := hStep0Track
    have hTrEq : step1.2.planner.track = _ :=
      (congrArg (fun x => x.2.planner.track) hs1Step).trans
        (step_planner_track tenDoorCfg step0.2 p1.obs p1.reward p1.available p1.signals)
    have hEv := defaultTrackEvent_not_idle tenDoorCfg step0.2.planner
      (encodeAndForwardCosted tenDoorCfg step0.2 p1.obs).val.zLatent (by decide)
      (by rw [hTr0]; rfl)
    rw [hTrEq, hTr0, hEv]; unfold advanceTrack; split <;> rfl
  let p0i : PolyPercept tenDoorPolyInterface := p0
  have hFwd2 := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    tenDoorCfg rfl step1.2 hStep1Rtu hStep1Trunk p0i.obs hp0Obs
  dsimp only at hFwd2
  have hQS := realSwiftSarsa_tenDoor_step2_qBounds step0.1 sel1.1.action hit
    tenDoorCfg.sarsaCfg.td.gamma.value tgt0.value sel0.1.behaviorProb.value
    tenDoorCfg.sarsaCfg.td.gamma.value tgt1.value sel1.1.behaviorProb.value
  have hC1Eq : step1.2.control =
      (((RealSwiftSarsaState.initial defaultSarsaConfig
          (tenDoorCfg.latentDim + 1) tenDoorPolyInterface.maxActions).step
        ⟨zeroBiasFeatures tenDoorCfg, ActionMask.all tenDoorPolyInterface.maxActions,
          step0.1, Binary32.zero, tenDoorCfg.sarsaCfg.td.gamma.value,
          tgt0.value, sel0.1.behaviorProb.value⟩).1.step
        ⟨zeroBiasFeatures tenDoorCfg, ActionMask.all tenDoorPolyInterface.maxActions,
          sel1.1.action, if hit then Binary32.one else Binary32.one.negate,
          tenDoorCfg.sarsaCfg.td.gamma.value, tgt1.value, sel1.1.behaviorProb.value⟩).1 := by
    rw [hC1, hC0Eq, hFwd1.2.1, hp1Av, hp1Rew]; rfl
  have hPredCtrlEq :
      (step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val =
        (((((RealSwiftSarsaState.initial defaultSarsaConfig
            (tenDoorCfg.latentDim + 1) tenDoorPolyInterface.maxActions).step
          ⟨zeroBiasFeatures tenDoorCfg, ActionMask.all tenDoorPolyInterface.maxActions,
            step0.1, Binary32.zero, tenDoorCfg.sarsaCfg.td.gamma.value,
            tgt0.value, sel0.1.behaviorProb.value⟩).1.step
          ⟨zeroBiasFeatures tenDoorCfg, ActionMask.all tenDoorPolyInterface.maxActions,
            sel1.1.action, if hit then Binary32.one else Binary32.one.negate,
            tenDoorCfg.sarsaCfg.td.gamma.value, tgt1.value,
            sel1.1.behaviorProb.value⟩).1).predictAllCosted
          (zeroBiasFeatures tenDoorCfg)).val :=
    congrArg (fun c => (c.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val) hC1Eq
  have hEps2 : step1.2.control.epsilon = defaultSarsaConfig.initialEpsilon := by
    rw [hC1, sarsa_step_epsilon_eq10, hC0, sarsa_step_epsilon_eq10, hM0Ctrl]; rfl
  have hV2Eq : vals2 =
      (blendActionValuesCosted
        (step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val
        (plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val
        none).val := by
    have hBonusNone :
        (defaultActionBonusCosted tenDoorCfg step1.2.planner probeZeroLatent p0i.available).val =
          none :=
      defaultActionBonus_idle tenDoorCfg step1.2.planner probeZeroLatent p0i.available hStep1Track
    rw [hv2]; unfold v2ValProj10; dsimp only
    rw [hFwd2.1, hFwd2.2.1]
    exact congrArg (fun h => (blendActionValuesCosted _ _ h).val) hBonusNone
  have hPA0Eq := plannerActionValues_get tenDoorCfg step1.2.planner probeZeroLatent step0.1
  have hPlanA0 : 0 ≤ hitSign hit * numerical32
      ((plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val.get step0.1) := by
    have hEq := (congrArg numerical32 hPA0Eq).trans
      (linearHead_eval_zeroLatent (d := tenDoorCfg.latentDim)
        (step1.2.planner.actionValues.get step0.1) probeZeroLatent probeZeroLatent_zero)
    exact (congrArg (fun x => 0 ≤ hitSign hit * x) hEq).mpr hStep1Plan.2.2.2.2.1
  have hPlanA0F :
      ((plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val.get
        step0.1).Finite :=
    hPA0Eq.symm ▸ ((step1.2.planner.actionValues.get step0.1).eval _).legal.1
  have hPlanA0Abs : |numerical32
      ((plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val.get
        step0.1)| ≤ 16 := by
    have hEq := (congrArg numerical32 hPA0Eq).trans
      (linearHead_eval_zeroLatent (d := tenDoorCfg.latentDim)
        (step1.2.planner.actionValues.get step0.1) probeZeroLatent probeZeroLatent_zero)
    exact (congrArg (fun x => |x| ≤ 16) hEq).mpr (modelWeight_abs_le _)
  have hQSA0F : ((step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get
      step0.1).Finite := (congrArg (fun v => v.get step0.1) hPredCtrlEq).symm ▸ hQS.2.1
  have hQSA0Abs : |numerical32 ((step1.2.control.predictAllCosted
      (zeroBiasFeatures tenDoorCfg)).val.get step0.1)| ≤ 1 := by
    rw [congrArg (fun v => v.get step0.1) hPredCtrlEq]; exact hQS.2.2.1
  have hQSA0Gap : (1 : ℚ) / 65536 ≤ hitSign hit * numerical32
      ((step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get step0.1) := by
    rw [congrArg (fun v => v.get step0.1) hPredCtrlEq]; exact hQS.2.2.2
  have hA0Blend := blended64_halfSum_sign_gap _ _ hit hQSA0F hPlanA0F hQSA0Abs hPlanA0Abs
    hQSA0Gap hPlanA0
  have hV2A0 : vals2.get step0.1 =
      Conversion.narrow (half64.mul
        ((Conversion.widen
            ((step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get step0.1)).add
          (Conversion.widen
            ((plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val.get
              step0.1)))) :=
    (congrArg (fun v => v.get step0.1) hV2Eq).trans (blendActionValues_none_get _ _ step0.1)
  have hStep2Act : (v2WireStep tenDoorWireInterface step1.2 p0).1 =
      (selectMaskedAction vals2 (ActionMask.all tenDoorPolyInterface.maxActions)
        defaultSarsaConfig.initialEpsilon tenDoorCfg.sarsaCfg.targetEpsilon
        (Rng.advance 22 (v2SeedToRng10 seed))).1.action := by
    have hS2 := congrArg Prod.fst (v2WireStep_eq_step tenDoorWireInterface step1.2 p0)
    have hProj2 := step_uniform_projection_of tenDoorCfg step1.2 p0.obs p0.reward p0.available
      p0.signals _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [hS2, hProj2.2.2.1]
    change (selectMaskedAction (v2ValProj10 step1.2 p0) p0.available
      step1.2.control.epsilon tenDoorCfg.sarsaCfg.targetEpsilon step1.2.controlRng.val).1.action = _
    rw [← hv2, hp0Av, hEps2, hRng1]
  refine ⟨fun b hb => ?_, ?_, ?_, ?_, hEps2, hRng1, hStep2Act⟩
  · have hPBEq := plannerActionValues_get tenDoorCfg step1.2.planner probeZeroLatent b
    have hPlanB : numerical32
        ((plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val.get b) = 0 :=
      (congrArg numerical32 hPBEq).trans
        ((linearHead_eval_zeroLatent (d := tenDoorCfg.latentDim)
          (step1.2.planner.actionValues.get b) probeZeroLatent
          probeZeroLatent_zero).trans (hStep1Plan.2.2.2.2.2.1 b hb))
    have hPlanBF :
        ((plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val.get b).Finite :=
      hPBEq.symm ▸ ((step1.2.planner.actionValues.get b).eval _).legal.1
    have hQSB :
        ((step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get b).Finite ∧
        numerical32 ((step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get b) =
          0 := by
      rw [congrArg (fun v => v.get b) hPredCtrlEq]; exact hQS.1 b hb
    have hBlendB := blended64_halfSum_zero _ _ hQSB.1 hPlanBF hQSB.2 hPlanB
    have hV2B : vals2.get b =
        Conversion.narrow (half64.mul
          ((Conversion.widen
              ((step1.2.control.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get b)).add
            (Conversion.widen
              ((plannerActionValuesCosted tenDoorCfg step1.2.planner probeZeroLatent).val.get
                b)))) :=
      (congrArg (fun v => v.get b) hV2Eq).trans (blendActionValues_none_get _ _ b)
    exact ⟨hV2B.symm ▸ hBlendB.1, (congrArg numerical32 hV2B).trans hBlendB.2⟩
  · exact hV2A0.symm ▸ hA0Blend.1
  · exact (congrArg (fun x => |numerical32 x| ≤ 16) hV2A0).mpr hA0Blend.2.1
  · exact (congrArg (fun x => (1 : ℚ) / 200000 ≤ hitSign hit * numerical32 x) hV2A0).mpr
      hA0Blend.2.2

theorem v2WireFactory_tenDoor_separated (seed : UInt64) (hit : Bool) :
    let m0 := v2WireFactory.init tenDoorWireInterface seed
    let p0 := AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero
    let step0 := v2WireFactory.step tenDoorWireInterface m0 p0
    let p1 := AgentV2CapacityMemory.tenDoorPolyPercept
      (if hit then Binary32.one else Binary32.one.negate)
    let step1 := v2WireFactory.step tenDoorWireInterface step0.2 p1
    let vals2 := v2ValProj10 step1.2 p0
    (∀ b : Fin 10, b ≠ step0.1 → (vals2.get b).Finite ∧ numerical32 (vals2.get b) = 0) ∧
      (vals2.get step0.1).Finite ∧
      |numerical32 (vals2.get step0.1)| ≤ 16 ∧
      (1 : ℚ) / 200000 ≤ (if hit then 1 else -1) * numerical32 (vals2.get step0.1) ∧
      step1.2.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      step1.2.controlRng.val = Rng.advance 22 (v2SeedToRng10 seed) ∧
      (v2WireFactory.step tenDoorWireInterface step1.2 p0).1 =
        (selectMaskedAction vals2 (ActionMask.all tenDoorPolyInterface.maxActions)
          defaultSarsaConfig.initialEpsilon tenDoorCfg.sarsaCfg.targetEpsilon
          (Rng.advance 22 (v2SeedToRng10 seed))).1.action := by
  have h := v2WireFactory_tenDoor_separated_of seed hit
    _ (v2WireFactory_init_eq tenDoorWireInterface seed)
    _ rfl
    _ (v2WireFactory_step_eq tenDoorWireInterface _ _)
    _ rfl
    _ (v2WireFactory_step_eq tenDoorWireInterface _ _)
    _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  exact (congrArg Prod.fst (v2WireFactory_step_eq tenDoorWireInterface _ _)).trans h.2.2.2.2.2.2

end AcornVerif.V2.AgentV2CapacityTenDoorCore
