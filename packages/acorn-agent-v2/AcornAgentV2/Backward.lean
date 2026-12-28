module

public import AcornAgentV2.State

public section

namespace Acorn.V2.Agent

@[expose] def rtuSeamGradEntry (negTd64 : Binary64) (w : Acorn.V2.LatentActionModel.ModelWeight) :
    Binary32 :=
  Acorn.R2A2Cap.admit32 (Conversion.narrow (negTd64.mul (Conversion.widen w.value)))

def rtuSeamGradCosted (cfg : AgentConfig)
    (stateValue : Acorn.V2.AmortizedPlanner.LinearHead cfg.latentDim)
    (prev : PrevStep cfg) (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (reward : Binary32) :
    AgentCosted (Vector Binary32 cfg.rtuUnits × Vector Binary32 cfg.rtuUnits) := do
  let vPrev ← (stateValue.evalCosted prev.latent).mapSite
    (AgentSite.smdp ∘ Acorn.V2.SmdpOptionPlanner.SmdpSite.planner)
  let vNext ← (stateValue.evalCosted zLatent).mapSite
    (AgentSite.smdp ∘ Acorn.V2.SmdpOptionPlanner.SmdpSite.planner)
  let rewProj := Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward
  let target := Acorn.V2.AmortizedPlanner.bellmanTarget cfg.plannerGamma rewProj vNext
  let negTd64 := (Conversion.widen vPrev.value).sub (Conversion.widen target.value)
  let dy1 ← CostedWith.ofFn fun u : Fin cfg.rtuUnits =>
    let idx : Fin cfg.latentDim := ⟨u.val, by unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim; omega⟩
    CostedWith.op .bridgeStep (rtuSeamGradEntry negTd64 (stateValue.weights.get idx))
  let dy2 ← CostedWith.ofFn fun u : Fin cfg.rtuUnits =>
    let idx : Fin cfg.latentDim :=
      ⟨cfg.rtuUnits + u.val, by unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim; omega⟩
    CostedWith.op .bridgeStep (rtuSeamGradEntry negTd64 (stateValue.weights.get idx))
  CostedWith.op .bridgeStep (dy1, dy2)

def applyRtuParamUpdateCosted {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (grad : Acorn.DiagonalRtu.ParamGrad units inputDim)
    (stepSize : Binary32) :
    AgentCosted (Acorn.DiagonalRtu.Params units inputDim) := do
  let nuLog ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .bridgeStep
      (Acorn.DiagonalRtu.safeBoundedSubStep32 (params.nuLog.get i) (grad.dNuLog.get i) stepSize)
  let thetaLog ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .bridgeStep
      (Acorn.DiagonalRtu.safeBoundedSubStep32 (params.thetaLog.get i) (grad.dThetaLog.get i) stepSize)
  let wx1 ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.ofFn fun j : Fin inputDim =>
      CostedWith.op .bridgeStep
        (Acorn.DiagonalRtu.safeSubStepFinite32 ((params.wx1.get i).get j)
          ((grad.dWx1.get i).get j) stepSize)
  let wx2 ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.ofFn fun j : Fin inputDim =>
      CostedWith.op .bridgeStep
        (Acorn.DiagonalRtu.safeSubStepFinite32 ((params.wx2.get i).get j)
          ((grad.dWx2.get i).get j) stepSize)
  CostedWith.op .bridgeStep ⟨nuLog, thetaLog, wx1, wx2⟩

def updateRtuCosted (cfg : AgentConfig)
    (rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (stateValue : Acorn.V2.AmortizedPlanner.LinearHead cfg.latentDim)
    (prev : PrevStep cfg) (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (reward : Binary32) :
    AgentCosted (Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim) := do
  let dyPair ← rtuSeamGradCosted cfg stateValue prev zLatent reward
  let rtuBack ← (Acorn.DiagonalRtu.linearBackwardCosted .tanh rtuParams rtuState
    dyPair.1 dyPair.2).mapSite AgentSite.rtu
  applyRtuParamUpdateCosted rtuParams rtuBack.1 cfg.rtuStepSize.value

@[expose] def rtuSeamGradWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  let κP := κ ∘ (AgentSite.smdp ∘ Acorn.V2.SmdpOptionPlanner.SmdpSite.planner)
  Acorn.V2.AmortizedPlanner.linearEvalWork cfg.latentDim κP +
    (Acorn.V2.AmortizedPlanner.linearEvalWork cfg.latentDim κP +
      (Library.ofFn.work (κ .visit) cfg.rtuUnits (κ .bridgeStep) +
        (Library.ofFn.work (κ .visit) cfg.rtuUnits (κ .bridgeStep) + κ .bridgeStep)))

@[expose] def applyRtuParamUpdateWork (units inputDim : Nat) (κ : CostsOf AgentSite) : Nat :=
  Library.ofFn.work (κ .visit) units (κ .bridgeStep) +
    (Library.ofFn.work (κ .visit) units (κ .bridgeStep) +
      (Library.ofFn.work (κ .visit) units (Library.ofFn.work (κ .visit) inputDim (κ .bridgeStep)) +
        (Library.ofFn.work (κ .visit) units (Library.ofFn.work (κ .visit) inputDim (κ .bridgeStep)) +
          κ .bridgeStep)))

@[expose] def updateRtuWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  rtuSeamGradWork cfg κ +
    (Acorn.DiagonalRtu.backwardWork (κ ∘ AgentSite.rtu) cfg.rtuUnits cfg.obsDim +
      applyRtuParamUpdateWork cfg.rtuUnits cfg.obsDim κ)

theorem rtuSeamGradCosted_within (cfg : AgentConfig)
    (stateValue : Acorn.V2.AmortizedPlanner.LinearHead cfg.latentDim)
    (prev : PrevStep cfg) (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (reward : Binary32) (κ : CostsOf AgentSite) :
    (rtuSeamGradCosted cfg stateValue prev zLatent reward).Within κ (rtuSeamGradWork cfg κ) := by
  unfold rtuSeamGradCosted rtuSeamGradWork
  refine CostedWith.bind_within
    (CostedWith.mapSite_within
      (Acorn.V2.AmortizedPlanner.LinearHead.evalCosted_within stateValue prev.latent _)) ?_
  refine CostedWith.bind_within
    (CostedWith.mapSite_within
      (Acorn.V2.AmortizedPlanner.LinearHead.evalCosted_within stateValue zLatent _)) ?_
  refine CostedWith.bind_within
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) ?_
  refine CostedWith.bind_within
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) ?_
  exact CostedWith.op_within .bridgeStep _ κ

theorem applyRtuParamUpdateCosted_within {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (grad : Acorn.DiagonalRtu.ParamGrad units inputDim)
    (stepSize : Binary32) (κ : CostsOf AgentSite) :
    (applyRtuParamUpdateCosted params grad stepSize).Within κ
      (applyRtuParamUpdateWork units inputDim κ) := by
  unfold applyRtuParamUpdateCosted applyRtuParamUpdateWork
  refine CostedWith.bind_within
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) ?_
  refine CostedWith.bind_within
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) ?_
  refine CostedWith.bind_within
    (CostedWith.ofFn_within fun _ =>
      CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) ?_
  refine CostedWith.bind_within
    (CostedWith.ofFn_within fun _ =>
      CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) ?_
  exact CostedWith.op_within .bridgeStep _ κ

theorem updateRtuCosted_within (cfg : AgentConfig)
    (rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (stateValue : Acorn.V2.AmortizedPlanner.LinearHead cfg.latentDim)
    (prev : PrevStep cfg) (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (reward : Binary32) (κ : CostsOf AgentSite) :
    (updateRtuCosted cfg rtuParams rtuState stateValue prev zLatent reward).Within κ
      (updateRtuWork cfg κ) := by
  unfold updateRtuCosted updateRtuWork
  refine CostedWith.bind_within
    (rtuSeamGradCosted_within cfg stateValue prev zLatent reward κ) ?_
  refine CostedWith.bind_within
    (CostedWith.mapSite_within
      (Acorn.DiagonalRtu.linearBackwardCosted_within .tanh rtuParams rtuState _ _ _)) ?_
  exact applyRtuParamUpdateCosted_within rtuParams _ cfg.rtuStepSize.value κ

theorem updateRtuCosted_val_eq_of_project_eq (cfg : AgentConfig)
    (rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (stateValue : Acorn.V2.AmortizedPlanner.LinearHead cfg.latentDim)
    (prev : PrevStep cfg) (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (reward₁ reward₂ : Binary32)
    (hRew : Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward₁ =
      Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward₂) :
    (updateRtuCosted cfg rtuParams rtuState stateValue prev zLatent reward₁).val =
      (updateRtuCosted cfg rtuParams rtuState stateValue prev zLatent reward₂).val := by
  unfold updateRtuCosted rtuSeamGradCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.ofFn_val,
    CostedWith.op_val, hRew]

end Acorn.V2.Agent
