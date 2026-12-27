module

public import AcornPrimitives.CsluOr2Or3Step
public import AcornPrimitives.SmdpOptionPlanner

public section

namespace Acorn.V2.Agent

inductive AgentSite where
  | visit
  | compare
  | read
  | cslu (site : Acorn.Cslu.CsluSite)
  | or2 (site : Acorn.Or2.Or2Site)
  | or3 (site : Acorn.Or3.Or3Site)
  | rtu (site : Acorn.DiagonalRtu.RtuSite)
  | smdp (site : Acorn.V2.SmdpOptionPlanner.SmdpSite)
  | encodeToken
  | encodeScalar
  | encodeClose
  | bridgeStep
  | smdpHook
  | learnClose
  | stepClose
  deriving DecidableEq

instance : CostSite AgentSite where
  visit := .visit
  compare := .compare
  read := .read

abbrev AgentCosted (α : Type) := CostedWith AgentSite α

@[expose] def maxTokenBuckets : Nat := 64

@[expose] def maxScalarBuckets : Nat := 64

@[expose] def maxRtuUnits : Nat := 32

@[expose] def maxLatentDim : Nat := 64

@[expose] def maxAgentActions : Nat := 4096

@[expose] def maxAgentOptions : Nat := 16

@[expose] def maxAgentGvfs : Nat := 16

@[expose] def maxAgentPlanBudget : Nat := 16

@[expose] def maxAgentQueryCap : Nat := 64

@[expose] def defaultRtuStepSize : Acorn.V2.LatentActionModel.UnitProb :=
  ⟨⟨0x3a83126f⟩, by decide⟩

@[expose] def defaultPlannerStepSize : Acorn.V2.LatentActionModel.UnitProb :=
  ⟨⟨0x3c23d70a⟩, by decide⟩

@[expose] def defaultPlannerLambda : Acorn.V2.LatentActionModel.UnitProb :=
  ⟨⟨0x3f4ccccd⟩, by decide⟩

@[expose] def defaultPlannerGamma : Acorn.V2.LatentActionModel.StrictDiscount :=
  Acorn.V2.LatentActionModel.geometricGamma 6

@[expose] def defaultOptionTermProb : Acorn.V2.LatentActionModel.UnitProb :=
  ⟨⟨0x3e800000⟩, by decide⟩

structure AgentConfig where
  wire : Acorn.Wire.WireInterface
  csluCfg : Acorn.Cslu.Config
  csluCfgEq : csluCfg = Acorn.Cslu.Config.forWire wire
  or2Cfg : Acorn.Or2.Or2Config
  or2CfgEq : or2Cfg = Acorn.Or2.Or2Config.forWire wire
  or3Cfg : Acorn.Or3.Or3Config
  or3CfgEq : or3Cfg = Acorn.Or3.Or3Config.forWire wire
  tokenBuckets : Nat
  tokenBucketsPos : 0 < tokenBuckets
  tokenBucketsBound : tokenBuckets ≤ maxTokenBuckets
  scalarBuckets : Nat
  scalarBucketsPos : 0 < scalarBuckets
  scalarBucketsBound : scalarBuckets ≤ maxScalarBuckets
  rtuUnits : Nat
  rtuUnitsPos : 0 < rtuUnits
  rtuUnitsBound : rtuUnits ≤ maxRtuUnits
  optionCount : Nat
  optionCountBound : optionCount ≤ maxAgentOptions
  gvfCount : Nat
  gvfCountBound : gvfCount ≤ maxAgentGvfs
  planBudget : Nat
  planBudgetPos : 0 < planBudget
  planBudgetBound : planBudget ≤ maxAgentPlanBudget
  queryCapacity : Nat
  queryCapacityPos : 0 < queryCapacity
  queryCapacityBound : queryCapacity ≤ maxAgentQueryCap
  rtuStepSize : Acorn.V2.LatentActionModel.UnitProb
  plannerStepSize : Acorn.V2.LatentActionModel.UnitProb
  plannerGamma : Acorn.V2.LatentActionModel.StrictDiscount
  plannerTraceMode : Acorn.V2.LatentActionModel.OffPolicyTraceMode
  plannerLambda : Acorn.V2.LatentActionModel.UnitProb
  plannerGvfDag : Acorn.V2.LatentActionModel.GvfDag gvfCount
  plannerGvfDagEq : plannerGvfDag = Acorn.V2.LatentActionModel.GvfDag.defaultGeometric
    gvfCount (2 * rtuUnits) (by omega)

namespace AgentConfig

@[expose] def maxActions (cfg : AgentConfig) : Word.Count :=
  cfg.wire.iface.maxActions

theorem maxActionsBound (cfg : AgentConfig) :
    cfg.maxActions.word.toNat ≤ maxAgentActions :=
  cfg.wire.actionsBounded

@[expose] def obsDim (cfg : AgentConfig) : Nat :=
  cfg.tokenBuckets + 2 * cfg.scalarBuckets

theorem obsDimPos (cfg : AgentConfig) : 0 < cfg.obsDim := by
  have ht := cfg.tokenBucketsPos
  unfold obsDim
  omega

theorem obsDimBound (cfg : AgentConfig) : cfg.obsDim ≤ 192 := by
  have ht := cfg.tokenBucketsBound
  have hs := cfg.scalarBucketsBound
  unfold obsDim maxTokenBuckets maxScalarBuckets at *
  omega

@[expose] def rtuFeatureDim (cfg : AgentConfig) : Nat :=
  2 * cfg.rtuUnits

theorem rtuFeatureDimPos (cfg : AgentConfig) : 0 < cfg.rtuFeatureDim := by
  have hr := cfg.rtuUnitsPos
  unfold rtuFeatureDim
  omega

theorem rtuFeatureDimBound (cfg : AgentConfig) : cfg.rtuFeatureDim ≤ maxLatentDim := by
  have hr := cfg.rtuUnitsBound
  unfold rtuFeatureDim maxRtuUnits maxLatentDim at *
  omega

@[expose] def latentDim (cfg : AgentConfig) : Nat :=
  cfg.rtuFeatureDim

theorem latentDimPos (cfg : AgentConfig) : 0 < cfg.latentDim :=
  cfg.rtuFeatureDimPos

theorem latentDimBound (cfg : AgentConfig) : cfg.latentDim ≤ maxLatentDim :=
  cfg.rtuFeatureDimBound

@[expose] def modelConfig (cfg : AgentConfig) : Acorn.V2.LatentActionModel.ModelConfig where
  latentDim := cfg.latentDim
  latentDimPos := cfg.latentDimPos
  latentDimBound := Nat.le_trans cfg.latentDimBound (by decide)
  actionCount := cfg.maxActions.word.toNat
  actionCountPos := cfg.maxActions.positive
  actionCountBound := cfg.maxActionsBound
  optionCount := cfg.optionCount
  optionCountBound := Nat.le_trans cfg.optionCountBound (by decide)
  gvfCount := cfg.gvfCount
  gvfCountBound := Nat.le_trans cfg.gvfCountBound (by decide)
  traceMode := cfg.plannerTraceMode
  lambda := cfg.plannerLambda
  stepSize := cfg.plannerStepSize
  transitionDiscount := cfg.plannerGamma
  gvfDag := cfg.plannerGvfDag

@[expose] def plannerConfig (cfg : AgentConfig) : Acorn.V2.AmortizedPlanner.PlannerConfig where
  model := cfg.modelConfig
  planBudget := cfg.planBudget
  planBudgetPos := cfg.planBudgetPos
  planBudgetBound := Nat.le_trans cfg.planBudgetBound (by decide)
  queryCapacity := cfg.queryCapacity
  queryCapacityPos := cfg.queryCapacityPos
  queryCapacityBound := Nat.le_trans cfg.queryCapacityBound (by decide)
  planStepSize := cfg.plannerStepSize
  gamma := cfg.plannerGamma

@[expose] def csluParamCount (cfg : AgentConfig) : Nat :=
  2208 + 145 * cfg.maxActions.word.toNat

@[expose] def rtuParamCount (cfg : AgentConfig) : Nat :=
  2 * cfg.rtuUnits + 2 * cfg.rtuUnits * cfg.obsDim

@[expose] def modelParamCount (cfg : AgentConfig) : Nat :=
  Acorn.V2.SmdpOptionPlanner.smdpParamCount cfg.plannerConfig

@[expose] def paramCount (cfg : AgentConfig) : Nat :=
  cfg.csluParamCount + cfg.rtuParamCount + cfg.modelParamCount

theorem paramCount_pos (cfg : AgentConfig) : 0 < cfg.paramCount := by
  unfold paramCount csluParamCount
  omega

theorem csluParamCount_le_paramCount (cfg : AgentConfig) :
    cfg.csluParamCount ≤ cfg.paramCount := by
  unfold paramCount
  omega

theorem rtuParamCount_le_paramCount (cfg : AgentConfig) :
    cfg.rtuParamCount ≤ cfg.paramCount := by
  unfold paramCount
  omega

theorem modelParamCount_le_paramCount (cfg : AgentConfig) :
    cfg.modelParamCount ≤ cfg.paramCount := by
  unfold paramCount
  omega

@[expose] def forWire (w : Acorn.Wire.WireInterface) : AgentConfig where
  wire := w
  csluCfg := Acorn.Cslu.Config.forWire w
  csluCfgEq := rfl
  or2Cfg := Acorn.Or2.Or2Config.forWire w
  or2CfgEq := rfl
  or3Cfg := Acorn.Or3.Or3Config.forWire w
  or3CfgEq := rfl
  tokenBuckets := 16
  tokenBucketsPos := by decide
  tokenBucketsBound := by decide
  scalarBuckets := 8
  scalarBucketsPos := by decide
  scalarBucketsBound := by decide
  rtuUnits := 8
  rtuUnitsPos := by decide
  rtuUnitsBound := by decide
  optionCount := 4
  optionCountBound := by decide
  gvfCount := 4
  gvfCountBound := by decide
  planBudget := 4
  planBudgetPos := by decide
  planBudgetBound := by decide
  queryCapacity := 16
  queryCapacityPos := by decide
  queryCapacityBound := by decide
  rtuStepSize := defaultRtuStepSize
  plannerStepSize := defaultPlannerStepSize
  plannerGamma := defaultPlannerGamma
  plannerTraceMode := .retrace
  plannerLambda := defaultPlannerLambda
  plannerGvfDag := Acorn.V2.LatentActionModel.GvfDag.defaultGeometric 4 16 (by decide)
  plannerGvfDagEq := rfl

theorem forWire_paramCount (w : Acorn.Wire.WireInterface) :
    (forWire w).paramCount = 2889 + 507 * w.iface.maxActions.word.toNat := by
  simp only [forWire, paramCount, csluParamCount, rtuParamCount, modelParamCount, maxActions,
    Acorn.V2.SmdpOptionPlanner.smdpParamCount, plannerConfig, modelConfig,
    obsDim, latentDim, rtuFeatureDim]
  omega

end AgentConfig

@[expose] def pickFirstLegal {α : Type} (acc : Option α) (cand : α) : Option α :=
  match acc with
  | some prev => some prev
  | none => some cand

@[expose] def firstLegalFoldStep {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions)
    (acc : Option { a : Fin maxActions.word.toNat // mask.allowed[a] = true })
    (cand : Fin maxActions.word.toNat) :
    AgentCosted (Option { a : Fin maxActions.word.toNat // mask.allowed[a] = true }) :=
  CostedWith.dite (mask.allowed[cand] = true)
    (fun hLegal => CostedWith.op .smdpHook (pickFirstLegal acc ⟨cand, hLegal⟩))
    (fun _ => CostedWith.op .smdpHook acc)

theorem firstLegalFold_isSome {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    ∀ (items : List (Fin maxActions.word.toNat))
      (acc : Option { a : Fin maxActions.word.toNat // mask.allowed[a] = true }),
      (acc.isSome = true ∨ ∃ a ∈ items, mask.allowed[a] = true) →
      (items.foldl (fun a c => (firstLegalFoldStep mask a c).val) acc).isSome = true
  | [], acc, h => by
    rcases h with hSome | ⟨_, hMem, _⟩
    · exact hSome
    · exact nomatch hMem
  | head :: tail, acc, h => by
    apply firstLegalFold_isSome mask tail
    by_cases hHead : mask.allowed[head] = true
    · left
      dsimp only
      unfold firstLegalFoldStep
      rw [CostedWith.dite_val, dite_eq_left hHead, CostedWith.op_val]
      cases acc <;> rfl
    · rcases h with hSome | ⟨a, hMem, hLegal⟩
      · left
        dsimp only
        unfold firstLegalFoldStep
        rw [CostedWith.dite_val, dite_eq_right hHead, CostedWith.op_val]
        exact hSome
      · rcases List.mem_cons.mp hMem with rfl | hTail
        · exact absurd hLegal hHead
        · exact Or.inr ⟨a, hTail, hLegal⟩

@[expose] def firstLegalActionCosted {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    AgentCosted { a : Fin maxActions.word.toNat // mask.allowed[a] = true } := do
  let idxs ← CostedWith.attach (CostedWith.finRange maxActions.word.toNat)
  let found ← CostedWith.attach (CostedWith.foldl (firstLegalFoldStep mask) none idxs.val)
  match hFound : found.val with
  | some a => CostedWith.op .smdpHook a
  | none => False.elim (by
      have hIsSome := firstLegalFold_isSome mask (List.finRange maxActions.word.toNat) none
        (Or.inr (let ⟨a, ha⟩ := mask.nonempty; ⟨a, List.mem_finRange a, ha⟩))
      have hEq : found.val = (List.finRange maxActions.word.toNat).foldl
          (fun a c => (firstLegalFoldStep mask a c).val) none := by
        rw [found.property, CostedWith.foldl_val, idxs.property, CostedWith.finRange_val]
      rw [← hEq, hFound] at hIsSome
      exact Bool.noConfusion hIsSome)

@[expose] def firstLegalActionWork (actionCount : Nat) (κ : CostsOf AgentSite) : Nat :=
  Library.finRange.control (κ .visit) actionCount +
    (Library.foldl.work (κ .visit) actionCount (κ .smdpHook) + κ .smdpHook)

theorem firstLegalActionCosted_within {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) (κ : CostsOf AgentSite) :
    (firstLegalActionCosted mask).Within κ (firstLegalActionWork maxActions.word.toNat κ) := by
  unfold firstLegalActionCosted firstLegalActionWork
  refine CostedWith.bind_within
    (CostedWith.attach_within (CostedWith.finRange_within maxActions.word.toNat κ)) ?_
  refine CostedWith.bind_within_all ?_ (fun found => by
    split
    · exact CostedWith.op_within .smdpHook _ κ
    · rename_i hNone; exfalso
      have hIsSome := firstLegalFold_isSome mask (List.finRange maxActions.word.toNat) none
        (Or.inr (let ⟨a, ha⟩ := mask.nonempty; ⟨a, List.mem_finRange a, ha⟩))
      have hEq : found.val = (List.finRange maxActions.word.toNat).foldl
          (fun a c => (firstLegalFoldStep mask a c).val) none := by
        rw [found.property, CostedWith.foldl_val, CostedWith.attach_val, CostedWith.finRange_val]
      rw [← hEq, hNone] at hIsSome
      exact Bool.noConfusion hIsSome)
  apply CostedWith.attach_within
  rw [CostedWith.attach_val, CostedWith.finRange_val]
  have hFold := CostedWith.foldl_within (step := firstLegalFoldStep mask) (init := none)
    (items := List.finRange maxActions.word.toNat) (κ := κ) (bound := κ .smdpHook)
    (fun acc cand _ => CostedWith.dite_within
      (fun _ => CostedWith.op_within .smdpHook _ κ)
      (fun _ => CostedWith.op_within .smdpHook acc κ))
  rw [List.length_finRange] at hFold
  exact hFold

@[expose] def v2FirstLegal {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    { a : Fin maxActions.word.toNat // mask.allowed[a] = true } :=
  (firstLegalActionCosted mask).val

@[expose] def v2OptionTargetActionWithFallback (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fallback : { a : Fin cfg.maxActions.word.toNat // mask.allowed[a] = true })
    (opt : Fin cfg.optionCount) : Fin cfg.maxActions.word.toNat :=
  let pref : Fin cfg.maxActions.word.toNat :=
    ⟨opt.val % cfg.maxActions.word.toNat, Nat.mod_lt _ cfg.maxActions.positive⟩
  if mask.allowed[pref] = true then pref else fallback.val

@[expose] def v2OptionTargetAction (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) : Fin cfg.maxActions.word.toNat :=
  v2OptionTargetActionWithFallback cfg mask (v2FirstLegal mask) opt

theorem v2OptionTargetActionWithFallback_legal (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fallback : { a : Fin cfg.maxActions.word.toNat // mask.allowed[a] = true })
    (opt : Fin cfg.optionCount) :
    mask.allowed[v2OptionTargetActionWithFallback cfg mask fallback opt] = true := by
  unfold v2OptionTargetActionWithFallback
  dsimp only
  split
  · assumption
  · exact fallback.property

theorem v2OptionTargetAction_legal (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (opt : Fin cfg.optionCount) :
    mask.allowed[v2OptionTargetAction cfg mask opt] = true :=
  v2OptionTargetActionWithFallback_legal cfg mask (v2FirstLegal mask) opt

theorem v2OptionTargetAction_of_allowed (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (opt : Fin cfg.optionCount)
    (hAllow :
      mask.allowed[(⟨opt.val % cfg.maxActions.word.toNat,
        Nat.mod_lt _ cfg.maxActions.positive⟩ : Fin cfg.maxActions.word.toNat)] = true) :
    v2OptionTargetAction cfg mask opt =
      ⟨opt.val % cfg.maxActions.word.toNat, Nat.mod_lt _ cfg.maxActions.positive⟩ := by
  unfold v2OptionTargetAction v2OptionTargetActionWithFallback
  dsimp only
  rw [ite_eq_left hAllow]

theorem v2OptionTargetAction_all (cfg : AgentConfig) (opt : Fin cfg.optionCount) :
    v2OptionTargetAction cfg (Acorn.Poly.ActionMask.all cfg.maxActions) opt =
      ⟨opt.val % cfg.maxActions.word.toNat, Nat.mod_lt _ cfg.maxActions.positive⟩ :=
  v2OptionTargetAction_of_allowed cfg (Acorn.Poly.ActionMask.all cfg.maxActions) opt (by
    change (Vector.replicate cfg.maxActions.word.toNat true)[opt.val % cfg.maxActions.word.toNat]'(
      Nat.mod_lt _ cfg.maxActions.positive) = true
    exact Vector.getElem_replicate (Nat.mod_lt _ cfg.maxActions.positive))

@[expose] def v2OptionPolicyWithFallback (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fallback : { a : Fin cfg.maxActions.word.toNat // mask.allowed[a] = true }) :
    Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.modelConfig :=
  fun opt _ =>
    let target := v2OptionTargetActionWithFallback cfg mask fallback opt
    Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
      if a.val = target.val then
        Acorn.V2.LatentActionModel.oneUnit
      else
        Acorn.V2.LatentActionModel.zeroUnit

@[expose] def v2OptionPolicy (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.modelConfig :=
  v2OptionPolicyWithFallback cfg mask (v2FirstLegal mask)

@[expose] def v2OptionTargetProbs (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) :
    Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount :=
  Vector.ofFn fun opt : Fin cfg.optionCount =>
    if action.val = (v2OptionTargetAction cfg mask opt).val then
      Acorn.V2.LatentActionModel.oneUnit
    else
      Acorn.V2.LatentActionModel.zeroUnit

@[expose] def v2OptionNextPolicies (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (z : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    Vector (Vector Acorn.V2.LatentActionModel.UnitProb cfg.maxActions.word.toNat)
      cfg.optionCount :=
  Vector.ofFn fun opt : Fin cfg.optionCount => v2OptionPolicy cfg mask opt z

@[expose] def v2OptionTermProbs (cfg : AgentConfig) :
    Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount :=
  Vector.replicate cfg.optionCount defaultOptionTermProb

@[expose] def v2StepUnitWorkBound (cfg : AgentConfig) (maxTokens maxScalars : Nat) : Nat :=
  896 * cfg.paramCount + 1061006 * maxTokens + 1006 * maxScalars +
    110000 * cfg.maxActions.word.toNat + 30004096

theorem v2StepUnitWorkBound_lt_u64 (w : Acorn.Wire.WireInterface) :
    v2StepUnitWorkBound (AgentConfig.forWire w) w.iface.maxTokens w.iface.maxScalars <
      UInt64.size := by
  have hParam := AgentConfig.forWire_paramCount w
  have ha := w.actionsBounded
  have ht := w.tokensBounded
  have hs := w.scalarsBounded
  have hSz : UInt64.size = 18446744073709551616 := rfl
  unfold v2StepUnitWorkBound AgentConfig.maxActions
  rw [hParam]
  dsimp only [AgentConfig.forWire]
  unfold Acorn.Wire.maxWireActions Acorn.Wire.maxWireTokens Acorn.Wire.maxWireScalars at *
  omega

end Acorn.V2.Agent
