module

public import AcornContracts.Cost
public import AcornContracts.Poly
public import AcornContracts.Wire.Protocol
public import AcornPrimitives.AmortizedPlanner
public import AcornPrimitives.CompactTrunk
public import AcornPrimitives.DiagonalRtu
public import AcornPrimitives.LatentActionModel
public import AcornPrimitives.RealSwiftTd
public import AcornPrimitives.SmdpOptionPlanner

public section

namespace Acorn.V2.Agent

inductive AgentSite where
  | visit
  | compare
  | read
  | rtu (site : Acorn.DiagonalRtu.RtuSite)
  | trunk (site : Acorn.CompactTrunk.TrunkSite)
  | control (site : Acorn.RealSwiftTd.RealTdSite)
  | smdp (site : Acorn.V2.SmdpOptionPlanner.SmdpSite)
  | encodeToken
  | encodeScalar
  | encodeClose
  | bridgeStep
  | smdpHook
  | chooseClose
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

@[expose] def maxRtuUnits : Nat := 64

@[expose] def maxTrunkHidden : Nat := 64

@[expose] def maxLatentDim : Nat := 64

@[expose] def maxAgentActions : Nat := 4096

@[expose] def maxAgentOptions : Nat := 16

@[expose] def maxAgentGvfs : Nat := 16

@[expose] def maxAgentPlanBudget : Nat := 16

@[expose] def maxAgentQueryCap : Nat := 64

@[expose] def defaultRtuStepSize : Acorn.CompactTrunk.UnitRate32 :=
  ⟨⟨0x3a83126f⟩, by decide⟩

@[expose] def defaultPlannerStepSize : Acorn.V2.LatentActionModel.UnitProb :=
  ⟨⟨0x3c23d70a⟩, by decide⟩

@[expose] def defaultPlannerLambda : Acorn.V2.LatentActionModel.UnitProb :=
  ⟨⟨0x3f4ccccd⟩, by decide⟩

@[expose] def defaultPlannerGamma : Acorn.V2.LatentActionModel.StrictDiscount :=
  Acorn.V2.LatentActionModel.geometricGamma 6

@[expose] def defaultOptionTermProb : Acorn.V2.LatentActionModel.UnitProb :=
  ⟨⟨0x3e800000⟩, by decide⟩

@[expose] def controlLatentScale32 : Binary32 := ⟨0x3d800000⟩

@[expose] def controlLatentRange : Interval32 where
  lower := ⟨0xbd800000⟩
  upper := ⟨0x3d800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

structure AgentConfig where
  maxActions : Word.Count
  maxActionsBound : maxActions.word.toNat ≤ maxAgentActions
  tokenBuckets : Nat
  tokenBucketsPos : 0 < tokenBuckets
  tokenBucketsBound : tokenBuckets ≤ maxTokenBuckets
  scalarBuckets : Nat
  scalarBucketsPos : 0 < scalarBuckets
  scalarBucketsBound : scalarBuckets ≤ maxScalarBuckets
  rtuUnits : Nat
  rtuUnitsPos : 0 < rtuUnits
  rtuUnitsBound : rtuUnits ≤ maxRtuUnits
  trunkHidden : Nat
  trunkHiddenPos : 0 < trunkHidden
  trunkHiddenBound : trunkHidden ≤ maxTrunkHidden
  latentDim : Nat
  latentDimPos : 0 < latentDim
  latentDimBound : latentDim ≤ maxLatentDim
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
  rtuStepSize : Acorn.CompactTrunk.UnitRate32
  trunkCfg : Acorn.CompactTrunk.Config
  sarsaCfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig
  plannerStepSize : Acorn.V2.LatentActionModel.UnitProb
  plannerGamma : Acorn.V2.LatentActionModel.StrictDiscount
  plannerTraceMode : Acorn.V2.LatentActionModel.OffPolicyTraceMode
  plannerLambda : Acorn.V2.LatentActionModel.UnitProb

namespace AgentConfig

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

theorem rtuFeatureDimBound (cfg : AgentConfig) : cfg.rtuFeatureDim ≤ 128 := by
  have hr := cfg.rtuUnitsBound
  unfold rtuFeatureDim maxRtuUnits at *
  omega

@[expose] def trunkShape (cfg : AgentConfig) : Acorn.CompactTrunk.Shape where
  inputDim := cfg.rtuFeatureDim
  hiddenDim := cfg.trunkHidden
  outputDim := cfg.latentDim
  inputPos := cfg.rtuFeatureDimPos
  hiddenPos := cfg.trunkHiddenPos
  outputPos := cfg.latentDimPos
  inputBound := Nat.le_trans cfg.rtuFeatureDimBound (by decide)
  hiddenBound := Nat.le_trans cfg.trunkHiddenBound (by decide)
  outputBound := Nat.le_trans cfg.latentDimBound (by decide)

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
  gvfDag := Acorn.V2.LatentActionModel.GvfDag.defaultGeometric
    cfg.gvfCount cfg.latentDim cfg.latentDimPos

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

@[expose] def rtuParamCount (cfg : AgentConfig) : Nat :=
  2 * cfg.rtuUnits + 2 * cfg.rtuUnits * cfg.obsDim

@[expose] def controlDim (cfg : AgentConfig) : Nat :=
  cfg.latentDim + 1

theorem controlDimPos (cfg : AgentConfig) : 0 < cfg.controlDim := by
  unfold controlDim
  omega

theorem controlDimBound (cfg : AgentConfig) : cfg.controlDim ≤ 65 := by
  have hd := cfg.latentDimBound
  unfold controlDim maxLatentDim at *
  omega

@[expose] def controlParamCount (cfg : AgentConfig) : Nat :=
  cfg.maxActions.word.toNat * cfg.controlDim

@[expose] def modelParamCount (cfg : AgentConfig) : Nat :=
  Acorn.V2.SmdpOptionPlanner.smdpParamCount cfg.plannerConfig

@[expose] def paramCount (cfg : AgentConfig) : Nat :=
  cfg.rtuParamCount + cfg.trunkShape.paramCount + cfg.controlParamCount + cfg.modelParamCount

theorem paramCount_pos (cfg : AgentConfig) : 0 < cfg.paramCount := by
  have hr := cfg.rtuUnitsPos
  unfold paramCount rtuParamCount
  omega

theorem rtuParamCount_le_paramCount (cfg : AgentConfig) :
    cfg.rtuParamCount ≤ cfg.paramCount := by
  unfold paramCount
  omega

theorem trunkParamCount_le_paramCount (cfg : AgentConfig) :
    cfg.trunkShape.paramCount ≤ cfg.paramCount := by
  unfold paramCount
  omega

theorem controlParamCount_le_paramCount (cfg : AgentConfig) :
    cfg.controlParamCount ≤ cfg.paramCount := by
  unfold paramCount
  omega

theorem modelParamCount_le_paramCount (cfg : AgentConfig) :
    cfg.modelParamCount ≤ cfg.paramCount := by
  unfold paramCount
  omega

@[expose] def default (maxActions : Word.Count)
    (hBound : maxActions.word.toNat ≤ maxAgentActions) : AgentConfig where
  maxActions := maxActions
  maxActionsBound := hBound
  tokenBuckets := 16
  tokenBucketsPos := by decide
  tokenBucketsBound := by decide
  scalarBuckets := 8
  scalarBucketsPos := by decide
  scalarBucketsBound := by decide
  rtuUnits := 8
  rtuUnitsPos := by decide
  rtuUnitsBound := by decide
  trunkHidden := 16
  trunkHiddenPos := by decide
  trunkHiddenBound := by decide
  latentDim := 16
  latentDimPos := by decide
  latentDimBound := by decide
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
  trunkCfg := Acorn.CompactTrunk.Config.default
  sarsaCfg := Acorn.RealSwiftTd.defaultSarsaConfig
  plannerStepSize := defaultPlannerStepSize
  plannerGamma := defaultPlannerGamma
  plannerTraceMode := .retrace
  plannerLambda := defaultPlannerLambda

@[expose] def forWire (w : Acorn.Wire.WireInterface) : AgentConfig :=
  default w.iface.maxActions w.actionsBounded

theorem default_compact_paramCount (maxActions : Word.Count)
    (hBound : maxActions.word.toNat ≤ maxAgentActions) :
    (default maxActions hBound).paramCount =
      1225 + 379 * maxActions.word.toNat := by
  unfold default paramCount rtuParamCount controlParamCount controlDim modelParamCount
    Acorn.V2.SmdpOptionPlanner.smdpParamCount plannerConfig modelConfig
    CompactTrunk.Shape.paramCount trunkShape obsDim rtuFeatureDim
  dsimp only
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
  896 * cfg.paramCount + 4 * maxTokens + 4 * maxScalars + 4096

theorem v2StepUnitWorkBound_lt_u64 (w : Acorn.Wire.WireInterface) :
    v2StepUnitWorkBound (AgentConfig.forWire w) w.iface.maxTokens w.iface.maxScalars <
      UInt64.size := by
  have hParam := AgentConfig.default_compact_paramCount w.iface.maxActions w.actionsBounded
  have ha := w.actionsBounded
  have ht := w.tokensBounded
  have hs := w.scalarsBounded
  have hSz : UInt64.size = 18446744073709551616 := rfl
  unfold v2StepUnitWorkBound AgentConfig.forWire
  rw [hParam]
  unfold AgentConfig.default Acorn.Wire.maxWireActions Acorn.Wire.maxWireTokens
    Acorn.Wire.maxWireScalars at *
  omega

end Acorn.V2.Agent
