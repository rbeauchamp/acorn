module

public import AcornContracts.Conversion
public import AcornAgentV2.Config
public import AcornAgentV2.State

public section

namespace Acorn.V2.Agent

@[expose] def finiteRtuFeatsToBinary32 {n : Nat} (v : Vector Acorn.DiagonalRtu.Finite32 n) :
    Vector Binary32 n :=
  Vector.ofFn fun i => (v.get i).value

@[expose] def effectiveRtuStepSize (cfg : AgentConfig) (trunkAlpha : Binary32) : Binary32 :=
  if !decide trunkAlpha.Finite || trunkAlpha.less .zero then
    cfg.rtuStepSize.value
  else if trunkAlpha.less cfg.rtuStepSize.value then
    trunkAlpha
  else
    cfg.rtuStepSize.value

def prevControlOutputGradCosted (cfg : AgentConfig)
    (control : Acorn.RealSwiftTd.RealSwiftSarsaState cfg.sarsaCfg cfg.controlDim cfg.maxActions)
    (prev : PrevStep cfg) :
    AgentCosted (Vector Binary32 cfg.latentDim) :=
  let head := control.heads.get prev.action
  let scale64 := Conversion.widen controlLatentScale32
  CostedWith.ofFn fun k : Fin cfg.latentDim =>
    let slotIdx : Fin cfg.controlDim := ⟨k.val, by unfold AgentConfig.controlDim; omega⟩
    let w64 := Conversion.widen (head.slots.get slotIdx).weight.value
    let z64 := Conversion.widen (prev.latent.get k).value
    let sechSq64 := PortableTrig.one64.sub (z64.mul z64)
    CostedWith.op .bridgeStep (Conversion.narrow ((w64.mul scale64).mul sechSq64))

def trunkHiddenPreGradCosted (cfg : AgentConfig)
    (trunk : Acorn.CompactTrunk.TrunkState cfg.trunkShape)
    (hidden : Vector Binary32 cfg.trunkHidden)
    (outputGrad : Vector Binary32 cfg.latentDim) :
    AgentCosted (Vector Binary64 cfg.trunkHidden) :=
  CostedWith.ofFn fun i : Fin cfg.trunkHidden => do
    let outIdxs ← CostedWith.finRange cfg.latentDim
    let dh64 ← CostedWith.foldl
      (fun acc k =>
        CostedWith.op .bridgeStep
          (acc.add ((Conversion.widen (outputGrad.get k)).mul
            (Conversion.widen ((trunk.wOut.get k).get i).value))))
      PortableTrig.zero64 outIdxs
    let actDeriv := cfg.trunkCfg.activation.derivativeOfOutput (hidden.get i)
    CostedWith.op .bridgeStep (dh64.mul (Conversion.widen actDeriv))

def trunkXNormGradCosted (cfg : AgentConfig)
    (trunk : Acorn.CompactTrunk.TrunkState cfg.trunkShape)
    (dPre : Vector Binary64 cfg.trunkHidden) :
    AgentCosted (Vector Binary64 cfg.rtuFeatureDim) :=
  CostedWith.ofFn fun j : Fin cfg.rtuFeatureDim => do
    let hidIdxs ← CostedWith.finRange cfg.trunkHidden
    CostedWith.foldl
      (fun acc i =>
        CostedWith.op .bridgeStep
          (acc.add ((dPre.get i).mul (Conversion.widen ((trunk.wIn.get i).get j).value))))
      PortableTrig.zero64 hidIdxs

def rmsNormBackwardDotCosted {d : Nat}
    (dXNorm : Vector Binary64 d) (xNorm : Vector Binary32 d) :
    AgentCosted Binary64 := do
  let idxs ← CostedWith.finRange d
  CostedWith.foldl
    (fun acc j =>
      CostedWith.op .bridgeStep
        (acc.add ((dXNorm.get j).mul (Conversion.widen (xNorm.get j)))))
    PortableTrig.zero64 idxs

@[expose] def rmsBackwardEntry (denom64 meanDot negDelta64 dXNormJ : Binary64)
    (xNormJ : Binary32) : Binary32 :=
  let proj := dXNormJ.sub (meanDot.mul (Conversion.widen xNormJ))
  let dx64 := proj.div denom64
  let scaled := Conversion.narrow (negDelta64.mul dx64)
  if decide scaled.Finite then scaled else .zero

def rmsNormBackwardSplitCosted (cfg : AgentConfig)
    (prevRtu32 xNorm : Vector Binary32 cfg.rtuFeatureDim)
    (dXNorm : Vector Binary64 cfg.rtuFeatureDim) (dotNorm : Binary64) (tdError : Binary32) :
    AgentCosted (Vector Binary32 cfg.rtuUnits × Vector Binary32 cfg.rtuUnits) := do
  let sumSq ← (Acorn.CompactTrunk.rmsSumSq64Costed prevRtu32).mapSite AgentSite.trunk
  let meanSq := sumSq.div (Binary64.ofUInt64 cfg.rtuFeatureDim.toUInt64)
  let rad64 := meanSq.add (Conversion.widen cfg.trunkCfg.rmsEps.value)
  let denom64 ← CostedWith.op .bridgeStep (Acorn.CompactTrunk.rmsDenomOfRad64 rad64)
  let meanDot := dotNorm.div (Binary64.ofUInt64 cfg.rtuFeatureDim.toUInt64)
  let negDelta64 := if decide tdError.Finite then Conversion.widen tdError.negate else PortableTrig.zero64
  let dy1 ← CostedWith.ofFn fun u : Fin cfg.rtuUnits =>
    let idx : Fin cfg.rtuFeatureDim := ⟨u.val, by unfold AgentConfig.rtuFeatureDim; omega⟩
    CostedWith.op .bridgeStep
      (rmsBackwardEntry denom64 meanDot negDelta64 (dXNorm.get idx) (xNorm.get idx))
  let dy2 ← CostedWith.ofFn fun u : Fin cfg.rtuUnits =>
    let idx : Fin cfg.rtuFeatureDim := ⟨cfg.rtuUnits + u.val, by unfold AgentConfig.rtuFeatureDim; omega⟩
    CostedWith.op .bridgeStep
      (rmsBackwardEntry denom64 meanDot negDelta64 (dXNorm.get idx) (xNorm.get idx))
  CostedWith.op .bridgeStep (dy1, dy2)

def trunkInputGradCosted (cfg : AgentConfig)
    (trunk : Acorn.CompactTrunk.TrunkState cfg.trunkShape)
    (prevRtu32 : Vector Binary32 cfg.rtuFeatureDim)
    (outputGrad : Vector Binary32 cfg.latentDim) (tdError : Binary32) :
    AgentCosted (Vector Binary32 cfg.rtuUnits × Vector Binary32 cfg.rtuUnits) := do
  let cache ← (Acorn.CompactTrunk.forwardWithCacheCosted cfg.trunkCfg trunk prevRtu32).mapSite
    AgentSite.trunk
  let dPre ← trunkHiddenPreGradCosted cfg trunk cache.hidden outputGrad
  let dXNorm ← trunkXNormGradCosted cfg trunk dPre
  let dotNorm ← rmsNormBackwardDotCosted dXNorm cache.xNorm
  rmsNormBackwardSplitCosted cfg prevRtu32 cache.xNorm dXNorm dotNorm tdError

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

def updateTrunkAndRtuCosted (cfg : AgentConfig) (state : State cfg)
    (prev : PrevStep cfg) (tdError : Binary32) :
    AgentCosted (Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim ×
      Acorn.CompactTrunk.TrunkState cfg.trunkShape) := do
  let prevRtu32 := finiteRtuFeatsToBinary32 prev.rtuFeats
  let outGrad ← prevControlOutputGradCosted cfg state.control prev
  let trunkRes ← (Acorn.CompactTrunk.stepCosted cfg.trunkCfg state.trunk prevRtu32
    outGrad tdError).mapSite AgentSite.trunk
  let dyPair ← trunkInputGradCosted cfg state.trunk prevRtu32 outGrad tdError
  let rtuBack ← (Acorn.DiagonalRtu.linearBackwardCosted .tanh state.rtuParams state.rtuState
    dyPair.1 dyPair.2).mapSite AgentSite.rtu
  let nextRtuParams ← applyRtuParamUpdateCosted state.rtuParams rtuBack.1
    (effectiveRtuStepSize cfg trunkRes.1.alphaEff)
  CostedWith.op .bridgeStep (nextRtuParams, trunkRes.2)

@[expose] def trunkInputGradWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Acorn.CompactTrunk.forwardWork cfg.trunkShape (fun s => κ (.trunk s)) +
    (Library.ofFn.work (κ .visit) cfg.trunkHidden
        (Library.finRange.control (κ .visit) cfg.latentDim +
          (Library.foldl.work (κ .visit) cfg.latentDim (κ .bridgeStep) + κ .bridgeStep)) +
      (Library.ofFn.work (κ .visit) cfg.rtuFeatureDim
          (Library.finRange.control (κ .visit) cfg.trunkHidden +
            Library.foldl.work (κ .visit) cfg.trunkHidden (κ .bridgeStep)) +
        ((Library.finRange.control (κ .visit) cfg.rtuFeatureDim +
            Library.foldl.work (κ .visit) cfg.rtuFeatureDim (κ .bridgeStep)) +
          ((Library.finRange.control (κ (.trunk .visit)) cfg.rtuFeatureDim +
              Library.foldl.work (κ (.trunk .visit)) cfg.rtuFeatureDim (κ (.trunk .rmsTerm))) +
            (κ .bridgeStep +
              (Library.ofFn.work (κ .visit) cfg.rtuUnits (κ .bridgeStep) +
                (Library.ofFn.work (κ .visit) cfg.rtuUnits (κ .bridgeStep) + κ .bridgeStep)))))))

@[expose] def applyRtuParamUpdateWork (units inputDim : Nat) (κ : CostsOf AgentSite) : Nat :=
  Library.ofFn.work (κ .visit) units (κ .bridgeStep) +
    (Library.ofFn.work (κ .visit) units (κ .bridgeStep) +
      (Library.ofFn.work (κ .visit) units (Library.ofFn.work (κ .visit) inputDim (κ .bridgeStep)) +
        (Library.ofFn.work (κ .visit) units (Library.ofFn.work (κ .visit) inputDim (κ .bridgeStep)) +
          κ .bridgeStep)))

@[expose] def updateTrunkAndRtuWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Library.ofFn.work (κ .visit) cfg.latentDim (κ .bridgeStep) +
    (Acorn.CompactTrunk.stepWorkBound cfg.trunkShape (fun s => κ (.trunk s)) +
      (trunkInputGradWork cfg κ +
        (Acorn.DiagonalRtu.backwardWork (fun s => κ (.rtu s)) cfg.rtuUnits cfg.obsDim +
          (applyRtuParamUpdateWork cfg.rtuUnits cfg.obsDim κ + κ .bridgeStep))))

theorem trunkInputGradCosted_within (cfg : AgentConfig)
    (trunk : Acorn.CompactTrunk.TrunkState cfg.trunkShape)
    (prevRtu32 : Vector Binary32 cfg.rtuFeatureDim)
    (outputGrad : Vector Binary32 cfg.latentDim) (tdError : Binary32)
    (κ : CostsOf AgentSite) :
    (trunkInputGradCosted cfg trunk prevRtu32 outputGrad tdError).Within κ
      (trunkInputGradWork cfg κ) := by
  unfold trunkInputGradCosted trunkInputGradWork trunkHiddenPreGradCosted trunkXNormGradCosted
    rmsNormBackwardDotCosted rmsNormBackwardSplitCosted
  refine CostedWith.bind_mapSite_within_all
    (Acorn.CompactTrunk.forwardWithCacheCosted_within cfg.trunkCfg trunk prevRtu32
      (fun s => κ (.trunk s))) fun cache => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun i =>
      CostedWith.bind_within (CostedWith.finRange_within cfg.latentDim κ) (by
        rw [CostedWith.finRange_val]
        refine CostedWith.bind_within_all ?_ fun _ => CostedWith.op_within .bridgeStep _ κ
        have hF := CostedWith.foldl_within (κ := κ) (bound := κ .bridgeStep)
          (init := PortableTrig.zero64) (items := List.finRange cfg.latentDim)
          (step := fun acc (k : Fin cfg.latentDim) =>
            CostedWith.op .bridgeStep
              (acc.add ((Conversion.widen (outputGrad.get k)).mul
                (Conversion.widen ((trunk.wOut.get k).get i).value))))
          (fun _ _ _ => CostedWith.op_within .bridgeStep _ κ)
        rw [List.length_finRange] at hF
        exact hF)) fun dPre => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun j =>
      CostedWith.bind_within (CostedWith.finRange_within cfg.trunkHidden κ) (by
        rw [CostedWith.finRange_val]
        have hF := CostedWith.foldl_within (κ := κ) (bound := κ .bridgeStep)
          (init := PortableTrig.zero64) (items := List.finRange cfg.trunkHidden)
          (step := fun acc (i : Fin cfg.trunkHidden) =>
            CostedWith.op .bridgeStep
              (acc.add ((dPre.get i).mul (Conversion.widen ((trunk.wIn.get i).get j).value))))
          (fun _ _ _ => CostedWith.op_within .bridgeStep _ κ)
        rw [List.length_finRange] at hF
        exact hF)) fun dXNorm => ?_
  refine CostedWith.bind_within_all
    (CostedWith.bind_within (CostedWith.finRange_within cfg.rtuFeatureDim κ) (by
      rw [CostedWith.finRange_val]
      have hF := CostedWith.foldl_within (κ := κ) (bound := κ .bridgeStep)
        (init := PortableTrig.zero64) (items := List.finRange cfg.rtuFeatureDim)
        (step := fun acc (j : Fin cfg.rtuFeatureDim) =>
          CostedWith.op .bridgeStep
            (acc.add ((dXNorm.get j).mul (Conversion.widen (cache.xNorm.get j)))))
        (fun _ _ _ => CostedWith.op_within .bridgeStep _ κ)
      rw [List.length_finRange] at hF
      exact hF)) fun _ => ?_
  refine CostedWith.bind_mapSite_within_all
    (Acorn.CompactTrunk.rmsSumSq64Costed_within prevRtu32 (fun s => κ (.trunk s))) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem applyRtuParamUpdateCosted_within {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (grad : Acorn.DiagonalRtu.ParamGrad units inputDim)
    (stepSize : Binary32) (κ : CostsOf AgentSite) :
    (applyRtuParamUpdateCosted params grad stepSize).Within κ
      (applyRtuParamUpdateWork units inputDim κ) := by
  unfold applyRtuParamUpdateCosted applyRtuParamUpdateWork
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ =>
      CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ =>
      CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem updateTrunkAndRtuCosted_within (cfg : AgentConfig) (state : State cfg)
    (prev : PrevStep cfg) (tdError : Binary32) (κ : CostsOf AgentSite) :
    (updateTrunkAndRtuCosted cfg state prev tdError).Within κ (updateTrunkAndRtuWork cfg κ) := by
  unfold updateTrunkAndRtuCosted updateTrunkAndRtuWork prevControlOutputGradCosted
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun outGrad => ?_
  refine CostedWith.bind_mapSite_within_all
    (Acorn.CompactTrunk.stepCosted_within cfg.trunkCfg state.trunk
      (finiteRtuFeatsToBinary32 prev.rtuFeats) outGrad tdError (fun s => κ (.trunk s)))
    fun trunkRes => ?_
  refine CostedWith.bind_within_all
    (trunkInputGradCosted_within cfg state.trunk (finiteRtuFeatsToBinary32 prev.rtuFeats)
      outGrad tdError κ) fun dyPair => ?_
  refine CostedWith.bind_mapSite_within_all
    (Acorn.DiagonalRtu.linearBackwardCosted_within .tanh state.rtuParams state.rtuState
      dyPair.1 dyPair.2 (fun s => κ (.rtu s))) fun rtuBack => ?_
  exact CostedWith.bind_within_all
    (applyRtuParamUpdateCosted_within state.rtuParams rtuBack.1
      (effectiveRtuStepSize cfg trunkRes.1.alphaEff) κ)
    fun _ => CostedWith.op_within .bridgeStep _ κ

theorem prevControlOutputGrad_zero_of (cfg : AgentConfig)
    (control : Acorn.RealSwiftTd.RealSwiftSarsaState cfg.sarsaCfg cfg.controlDim cfg.maxActions)
    (prev : PrevStep cfg)
    (hW : ∀ k : Fin cfg.latentDim,
      ((control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.value = Binary32.zero)
    (hZ : prev.latent = Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent) :
    (prevControlOutputGradCosted cfg control prev).val =
      Vector.replicate cfg.latentDim Binary32.zero := by
  unfold prevControlOutputGradCosted
  rw [CostedWith.ofFn_val]
  ext k hk
  rw [Vector.getElem_ofFn, Vector.getElem_replicate hk, CostedWith.op_val]
  have hWk := hW ⟨k, hk⟩
  have hZk : prev.latent.get ⟨k, hk⟩ = Acorn.V2.LatentActionModel.zeroLatent := by
    rw [hZ]
    change (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)[k]'hk = _
    exact Vector.getElem_replicate hk
  dsimp only
  rw [hWk, hZk]
  decide

theorem prevControlOutputGrad_zero_or_negZero (cfg : AgentConfig)
    (control : Acorn.RealSwiftTd.RealSwiftSarsaState cfg.sarsaCfg cfg.controlDim cfg.maxActions)
    (prev : PrevStep cfg)
    (hW : ∀ k : Fin cfg.latentDim,
      let w := ((control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.value
      w = Binary32.zero ∨ w = Binary32.zero.negate)
    (hZ : prev.latent = Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)
    (k : Fin cfg.latentDim) :
    (prevControlOutputGradCosted cfg control prev).val[k] = Binary32.zero ∨
      (prevControlOutputGradCosted cfg control prev).val[k] = Binary32.zero.negate := by
  unfold prevControlOutputGradCosted
  simp only [CostedWith.ofFn_val, Fin.getElem_fin, Vector.getElem_ofFn, CostedWith.op_val]
  have hZk : prev.latent.get k = Acorn.V2.LatentActionModel.zeroLatent := by
    rw [hZ]
    change (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)[k.val]'k.isLt = _
    exact Vector.getElem_replicate k.isLt
  rcases hW k with h0 | h0
  · rw [h0, hZk]; left; decide
  · rw [h0, hZk]; right; decide

theorem updateTrunkAndRtu_trunk_eq (cfg : AgentConfig) (state : State cfg)
    (prev : PrevStep cfg) (tdError : Binary32) :
    (updateTrunkAndRtuCosted cfg state prev tdError).val.2 =
      (Acorn.CompactTrunk.step cfg.trunkCfg state.trunk
        (finiteRtuFeatsToBinary32 prev.rtuFeats)
        (prevControlOutputGradCosted cfg state.control prev).val tdError).2 := by
  simp only [updateTrunkAndRtuCosted, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  exact congrArg Prod.snd (Acorn.CompactTrunk.step_eq_stepCosted_val cfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats)
    (prevControlOutputGradCosted cfg state.control prev).val tdError).symm

theorem prevControlOutputGrad_get_eq (cfg : AgentConfig)
    (control : Acorn.RealSwiftTd.RealSwiftSarsaState cfg.sarsaCfg cfg.controlDim cfg.maxActions)
    (prev : PrevStep cfg) (k : Fin cfg.latentDim) :
    (prevControlOutputGradCosted cfg control prev).val.get k =
      let slotIdx : Fin cfg.controlDim := ⟨k.val, by unfold AgentConfig.controlDim; omega⟩
      let w64 := Conversion.widen ((control.heads.get prev.action).slots.get slotIdx).weight.value
      let z64 := Conversion.widen (prev.latent.get k).value
      Conversion.narrow ((w64.mul (Conversion.widen controlLatentScale32)).mul
        (PortableTrig.one64.sub (z64.mul z64))) := by
  unfold prevControlOutputGradCosted
  rw [CostedWith.ofFn_val]
  change (Vector.ofFn _)[k.val]'k.isLt = _
  rw [Vector.getElem_ofFn, CostedWith.op_val]

theorem trunkInputGrad_val_eq (cfg : AgentConfig)
    (trunk : Acorn.CompactTrunk.TrunkState cfg.trunkShape)
    (prevRtu32 : Vector Binary32 cfg.rtuFeatureDim)
    (outputGrad : Vector Binary32 cfg.latentDim) (tdError : Binary32) :
    let cache := Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg trunk prevRtu32
    let dPre : Vector Binary64 cfg.trunkHidden := Vector.ofFn fun i : Fin cfg.trunkHidden =>
      ((List.finRange cfg.latentDim).foldl (fun acc k =>
        acc.add ((Conversion.widen (outputGrad.get k)).mul
          (Conversion.widen ((trunk.wOut.get k).get i).value)))
        PortableTrig.zero64).mul
        (Conversion.widen (cfg.trunkCfg.activation.derivativeOfOutput (cache.hidden.get i)))
    let dXNorm : Vector Binary64 cfg.rtuFeatureDim := Vector.ofFn fun j : Fin cfg.rtuFeatureDim =>
      (List.finRange cfg.trunkHidden).foldl (fun acc i =>
        acc.add ((dPre.get i).mul (Conversion.widen ((trunk.wIn.get i).get j).value)))
        PortableTrig.zero64
    let dotNorm : Binary64 := (List.finRange cfg.rtuFeatureDim).foldl (fun acc j =>
      acc.add ((dXNorm.get j).mul (Conversion.widen (cache.xNorm.get j)))) PortableTrig.zero64
    let denom64 := Acorn.CompactTrunk.rmsDenom64 prevRtu32 cfg.rtuFeatureDimPos cfg.trunkCfg.rmsEps
    let meanDot := dotNorm.div (Binary64.ofUInt64 cfg.rtuFeatureDim.toUInt64)
    let negDelta64 := if decide tdError.Finite then Conversion.widen tdError.negate else PortableTrig.zero64
    let dy := (trunkInputGradCosted cfg trunk prevRtu32 outputGrad tdError).val
    (∀ u : Fin cfg.rtuUnits, dy.1.get u =
      rmsBackwardEntry denom64 meanDot negDelta64
        (dXNorm.get ⟨u.val, by unfold AgentConfig.rtuFeatureDim; omega⟩)
        (cache.xNorm.get ⟨u.val, by unfold AgentConfig.trunkShape AgentConfig.rtuFeatureDim; dsimp only; omega⟩)) ∧
    (∀ u : Fin cfg.rtuUnits, dy.2.get u =
      rmsBackwardEntry denom64 meanDot negDelta64
        (dXNorm.get ⟨cfg.rtuUnits + u.val, by unfold AgentConfig.rtuFeatureDim; omega⟩)
        (cache.xNorm.get ⟨cfg.rtuUnits + u.val, by unfold AgentConfig.trunkShape AgentConfig.rtuFeatureDim; dsimp only; omega⟩)) := by
  unfold trunkInputGradCosted trunkHiddenPreGradCosted trunkXNormGradCosted
    rmsNormBackwardDotCosted rmsNormBackwardSplitCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val,
    CostedWith.ofFn_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val,
    Acorn.CompactTrunk.rmsSumSq64Costed_val]
  have hCache : (Acorn.CompactTrunk.forwardWithCacheCosted cfg.trunkCfg trunk prevRtu32).val =
      Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg trunk prevRtu32 :=
    Acorn.CompactTrunk.forwardWithCacheCosted_val cfg.trunkCfg trunk prevRtu32
  rw [hCache]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · change (Vector.ofFn _)[u.val]'u.isLt = _; rw [Vector.getElem_ofFn]; rfl
  · change (Vector.ofFn _)[u.val]'u.isLt = _; rw [Vector.getElem_ofFn]; rfl

theorem updateTrunkAndRtu_rtu_eq (cfg : AgentConfig) (state : State cfg)
    (prev : PrevStep cfg) (tdError : Binary32) :
    let prevRtu32 := finiteRtuFeatsToBinary32 prev.rtuFeats
    let outGrad := (prevControlOutputGradCosted cfg state.control prev).val
    let trunkRes := (Acorn.CompactTrunk.stepCosted cfg.trunkCfg state.trunk prevRtu32 outGrad tdError).val
    let dyPair := (trunkInputGradCosted cfg state.trunk prevRtu32 outGrad tdError).val
    let rtuBack := (Acorn.DiagonalRtu.linearBackwardCosted .tanh state.rtuParams state.rtuState dyPair.1 dyPair.2).val
    (updateTrunkAndRtuCosted cfg state prev tdError).val.1 =
      Acorn.DiagonalRtu.applyParamUpdate state.rtuParams rtuBack.1
        (effectiveRtuStepSize cfg trunkRes.1.alphaEff) := by
  unfold updateTrunkAndRtuCosted applyRtuParamUpdateCosted Acorn.DiagonalRtu.applyParamUpdate
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.ofFn_val, CostedWith.op_val]

end Acorn.V2.Agent
