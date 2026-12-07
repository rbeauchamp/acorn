module

public import AcornContracts.Arithmetic
public import AcornContracts.Conversion
public import AcornContracts.Cost
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornContracts.Portable

public section

namespace Acorn.V2.LatentActionModel

@[expose] def binary64Zero : Binary64 := ⟨0⟩

@[expose] def binary64One : Binary64 := ⟨0x3ff0000000000000⟩

@[expose] def maxLatentDim : Nat := 4096

@[expose] def maxModelActions : Nat := 4096

@[expose] def maxModelOptions : Nat := 256

@[expose] def maxGvfHeads : Nat := 256

@[expose] def weightRange : Interval32 where
  lower := ⟨0xc1800000⟩
  upper := ⟨0x41800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def traceRange : Interval32 where
  lower := ⟨0xc2800000⟩
  upper := ⟨0x42800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def rewardRange : Interval32 where
  lower := ⟨0xc2800000⟩
  upper := ⟨0x42800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def strictDiscountRange : Interval32 where
  lower := .zero
  upper := ⟨0x3f7fc000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

abbrev LatentScalar := Acorn.Poly.UnitScalar

abbrev UnitProb := Bounded32 Acorn.Poly.unitInterval

abbrev ModelWeight := Bounded32 weightRange

abbrev ModelTrace := Bounded32 traceRange

abbrev ModelReward := Bounded32 rewardRange

abbrev StrictDiscount := Bounded32 strictDiscountRange

abbrev LatentVec (d : Nat) := Vector LatentScalar d

@[expose] def zeroLatent : LatentScalar := ⟨.zero, by decide⟩

@[expose] def zeroUnit : UnitProb := ⟨.zero, by decide⟩

@[expose] def oneUnit : UnitProb := ⟨.one, by decide⟩

@[expose] def zeroWeight : ModelWeight := ⟨.zero, by decide⟩

@[expose] def zeroTrace : ModelTrace := ⟨.zero, by decide⟩

@[expose] def zeroReward : ModelReward := ⟨.zero, by decide⟩

@[expose] def zeroDiscount : StrictDiscount := ⟨.zero, by decide⟩

@[expose] def geometricGammaBits : Nat → UInt32
  | 0 => 0x3f000000
  | 1 => 0x3f400000
  | 2 => 0x3f600000
  | 3 => 0x3f700000
  | 4 => 0x3f780000
  | 5 => 0x3f7c0000
  | 6 => 0x3f7e0000
  | 7 => 0x3f7f0000
  | 8 => 0x3f7f8000
  | _ => 0x3f7fc000

@[expose] def geometricGamma (idx : Nat) : StrictDiscount :=
  ⟨⟨geometricGammaBits idx⟩, by
    match idx with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | 8 => decide
    | _ + 9 =>
      show strictDiscountRange.Contains ⟨0x3f7fc000⟩
      decide⟩

inductive ModelSite where
  | visit
  | compare
  | read
  | macWide
  | narrow
  | activate
  | traceUpdate
  | weightUpdate
  | gvfEval
  | optionStep
  | transitionStep
  | modelClose
  deriving DecidableEq, Repr

instance : CostSite ModelSite where
  visit := .visit
  compare := .compare
  read := .read

abbrev ModelCosted (α : Type) := CostedWith ModelSite α

inductive OptionTrack where
  | idle
  | executing (opt : Nat)
  | following (opt : Nat)
  deriving DecidableEq, Repr

namespace OptionTrack

@[expose] def isIdle : OptionTrack → Bool
  | .idle => true
  | .executing _ => false
  | .following _ => false

@[expose] def isExecuting : OptionTrack → Bool
  | .idle => false
  | .executing _ => true
  | .following _ => false

@[expose] def isFollowing : OptionTrack → Bool
  | .idle => false
  | .executing _ => false
  | .following _ => true

@[expose] def activeOption : OptionTrack → Option Nat
  | .idle => none
  | .executing opt => some opt
  | .following opt => some opt

@[expose] def activeConsumerCount : OptionTrack → Nat
  | .idle => 0
  | .executing _ => 1
  | .following _ => 1

@[expose] def Valid (optionCount : Nat) : OptionTrack → Prop
  | .idle => True
  | .executing opt => opt < optionCount
  | .following opt => opt < optionCount

instance (optionCount : Nat) (track : OptionTrack) : Decidable (track.Valid optionCount) :=
  match track with
  | .idle => isTrue trivial
  | .executing opt => inferInstanceAs (Decidable (opt < optionCount))
  | .following opt => inferInstanceAs (Decidable (opt < optionCount))

@[expose] def startExecuting {optionCount : Nat} (opt : Fin optionCount) : OptionTrack :=
  .executing opt.val

@[expose] def startFollowing {optionCount : Nat} (opt : Fin optionCount) : OptionTrack :=
  .following opt.val

@[expose] def finish : OptionTrack :=
  .idle

theorem startExecuting_valid {optionCount : Nat} (opt : Fin optionCount) :
    (startExecuting opt).Valid optionCount :=
  opt.isLt

theorem startFollowing_valid {optionCount : Nat} (opt : Fin optionCount) :
    (startFollowing opt).Valid optionCount :=
  opt.isLt

theorem finish_valid (optionCount : Nat) : finish.Valid optionCount :=
  trivial

end OptionTrack

inductive OffPolicyTraceMode where
  | retrace
  | treeBackup
  deriving DecidableEq, Repr

@[expose] def retraceWeight (lambda piProb muProb : UnitProb) : UnitProb :=
  if !(Binary32.zero.less muProb.value) || !(Binary32.zero.less piProb.value) then
    zeroUnit
  else
    let ratio64 := (Conversion.widen piProb.value).div (Conversion.widen muProb.value)
    let clipped64 := if binary64One.less ratio64 then binary64One else ratio64
    let raw := Conversion.narrow ((Conversion.widen lambda.value).mul clipped64)
    Bounded32.project Acorn.Poly.unitInterval raw

theorem retraceWeight_not_pos_target (lambda piProb muProb : UnitProb)
    (hZero : Binary32.zero.less piProb.value = false) :
    retraceWeight lambda piProb muProb = zeroUnit := by
  unfold retraceWeight
  rw [hZero]
  simp

theorem retraceWeight_zero_target (lambda muProb : UnitProb) :
    retraceWeight lambda zeroUnit muProb = zeroUnit :=
  retraceWeight_not_pos_target lambda zeroUnit muProb (by decide)

@[expose] def treeBackupWeight (lambda piProb : UnitProb) : UnitProb :=
  if !(Binary32.zero.less lambda.value) || !(Binary32.zero.less piProb.value) then
    zeroUnit
  else
    let raw := Conversion.narrow
      ((Conversion.widen lambda.value).mul (Conversion.widen piProb.value))
    Bounded32.project Acorn.Poly.unitInterval raw

theorem treeBackupWeight_not_pos_target (lambda piProb : UnitProb)
    (hZero : Binary32.zero.less piProb.value = false) :
    treeBackupWeight lambda piProb = zeroUnit := by
  unfold treeBackupWeight
  rw [hZero]
  simp

@[expose] def offPolicyTraceWeight (mode : OffPolicyTraceMode)
    (lambda piProb muProb : UnitProb) : UnitProb :=
  match mode with
  | .retrace => retraceWeight lambda piProb muProb
  | .treeBackup => treeBackupWeight lambda piProb

theorem offPolicyTraceWeight_not_pos_target (mode : OffPolicyTraceMode)
    (lambda piProb muProb : UnitProb) (hZero : Binary32.zero.less piProb.value = false) :
    offPolicyTraceWeight mode lambda piProb muProb = zeroUnit := by
  cases mode with
  | retrace => exact retraceWeight_not_pos_target lambda piProb muProb hZero
  | treeBackup => exact treeBackupWeight_not_pos_target lambda piProb hZero

@[expose] def updateTraceEntry (gamma : StrictDiscount) (traceCoeff : UnitProb)
    (prevTrace : ModelTrace) (feature : LatentScalar) : ModelTrace :=
  let decay64 := (Conversion.widen gamma.value).mul (Conversion.widen traceCoeff.value)
  let next64 := (decay64.mul (Conversion.widen prevTrace.value)).add (Conversion.widen feature.value)
  Bounded32.project traceRange (Conversion.narrow next64)

@[expose] def decayTraceEntry (gamma : StrictDiscount) (traceCoeff : UnitProb)
    (prevTrace : ModelTrace) : ModelTrace :=
  if Binary32.zero.less gamma.value && Binary32.zero.less traceCoeff.value then
    let decay64 := (Conversion.widen gamma.value).mul (Conversion.widen traceCoeff.value)
    let next64 := decay64.mul (Conversion.widen prevTrace.value)
    Bounded32.project traceRange (Conversion.narrow next64)
  else
    zeroTrace

@[expose] def updateStateTraceEntry (gamma : StrictDiscount) (traceCoeff rho : UnitProb)
    (prevTrace : ModelTrace) (feature : LatentScalar) : ModelTrace :=
  if Binary32.zero.less rho.value then
    let decay64 := (Conversion.widen gamma.value).mul (Conversion.widen traceCoeff.value)
    let current64 := (Conversion.widen rho.value).mul (Conversion.widen feature.value)
    let next64 := (decay64.mul (Conversion.widen prevTrace.value)).add current64
    Bounded32.project traceRange (Conversion.narrow next64)
  else
    zeroTrace

@[expose] def cutTraceOnTermination (contTarget : UnitProb) (activeTrace : ModelTrace) :
    ModelTrace :=
  if Binary32.zero.less contTarget.value then
    let next64 := (Conversion.widen contTarget.value).mul (Conversion.widen activeTrace.value)
    Bounded32.project traceRange (Conversion.narrow next64)
  else
    zeroTrace

theorem cutTraceOnTermination_zero (activeTrace : ModelTrace) :
    cutTraceOnTermination zeroUnit activeTrace = zeroTrace := by
  have hNotLess : Binary32.zero.less zeroUnit.value = false := by decide
  unfold cutTraceOnTermination
  rw [hNotLess]
  rfl

@[expose] def cutTraceOnEffGamma (gamma : StrictDiscount) (contTarget : UnitProb)
    (activeTrace : ModelTrace) : ModelTrace :=
  if Binary32.zero.less gamma.value && Binary32.zero.less contTarget.value then
    cutTraceOnTermination contTarget activeTrace
  else
    zeroTrace

theorem cutTraceOnEffGamma_zero_eff (gamma : StrictDiscount) (contTarget : UnitProb)
    (activeTrace : ModelTrace)
    (hZero : (Binary32.zero.less gamma.value && Binary32.zero.less contTarget.value) = false) :
    cutTraceOnEffGamma gamma contTarget activeTrace = zeroTrace := by
  unfold cutTraceOnEffGamma
  rw [hZero]
  rfl

theorem cutTraceOnEffGamma_zero_cont (gamma : StrictDiscount) (activeTrace : ModelTrace) :
    cutTraceOnEffGamma gamma zeroUnit activeTrace = zeroTrace := by
  apply cutTraceOnEffGamma_zero_eff
  have hNotLess : Binary32.zero.less zeroUnit.value = false := by decide
  rw [hNotLess, Bool.and_false]

theorem cutTraceOnEffGamma_zero_gamma (contTarget : UnitProb) (activeTrace : ModelTrace) :
    cutTraceOnEffGamma zeroDiscount contTarget activeTrace = zeroTrace := by
  apply cutTraceOnEffGamma_zero_eff
  have hNotLess : Binary32.zero.less zeroDiscount.value = false := by decide
  rw [hNotLess, Bool.false_and]

@[expose] def scaleCumulant (gamma : StrictDiscount) (rawCumulant : LatentScalar) :
    LatentScalar :=
  let oneMinusGamma64 := binary64One.sub (Conversion.widen gamma.value)
  let scaled64 := oneMinusGamma64.mul (Conversion.widen rawCumulant.value)
  Bounded32.project Acorn.Poly.unitSigned (Conversion.narrow scaled64)

@[expose] def normalizedGvfTarget (gamma : StrictDiscount)
    (rawCumulant nextPred : LatentScalar) : LatentScalar :=
  let oneMinusGamma64 := binary64One.sub (Conversion.widen gamma.value)
  let cumulant64 := oneMinusGamma64.mul (Conversion.widen rawCumulant.value)
  let bootstrap64 := (Conversion.widen gamma.value).mul (Conversion.widen nextPred.value)
  Bounded32.project Acorn.Poly.unitSigned (Conversion.narrow (cumulant64.add bootstrap64))

inductive GvfCumulantSource (idx : Nat) where
  | external (channel : Nat)
  | latentCoord (coord : Nat)
  | composed (dep : Fin idx) (weight : LatentScalar)
  deriving DecidableEq

structure GvfHeadSpec (idx : Nat) where
  gamma : StrictDiscount
  source : GvfCumulantSource idx
  deriving DecidableEq

inductive GvfDag : Nat → Type where
  | nil : GvfDag 0
  | snoc {n : Nat} (prev : GvfDag n) (spec : GvfHeadSpec n) : GvfDag (n + 1)

namespace GvfDag

@[expose] def get : {n : Nat} → GvfDag n → (i : Fin n) → GvfHeadSpec i.val
  | _ + 1, .snoc prev spec, i =>
    if h : i.val < _ then
      prev.get ⟨i.val, h⟩
    else
      have hEq : i.val = _ := by omega
      hEq ▸ spec

@[expose] def defaultGeometric (count latentDim : Nat) (hDim : 0 < latentDim) : GvfDag count :=
  match count with
  | 0 => .nil
  | n + 1 =>
    .snoc (defaultGeometric n latentDim hDim)
      ⟨geometricGamma n, .latentCoord (n % latentDim)⟩

end GvfDag

structure ModelConfig where
  latentDim : Nat
  latentDimPos : 0 < latentDim
  latentDimBound : latentDim ≤ maxLatentDim
  actionCount : Nat
  actionCountPos : 0 < actionCount
  actionCountBound : actionCount ≤ maxModelActions
  optionCount : Nat
  optionCountBound : optionCount ≤ maxModelOptions
  gvfCount : Nat
  gvfCountBound : gvfCount ≤ maxGvfHeads
  traceMode : OffPolicyTraceMode
  lambda : UnitProb
  stepSize : UnitProb
  transitionDiscount : StrictDiscount
  gvfDag : GvfDag gvfCount

def dotProductWideCosted {d : Nat} (weights : Vector ModelWeight d) (z : LatentVec d) :
    ModelCosted Binary64 :=
  CostedWith.bind (CostedWith.finRange d) fun idxs =>
    CostedWith.foldl (fun acc idx =>
      CostedWith.op .macWide
        (acc.add ((Conversion.widen (weights.get idx).value).mul
          (Conversion.widen (z.get idx).value))))
      binary64Zero idxs

@[expose] def dotProductWideWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  Library.finRange.control (κ .visit) d +
    Library.foldl.work (κ .visit) d (κ .macWide)

theorem dotProductWideCosted_within {d : Nat} (weights : Vector ModelWeight d) (z : LatentVec d)
    (κ : CostsOf ModelSite) :
    (dotProductWideCosted weights z).Within κ (dotProductWideWork d κ) := by
  unfold dotProductWideCosted dotProductWideWork
  refine CostedWith.bind_within (CostedWith.finRange_within d κ) ?_
  rw [CostedWith.finRange_val]
  have hFold := CostedWith.foldl_within (κ := κ) (bound := κ .macWide)
    (init := binary64Zero) (items := List.finRange d)
    (step := fun acc (idx : Fin d) =>
      CostedWith.op .macWide
        (acc.add ((Conversion.widen (weights.get idx).value).mul
          (Conversion.widen (z.get idx).value))))
    (fun _ _ _ => CostedWith.op_within .macWide _ κ)
  rw [List.length_finRange] at hFold
  exact hFold

def affineWideCosted {d : Nat} (weights : Vector ModelWeight d) (bias : ModelWeight)
    (z : LatentVec d) : ModelCosted Binary64 := do
  let dot ← dotProductWideCosted weights z
  CostedWith.op .macWide (dot.add (Conversion.widen bias.value))

@[expose] def affineWideWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  dotProductWideWork d κ + κ .macWide

theorem affineWideCosted_within {d : Nat} (weights : Vector ModelWeight d) (bias : ModelWeight)
    (z : LatentVec d) (κ : CostsOf ModelSite) :
    (affineWideCosted weights bias z).Within κ (affineWideWork d κ) := by
  unfold affineWideCosted affineWideWork
  exact CostedWith.bind_within_all (dotProductWideCosted_within weights z κ) fun _ =>
    CostedWith.op_within .macWide _ κ

theorem dotProductWideCosted_val_eq {d : Nat} (weights : Vector ModelWeight d) (z : LatentVec d) :
    (dotProductWideCosted weights z).val =
      (List.finRange d).foldl
        (fun acc idx => acc.add ((Conversion.widen (weights.get idx).value).mul
          (Conversion.widen (z.get idx).value)))
        binary64Zero := by
  simp only [dotProductWideCosted, ← CostedWith.bind_eq, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

theorem affineWideCosted_val_eq {d : Nat} (weights : Vector ModelWeight d) (bias : ModelWeight)
    (z : LatentVec d) :
    (affineWideCosted weights bias z).val =
      (dotProductWideCosted weights z).val.add (Conversion.widen bias.value) := by
  simp [affineWideCosted, CostedWith.bind_val, CostedWith.op_val]

def updateWeight64 (stepSize : UnitProb) (err64 : Binary64) (weight : ModelWeight)
    (dir : Binary32) : ModelWeight :=
  let delta64 := ((Conversion.widen stepSize.value).mul err64).mul (Conversion.widen dir)
  let next64 := (Conversion.widen weight.value).add delta64
  Bounded32.project weightRange (Conversion.narrow next64)

theorem updateWeight64_eq (stepSize : UnitProb) (err64 : Binary64) (weight : ModelWeight)
    (dir : Binary32) :
    updateWeight64 stepSize err64 weight dir =
      Bounded32.project weightRange (Conversion.narrow
        ((Conversion.widen weight.value).add
          (((Conversion.widen stepSize.value).mul err64).mul (Conversion.widen dir)))) := by
  unfold updateWeight64
  rfl

def updateBias64 (stepSize : UnitProb) (err64 : Binary64) (bias : ModelWeight) : ModelWeight :=
  let delta64 := (Conversion.widen stepSize.value).mul err64
  let next64 := (Conversion.widen bias.value).add delta64
  Bounded32.project weightRange (Conversion.narrow next64)

theorem updateBias64_eq (stepSize : UnitProb) (err64 : Binary64) (bias : ModelWeight) :
    updateBias64 stepSize err64 bias =
      Bounded32.project weightRange (Conversion.narrow
        ((Conversion.widen bias.value).add ((Conversion.widen stepSize.value).mul err64))) := by
  unfold updateBias64
  rfl

structure TransitionSlice (d : Nat) where
  diagWeights : Vector ModelWeight d
  rankIn : Vector ModelWeight d
  rankOut : Vector ModelWeight d
  bias : Vector ModelWeight d
  rewardWeights : Vector ModelWeight d
  rewardBias : ModelWeight
  deriving DecidableEq

@[expose] def posSixteenthWeight : ModelWeight := ⟨⟨0x3d800000⟩, by decide⟩

@[expose] def negSixteenthWeight : ModelWeight := ⟨⟨0xbd800000⟩, by decide⟩

@[expose] def initRankInWeight (idx : Nat) : ModelWeight :=
  if idx % 2 = 0 then posSixteenthWeight else negSixteenthWeight

def TransitionSlice.initial (d : Nat) : TransitionSlice d where
  diagWeights := Vector.replicate d zeroWeight
  rankIn := Vector.ofFn fun idx => initRankInWeight idx.val
  rankOut := Vector.replicate d zeroWeight
  bias := Vector.replicate d zeroWeight
  rewardWeights := Vector.replicate d zeroWeight
  rewardBias := zeroWeight

theorem TransitionSlice.initial_rankIn_get (d : Nat) (i : Fin d) :
    (TransitionSlice.initial d).rankIn.get i = initRankInWeight i.val := by
  simp [TransitionSlice.initial, Vector.get]
  rfl

theorem TransitionSlice.initial_rankOut_get (d : Nat) (i : Fin d) :
    (TransitionSlice.initial d).rankOut.get i = zeroWeight := by
  simp [TransitionSlice.initial, Vector.get]

theorem TransitionSlice.initial_bias_eq (d : Nat) :
    (TransitionSlice.initial d).bias = Vector.replicate d zeroWeight ∧
      (TransitionSlice.initial d).rewardBias = zeroWeight := by
  unfold TransitionSlice.initial
  exact ⟨rfl, rfl⟩
theorem TransitionSlice.initial_weights_eq (d : Nat) :
    (TransitionSlice.initial d).diagWeights = Vector.replicate d zeroWeight ∧
      (TransitionSlice.initial d).rewardWeights = Vector.replicate d zeroWeight := ⟨rfl, rfl⟩

structure TransitionPrediction (d : Nat) where
  nextLatent : LatentVec d
  reward : ModelReward
  deriving DecidableEq

def TransitionSlice.predictCosted {d : Nat} (slice : TransitionSlice d) (z : LatentVec d) :
    ModelCosted (TransitionPrediction d) := do
  let coupling64 ← dotProductWideCosted slice.rankIn z
  let nextLat ← CostedWith.ofFn fun idx : Fin d =>
    let diag64 := (Conversion.widen (slice.diagWeights.get idx).value).mul
      (Conversion.widen (z.get idx).value)
    let rank64 := coupling64.mul (Conversion.widen (slice.rankOut.get idx).value)
    let pre32 := Conversion.narrow ((diag64.add rank64).add
      (Conversion.widen (slice.bias.get idx).value))
    CostedWith.op .activate (Bounded32.project Acorn.Poly.unitSigned (Portable.tanh pre32))
  let reward64 ← affineWideCosted slice.rewardWeights slice.rewardBias z
  let reward ← CostedWith.op .narrow (Bounded32.project rewardRange (Conversion.narrow reward64))
  CostedWith.pure ⟨nextLat, reward⟩

@[expose] def transitionPredictWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  dotProductWideWork d κ +
    (Library.ofFn.work (κ .visit) d (κ .activate) +
      (affineWideWork d κ + (κ .narrow + 0)))

theorem TransitionSlice.predictCosted_within {d : Nat} (slice : TransitionSlice d)
    (z : LatentVec d) (κ : CostsOf ModelSite) :
    (slice.predictCosted z).Within κ (transitionPredictWork d κ) := by
  unfold TransitionSlice.predictCosted transitionPredictWork
  refine CostedWith.bind_within_all (dotProductWideCosted_within slice.rankIn z κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .activate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (affineWideCosted_within slice.rewardWeights slice.rewardBias z κ) fun _ => ?_
  exact CostedWith.bind_within_all (CostedWith.op_within .narrow _ κ) fun _ =>
    CostedWith.pure_within _ κ

def TransitionSlice.updateCosted {d : Nat} (slice : TransitionSlice d) (stepSize : UnitProb)
    (prevLatent nextLatent : LatentVec d) (reward : ModelReward) :
    ModelCosted (TransitionSlice d) := do
  let pred ← slice.predictCosted prevLatent
  let coupling64 ← dotProductWideCosted slice.rankIn prevLatent
  let coupling32 := Conversion.narrow coupling64
  let rErr64 := (Conversion.widen reward.value).sub (Conversion.widen pred.reward.value)
  let newDiag ← CostedWith.ofFn fun idx : Fin d =>
    let err64 := (Conversion.widen (nextLatent.get idx).value).sub
      (Conversion.widen (pred.nextLatent.get idx).value)
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize err64 (slice.diagWeights.get idx) (prevLatent.get idx).value)
  let newRankOut ← CostedWith.ofFn fun idx : Fin d =>
    let err64 := (Conversion.widen (nextLatent.get idx).value).sub
      (Conversion.widen (pred.nextLatent.get idx).value)
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize err64 (slice.rankOut.get idx) coupling32)
  let newBias ← CostedWith.ofFn fun idx : Fin d =>
    let err64 := (Conversion.widen (nextLatent.get idx).value).sub
      (Conversion.widen (pred.nextLatent.get idx).value)
    CostedWith.op .weightUpdate
      (updateBias64 stepSize err64 (slice.bias.get idx))
  let couplingGrad64 ← CostedWith.bind (CostedWith.finRange d) fun idxs =>
    CostedWith.foldl (fun acc idx =>
      let err64 := (Conversion.widen (nextLatent.get idx).value).sub
        (Conversion.widen (pred.nextLatent.get idx).value)
      CostedWith.op .macWide
        (acc.add (err64.mul (Conversion.widen (slice.rankOut.get idx).value))))
      binary64Zero idxs
  let newRankIn ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize couplingGrad64 (slice.rankIn.get idx) (prevLatent.get idx).value)
  let newRewardWeights ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize rErr64 (slice.rewardWeights.get idx) (prevLatent.get idx).value)
  let newRewardBias ← CostedWith.op .transitionStep
    (updateBias64 stepSize rErr64 slice.rewardBias)
  CostedWith.pure ⟨newDiag, newRankIn, newRankOut, newBias, newRewardWeights, newRewardBias⟩

@[expose] def transitionUpdateWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  transitionPredictWork d κ +
    (dotProductWideWork d κ +
      (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
        (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
          (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
            ((Library.finRange.control (κ .visit) d + Library.foldl.work (κ .visit) d (κ .macWide)) +
              (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
                (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
                  (κ .transitionStep + 0))))))))

theorem TransitionSlice.updateCosted_within {d : Nat} (slice : TransitionSlice d)
    (stepSize : UnitProb) (prevLatent nextLatent : LatentVec d) (reward : ModelReward)
    (κ : CostsOf ModelSite) :
    (slice.updateCosted stepSize prevLatent nextLatent reward).Within κ
      (transitionUpdateWork d κ) := by
  unfold TransitionSlice.updateCosted transitionUpdateWork
  refine CostedWith.bind_within_all (slice.predictCosted_within prevLatent κ) fun pred => ?_
  refine CostedWith.bind_within_all (dotProductWideCosted_within slice.rankIn prevLatent κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.bind_within (CostedWith.finRange_within d κ) (by
      rw [CostedWith.finRange_val]
      have hF := CostedWith.foldl_within (κ := κ) (bound := κ .macWide)
        (init := binary64Zero) (items := List.finRange d)
        (step := fun acc (idx : Fin d) =>
          let err64 := (Conversion.widen (nextLatent.get idx).value).sub
            (Conversion.widen (pred.nextLatent.get idx).value)
          CostedWith.op .macWide
            (acc.add (err64.mul (Conversion.widen (slice.rankOut.get idx).value))))
        (fun _ _ _ => CostedWith.op_within .macWide _ κ)
      rw [List.length_finRange] at hF
      exact hF)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  exact CostedWith.bind_within_all (CostedWith.op_within .transitionStep _ κ) fun _ =>
    CostedWith.pure_within _ κ

theorem TransitionSlice.predictCosted_val_eq {d : Nat} (slice : TransitionSlice d)
    (z : LatentVec d) :
    let pred := (slice.predictCosted z).val
    let c64 := (dotProductWideCosted slice.rankIn z).val
    pred.nextLatent = (Vector.ofFn fun idx : Fin d =>
      let d64 := (Conversion.widen (slice.diagWeights.get idx).value).mul
        (Conversion.widen (z.get idx).value)
      let r64 := c64.mul (Conversion.widen (slice.rankOut.get idx).value)
      Bounded32.project Acorn.Poly.unitSigned (Portable.tanh (Conversion.narrow
        ((d64.add r64).add (Conversion.widen (slice.bias.get idx).value))))) ∧
      pred.reward = Bounded32.project rewardRange
        (Conversion.narrow (affineWideCosted slice.rewardWeights slice.rewardBias z).val) := by
  simp [TransitionSlice.predictCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.op_val, CostedWith.pure_val]

theorem TransitionSlice.updateCosted_bias_eq {d : Nat} (slice : TransitionSlice d)
    (stepSize : UnitProb) (prevLatent nextLatent : LatentVec d) (reward : ModelReward) :
    let pred := (slice.predictCosted prevLatent).val
    let upd := (slice.updateCosted stepSize prevLatent nextLatent reward).val
    upd.bias = (Vector.ofFn fun idx : Fin d =>
      updateBias64 stepSize ((Conversion.widen (nextLatent.get idx).value).sub
        (Conversion.widen (pred.nextLatent.get idx).value)) (slice.bias.get idx)) ∧
      upd.rewardBias = updateBias64 stepSize ((Conversion.widen reward.value).sub
        (Conversion.widen pred.reward.value)) slice.rewardBias := by
  simp [TransitionSlice.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.op_val, CostedWith.pure_val]
theorem TransitionSlice.updateCosted_weights_eq {d : Nat} (slice : TransitionSlice d)
    (stepSize : UnitProb) (prevLatent nextLatent : LatentVec d) (reward : ModelReward) :
    let pred := (slice.predictCosted prevLatent).val
    let coupling32 := Conversion.narrow (dotProductWideCosted slice.rankIn prevLatent).val
    let couplingGrad64 := (List.finRange d).foldl (fun acc idx =>
      let err64 := (Conversion.widen (nextLatent.get idx).value).sub (Conversion.widen (pred.nextLatent.get idx).value)
      acc.add (err64.mul (Conversion.widen (slice.rankOut.get idx).value))) binary64Zero
    let upd := (slice.updateCosted stepSize prevLatent nextLatent reward).val
    upd.diagWeights = (Vector.ofFn fun idx : Fin d => updateWeight64 stepSize ((Conversion.widen (nextLatent.get idx).value).sub (Conversion.widen (pred.nextLatent.get idx).value)) (slice.diagWeights.get idx) (prevLatent.get idx).value) ∧
    upd.rankOut = (Vector.ofFn fun idx : Fin d => updateWeight64 stepSize ((Conversion.widen (nextLatent.get idx).value).sub (Conversion.widen (pred.nextLatent.get idx).value)) (slice.rankOut.get idx) coupling32) ∧
    upd.rankIn = (Vector.ofFn fun idx : Fin d => updateWeight64 stepSize couplingGrad64 (slice.rankIn.get idx) (prevLatent.get idx).value) ∧
    upd.rewardWeights = (Vector.ofFn fun idx : Fin d => updateWeight64 stepSize ((Conversion.widen reward.value).sub (Conversion.widen pred.reward.value)) (slice.rewardWeights.get idx) (prevLatent.get idx).value) := by
  simp [TransitionSlice.updateCosted, ← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val, CostedWith.pure_val]

structure OptionModelSlice (d : Nat) where
  rewardWeights : Vector ModelWeight d
  rewardBias : ModelWeight
  contWeights : Vector ModelWeight d
  contBias : ModelWeight
  outcomeDiag : Vector ModelWeight d
  outcomeBias : Vector ModelWeight d
  trace : Vector ModelTrace d
  deriving DecidableEq

def OptionModelSlice.initial (d : Nat) : OptionModelSlice d where
  rewardWeights := Vector.replicate d zeroWeight
  rewardBias := zeroWeight
  contWeights := Vector.replicate d zeroWeight
  contBias := zeroWeight
  outcomeDiag := Vector.replicate d zeroWeight
  outcomeBias := Vector.replicate d zeroWeight
  trace := Vector.replicate d zeroTrace

structure OptionPrediction (d : Nat) where
  reward : ModelReward
  continuation : UnitProb
  nextLatent : LatentVec d
  deriving DecidableEq

def OptionModelSlice.predictCosted {d : Nat} (slice : OptionModelSlice d) (z : LatentVec d) :
    ModelCosted (OptionPrediction d) := do
  let rew64 ← affineWideCosted slice.rewardWeights slice.rewardBias z
  let rew ← CostedWith.op .narrow (Bounded32.project rewardRange (Conversion.narrow rew64))
  let cont64 ← affineWideCosted slice.contWeights slice.contBias z
  let cont ← CostedWith.op .activate
    (Bounded32.project Acorn.Poly.unitInterval (Portable.sigmoid (Conversion.narrow cont64)))
  let nextLat ← CostedWith.ofFn fun idx : Fin d =>
    let pre64 := ((Conversion.widen (slice.outcomeDiag.get idx).value).mul
      (Conversion.widen (z.get idx).value)).add (Conversion.widen (slice.outcomeBias.get idx).value)
    CostedWith.op .activate
      (Bounded32.project Acorn.Poly.unitSigned (Portable.tanh (Conversion.narrow pre64)))
  CostedWith.pure ⟨rew, cont, nextLat⟩

@[expose] def optionPredictWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  affineWideWork d κ +
    (κ .narrow +
      (affineWideWork d κ +
        (κ .activate +
          (Library.ofFn.work (κ .visit) d (κ .activate) + 0))))

theorem OptionModelSlice.predictCosted_within {d : Nat} (slice : OptionModelSlice d)
    (z : LatentVec d) (κ : CostsOf ModelSite) :
    (slice.predictCosted z).Within κ (optionPredictWork d κ) := by
  unfold OptionModelSlice.predictCosted optionPredictWork
  refine CostedWith.bind_within_all
    (affineWideCosted_within slice.rewardWeights slice.rewardBias z κ) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .narrow _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (affineWideCosted_within slice.contWeights slice.contBias z κ) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .activate _ κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .activate _ κ)) fun _ =>
    CostedWith.pure_within _ κ

def OptionModelSlice.updateCosted {d : Nat} (slice : OptionModelSlice d)
    (gamma : StrictDiscount) (stepSize : UnitProb) (traceCoeff : UnitProb)
    (prevLatent nextLatent : LatentVec d) (reward : ModelReward) (contTarget : UnitProb) :
    ModelCosted (OptionModelSlice d) := do
  let predPrev ← slice.predictCosted prevLatent
  let predNext ← slice.predictCosted nextLatent
  let effGamma64 := (Conversion.widen gamma.value).mul (Conversion.widen contTarget.value)
  let oneMinusEffGamma64 := binary64One.sub effGamma64
  let activeTrace ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .traceUpdate
      (updateTraceEntry gamma traceCoeff (slice.trace.get idx) (prevLatent.get idx))
  let targetRew64 := (Conversion.widen reward.value).add
    (effGamma64.mul (Conversion.widen predNext.reward.value))
  let deltaRew64 := targetRew64.sub (Conversion.widen predPrev.reward.value)
  let deltaCont64 := (Conversion.widen contTarget.value).sub
    (Conversion.widen predPrev.continuation.value)
  let newRewWeights ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize deltaRew64 (slice.rewardWeights.get idx) (activeTrace.get idx).value)
  let newRewBias ← CostedWith.op .weightUpdate
    (updateBias64 stepSize deltaRew64 slice.rewardBias)
  let newContWeights ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize deltaCont64 (slice.contWeights.get idx) (prevLatent.get idx).value)
  let newContBias ← CostedWith.op .weightUpdate
    (updateBias64 stepSize deltaCont64 slice.contBias)
  let newOutcomeDiag ← CostedWith.ofFn fun idx : Fin d =>
    let targetLat64 := (oneMinusEffGamma64.mul (Conversion.widen (nextLatent.get idx).value)).add
      (effGamma64.mul (Conversion.widen (predNext.nextLatent.get idx).value))
    let latErr64 := targetLat64.sub (Conversion.widen (predPrev.nextLatent.get idx).value)
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize latErr64 (slice.outcomeDiag.get idx) (activeTrace.get idx).value)
  let newOutcomeBias ← CostedWith.ofFn fun idx : Fin d =>
    let targetLat64 := (oneMinusEffGamma64.mul (Conversion.widen (nextLatent.get idx).value)).add
      (effGamma64.mul (Conversion.widen (predNext.nextLatent.get idx).value))
    let latErr64 := targetLat64.sub (Conversion.widen (predPrev.nextLatent.get idx).value)
    CostedWith.op .weightUpdate
      (updateBias64 stepSize latErr64 (slice.outcomeBias.get idx))
  let storedTrace ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .traceUpdate (cutTraceOnEffGamma gamma contTarget (activeTrace.get idx))
  CostedWith.op .optionStep
    ⟨newRewWeights, newRewBias, newContWeights, newContBias,
      newOutcomeDiag, newOutcomeBias, storedTrace⟩

@[expose] def optionSliceUpdateWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  optionPredictWork d κ +
    (optionPredictWork d κ +
      (Library.ofFn.work (κ .visit) d (κ .traceUpdate) +
        (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
          (κ .weightUpdate +
            (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
              (κ .weightUpdate +
                (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
                  (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
                    (Library.ofFn.work (κ .visit) d (κ .traceUpdate) + κ .optionStep)))))))))

theorem OptionModelSlice.updateCosted_within {d : Nat} (slice : OptionModelSlice d)
    (gamma : StrictDiscount) (stepSize : UnitProb) (traceCoeff : UnitProb)
    (prevLatent nextLatent : LatentVec d) (reward : ModelReward) (contTarget : UnitProb)
    (κ : CostsOf ModelSite) :
    (slice.updateCosted gamma stepSize traceCoeff prevLatent nextLatent reward contTarget).Within κ
      (optionSliceUpdateWork d κ) := by
  unfold OptionModelSlice.updateCosted optionSliceUpdateWork
  refine CostedWith.bind_within_all (slice.predictCosted_within prevLatent κ) fun _ => ?_
  refine CostedWith.bind_within_all (slice.predictCosted_within nextLatent κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .weightUpdate _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .weightUpdate _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  exact CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceUpdate _ κ)) fun _ =>
    CostedWith.op_within .optionStep _ κ

def OptionModelSlice.decayAndCutTraceCosted {d : Nat} (slice : OptionModelSlice d)
    (gamma : StrictDiscount) (traceCoeff contTarget : UnitProb) :
    ModelCosted (OptionModelSlice d) := do
  let storedTrace ← CostedWith.ofFn fun idx : Fin d =>
    let decayed := decayTraceEntry gamma traceCoeff (slice.trace.get idx)
    CostedWith.op .traceUpdate (cutTraceOnEffGamma gamma contTarget decayed)
  CostedWith.op .optionStep { slice with trace := storedTrace }

@[expose] def optionSliceDecayWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  Library.ofFn.work (κ .visit) d (κ .traceUpdate) + κ .optionStep

theorem OptionModelSlice.decayAndCutTraceCosted_within {d : Nat} (slice : OptionModelSlice d)
    (gamma : StrictDiscount) (traceCoeff contTarget : UnitProb) (κ : CostsOf ModelSite) :
    (slice.decayAndCutTraceCosted gamma traceCoeff contTarget).Within κ
      (optionSliceDecayWork d κ) := by
  unfold OptionModelSlice.decayAndCutTraceCosted optionSliceDecayWork
  exact CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceUpdate _ κ))
    fun _ => CostedWith.op_within .optionStep _ κ

private theorem optionSliceDecayWork_le_updateWork (d : Nat) (κ : CostsOf ModelSite) :
    optionSliceDecayWork d κ ≤ optionSliceUpdateWork d κ := by
  unfold optionSliceDecayWork optionSliceUpdateWork
  omega

structure OptionModel (d actionCount : Nat) where
  gamma : StrictDiscount
  slices : Vector (OptionModelSlice d) actionCount
  lastTraceCoeff : UnitProb
  deriving DecidableEq

def OptionModel.initial (d actionCount : Nat) (gamma : StrictDiscount) :
    OptionModel d actionCount where
  gamma := gamma
  slices := Vector.replicate actionCount (OptionModelSlice.initial d)
  lastTraceCoeff := zeroUnit

def OptionModel.predictCosted {d actionCount : Nat} (optModel : OptionModel d actionCount)
    (z : LatentVec d) (action : Fin actionCount) : ModelCosted (OptionPrediction d) :=
  (optModel.slices.get action).predictCosted z

theorem OptionModel.predictCosted_within {d actionCount : Nat}
    (optModel : OptionModel d actionCount) (z : LatentVec d) (action : Fin actionCount)
    (κ : CostsOf ModelSite) :
    (optModel.predictCosted z action).Within κ (optionPredictWork d κ) :=
  (optModel.slices.get action).predictCosted_within z κ

def OptionModel.updateCosted {d actionCount : Nat} (optModel : OptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb contTarget : UnitProb)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward) :
    ModelCosted (OptionModel d actionCount) := do
  let traceCoeff := offPolicyTraceWeight mode lambda piProb muProb
  let nextSlices ← CostedWith.mapFinIdx optModel.slices fun idx slice _ =>
    CostedWith.ite (idx = action.val)
      (fun _ =>
        slice.updateCosted optModel.gamma stepSize traceCoeff
          prevLatent nextLatent reward contTarget)
      (fun _ =>
        slice.decayAndCutTraceCosted optModel.gamma traceCoeff contTarget)
  CostedWith.op .optionStep
    { optModel with
      slices := nextSlices
      lastTraceCoeff := traceCoeff }

@[expose] def optionModelUpdateWork (actionCount d : Nat) (κ : CostsOf ModelSite) : Nat :=
  Library.mapFinIdx.work (κ .visit) actionCount (optionSliceUpdateWork d κ) + κ .optionStep

theorem OptionModel.updateCosted_within {d actionCount : Nat}
    (optModel : OptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb contTarget : UnitProb)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (κ : CostsOf ModelSite) :
    (optModel.updateCosted mode lambda stepSize piProb muProb contTarget
      prevLatent nextLatent action reward).Within κ (optionModelUpdateWork actionCount d κ) := by
  unfold OptionModel.updateCosted optionModelUpdateWork
  refine CostedWith.bind_within_all
    (CostedWith.mapFinIdx_within fun idx =>
      CostedWith.ite_within
        (fun _ =>
          (optModel.slices.get idx).updateCosted_within optModel.gamma stepSize _
            prevLatent nextLatent reward contTarget κ)
        (fun _ =>
          ((optModel.slices.get idx).decayAndCutTraceCosted_within optModel.gamma _ contTarget
            κ).mono (optionSliceDecayWork_le_updateWork d κ)))
    fun _ => CostedWith.op_within .optionStep _ κ

structure GvfHeadState (d : Nat) where
  weights : Vector ModelWeight d
  bias : ModelWeight
  trace : Vector ModelTrace d
  prediction : LatentScalar
  deriving DecidableEq

def GvfHeadState.initial (d : Nat) : GvfHeadState d where
  weights := Vector.replicate d zeroWeight
  bias := zeroWeight
  trace := Vector.replicate d zeroTrace
  prediction := zeroLatent

def GvfHeadState.predictCosted {d : Nat} (head : GvfHeadState d) (z : LatentVec d) :
    ModelCosted LatentScalar := do
  let raw64 ← affineWideCosted head.weights head.bias z
  CostedWith.op .activate
    (Bounded32.project Acorn.Poly.unitSigned (Portable.tanh (Conversion.narrow raw64)))

def GvfHeadState.predict {d : Nat} (head : GvfHeadState d) (z : LatentVec d) : LatentScalar :=
  (head.predictCosted z).val

@[expose] def gvfPredictWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  affineWideWork d κ + κ .activate

theorem GvfHeadState.predictCosted_within {d : Nat} (head : GvfHeadState d) (z : LatentVec d)
    (κ : CostsOf ModelSite) :
    (head.predictCosted z).Within κ (gvfPredictWork d κ) := by
  unfold GvfHeadState.predictCosted gvfPredictWork
  exact CostedWith.bind_within_all
    (affineWideCosted_within head.weights head.bias z κ)
    fun _ => CostedWith.op_within .activate _ κ

@[expose] def resolveCumulant {d n : Nat} (idx : Fin n) (source : GvfCumulantSource idx.val)
    (nextLatent : LatentVec d) (extCumulants nextPreds : Vector LatentScalar n) : LatentScalar :=
  match source with
  | .external channel =>
    if h : channel < n then extCumulants[channel] else zeroLatent
  | .latentCoord coord =>
    if h : coord < d then nextLatent[coord] else zeroLatent
  | .composed dep weight =>
    let depVal := nextPreds[dep.val]'(Nat.lt_trans dep.isLt idx.isLt)
    Bounded32.project Acorn.Poly.unitSigned
      (Conversion.narrow ((Conversion.widen weight.value).mul (Conversion.widen depVal.value)))

def GvfHeadState.updateCosted {d : Nat} (head : GvfHeadState d)
    (gamma : StrictDiscount) (stepSize : UnitProb) (mode : OffPolicyTraceMode)
    (lambda targetProb behaviorProb : UnitProb)
    (prevLatent : LatentVec d) (rawCumulant nextPred : LatentScalar) :
    ModelCosted (GvfHeadState d) := do
  let prevPred ← head.predictCosted prevLatent
  let target := normalizedGvfTarget gamma rawCumulant nextPred
  let delta64 := (Conversion.widen target.value).sub (Conversion.widen prevPred.value)
  let rho := offPolicyTraceWeight mode oneUnit targetProb behaviorProb
  let traceCoeff := offPolicyTraceWeight mode lambda targetProb behaviorProb
  let active := Binary32.zero.less rho.value
  let newTrace ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .traceUpdate
      (updateStateTraceEntry gamma traceCoeff rho (head.trace.get idx) (prevLatent.get idx))
  let newWeights ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .weightUpdate
      (if active then
        updateWeight64 stepSize delta64 (head.weights.get idx) (newTrace.get idx).value
      else
        head.weights.get idx)
  let newBias ← CostedWith.op .weightUpdate
    (if active then
      updateBias64 stepSize ((Conversion.widen rho.value).mul delta64) head.bias
    else
      head.bias)
  CostedWith.op .gvfEval ⟨newWeights, newBias, newTrace, nextPred⟩

@[expose] def gvfHeadUpdateWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  gvfPredictWork d κ +
    (Library.ofFn.work (κ .visit) d (κ .traceUpdate) +
      (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
        (κ .weightUpdate + κ .gvfEval)))

theorem GvfHeadState.updateCosted_within {d : Nat} (head : GvfHeadState d)
    (gamma : StrictDiscount) (stepSize : UnitProb) (mode : OffPolicyTraceMode)
    (lambda targetProb behaviorProb : UnitProb)
    (prevLatent : LatentVec d) (rawCumulant nextPred : LatentScalar) (κ : CostsOf ModelSite) :
    (head.updateCosted gamma stepSize mode lambda targetProb behaviorProb
      prevLatent rawCumulant nextPred).Within κ (gvfHeadUpdateWork d κ) := by
  unfold GvfHeadState.updateCosted gvfHeadUpdateWork
  refine CostedWith.bind_within_all (head.predictCosted_within prevLatent κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  exact CostedWith.bind_within_all (CostedWith.op_within .weightUpdate _ κ) fun _ =>
    CostedWith.op_within .gvfEval _ κ

theorem GvfHeadState.updateCosted_notPosTarget_noWeightUpdate {d : Nat} (head : GvfHeadState d)
    (gamma : StrictDiscount) (stepSize : UnitProb) (mode : OffPolicyTraceMode)
    (lambda targetProb behaviorProb : UnitProb)
    (hZeroTarget : Binary32.zero.less targetProb.value = false)
    (prevLatent : LatentVec d) (rawCumulant nextPred : LatentScalar) :
    let updated := (head.updateCosted gamma stepSize mode lambda targetProb behaviorProb
      prevLatent rawCumulant nextPred).val
    updated.weights = head.weights ∧
      updated.bias = head.bias ∧
      updated.trace = Vector.replicate d zeroTrace ∧
      updated.prediction = nextPred := by
  have hRho : offPolicyTraceWeight mode oneUnit targetProb behaviorProb = zeroUnit :=
    offPolicyTraceWeight_not_pos_target mode oneUnit targetProb behaviorProb hZeroTarget
  have hNotLess : Binary32.zero.less zeroUnit.value = false := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i hi
    simp [GvfHeadState.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val,
      hRho, hNotLess, Vector.get]
  · simp [GvfHeadState.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val,
      hRho, hNotLess]
  · ext i hi
    simp [GvfHeadState.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val,
      updateStateTraceEntry, hRho, hNotLess]
  · simp [GvfHeadState.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]

theorem GvfHeadState.updateCosted_treeBackup_independent_of_behaviorProb {d : Nat}
    (head : GvfHeadState d) (gamma : StrictDiscount) (stepSize : UnitProb)
    (lambda targetProb behaviorProb1 behaviorProb2 : UnitProb)
    (prevLatent : LatentVec d) (rawCumulant nextPred : LatentScalar) :
    (head.updateCosted gamma stepSize .treeBackup lambda targetProb behaviorProb1
      prevLatent rawCumulant nextPred).val =
    (head.updateCosted gamma stepSize .treeBackup lambda targetProb behaviorProb2
      prevLatent rawCumulant nextPred).val := by
  unfold GvfHeadState.updateCosted offPolicyTraceWeight
  rfl

structure LatentModelState (cfg : ModelConfig) where
  transitions : Vector (TransitionSlice cfg.latentDim) cfg.actionCount
  options : Vector (OptionModel cfg.latentDim cfg.actionCount) cfg.optionCount
  gvfs : Vector (GvfHeadState cfg.latentDim) cfg.gvfCount
  track : OptionTrack
  trackValid : track.Valid cfg.optionCount
  stepsApplied : UInt64

instance {cfg : ModelConfig} : DecidableEq (LatentModelState cfg) :=
  fun left right =>
    match decEq left.transitions right.transitions, decEq left.options right.options,
      decEq left.gvfs right.gvfs, decEq left.track right.track,
      decEq left.stepsApplied right.stepsApplied with
    | isTrue ht, isTrue ho, isTrue hg, isTrue htr, isTrue hs =>
      isTrue (by
        cases left; cases right; cases ht; cases ho; cases hg; cases htr; cases hs; rfl)
    | isFalse ht, _, _, _, _ => isFalse (fun h => ht (congrArg LatentModelState.transitions h))
    | _, isFalse ho, _, _, _ => isFalse (fun h => ho (congrArg LatentModelState.options h))
    | _, _, isFalse hg, _, _ => isFalse (fun h => hg (congrArg LatentModelState.gvfs h))
    | _, _, _, isFalse htr, _ => isFalse (fun h => htr (congrArg LatentModelState.track h))
    | _, _, _, _, isFalse hs => isFalse (fun h => hs (congrArg LatentModelState.stepsApplied h))

def LatentModelState.initial (cfg : ModelConfig) : LatentModelState cfg where
  transitions := Vector.replicate cfg.actionCount (TransitionSlice.initial cfg.latentDim)
  options := Vector.ofFn fun idx =>
    OptionModel.initial cfg.latentDim cfg.actionCount (geometricGamma idx.val)
  gvfs := Vector.replicate cfg.gvfCount (GvfHeadState.initial cfg.latentDim)
  track := .idle
  trackValid := trivial
  stepsApplied := 0

theorem LatentModelState.initial_transition_get (cfg : ModelConfig) (a : Fin cfg.actionCount) :
    (LatentModelState.initial cfg).transitions.get a = TransitionSlice.initial cfg.latentDim := by
  simp [LatentModelState.initial, Vector.get]

structure ModelTransitionInput (cfg : ModelConfig) where
  prevLatent : LatentVec cfg.latentDim
  action : Fin cfg.actionCount
  reward : ModelReward
  nextLatent : LatentVec cfg.latentDim
  behaviorProb : UnitProb
  optionTargetProbs : Vector UnitProb cfg.optionCount
  optionContinuations : Vector UnitProb cfg.optionCount
  gvfTargetProbs : Vector UnitProb cfg.gvfCount
  externalCumulants : Vector LatentScalar cfg.gvfCount
  nextTrack : OptionTrack
  nextTrackValid : nextTrack.Valid cfg.optionCount

def predictTransitionCosted {cfg : ModelConfig} (state : LatentModelState cfg)
    (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) :
    ModelCosted (TransitionPrediction cfg.latentDim) :=
  (state.transitions.get action).predictCosted z

theorem predictTransitionCosted_within {cfg : ModelConfig} (state : LatentModelState cfg)
    (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) (κ : CostsOf ModelSite) :
    (predictTransitionCosted state z action).Within κ
      (transitionPredictWork cfg.latentDim κ) :=
  (state.transitions.get action).predictCosted_within z κ

def predictOptionCosted {cfg : ModelConfig} (state : LatentModelState cfg)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) :
    ModelCosted (OptionPrediction cfg.latentDim) :=
  (state.options.get opt).predictCosted z action

theorem predictOptionCosted_within {cfg : ModelConfig} (state : LatentModelState cfg)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount)
    (κ : CostsOf ModelSite) :
    (predictOptionCosted state opt z action).Within κ
      (optionPredictWork cfg.latentDim κ) :=
  (state.options.get opt).predictCosted_within z action κ

def stepCosted {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) : ModelCosted (LatentModelState cfg) := do
  let updatedSlice ← (state.transitions.get input.action).updateCosted
    cfg.stepSize input.prevLatent input.nextLatent input.reward
  let nextTransitions := state.transitions.set input.action.val updatedSlice input.action.isLt
  let nextOptions ← CostedWith.mapFinIdx state.options fun idx optModel bound =>
    let optIdx : Fin cfg.optionCount := ⟨idx, bound⟩
    optModel.updateCosted cfg.traceMode cfg.lambda cfg.stepSize
      (input.optionTargetProbs.get optIdx) input.behaviorProb
      (input.optionContinuations.get optIdx)
      input.prevLatent input.nextLatent input.action input.reward
  let nextGvfPreds ← CostedWith.mapVector (fun head => head.predictCosted input.nextLatent)
    state.gvfs
  let nextGvfs ← CostedWith.mapFinIdx state.gvfs fun idx head bound =>
    let gvfIdx : Fin cfg.gvfCount := ⟨idx, bound⟩
    let spec := cfg.gvfDag.get gvfIdx
    let rawCumulant := resolveCumulant gvfIdx spec.source input.nextLatent
      input.externalCumulants nextGvfPreds
    head.updateCosted spec.gamma cfg.stepSize cfg.traceMode cfg.lambda
      (input.gvfTargetProbs.get gvfIdx) input.behaviorProb
      input.prevLatent rawCumulant (nextGvfPreds.get gvfIdx)
  CostedWith.op .modelClose
    ⟨nextTransitions, nextOptions, nextGvfs, input.nextTrack, input.nextTrackValid,
      state.stepsApplied + 1⟩

def step {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) : LatentModelState cfg :=
  (stepCosted state input).val

theorem stepCosted_val {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) :
    (stepCosted state input).val = step state input := by rfl

@[expose] def modelStepWorkBound (cfg : ModelConfig) (κ : CostsOf ModelSite) : Nat :=
  transitionUpdateWork cfg.latentDim κ +
    (Library.mapFinIdx.work (κ .visit) cfg.optionCount
        (optionModelUpdateWork cfg.actionCount cfg.latentDim κ) +
      (Library.vectorMap.work (κ .visit) cfg.gvfCount (gvfPredictWork cfg.latentDim κ) +
        (Library.mapFinIdx.work (κ .visit) cfg.gvfCount (gvfHeadUpdateWork cfg.latentDim κ) +
          κ .modelClose)))

theorem stepCosted_within {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) (κ : CostsOf ModelSite) :
    (stepCosted state input).Within κ (modelStepWorkBound cfg κ) := by
  unfold stepCosted modelStepWorkBound
  refine CostedWith.bind_within_all
    ((state.transitions.get input.action).updateCosted_within
      cfg.stepSize input.prevLatent input.nextLatent input.reward κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.mapFinIdx_within fun idx =>
      (state.options.get idx).updateCosted_within cfg.traceMode cfg.lambda cfg.stepSize
        (input.optionTargetProbs.get idx) input.behaviorProb
        (input.optionContinuations.get idx)
        input.prevLatent input.nextLatent input.action input.reward κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.mapVector_within fun head _ => head.predictCosted_within input.nextLatent κ)
    fun nextPreds => ?_
  exact CostedWith.bind_within_all
    (CostedWith.mapFinIdx_within fun idx =>
      (state.gvfs.get idx).updateCosted_within (cfg.gvfDag.get idx).gamma cfg.stepSize
        cfg.traceMode cfg.lambda (input.gvfTargetProbs.get idx) input.behaviorProb
        input.prevLatent _ (nextPreds.get idx) κ)
    fun _ => CostedWith.op_within .modelClose _ κ

theorem step_track_eq {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) :
    (step state input).track = input.nextTrack := by
  simp [step, stepCosted, CostedWith.bind_val, CostedWith.op_val]

theorem step_stepsApplied_eq {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) :
    (step state input).stepsApplied = state.stepsApplied + 1 := by
  simp [step, stepCosted, CostedWith.bind_val, CostedWith.op_val]

theorem step_option_lastTraceCoeff {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) (opt : Fin cfg.optionCount) :
    ((step state input).options.get opt).lastTraceCoeff =
      offPolicyTraceWeight cfg.traceMode cfg.lambda
        (input.optionTargetProbs.get opt) input.behaviorProb := by
  simp [step, stepCosted, CostedWith.bind_val, CostedWith.mapFinIdx_val, CostedWith.op_val,
    OptionModel.updateCosted, Vector.get]
  rfl

theorem step_gvf_prediction_eq {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) (idx : Fin cfg.gvfCount) :
    ((step state input).gvfs.get idx).prediction =
      (state.gvfs.get idx).predict input.nextLatent := by
  simp [step, stepCosted, CostedWith.bind_val, CostedWith.mapFinIdx_val, CostedWith.mapVector_val,
    CostedWith.op_val, GvfHeadState.updateCosted, GvfHeadState.predict, Vector.get]
  rfl

theorem step_gvf_notPosTarget_noWeightUpdate {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) (idx : Fin cfg.gvfCount)
    (hZeroTarget : Binary32.zero.less (input.gvfTargetProbs.get idx).value = false) :
    let updated := (step state input).gvfs.get idx
    updated.weights = (state.gvfs.get idx).weights ∧
      updated.bias = (state.gvfs.get idx).bias ∧
      updated.trace = Vector.replicate cfg.latentDim zeroTrace := by
  let rawCumulant := resolveCumulant idx (cfg.gvfDag.get idx).source input.nextLatent
    input.externalCumulants (state.gvfs.map fun h => (h.predictCosted input.nextLatent).val)
  let nextPred := ((state.gvfs.get idx).predictCosted input.nextLatent).val
  have hHead : (step state input).gvfs.get idx =
      ((state.gvfs.get idx).updateCosted (cfg.gvfDag.get idx).gamma cfg.stepSize
        cfg.traceMode cfg.lambda (input.gvfTargetProbs.get idx) input.behaviorProb
        input.prevLatent rawCumulant nextPred).val := by
    simp [step, stepCosted, CostedWith.bind_val, CostedWith.mapFinIdx_val,
      CostedWith.mapVector_val, CostedWith.op_val, Vector.get, rawCumulant, nextPred]
    rfl
  dsimp only
  rw [hHead]
  have hRes := (state.gvfs.get idx).updateCosted_notPosTarget_noWeightUpdate
    (cfg.gvfDag.get idx).gamma cfg.stepSize cfg.traceMode cfg.lambda
    (input.gvfTargetProbs.get idx) input.behaviorProb hZeroTarget input.prevLatent
    rawCumulant nextPred
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1⟩

private theorem optionModelSlice_update_trace_zero_eff {d : Nat} (slice : OptionModelSlice d)
    (gamma : StrictDiscount) (stepSize traceCoeff : UnitProb)
    (prevLatent nextLatent : LatentVec d) (reward : ModelReward) (contTarget : UnitProb)
    (hZeroEff : (Binary32.zero.less gamma.value && Binary32.zero.less contTarget.value) = false)
    (coord : Fin d) :
    ((slice.updateCosted gamma stepSize traceCoeff prevLatent nextLatent reward contTarget).val.trace.get
      coord) = zeroTrace := by
  simp [OptionModelSlice.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val,
    Vector.get, cutTraceOnEffGamma_zero_eff gamma contTarget _ hZeroEff]

private theorem optionModelSlice_decay_trace_zero_eff {d : Nat} (slice : OptionModelSlice d)
    (gamma : StrictDiscount) (traceCoeff contTarget : UnitProb)
    (hZeroEff : (Binary32.zero.less gamma.value && Binary32.zero.less contTarget.value) = false)
    (coord : Fin d) :
    ((slice.decayAndCutTraceCosted gamma traceCoeff contTarget).val.trace.get coord) = zeroTrace := by
  simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.op_val, Vector.get, cutTraceOnEffGamma_zero_eff gamma contTarget _ hZeroEff]

private theorem step_option_get {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) (opt : Fin cfg.optionCount) :
    (step state input).options.get opt =
      ((state.options.get opt).updateCosted cfg.traceMode cfg.lambda cfg.stepSize
        (input.optionTargetProbs.get opt) input.behaviorProb
        (input.optionContinuations.get opt)
        input.prevLatent input.nextLatent input.action input.reward).val := by
  simp [step, stepCosted, CostedWith.bind_val, CostedWith.mapFinIdx_val, CostedWith.op_val,
    Vector.get]
  rfl

private theorem optionModel_update_slice_get {d actionCount : Nat}
    (optModel : OptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb contTarget : UnitProb)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    ((optModel.updateCosted mode lambda stepSize piProb muProb contTarget
        prevLatent nextLatent action reward).val.slices.get a) =
      if a.val = action.val then
        ((optModel.slices.get a).updateCosted optModel.gamma stepSize
          (offPolicyTraceWeight mode lambda piProb muProb)
          prevLatent nextLatent reward contTarget).val
      else
        ((optModel.slices.get a).decayAndCutTraceCosted optModel.gamma
          (offPolicyTraceWeight mode lambda piProb muProb) contTarget).val := by
  simp [OptionModel.updateCosted, CostedWith.bind_val, CostedWith.mapFinIdx_val,
    CostedWith.ite_val, CostedWith.op_val, Vector.get]
  rfl

theorem step_option_effGamma_zero_cuts_all_action_traces {cfg : ModelConfig}
    (state : LatentModelState cfg) (input : ModelTransitionInput cfg)
    (opt : Fin cfg.optionCount)
    (hZeroEff : (Binary32.zero.less (state.options.get opt).gamma.value &&
      Binary32.zero.less (input.optionContinuations.get opt).value) = false)
    (a : Fin cfg.actionCount) (coord : Fin cfg.latentDim) :
    ((((step state input).options.get opt).slices.get a).trace.get coord) = zeroTrace := by
  rw [step_option_get, optionModel_update_slice_get]
  split
  · exact optionModelSlice_update_trace_zero_eff _ _ _ _ _ _ _ _ hZeroEff coord
  · exact optionModelSlice_decay_trace_zero_eff _ _ _ _ hZeroEff coord

theorem step_option_terminal_cuts_all_action_traces {cfg : ModelConfig}
    (state : LatentModelState cfg) (input : ModelTransitionInput cfg)
    (opt : Fin cfg.optionCount) (hTerm : input.optionContinuations.get opt = zeroUnit)
    (a : Fin cfg.actionCount) (coord : Fin cfg.latentDim) :
    ((((step state input).options.get opt).slices.get a).trace.get coord) = zeroTrace := by
  apply step_option_effGamma_zero_cuts_all_action_traces state input opt _ a coord
  have hNotLess : Binary32.zero.less zeroUnit.value = false := by decide
  rw [hTerm, hNotLess, Bool.and_false]

theorem step_option_terminal_cuts_trace {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) (opt : Fin cfg.optionCount)
    (hTerm : input.optionContinuations.get opt = zeroUnit) (coord : Fin cfg.latentDim) :
    ((((step state input).options.get opt).slices.get input.action).trace.get coord) = zeroTrace :=
  step_option_terminal_cuts_all_action_traces state input opt hTerm input.action coord

theorem step_option_nontaken_slice_decays_trace {cfg : ModelConfig}
    (state : LatentModelState cfg) (input : ModelTransitionInput cfg)
    (opt : Fin cfg.optionCount) (a : Fin cfg.actionCount) (hNe : a ≠ input.action) :
    let prevSlice := (state.options.get opt).slices.get a
    let nextSlice := ((step state input).options.get opt).slices.get a
    let traceCoeff := offPolicyTraceWeight cfg.traceMode cfg.lambda
      (input.optionTargetProbs.get opt) input.behaviorProb
    nextSlice.rewardWeights = prevSlice.rewardWeights ∧
      nextSlice.rewardBias = prevSlice.rewardBias ∧
      nextSlice.contWeights = prevSlice.contWeights ∧
      nextSlice.contBias = prevSlice.contBias ∧
      nextSlice.outcomeDiag = prevSlice.outcomeDiag ∧
      nextSlice.outcomeBias = prevSlice.outcomeBias ∧
      (∀ coord : Fin cfg.latentDim,
        nextSlice.trace.get coord =
          cutTraceOnEffGamma (state.options.get opt).gamma (input.optionContinuations.get opt)
            (decayTraceEntry (state.options.get opt).gamma traceCoeff
              (prevSlice.trace.get coord))) := by
  have hNeVal : a.val ≠ input.action.val := fun h => hNe (Fin.ext h)
  dsimp only
  rw [step_option_get, optionModel_update_slice_get, ite_eq_right hNeVal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.op_val]
  · simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.op_val]
  · simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.op_val]
  · simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.op_val]
  · simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.op_val]
  · simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.op_val]
  · intro coord
    simp [OptionModelSlice.decayAndCutTraceCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.op_val, Vector.get]
    rfl

@[expose] def bounded32Format (range : Interval32) : Checkpoint.Format (Bounded32 range) :=
  Checkpoint.binary32Codec.format.filterMap (Bounded32.admit range) Bounded32.value

@[expose] def bounded32Format_boundedExact (range : Interval32) : (bounded32Format range).BoundedExact :=
  Checkpoint.Format.filterMapRange32_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical)
    range.lower.bits range.upper.bits
    (fun value => Bounded32.admit_self value)
    (fun raw value h => (Bounded32.admit_exact range raw value h).1)

@[expose] def modelWeightFormat : Checkpoint.Format ModelWeight := bounded32Format weightRange
@[expose] def modelWeightFormat_boundedExact : modelWeightFormat.BoundedExact := bounded32Format_boundedExact weightRange
theorem modelWeightFormat_maxBytes : modelWeightFormat_boundedExact.bounds.maxBytes = 4 := by
  unfold modelWeightFormat_boundedExact bounded32Format_boundedExact; rfl
@[expose] def modelTraceFormat : Checkpoint.Format ModelTrace := bounded32Format traceRange
@[expose] def modelTraceFormat_boundedExact : modelTraceFormat.BoundedExact := bounded32Format_boundedExact traceRange
@[expose] def unitProbFormat : Checkpoint.Format UnitProb := bounded32Format Acorn.Poly.unitInterval
@[expose] def unitProbFormat_boundedExact : unitProbFormat.BoundedExact := bounded32Format_boundedExact Acorn.Poly.unitInterval
@[expose] def strictDiscountFormat : Checkpoint.Format StrictDiscount := bounded32Format strictDiscountRange
@[expose] def strictDiscountFormat_boundedExact : strictDiscountFormat.BoundedExact := bounded32Format_boundedExact strictDiscountRange
@[expose] def latentScalarFormat : Checkpoint.Format LatentScalar := bounded32Format Acorn.Poly.unitSigned
@[expose] def latentScalarFormat_boundedExact : latentScalarFormat.BoundedExact := bounded32Format_boundedExact Acorn.Poly.unitSigned
theorem latentScalarFormat_maxBytes : latentScalarFormat_boundedExact.bounds.maxBytes = 4 := by
  unfold latentScalarFormat_boundedExact bounded32Format_boundedExact; rfl
@[expose] def validOptionTrackFormat (optionCount : Nat) :
    Checkpoint.Format { t : OptionTrack // t.Valid optionCount } :=
  (Checkpoint.Format.unit.sum
    ((Checkpoint.Format.fin 4 optionCount).sum (Checkpoint.Format.fin 4 optionCount))).map
    (fun raw =>
      match raw with
      | .inl () => ⟨.idle, trivial⟩
      | .inr (.inl opt) => ⟨.executing opt.val, opt.isLt⟩
      | .inr (.inr opt) => ⟨.following opt.val, opt.isLt⟩)
    (fun stored =>
      match stored with
      | ⟨.idle, _⟩ => .inl ()
      | ⟨.executing opt, h⟩ => .inr (.inl ⟨opt, h⟩)
      | ⟨.following opt, h⟩ => .inr (.inr ⟨opt, h⟩))
@[expose] def validOptionTrackFormat_boundedExact (optionCount : Nat) (hFits : optionCount ≤ 256 ^ 4) :
    (validOptionTrackFormat optionCount).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.sum_boundedExact (Checkpoint.Format.unit_boundedExact.named 1)
      (Checkpoint.Format.sum_boundedExact
        ((Checkpoint.Format.fin_boundedExact 4 optionCount hFits).named 2)
        ((Checkpoint.Format.fin_boundedExact 4 optionCount hFits).named 3)))
    (fun stored => by
      rcases stored with ⟨t, ht⟩
      cases t <;> rfl)
    (fun raw => by
      rcases raw with ⟨⟩ | ⟨opt⟩ | ⟨opt⟩ <;> rfl)
    0x4f5054545241434b
theorem validOptionTrackFormat_maxBytes (optionCount : Nat) (hFits : optionCount ≤ 256 ^ 4) :
    (validOptionTrackFormat_boundedExact optionCount hFits).bounds.maxBytes = 6 := by
  unfold validOptionTrackFormat_boundedExact; rfl
@[expose] def transitionSliceFormat (d : Nat) : Checkpoint.Format (TransitionSlice d) :=
  ((modelWeightFormat.vector d).pair
    ((modelWeightFormat.vector d).pair
      ((modelWeightFormat.vector d).pair
        ((modelWeightFormat.vector d).pair
          ((modelWeightFormat.vector d).pair modelWeightFormat))))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1, raw.2.2.2.2.2⟩)
    (fun s => (s.diagWeights, (s.rankIn, (s.rankOut, (s.bias, (s.rewardWeights, s.rewardBias))))))
@[expose] def transitionSliceFormat_boundedExact (d : Nat) : (transitionSliceFormat d).BoundedExact :=
  let wVec := Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (wVec.named 1)
      (Checkpoint.Format.pair_boundedExact (wVec.named 2)
        (Checkpoint.Format.pair_boundedExact (wVec.named 3)
          (Checkpoint.Format.pair_boundedExact (wVec.named 4)
            (Checkpoint.Format.pair_boundedExact (wVec.named 5)
              (modelWeightFormat_boundedExact.named 6))))))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨a, b, c, e, f, g⟩; rfl)
    0x5452414e534c4331
theorem transitionSliceFormat_maxBytes (d : Nat) :
    (transitionSliceFormat_boundedExact d).bounds.maxBytes = 20 * d + 4 := by
  simp only [transitionSliceFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.repeatCount,
    modelWeightFormat_maxBytes]
  omega
@[expose] def optionModelSliceFormat (d : Nat) : Checkpoint.Format (OptionModelSlice d) :=
  ((modelWeightFormat.vector d).pair
    (modelWeightFormat.pair
      ((modelWeightFormat.vector d).pair
        (modelWeightFormat.pair
          ((modelWeightFormat.vector d).pair
            ((modelWeightFormat.vector d).pair (modelTraceFormat.vector d))))))).map
    (fun raw =>
      ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1, raw.2.2.2.2.2.1, raw.2.2.2.2.2.2⟩)
    (fun s =>
      (s.rewardWeights, (s.rewardBias, (s.contWeights, (s.contBias,
        (s.outcomeDiag, (s.outcomeBias, s.trace)))))))
@[expose] def optionModelSliceFormat_boundedExact (d : Nat) : (optionModelSliceFormat d).BoundedExact :=
  let wVec := Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d
  let tVec := Checkpoint.Format.vector_boundedExact modelTraceFormat_boundedExact d
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (wVec.named 1)
      (Checkpoint.Format.pair_boundedExact (modelWeightFormat_boundedExact.named 2)
        (Checkpoint.Format.pair_boundedExact (wVec.named 3)
          (Checkpoint.Format.pair_boundedExact (modelWeightFormat_boundedExact.named 4)
            (Checkpoint.Format.pair_boundedExact (wVec.named 5)
              (Checkpoint.Format.pair_boundedExact (wVec.named 6) (tVec.named 7)))))))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨a, b, c, e, f, g, h⟩; rfl)
    0x4f5054534c433031
@[expose] def optionModelFormat (d actionCount : Nat) : Checkpoint.Format (OptionModel d actionCount) :=
  (strictDiscountFormat.pair
    (((optionModelSliceFormat d).vector actionCount).pair unitProbFormat)).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2⟩)
    (fun m => (m.gamma, (m.slices, m.lastTraceCoeff)))
@[expose] def optionModelFormat_boundedExact (d actionCount : Nat) :
    (optionModelFormat d actionCount).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (strictDiscountFormat_boundedExact.named 1)
      (Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact (optionModelSliceFormat_boundedExact d)
          actionCount).named 2)
        (unitProbFormat_boundedExact.named 3)))
    (fun m => by cases m; rfl)
    (fun raw => by rcases raw with ⟨a, b, c⟩; rfl)
    0x4f50544d4f443031
@[expose] def gvfHeadStateFormat (d : Nat) : Checkpoint.Format (GvfHeadState d) :=
  ((modelWeightFormat.vector d).pair
    (modelWeightFormat.pair
      ((modelTraceFormat.vector d).pair latentScalarFormat))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun h => (h.weights, (h.bias, (h.trace, h.prediction))))
@[expose] def gvfHeadStateFormat_boundedExact (d : Nat) : (gvfHeadStateFormat d).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d).named 1)
      (Checkpoint.Format.pair_boundedExact (modelWeightFormat_boundedExact.named 2)
        (Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.vector_boundedExact modelTraceFormat_boundedExact d).named 3)
          (latentScalarFormat_boundedExact.named 4))))
    (fun h => by cases h; rfl)
    (fun raw => by rcases raw with ⟨a, b, c, e⟩; rfl)
    0x4756464845414431
theorem gvfHeadStateFormat_maxBytes (d : Nat) :
    (gvfHeadStateFormat_boundedExact d).bounds.maxBytes = 8 * d + 8 := by
  have hTr : modelTraceFormat_boundedExact.bounds.maxBytes = 4 := rfl
  simp only [gvfHeadStateFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.repeatCount,
    modelWeightFormat_maxBytes, latentScalarFormat_maxBytes, hTr]
  omega
@[expose] def latentModelStateFormat (cfg : ModelConfig) : Checkpoint.Format (LatentModelState cfg) :=
  (((transitionSliceFormat cfg.latentDim).vector cfg.actionCount).pair
    (((optionModelFormat cfg.latentDim cfg.actionCount).vector cfg.optionCount).pair
      (((gvfHeadStateFormat cfg.latentDim).vector cfg.gvfCount).pair
        ((validOptionTrackFormat cfg.optionCount).pair Checkpoint.u64Codec.format)))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1.val, raw.2.2.2.1.property, raw.2.2.2.2⟩)
    (fun s => (s.transitions, (s.options, (s.gvfs, (⟨s.track, s.trackValid⟩, s.stepsApplied)))))
@[expose] def latentModelStateFormat_boundedExact (cfg : ModelConfig) :
    (latentModelStateFormat cfg).BoundedExact :=
  have hOptFits : cfg.optionCount ≤ 256 ^ 4 :=
    Nat.le_trans cfg.optionCountBound (by decide)
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact
        (transitionSliceFormat_boundedExact cfg.latentDim) cfg.actionCount).named 1)
      (Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact
          (optionModelFormat_boundedExact cfg.latentDim cfg.actionCount) cfg.optionCount).named 2)
        (Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.vector_boundedExact
            (gvfHeadStateFormat_boundedExact cfg.latentDim) cfg.gvfCount).named 3)
          (Checkpoint.Format.pair_boundedExact
            ((validOptionTrackFormat_boundedExact cfg.optionCount hOptFits).named 4)
            ((Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical).named 5)))))
    (fun s => by cases s; rfl)
    (fun raw => by
      rcases raw with ⟨tr, opts, gvfs, ⟨trk, htrk⟩, steps⟩
      rfl)
    0x4c41544d4f445354
end Acorn.V2.LatentActionModel
