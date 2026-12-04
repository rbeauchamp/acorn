module

public import AcornContracts.Arithmetic
public import AcornContracts.Conversion
public import AcornContracts.Cost
public import AcornContracts.Envelope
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
  if !(Binary32.zero.less muProb.value) then
    zeroUnit
  else
    let ratio64 := (Conversion.widen piProb.value).div (Conversion.widen muProb.value)
    let clipped64 := if binary64One.less ratio64 then binary64One else ratio64
    let raw := Conversion.narrow ((Conversion.widen lambda.value).mul clipped64)
    Bounded32.project Acorn.Poly.unitInterval raw

@[expose] def treeBackupWeight (lambda piProb : UnitProb) : UnitProb :=
  let raw := Conversion.narrow
    ((Conversion.widen lambda.value).mul (Conversion.widen piProb.value))
  Bounded32.project Acorn.Poly.unitInterval raw

@[expose] def offPolicyTraceWeight (mode : OffPolicyTraceMode)
    (lambda piProb muProb : UnitProb) : UnitProb :=
  match mode with
  | .retrace => retraceWeight lambda piProb muProb
  | .treeBackup => treeBackupWeight lambda piProb

@[expose] def updateTraceEntry (gamma : StrictDiscount) (traceCoeff : UnitProb)
    (prevTrace : ModelTrace) (feature : LatentScalar) : ModelTrace :=
  let decay64 := (Conversion.widen gamma.value).mul (Conversion.widen traceCoeff.value)
  let next64 := (decay64.mul (Conversion.widen prevTrace.value)).add (Conversion.widen feature.value)
  Bounded32.project traceRange (Conversion.narrow next64)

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

def dotProductWide {d : Nat} (weights : Vector ModelWeight d) (z : LatentVec d) : Binary64 :=
  (dotProductWideCosted weights z).val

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

def affineWide {d : Nat} (weights : Vector ModelWeight d) (bias : ModelWeight)
    (z : LatentVec d) : Binary64 :=
  (affineWideCosted weights bias z).val

@[expose] def affineWideWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  dotProductWideWork d κ + κ .macWide

theorem affineWideCosted_within {d : Nat} (weights : Vector ModelWeight d) (bias : ModelWeight)
    (z : LatentVec d) (κ : CostsOf ModelSite) :
    (affineWideCosted weights bias z).Within κ (affineWideWork d κ) := by
  unfold affineWideCosted affineWideWork
  exact CostedWith.bind_within_all (dotProductWideCosted_within weights z κ) fun _ =>
    CostedWith.op_within .macWide _ κ

def updateWeight64 (stepSize : UnitProb) (err64 : Binary64) (weight : ModelWeight)
    (dir : Binary32) : ModelWeight :=
  let delta64 := ((Conversion.widen stepSize.value).mul err64).mul (Conversion.widen dir)
  let next64 := (Conversion.widen weight.value).add delta64
  Bounded32.project weightRange (Conversion.narrow next64)

def updateBias64 (stepSize : UnitProb) (err64 : Binary64) (bias : ModelWeight) : ModelWeight :=
  let delta64 := (Conversion.widen stepSize.value).mul err64
  let next64 := (Conversion.widen bias.value).add delta64
  Bounded32.project weightRange (Conversion.narrow next64)

structure TransitionSlice (d : Nat) where
  diagWeights : Vector ModelWeight d
  rankIn : Vector ModelWeight d
  rankOut : Vector ModelWeight d
  bias : Vector ModelWeight d
  rewardWeights : Vector ModelWeight d
  rewardBias : ModelWeight
  deriving DecidableEq

def TransitionSlice.initial (d : Nat) : TransitionSlice d where
  diagWeights := Vector.replicate d zeroWeight
  rankIn := Vector.replicate d zeroWeight
  rankOut := Vector.replicate d zeroWeight
  bias := Vector.replicate d zeroWeight
  rewardWeights := Vector.replicate d zeroWeight
  rewardBias := zeroWeight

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

def TransitionSlice.predict {d : Nat} (slice : TransitionSlice d) (z : LatentVec d) :
    TransitionPrediction d :=
  (slice.predictCosted z).val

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
    CostedWith.op .traceUpdate (cutTraceOnTermination contTarget (activeTrace.get idx))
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

def OptionModel.predict {d actionCount : Nat} (optModel : OptionModel d actionCount)
    (z : LatentVec d) (action : Fin actionCount) : OptionPrediction d :=
  (optModel.predictCosted z action).val

def OptionModel.updateCosted {d actionCount : Nat} (optModel : OptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb contTarget : UnitProb)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward) :
    ModelCosted (OptionModel d actionCount) := do
  let traceCoeff := offPolicyTraceWeight mode lambda piProb muProb
  let updatedSlice ← (optModel.slices.get action).updateCosted
    optModel.gamma stepSize traceCoeff prevLatent nextLatent reward contTarget
  CostedWith.op .optionStep
    { optModel with
      slices := optModel.slices.set action.val updatedSlice action.isLt
      lastTraceCoeff := traceCoeff }

@[expose] def optionModelUpdateWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  optionSliceUpdateWork d κ + κ .optionStep

theorem OptionModel.updateCosted_within {d actionCount : Nat}
    (optModel : OptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb contTarget : UnitProb)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (κ : CostsOf ModelSite) :
    (optModel.updateCosted mode lambda stepSize piProb muProb contTarget
      prevLatent nextLatent action reward).Within κ (optionModelUpdateWork d κ) := by
  unfold OptionModel.updateCosted optionModelUpdateWork
  exact CostedWith.bind_within_all
    ((optModel.slices.get action).updateCosted_within optModel.gamma stepSize _
      prevLatent nextLatent reward contTarget κ)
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
    (gamma : StrictDiscount) (stepSize : UnitProb) (traceCoeff : UnitProb)
    (prevLatent : LatentVec d) (rawCumulant nextPred : LatentScalar) :
    ModelCosted (GvfHeadState d) := do
  let prevPred ← head.predictCosted prevLatent
  let target := normalizedGvfTarget gamma rawCumulant nextPred
  let delta64 := (Conversion.widen target.value).sub (Conversion.widen prevPred.value)
  let newTrace ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .traceUpdate
      (updateTraceEntry gamma traceCoeff (head.trace.get idx) (prevLatent.get idx))
  let newWeights ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .weightUpdate
      (updateWeight64 stepSize delta64 (head.weights.get idx) (newTrace.get idx).value)
  let newBias ← CostedWith.op .weightUpdate (updateBias64 stepSize delta64 head.bias)
  CostedWith.op .gvfEval ⟨newWeights, newBias, newTrace, nextPred⟩

@[expose] def gvfHeadUpdateWork (d : Nat) (κ : CostsOf ModelSite) : Nat :=
  gvfPredictWork d κ +
    (Library.ofFn.work (κ .visit) d (κ .traceUpdate) +
      (Library.ofFn.work (κ .visit) d (κ .weightUpdate) +
        (κ .weightUpdate + κ .gvfEval)))

theorem GvfHeadState.updateCosted_within {d : Nat} (head : GvfHeadState d)
    (gamma : StrictDiscount) (stepSize : UnitProb) (traceCoeff : UnitProb)
    (prevLatent : LatentVec d) (rawCumulant nextPred : LatentScalar) (κ : CostsOf ModelSite) :
    (head.updateCosted gamma stepSize traceCoeff prevLatent rawCumulant nextPred).Within κ
      (gvfHeadUpdateWork d κ) := by
  unfold GvfHeadState.updateCosted gvfHeadUpdateWork
  refine CostedWith.bind_within_all (head.predictCosted_within prevLatent κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceUpdate _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) fun _ => ?_
  exact CostedWith.bind_within_all (CostedWith.op_within .weightUpdate _ κ) fun _ =>
    CostedWith.op_within .gvfEval _ κ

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

def predictTransition {cfg : ModelConfig} (state : LatentModelState cfg)
    (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) :
    TransitionPrediction cfg.latentDim :=
  (predictTransitionCosted state z action).val

theorem predictTransitionCosted_within {cfg : ModelConfig} (state : LatentModelState cfg)
    (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) (κ : CostsOf ModelSite) :
    (predictTransitionCosted state z action).Within κ
      (transitionPredictWork cfg.latentDim κ) :=
  (state.transitions.get action).predictCosted_within z κ

def predictOptionCosted {cfg : ModelConfig} (state : LatentModelState cfg)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) :
    ModelCosted (OptionPrediction cfg.latentDim) :=
  (state.options.get opt).predictCosted z action

def predictOption {cfg : ModelConfig} (state : LatentModelState cfg)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) :
    OptionPrediction cfg.latentDim :=
  (predictOptionCosted state opt z action).val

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
    let traceCoeff := offPolicyTraceWeight cfg.traceMode cfg.lambda
      (input.gvfTargetProbs.get gvfIdx) input.behaviorProb
    head.updateCosted spec.gamma cfg.stepSize traceCoeff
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

theorem predictTransitionCosted_val {cfg : ModelConfig} (state : LatentModelState cfg)
    (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) :
    (predictTransitionCosted state z action).val = predictTransition state z action := by rfl

theorem predictOptionCosted_val {cfg : ModelConfig} (state : LatentModelState cfg)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) (action : Fin cfg.actionCount) :
    (predictOptionCosted state opt z action).val = predictOption state opt z action := by rfl

@[expose] def modelStepWorkBound (cfg : ModelConfig) (κ : CostsOf ModelSite) : Nat :=
  transitionUpdateWork cfg.latentDim κ +
    (Library.mapFinIdx.work (κ .visit) cfg.optionCount (optionModelUpdateWork cfg.latentDim κ) +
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
      (state.gvfs.get idx).updateCosted_within (cfg.gvfDag.get idx).gamma cfg.stepSize _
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

private theorem optionModelSlice_update_trace_zero {d : Nat} (slice : OptionModelSlice d)
    (gamma : StrictDiscount) (stepSize traceCoeff : UnitProb)
    (prevLatent nextLatent : LatentVec d) (reward : ModelReward) (coord : Fin d) :
    ((slice.updateCosted gamma stepSize traceCoeff prevLatent nextLatent reward zeroUnit).val.trace.get
      coord) = zeroTrace := by
  simp [OptionModelSlice.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val,
    Vector.get, cutTraceOnTermination_zero]

theorem step_option_terminal_cuts_trace {cfg : ModelConfig} (state : LatentModelState cfg)
    (input : ModelTransitionInput cfg) (opt : Fin cfg.optionCount)
    (hTerm : input.optionContinuations.get opt = zeroUnit) (coord : Fin cfg.latentDim) :
    ((((step state input).options.get opt).slices.get input.action).trace.get coord) = zeroTrace := by
  have hOpt : (step state input).options.get opt =
      ((state.options.get opt).updateCosted cfg.traceMode cfg.lambda cfg.stepSize
        (input.optionTargetProbs.get opt) input.behaviorProb
        (input.optionContinuations.get opt)
        input.prevLatent input.nextLatent input.action input.reward).val := by
    simp [step, stepCosted, CostedWith.bind_val, CostedWith.mapFinIdx_val, CostedWith.op_val,
      Vector.get]
    rfl
  rw [hOpt, hTerm]
  have hSlice : (((state.options.get opt).updateCosted cfg.traceMode cfg.lambda cfg.stepSize
        (input.optionTargetProbs.get opt) input.behaviorProb zeroUnit
        input.prevLatent input.nextLatent input.action input.reward).val.slices.get input.action) =
      (((state.options.get opt).slices.get input.action).updateCosted
        (state.options.get opt).gamma cfg.stepSize
        (offPolicyTraceWeight cfg.traceMode cfg.lambda
          (input.optionTargetProbs.get opt) input.behaviorProb)
        input.prevLatent input.nextLatent input.reward zeroUnit).val := by
    simp [OptionModel.updateCosted, CostedWith.bind_val, CostedWith.op_val, Vector.get]
    exact Array.getElem_set_self _
  rw [hSlice]
  exact optionModelSlice_update_trace_zero _ _ _ _ _ _ _ coord

def bounded32Format (range : Interval32) : Checkpoint.Format (Bounded32 range) :=
  Checkpoint.binary32Codec.format.filterMap (Bounded32.admit range) Bounded32.value

def bounded32Format_boundedExact (range : Interval32) : (bounded32Format range).BoundedExact :=
  Checkpoint.Format.filterMap_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical)
    (fun value => Bounded32.admit_self value)
    (fun raw value h => (Bounded32.admit_exact range raw value h).1)

def modelWeightFormat : Checkpoint.Format ModelWeight :=
  bounded32Format weightRange

def modelWeightFormat_boundedExact : modelWeightFormat.BoundedExact :=
  bounded32Format_boundedExact weightRange

def modelTraceFormat : Checkpoint.Format ModelTrace :=
  bounded32Format traceRange

def modelTraceFormat_boundedExact : modelTraceFormat.BoundedExact :=
  bounded32Format_boundedExact traceRange

def unitProbFormat : Checkpoint.Format UnitProb :=
  bounded32Format Acorn.Poly.unitInterval

def unitProbFormat_boundedExact : unitProbFormat.BoundedExact :=
  bounded32Format_boundedExact Acorn.Poly.unitInterval

def strictDiscountFormat : Checkpoint.Format StrictDiscount :=
  bounded32Format strictDiscountRange

def strictDiscountFormat_boundedExact : strictDiscountFormat.BoundedExact :=
  bounded32Format_boundedExact strictDiscountRange

def latentScalarFormat : Checkpoint.Format LatentScalar :=
  bounded32Format Acorn.Poly.unitSigned

def latentScalarFormat_boundedExact : latentScalarFormat.BoundedExact :=
  bounded32Format_boundedExact Acorn.Poly.unitSigned

def validOptionTrackFormat (optionCount : Nat) :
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

def validOptionTrackFormat_boundedExact (optionCount : Nat) (hFits : optionCount ≤ 256 ^ 4) :
    (validOptionTrackFormat optionCount).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.sum_boundedExact Checkpoint.Format.unit_boundedExact
      (Checkpoint.Format.sum_boundedExact
        (Checkpoint.Format.fin_boundedExact 4 optionCount hFits)
        (Checkpoint.Format.fin_boundedExact 4 optionCount hFits)))
    (fun stored => by
      rcases stored with ⟨t, ht⟩
      cases t <;> rfl)
    (fun raw => by
      rcases raw with ⟨⟩ | ⟨opt⟩ | ⟨opt⟩ <;> rfl)

def transitionSliceFormat (d : Nat) : Checkpoint.Format (TransitionSlice d) :=
  ((modelWeightFormat.vector d).pair
    ((modelWeightFormat.vector d).pair
      ((modelWeightFormat.vector d).pair
        ((modelWeightFormat.vector d).pair
          ((modelWeightFormat.vector d).pair modelWeightFormat))))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1, raw.2.2.2.2.2⟩)
    (fun s => (s.diagWeights, (s.rankIn, (s.rankOut, (s.bias, (s.rewardWeights, s.rewardBias))))))

def transitionSliceFormat_boundedExact (d : Nat) : (transitionSliceFormat d).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
        (Checkpoint.Format.pair_boundedExact
          (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
          (Checkpoint.Format.pair_boundedExact
            (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
            (Checkpoint.Format.pair_boundedExact
              (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
              modelWeightFormat_boundedExact)))))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨a, b, c, e, f, g⟩; rfl)

def optionModelSliceFormat (d : Nat) : Checkpoint.Format (OptionModelSlice d) :=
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

def optionModelSliceFormat_boundedExact (d : Nat) : (optionModelSliceFormat d).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
      (Checkpoint.Format.pair_boundedExact
        modelWeightFormat_boundedExact
        (Checkpoint.Format.pair_boundedExact
          (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
          (Checkpoint.Format.pair_boundedExact
            modelWeightFormat_boundedExact
            (Checkpoint.Format.pair_boundedExact
              (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
              (Checkpoint.Format.pair_boundedExact
                (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
                (Checkpoint.Format.vector_boundedExact modelTraceFormat_boundedExact d)))))))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨a, b, c, e, f, g, h⟩; rfl)

def optionModelFormat (d actionCount : Nat) : Checkpoint.Format (OptionModel d actionCount) :=
  (strictDiscountFormat.pair
    (((optionModelSliceFormat d).vector actionCount).pair unitProbFormat)).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2⟩)
    (fun m => (m.gamma, (m.slices, m.lastTraceCoeff)))

def optionModelFormat_boundedExact (d actionCount : Nat) :
    (optionModelFormat d actionCount).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact strictDiscountFormat_boundedExact
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.vector_boundedExact (optionModelSliceFormat_boundedExact d) actionCount)
        unitProbFormat_boundedExact))
    (fun m => by cases m; rfl)
    (fun raw => by rcases raw with ⟨a, b, c⟩; rfl)

def gvfHeadStateFormat (d : Nat) : Checkpoint.Format (GvfHeadState d) :=
  ((modelWeightFormat.vector d).pair
    (modelWeightFormat.pair
      ((modelTraceFormat.vector d).pair latentScalarFormat))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun h => (h.weights, (h.bias, (h.trace, h.prediction))))

def gvfHeadStateFormat_boundedExact (d : Nat) : (gvfHeadStateFormat d).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
      (Checkpoint.Format.pair_boundedExact
        modelWeightFormat_boundedExact
        (Checkpoint.Format.pair_boundedExact
          (Checkpoint.Format.vector_boundedExact modelTraceFormat_boundedExact d)
          latentScalarFormat_boundedExact)))
    (fun h => by cases h; rfl)
    (fun raw => by rcases raw with ⟨a, b, c, e⟩; rfl)

def latentModelStateFormat (cfg : ModelConfig) : Checkpoint.Format (LatentModelState cfg) :=
  (((transitionSliceFormat cfg.latentDim).vector cfg.actionCount).pair
    (((optionModelFormat cfg.latentDim cfg.actionCount).vector cfg.optionCount).pair
      (((gvfHeadStateFormat cfg.latentDim).vector cfg.gvfCount).pair
        ((validOptionTrackFormat cfg.optionCount).pair Checkpoint.u64Codec.format)))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1.val, raw.2.2.2.1.property, raw.2.2.2.2⟩)
    (fun s => (s.transitions, (s.options, (s.gvfs, (⟨s.track, s.trackValid⟩, s.stepsApplied)))))

def latentModelStateFormat_boundedExact (cfg : ModelConfig) :
    (latentModelStateFormat cfg).BoundedExact :=
  have hOptFits : cfg.optionCount ≤ 256 ^ 4 :=
    Nat.le_trans cfg.optionCountBound (by decide)
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact
        (transitionSliceFormat_boundedExact cfg.latentDim) cfg.actionCount)
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.vector_boundedExact
          (optionModelFormat_boundedExact cfg.latentDim cfg.actionCount) cfg.optionCount)
        (Checkpoint.Format.pair_boundedExact
          (Checkpoint.Format.vector_boundedExact
            (gvfHeadStateFormat_boundedExact cfg.latentDim) cfg.gvfCount)
          (Checkpoint.Format.pair_boundedExact
            (validOptionTrackFormat_boundedExact cfg.optionCount hOptFits)
            (Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical)))))
    (fun s => by cases s; rfl)
    (fun raw => by
      rcases raw with ⟨tr, opts, gvfs, ⟨trk, htrk⟩, steps⟩
      rfl)

end Acorn.V2.LatentActionModel
