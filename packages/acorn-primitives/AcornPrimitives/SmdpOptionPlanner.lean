module

public import AcornContracts.Arithmetic
public import AcornContracts.Conversion
public import AcornContracts.Cost
public import AcornContracts.Envelope
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornContracts.Portable
public import AcornPrimitives.AmortizedPlanner
public import AcornPrimitives.LatentActionModel

public section

namespace Acorn.V2.SmdpOptionPlanner

open Acorn.V2.LatentActionModel
open Acorn.V2.AmortizedPlanner

inductive SmdpSite where
  | visit
  | compare
  | read
  | model (site : ModelSite)
  | planner (site : PlannerSite)
  | gammaTauEval
  | outcomeEval
  | expectedBootstrap
  | smdpTarget
  | smdpSliceUpdate
  | smdpModelStep
  | bellmanEval
  | smdpBackupStep
  | trackStep
  | smdpChoose
  | smdpClose
  deriving DecidableEq

instance : CostSite SmdpSite where
  visit := .visit
  compare := .compare
  read := .read

abbrev SmdpCosted (α : Type) := CostedWith SmdpSite α

@[expose] def oneLatent : LatentScalar := ⟨.one, by decide⟩

@[expose] def optionDiscountRange (gamma : StrictDiscount) : Interval32 where
  lower := .zero
  upper := gamma.value
  lowerFinite := by decide
  upperFinite := gamma.legal.1
  ordered := gamma.legal.2.1

abbrev OptionDiscount (gamma : StrictDiscount) := Bounded32 (optionDiscountRange gamma)

@[expose] def zeroOptionDiscount (gamma : StrictDiscount) : OptionDiscount gamma :=
  ⟨.zero, ⟨by decide, Int.le_refl _, gamma.legal.2.1⟩⟩

@[expose] def fullOptionDiscount (gamma : StrictDiscount) : OptionDiscount gamma :=
  ⟨gamma.value, ⟨gamma.legal.1, gamma.legal.2.1, Int.le_refl _⟩⟩

@[expose] def OptionDiscount.toStrictDiscount {gamma : StrictDiscount}
    (d : OptionDiscount gamma) : StrictDiscount :=
  ⟨d.value, ⟨d.legal.1, d.legal.2.1, Int.le_trans d.legal.2.2 gamma.legal.2.2⟩⟩

@[expose] def OptionDiscount.ofStrictDiscount {gamma : StrictDiscount}
    (d : StrictDiscount) (hLe : d.value.key ≤ gamma.value.key) : OptionDiscount gamma :=
  ⟨d.value, ⟨d.legal.1, d.legal.2.1, hLe⟩⟩

theorem binary32_negate_magnitude (x : Binary32) : x.negate.magnitude = x.magnitude := by
  unfold Binary32.negate Binary32.magnitude
  have hMask : ((x.bits ^^^ 0x80000000) &&& 0x7fffffff) = (x.bits &&& 0x7fffffff) := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, UInt32.toNat_xor]
    have hXor : (x.bits.toNat ^^^ (0x80000000 : UInt32).toNat) &&& (0x7fffffff : UInt32).toNat =
        (x.bits.toNat &&& (0x7fffffff : UInt32).toNat) ^^^
          ((0x80000000 : UInt32).toNat &&& (0x7fffffff : UInt32).toNat) :=
      Nat.and_xor_distrib_right
    have hZero : (0x80000000 : UInt32).toNat &&& (0x7fffffff : UInt32).toNat = 0 := by decide
    rw [hXor, hZero, Nat.xor_zero]
  rw [hMask]

theorem binary32_negate_finite (x : Binary32) (h : x.Finite) : x.negate.Finite := by
  unfold Binary32.Finite at *
  rw [binary32_negate_magnitude]
  exact h

theorem binary32_negate_negative (x : Binary32) : x.negate.negative = !x.negative := by
  unfold Binary32.negate Binary32.negative
  have hBit : ((x.bits ^^^ 0x80000000) &&& 0x80000000) =
      ((x.bits &&& 0x80000000) ^^^ 0x80000000) := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, UInt32.toNat_xor]
    have hDist : (x.bits.toNat ^^^ (0x80000000 : UInt32).toNat) &&& (0x80000000 : UInt32).toNat =
        (x.bits.toNat &&& (0x80000000 : UInt32).toNat) ^^^
          ((0x80000000 : UInt32).toNat &&& (0x80000000 : UInt32).toNat) :=
      Nat.and_xor_distrib_right
    have hSelf : (0x80000000 : UInt32).toNat &&& (0x80000000 : UInt32).toNat =
        (0x80000000 : UInt32).toNat := by decide
    rw [hDist, hSelf]
  rw [hBit]
  have hCases : x.bits &&& 0x80000000 = 0 ∨ x.bits &&& 0x80000000 = 0x80000000 := by
    have hLe := Nat.and_le_right (n := x.bits.toNat) (m := (0x80000000 : UInt32).toNat)
    have hDiv : (x.bits.toNat &&& 2 ^ 31) % 2 ^ 31 = 0 := by
      rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
    have hVal : (0x80000000 : UInt32).toNat = 2 ^ 31 := by decide
    rw [← UInt32.toNat_inj, ← UInt32.toNat_inj]
    simp only [UInt32.toNat_and, UInt32.toNat_zero, hVal] at hLe ⊢
    omega
  rcases hCases with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

theorem binary32_negate_key (x : Binary32) : x.negate.key = -x.key := by
  rw [Binary32.key_eq_negative, Binary32.key_eq_negative, binary32_negate_negative,
    binary32_negate_magnitude]
  cases x.negative <;> simp

@[expose] def discountedCoordRange (bound : StrictDiscount) : Interval32 where
  lower := bound.value.negate
  upper := bound.value
  lowerFinite := binary32_negate_finite bound.value bound.legal.1
  upperFinite := bound.legal.1
  ordered := by
    rw [binary32_negate_key]
    have hNonneg : (0 : Int) ≤ bound.value.key := bound.legal.2.1
    omega

@[expose] def discountedCoordToLatent {bound : StrictDiscount}
    (x : Bounded32 (discountedCoordRange bound)) : LatentScalar :=
  ⟨x.value, by
    refine ⟨x.legal.1, ?_, ?_⟩
    · have hMax : bound.value.key ≤ (⟨0x3f7fc000⟩ : Binary32).key := bound.legal.2.2
      have hLo : -bound.value.key ≤ x.value.key := by
        have h := x.legal.2.1
        change bound.value.negate.key ≤ x.value.key at h
        rw [binary32_negate_key] at h
        exact h
      have hNegOne : (Acorn.Poly.unitSigned.lower).key = -(0x3f800000 : Int) := by decide
      have hMaxKey : (⟨0x3f7fc000⟩ : Binary32).key = (0x3f7fc000 : Int) := by decide
      omega
    · have hMax : bound.value.key ≤ (⟨0x3f7fc000⟩ : Binary32).key := bound.legal.2.2
      have hHi : x.value.key ≤ bound.value.key := x.legal.2.2
      have hOne : (Acorn.Poly.unitSigned.upper).key = (0x3f800000 : Int) := by decide
      have hMaxKey : (⟨0x3f7fc000⟩ : Binary32).key = (0x3f7fc000 : Int) := by decide
      omega⟩

inductive TrackEvent (optionCount : Nat) where
  | stay
  | startExecuting (opt : Fin optionCount)
  | startFollowing (opt : Fin optionCount)
  | terminate
  deriving DecidableEq

@[expose] def stepTrack {optionCount : Nat} (cur : OptionTrack)
    (ev : TrackEvent optionCount) : OptionTrack :=
  match cur, ev with
  | .idle, .stay => .idle
  | .idle, .startExecuting opt => .executing opt.val
  | .idle, .startFollowing opt => .following opt.val
  | .idle, .terminate => .idle
  | .executing _, .terminate => .idle
  | .executing opt, _ => .executing opt
  | .following _, .terminate => .idle
  | .following opt, _ => .following opt

@[expose] def optionMustTerminate {optionCount : Nat} (track : OptionTrack)
    (termProbs : Vector UnitProb optionCount) : Bool :=
  match track with
  | .idle => false
  | .executing opt =>
    if h : opt < optionCount then !((termProbs.get ⟨opt, h⟩).value.less .one) else true
  | .following opt =>
    if h : opt < optionCount then !((termProbs.get ⟨opt, h⟩).value.less .one) else true

@[expose] def advanceTrack {optionCount : Nat} (cur : OptionTrack)
    (termProbs : Vector UnitProb optionCount) (ev : TrackEvent optionCount) : OptionTrack :=
  if optionMustTerminate cur termProbs then .idle else stepTrack cur ev

theorem stepTrack_valid {optionCount : Nat} (cur : OptionTrack) (hCur : cur.Valid optionCount)
    (ev : TrackEvent optionCount) : (stepTrack cur ev).Valid optionCount := by
  cases cur with
  | idle =>
    cases ev with
    | stay => exact trivial
    | startExecuting opt => exact opt.isLt
    | startFollowing opt => exact opt.isLt
    | terminate => exact trivial
  | executing opt =>
    cases ev <;> simp [stepTrack, OptionTrack.Valid] <;> exact hCur
  | following opt =>
    cases ev <;> simp [stepTrack, OptionTrack.Valid] <;> exact hCur

theorem advanceTrack_valid {optionCount : Nat} (cur : OptionTrack) (hCur : cur.Valid optionCount)
    (termProbs : Vector UnitProb optionCount) (ev : TrackEvent optionCount) :
    (advanceTrack cur termProbs ev).Valid optionCount := by
  unfold advanceTrack
  split
  · exact trivial
  · exact stepTrack_valid cur hCur ev

@[expose] def smdpGammaTauTarget64 (gamma : StrictDiscount) (termProb : UnitProb)
    (nextGammaTau : OptionDiscount gamma) : Binary64 :=
  let gamma64 := Conversion.widen gamma.value
  let beta64 := Conversion.widen termProb.value
  let cont64 := binary64One.sub beta64
  (gamma64.mul (cont64.mul (Conversion.widen nextGammaTau.value))).add (gamma64.mul beta64)

@[expose] def smdpGammaTauTarget (gamma : StrictDiscount) (termProb : UnitProb)
    (nextGammaTau : OptionDiscount gamma) : OptionDiscount gamma :=
  Bounded32.project (optionDiscountRange gamma)
    (Conversion.narrow (smdpGammaTauTarget64 gamma termProb nextGammaTau))

@[expose] def smdpRewardTarget64 (gamma : StrictDiscount) (termProb : UnitProb)
    (reward nextReward : ModelReward) : Binary64 :=
  let cont64 := binary64One.sub (Conversion.widen termProb.value)
  let effGamma64 := (Conversion.widen gamma.value).mul cont64
  (Conversion.widen reward.value).add (effGamma64.mul (Conversion.widen nextReward.value))

@[expose] def smdpRewardTarget (gamma : StrictDiscount) (termProb : UnitProb)
    (reward nextReward : ModelReward) : ModelReward :=
  Bounded32.project rewardRange (Conversion.narrow (smdpRewardTarget64 gamma termProb reward nextReward))

@[expose] def smdpOutcomeCoordTarget64 (gamma : StrictDiscount) (termProb : UnitProb)
    (nextLatentCoord nextOutcomeCoord : LatentScalar) : Binary64 :=
  let gamma64 := Conversion.widen gamma.value
  let beta64 := Conversion.widen termProb.value
  let cont64 := binary64One.sub beta64
  ((gamma64.mul beta64).mul (Conversion.widen nextLatentCoord.value)).add
    ((gamma64.mul cont64).mul (Conversion.widen nextOutcomeCoord.value))

@[expose] def activateTraceEntry (traceCoeff : UnitProb) (storedTrace : ModelTrace)
    (feature : LatentScalar) (isTaken : Bool) : ModelTrace :=
  if Binary32.zero.less traceCoeff.value then
    let decayed64 := (Conversion.widen traceCoeff.value).mul (Conversion.widen storedTrace.value)
    if isTaken then
      Bounded32.project traceRange
        (Conversion.narrow (decayed64.add (Conversion.widen feature.value)))
    else
      Bounded32.project traceRange (Conversion.narrow decayed64)
  else
    if isTaken then
      Bounded32.project traceRange feature.value
    else
      zeroTrace

@[expose] def activateBiasTrace (traceCoeff : UnitProb) (storedBiasTrace : ModelTrace)
    (isTaken : Bool) : ModelTrace :=
  activateTraceEntry traceCoeff storedBiasTrace oneLatent isTaken

@[expose] def storeTraceAfterTermination (gamma : StrictDiscount) (termProb : UnitProb)
    (activeTrace : ModelTrace) : ModelTrace :=
  if Binary32.zero.less gamma.value && termProb.value.less .one then
    let cont64 := binary64One.sub (Conversion.widen termProb.value)
    let effGamma64 := (Conversion.widen gamma.value).mul cont64
    Bounded32.project traceRange
      (Conversion.narrow (effGamma64.mul (Conversion.widen activeTrace.value)))
  else
    zeroTrace

@[expose] def safeUpdateWeight64 (stepSize : UnitProb) (err64 : Binary64)
    (weight : ModelWeight) (dir : ModelTrace) : ModelWeight :=
  if dir.value.magnitudeEq 0 then weight else updateWeight64 stepSize err64 weight dir.value

structure SmdpOptionSlice (d : Nat) where
  rewardWeights : Vector ModelWeight d
  rewardBias : ModelWeight
  gammaTauWeights : Vector ModelWeight d
  gammaTauBias : ModelWeight
  outcomeDiag : Vector ModelWeight d
  outcomeBias : Vector ModelWeight d
  trace : Vector ModelTrace d
  biasTrace : ModelTrace
  deriving DecidableEq

@[expose] def SmdpOptionSlice.initial (d : Nat) : SmdpOptionSlice d where
  rewardWeights := Vector.replicate d zeroWeight
  rewardBias := zeroWeight
  gammaTauWeights := Vector.replicate d zeroWeight
  gammaTauBias := zeroWeight
  outcomeDiag := Vector.replicate d zeroWeight
  outcomeBias := Vector.replicate d zeroWeight
  trace := Vector.replicate d zeroTrace
  biasTrace := zeroTrace

structure SmdpOptionPrediction (d : Nat) (gamma : StrictDiscount) where
  reward : ModelReward
  gammaTau : OptionDiscount gamma
  discountedLatent : LatentVec d
  discountedLatentBound :
    ∀ i : Fin d, (discountedCoordRange gammaTau.toStrictDiscount).Contains (discountedLatent.get i).value

@[expose] def predictOutcomeCoord (gammaTau : StrictDiscount) (diag bias : ModelWeight)
    (zCoord : LatentScalar) : LatentScalar :=
  let pre64 := ((Conversion.widen diag.value).mul (Conversion.widen zCoord.value)).add
    (Conversion.widen bias.value)
  let tanh32 := Portable.tanh (Conversion.narrow pre64)
  let scaled64 := (Conversion.widen gammaTau.value).mul (Conversion.widen tanh32)
  discountedCoordToLatent
    (Bounded32.project (discountedCoordRange gammaTau) (Conversion.narrow scaled64))

theorem predictOutcomeCoord_bound (gammaTau : StrictDiscount) (diag bias : ModelWeight)
    (zCoord : LatentScalar) :
    (discountedCoordRange gammaTau).Contains
      (predictOutcomeCoord gammaTau diag bias zCoord).value := by
  unfold predictOutcomeCoord discountedCoordToLatent
  exact (Bounded32.project (discountedCoordRange gammaTau) _).legal

private theorem vector_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

private theorem vector_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := by
  change (v.map f)[i.val] = f v[i.val]
  simp

private theorem vector_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (idx : Nat) → α → idx < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := by
  change (v.mapFinIdx f)[i.val] = f i.val v[i.val] i.isLt
  simp

@[expose] def SmdpOptionSlice.predictGammaTauCosted {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (z : LatentVec d) : SmdpCosted (OptionDiscount gamma) := do
  let raw64 ← (affineWideCosted slice.gammaTauWeights slice.gammaTauBias z).mapSite SmdpSite.model
  let sig32 := Portable.sigmoid (Conversion.narrow raw64)
  let scaled64 := (Conversion.widen gamma.value).mul (Conversion.widen sig32)
  CostedWith.op .gammaTauEval
    (Bounded32.project (optionDiscountRange gamma) (Conversion.narrow scaled64))

@[expose] def smdpPredictGammaTauWork (d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  affineWideWork d (fun s => κ (.model s)) + κ .gammaTauEval

theorem SmdpOptionSlice.predictGammaTauCosted_within {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (z : LatentVec d) (κ : CostsOf SmdpSite) :
    (slice.predictGammaTauCosted gamma z).Within κ (smdpPredictGammaTauWork d κ) := by
  unfold SmdpOptionSlice.predictGammaTauCosted smdpPredictGammaTauWork
  exact CostedWith.bind_mapSite_within_all
    (affineWideCosted_within slice.gammaTauWeights slice.gammaTauBias z (fun s => κ (.model s)))
    fun _ => CostedWith.op_within .gammaTauEval _ κ

@[expose] def SmdpOptionSlice.predictCosted {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (z : LatentVec d) : SmdpCosted (SmdpOptionPrediction d gamma) := do
  let rew64 ← (affineWideCosted slice.rewardWeights slice.rewardBias z).mapSite SmdpSite.model
  let rew ← CostedWith.op .smdpTarget (Bounded32.project rewardRange (Conversion.narrow rew64))
  let gt ← slice.predictGammaTauCosted gamma z
  let nextLat ← CostedWith.attach (CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .outcomeEval
      (predictOutcomeCoord gt.toStrictDiscount (slice.outcomeDiag.get idx)
        (slice.outcomeBias.get idx) (z.get idx)))
  CostedWith.op .smdpModelStep
    ⟨rew, gt, nextLat.val, by
      intro i
      rw [nextLat.property, CostedWith.ofFn_val, vector_get_ofFn, CostedWith.op_val]
      exact predictOutcomeCoord_bound gt.toStrictDiscount (slice.outcomeDiag.get i)
        (slice.outcomeBias.get i) (z.get i)⟩

@[expose] def smdpSlicePredictWork (d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  affineWideWork d (fun s => κ (.model s)) +
    (κ .smdpTarget +
      (smdpPredictGammaTauWork d κ +
        (Library.ofFn.work (κ .visit) d (κ .outcomeEval) + κ .smdpModelStep)))

theorem SmdpOptionSlice.predictCosted_within {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (z : LatentVec d) (κ : CostsOf SmdpSite) :
    (slice.predictCosted gamma z).Within κ (smdpSlicePredictWork d κ) := by
  unfold SmdpOptionSlice.predictCosted smdpSlicePredictWork
  refine CostedWith.bind_mapSite_within_all
    (affineWideCosted_within slice.rewardWeights slice.rewardBias z (fun s => κ (.model s)))
    fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .smdpTarget _ κ) fun _ => ?_
  refine CostedWith.bind_within_all (slice.predictGammaTauCosted_within gamma z κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (CostedWith.attach_within (CostedWith.ofFn_within (fun _ => CostedWith.op_within .outcomeEval _ κ)))
    fun _ => CostedWith.op_within .smdpModelStep _ κ

structure SmdpOptionModel (d actionCount : Nat) where
  gamma : StrictDiscount
  slices : Vector (SmdpOptionSlice d) actionCount
  lastTraceCoeff : UnitProb
  lastGammaTau : StrictDiscount
  lastGammaTauLe : lastGammaTau.value.key ≤ gamma.value.key

@[expose] def SmdpOptionModel.initial (d actionCount : Nat) (gamma : StrictDiscount) :
    SmdpOptionModel d actionCount where
  gamma := gamma
  slices := Vector.replicate actionCount (SmdpOptionSlice.initial d)
  lastTraceCoeff := zeroUnit
  lastGammaTau := zeroDiscount
  lastGammaTauLe := gamma.legal.2.1

@[expose] def SmdpOptionModel.predictCosted {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (z : LatentVec d) (action : Fin actionCount) :
    SmdpCosted (SmdpOptionPrediction d optModel.gamma) :=
  (optModel.slices.get action).predictCosted optModel.gamma z

theorem SmdpOptionModel.predictCosted_within {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (z : LatentVec d) (action : Fin actionCount)
    (κ : CostsOf SmdpSite) :
    (optModel.predictCosted z action).Within κ (smdpSlicePredictWork d κ) :=
  (optModel.slices.get action).predictCosted_within optModel.gamma z κ

@[expose] def policySumCosted {actionCount : Nat} (policyProbs : Vector UnitProb actionCount) :
    SmdpCosted Binary64 :=
  CostedWith.bind (CostedWith.finRange actionCount) fun idxs =>
    CostedWith.foldl (fun acc idx =>
      CostedWith.op .expectedBootstrap
        (acc.add (Conversion.widen (policyProbs.get idx).value)))
      binary64Zero idxs

@[expose] def policySumWork (actionCount : Nat) (κ : CostsOf SmdpSite) : Nat :=
  Library.finRange.control (κ .visit) actionCount +
    Library.foldl.work (κ .visit) actionCount (κ .expectedBootstrap)

theorem policySumCosted_within {actionCount : Nat} (policyProbs : Vector UnitProb actionCount)
    (κ : CostsOf SmdpSite) :
    (policySumCosted policyProbs).Within κ (policySumWork actionCount κ) := by
  unfold policySumCosted policySumWork
  refine CostedWith.bind_within (CostedWith.finRange_within actionCount κ) ?_
  rw [CostedWith.finRange_val]
  have hF := CostedWith.foldl_within (κ := κ) (bound := κ .expectedBootstrap)
    (init := binary64Zero) (items := List.finRange actionCount)
    (step := fun acc (idx : Fin actionCount) =>
      CostedWith.op .expectedBootstrap (acc.add (Conversion.widen (policyProbs.get idx).value)))
    (fun _ _ _ => CostedWith.op_within .expectedBootstrap _ κ)
  rw [List.length_finRange] at hF
  exact hF

@[expose] def weightedScalarCosted {actionCount : Nat} (policyProbs : Vector UnitProb actionCount)
    (probSum64 : Binary64) (read : Fin actionCount → Binary32) : SmdpCosted Binary64 := do
  let idxs ← CostedWith.finRange actionCount
  let rawSum ← CostedWith.foldl (fun acc idx =>
    CostedWith.op .expectedBootstrap
      (acc.add ((Conversion.widen (policyProbs.get idx).value).mul
        (Conversion.widen (read idx)))))
    binary64Zero idxs
  CostedWith.op .expectedBootstrap
    (if binary64One.less probSum64 then rawSum.div probSum64 else rawSum)

@[expose] def weightedScalarWork (actionCount : Nat) (κ : CostsOf SmdpSite) : Nat :=
  Library.finRange.control (κ .visit) actionCount +
    (Library.foldl.work (κ .visit) actionCount (κ .expectedBootstrap) + κ .expectedBootstrap)

theorem weightedScalarCosted_within {actionCount : Nat}
    (policyProbs : Vector UnitProb actionCount) (probSum64 : Binary64)
    (read : Fin actionCount → Binary32) (κ : CostsOf SmdpSite) :
    (weightedScalarCosted policyProbs probSum64 read).Within κ
      (weightedScalarWork actionCount κ) := by
  unfold weightedScalarCosted weightedScalarWork
  refine CostedWith.bind_within (CostedWith.finRange_within actionCount κ) ?_
  rw [CostedWith.finRange_val]
  have hF := CostedWith.foldl_within (κ := κ) (bound := κ .expectedBootstrap)
    (init := binary64Zero) (items := List.finRange actionCount)
    (step := fun acc (idx : Fin actionCount) =>
      CostedWith.op .expectedBootstrap
        (acc.add ((Conversion.widen (policyProbs.get idx).value).mul
          (Conversion.widen (read idx)))))
    (fun _ _ _ => CostedWith.op_within .expectedBootstrap _ κ)
  rw [List.length_finRange] at hF
  exact CostedWith.bind_within_all hF fun _ => CostedWith.op_within .expectedBootstrap _ κ

@[expose] def clampExpectedCoord (expGammaTau : StrictDiscount) (raw64 : Binary64) : LatentScalar :=
  discountedCoordToLatent
    (Bounded32.project (discountedCoordRange expGammaTau) (Conversion.narrow raw64))

theorem clampExpectedCoord_bound (expGammaTau : StrictDiscount) (raw64 : Binary64) :
    (discountedCoordRange expGammaTau).Contains (clampExpectedCoord expGammaTau raw64).value := by
  unfold clampExpectedCoord discountedCoordToLatent
  exact (Bounded32.project (discountedCoordRange expGammaTau) _).legal

@[expose] def expectedOutcomeVecCosted {d actionCount : Nat} {gamma : StrictDiscount}
    (policyProbs : Vector UnitProb actionCount) (probSum64 : Binary64)
    (preds : Vector (SmdpOptionPrediction d gamma) actionCount)
    (expGammaTau : OptionDiscount gamma) :
    SmdpCosted { v : LatentVec d //
      ∀ i : Fin d, (discountedCoordRange expGammaTau.toStrictDiscount).Contains (v.get i).value } := do
  let vec ← CostedWith.attach (CostedWith.ofFn fun idx : Fin d => do
    let raw64 ← weightedScalarCosted policyProbs probSum64
      (fun a => ((preds.get a).discountedLatent.get idx).value)
    CostedWith.op .outcomeEval (clampExpectedCoord expGammaTau.toStrictDiscount raw64))
  CostedWith.op .expectedBootstrap ⟨vec.val, by
    intro i
    rw [vec.property, CostedWith.ofFn_val, vector_get_ofFn, CostedWith.bind_val, CostedWith.op_val]
    exact clampExpectedCoord_bound expGammaTau.toStrictDiscount _⟩

@[expose] def expectedOutcomeVecWork (d actionCount : Nat) (κ : CostsOf SmdpSite) : Nat :=
  Library.ofFn.work (κ .visit) d (weightedScalarWork actionCount κ + κ .outcomeEval) +
    κ .expectedBootstrap

theorem expectedOutcomeVecCosted_within {d actionCount : Nat} {gamma : StrictDiscount}
    (policyProbs : Vector UnitProb actionCount) (probSum64 : Binary64)
    (preds : Vector (SmdpOptionPrediction d gamma) actionCount)
    (expGammaTau : OptionDiscount gamma) (κ : CostsOf SmdpSite) :
    (expectedOutcomeVecCosted policyProbs probSum64 preds expGammaTau).Within κ
      (expectedOutcomeVecWork d actionCount κ) := by
  unfold expectedOutcomeVecCosted expectedOutcomeVecWork
  refine CostedWith.bind_within_all
    (CostedWith.attach_within (CostedWith.ofFn_within fun idx =>
      CostedWith.bind_within_all
        (weightedScalarCosted_within policyProbs probSum64
          (fun a => ((preds.get a).discountedLatent.get idx).value) κ)
        fun _ => CostedWith.op_within .outcomeEval _ κ))
    fun _ => CostedWith.op_within .expectedBootstrap _ κ

@[expose] def SmdpOptionModel.expectedPredictCosted {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (z : LatentVec d)
    (policyProbs : Vector UnitProb actionCount) :
    SmdpCosted (SmdpOptionPrediction d optModel.gamma) := do
  let preds ← CostedWith.mapVector (fun slice => slice.predictCosted optModel.gamma z) optModel.slices
  let probSum64 ← policySumCosted policyProbs
  let expRew64 ← weightedScalarCosted policyProbs probSum64 (fun a => (preds.get a).reward.value)
  let expRew ← CostedWith.op .expectedBootstrap
    (Bounded32.project rewardRange (Conversion.narrow expRew64))
  let expGt64 ← weightedScalarCosted policyProbs probSum64 (fun a => (preds.get a).gammaTau.value)
  let expGt ← CostedWith.op .expectedBootstrap
    (Bounded32.project (optionDiscountRange optModel.gamma) (Conversion.narrow expGt64))
  let expLat ← expectedOutcomeVecCosted policyProbs probSum64 preds expGt
  CostedWith.op .smdpModelStep ⟨expRew, expGt, expLat.val, expLat.property⟩

@[expose] def smdpExpectedPredictWork (actionCount d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  Library.vectorMap.work (κ .visit) actionCount (smdpSlicePredictWork d κ) +
    (policySumWork actionCount κ +
      (weightedScalarWork actionCount κ +
        (κ .expectedBootstrap +
          (weightedScalarWork actionCount κ +
            (κ .expectedBootstrap +
              (expectedOutcomeVecWork d actionCount κ + κ .smdpModelStep))))))

theorem SmdpOptionModel.expectedPredictCosted_within {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (z : LatentVec d)
    (policyProbs : Vector UnitProb actionCount) (κ : CostsOf SmdpSite) :
    (optModel.expectedPredictCosted z policyProbs).Within κ
      (smdpExpectedPredictWork actionCount d κ) := by
  unfold SmdpOptionModel.expectedPredictCosted smdpExpectedPredictWork
  refine CostedWith.bind_within_all
    (CostedWith.mapVector_within fun slice _ => slice.predictCosted_within optModel.gamma z κ)
    fun preds => ?_
  refine CostedWith.bind_within_all (policySumCosted_within policyProbs κ) fun probSum64 => ?_
  refine CostedWith.bind_within_all
    (weightedScalarCosted_within policyProbs probSum64 (fun a => (preds.get a).reward.value) κ)
    fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .expectedBootstrap _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (weightedScalarCosted_within policyProbs probSum64 (fun a => (preds.get a).gammaTau.value) κ)
    fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .expectedBootstrap _ κ) fun expGt => ?_
  exact CostedWith.bind_within_all
    (expectedOutcomeVecCosted_within policyProbs probSum64 preds expGt κ)
    fun _ => CostedWith.op_within .smdpModelStep _ κ

@[expose] def sliceVecScalarWork (d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  Library.ofFn.work (κ .visit) d (κ .smdpSliceUpdate) + (κ .smdpSliceUpdate + 0)

@[expose] def activateSliceTracesCosted {d : Nat} (slice : SmdpOptionSlice d)
    (traceCoeff : UnitProb) (prevLatent : LatentVec d) (isTaken : Bool) :
    SmdpCosted (Vector ModelTrace d × ModelTrace) := do
  let activeTrace ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .smdpSliceUpdate
      (activateTraceEntry traceCoeff (slice.trace.get idx) (prevLatent.get idx) isTaken)
  let activeBias ← CostedWith.op .smdpSliceUpdate
    (activateBiasTrace traceCoeff slice.biasTrace isTaken)
  CostedWith.pure (activeTrace, activeBias)

theorem activateSliceTracesCosted_within {d : Nat} (slice : SmdpOptionSlice d)
    (traceCoeff : UnitProb) (prevLatent : LatentVec d) (isTaken : Bool) (κ : CostsOf SmdpSite) :
    (activateSliceTracesCosted slice traceCoeff prevLatent isTaken).Within κ
      (sliceVecScalarWork d κ) :=
  CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
      CostedWith.pure_within _ κ

@[expose] def updateSliceScalarHeadCosted {d : Nat} (weights : Vector ModelWeight d)
    (bias : ModelWeight) (stepSize : UnitProb) (err64 : Binary64)
    (activeTrace : Vector ModelTrace d) (activeBias : ModelTrace) :
    SmdpCosted (Vector ModelWeight d × ModelWeight) := do
  let newWeights ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .smdpSliceUpdate
      (safeUpdateWeight64 stepSize err64 (weights.get idx) (activeTrace.get idx))
  let newBias ← CostedWith.op .smdpSliceUpdate
    (safeUpdateWeight64 stepSize err64 bias activeBias)
  CostedWith.pure (newWeights, newBias)

theorem updateSliceScalarHeadCosted_within {d : Nat} (weights : Vector ModelWeight d)
    (bias : ModelWeight) (stepSize : UnitProb) (err64 : Binary64)
    (activeTrace : Vector ModelTrace d) (activeBias : ModelTrace) (κ : CostsOf SmdpSite) :
    (updateSliceScalarHeadCosted weights bias stepSize err64 activeTrace activeBias).Within κ
      (sliceVecScalarWork d κ) :=
  CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
      CostedWith.pure_within _ κ

@[expose] def updateSliceOutcomeCosted {d : Nat} (diag bias : Vector ModelWeight d)
    (stepSize : UnitProb) (deltaLat64 : Vector Binary64 d)
    (activeTrace : Vector ModelTrace d) (activeBias : ModelTrace) :
    SmdpCosted (Vector ModelWeight d × Vector ModelWeight d) := do
  let newDiag ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .smdpSliceUpdate
      (safeUpdateWeight64 stepSize (deltaLat64.get idx) (diag.get idx) (activeTrace.get idx))
  let newBias ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .smdpSliceUpdate
      (safeUpdateWeight64 stepSize (deltaLat64.get idx) (bias.get idx) activeBias)
  CostedWith.pure (newDiag, newBias)

@[expose] def updateSliceOutcomeWork (d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  Library.ofFn.work (κ .visit) d (κ .smdpSliceUpdate) +
    (Library.ofFn.work (κ .visit) d (κ .smdpSliceUpdate) + 0)

theorem updateSliceOutcomeCosted_within {d : Nat} (diag bias : Vector ModelWeight d)
    (stepSize : UnitProb) (deltaLat64 : Vector Binary64 d)
    (activeTrace : Vector ModelTrace d) (activeBias : ModelTrace) (κ : CostsOf SmdpSite) :
    (updateSliceOutcomeCosted diag bias stepSize deltaLat64 activeTrace activeBias).Within κ
      (updateSliceOutcomeWork d κ) :=
  CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
    CostedWith.bind_within_all
      (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
      CostedWith.pure_within _ κ

@[expose] def storeSliceTracesCosted {d : Nat} (gamma : StrictDiscount) (termProb : UnitProb)
    (activeTrace : Vector ModelTrace d) (activeBias : ModelTrace) :
    SmdpCosted (Vector ModelTrace d × ModelTrace) := do
  let storedTrace ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .smdpSliceUpdate
      (storeTraceAfterTermination gamma termProb (activeTrace.get idx))
  let storedBias ← CostedWith.op .smdpSliceUpdate
    (storeTraceAfterTermination gamma termProb activeBias)
  CostedWith.pure (storedTrace, storedBias)

theorem storeSliceTracesCosted_within {d : Nat} (gamma : StrictDiscount) (termProb : UnitProb)
    (activeTrace : Vector ModelTrace d) (activeBias : ModelTrace) (κ : CostsOf SmdpSite) :
    (storeSliceTracesCosted gamma termProb activeTrace activeBias).Within κ
      (sliceVecScalarWork d κ) :=
  CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .smdpSliceUpdate _ κ) fun _ =>
      CostedWith.pure_within _ κ

@[expose] def SmdpOptionSlice.applyTdCosted {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (stepSize traceCoeff termProb : UnitProb)
    (prevLatent : LatentVec d) (isTaken : Bool)
    (deltaRew64 deltaGammaTau64 : Binary64) (deltaLat64 : Vector Binary64 d) :
    SmdpCosted (SmdpOptionSlice d) := do
  let traces ← activateSliceTracesCosted slice traceCoeff prevLatent isTaken
  let rewPair ← updateSliceScalarHeadCosted slice.rewardWeights slice.rewardBias
    stepSize deltaRew64 traces.1 traces.2
  let gtPair ← updateSliceScalarHeadCosted slice.gammaTauWeights slice.gammaTauBias
    stepSize deltaGammaTau64 traces.1 traces.2
  let outPair ← updateSliceOutcomeCosted slice.outcomeDiag slice.outcomeBias
    stepSize deltaLat64 traces.1 traces.2
  let stored ← storeSliceTracesCosted gamma termProb traces.1 traces.2
  CostedWith.op .smdpModelStep
    ⟨rewPair.1, rewPair.2, gtPair.1, gtPair.2, outPair.1, outPair.2, stored.1, stored.2⟩

@[expose] def smdpSliceApplyTdWork (d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  sliceVecScalarWork d κ +
    (sliceVecScalarWork d κ +
      (sliceVecScalarWork d κ +
        (updateSliceOutcomeWork d κ +
          (sliceVecScalarWork d κ + κ .smdpModelStep))))

theorem SmdpOptionSlice.applyTdCosted_within {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (stepSize traceCoeff termProb : UnitProb)
    (prevLatent : LatentVec d) (isTaken : Bool)
    (deltaRew64 deltaGammaTau64 : Binary64) (deltaLat64 : Vector Binary64 d)
    (κ : CostsOf SmdpSite) :
    (slice.applyTdCosted gamma stepSize traceCoeff termProb prevLatent isTaken
      deltaRew64 deltaGammaTau64 deltaLat64).Within κ (smdpSliceApplyTdWork d κ) := by
  unfold SmdpOptionSlice.applyTdCosted smdpSliceApplyTdWork
  refine CostedWith.bind_within_all
    (activateSliceTracesCosted_within slice traceCoeff prevLatent isTaken κ) fun traces => ?_
  refine CostedWith.bind_within_all
    (updateSliceScalarHeadCosted_within slice.rewardWeights slice.rewardBias
      stepSize deltaRew64 traces.1 traces.2 κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (updateSliceScalarHeadCosted_within slice.gammaTauWeights slice.gammaTauBias
      stepSize deltaGammaTau64 traces.1 traces.2 κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (updateSliceOutcomeCosted_within slice.outcomeDiag slice.outcomeBias
      stepSize deltaLat64 traces.1 traces.2 κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (storeSliceTracesCosted_within gamma termProb traces.1 traces.2 κ)
    fun _ => CostedWith.op_within .smdpModelStep _ κ

@[expose] def SmdpOptionModel.updateCosted {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward) :
    SmdpCosted (SmdpOptionModel d actionCount) := do
  let traceCoeff := offPolicyTraceWeight mode lambda piProb muProb
  let predPrev ← optModel.predictCosted prevLatent action
  let predNext ← optModel.expectedPredictCosted nextLatent nextPolicyProbs
  let targetRew64 := smdpRewardTarget64 optModel.gamma termProb reward predNext.reward
  let deltaRew64 := targetRew64.sub (Conversion.widen predPrev.reward.value)
  let targetGammaTau := smdpGammaTauTarget optModel.gamma termProb predNext.gammaTau
  let deltaGammaTau64 := (Conversion.widen targetGammaTau.value).sub
    (Conversion.widen predPrev.gammaTau.value)
  let deltaLat64 ← CostedWith.ofFn fun idx : Fin d =>
    let tgt := smdpOutcomeCoordTarget64 optModel.gamma termProb
      (nextLatent.get idx) (predNext.discountedLatent.get idx)
    CostedWith.op .smdpTarget
      (tgt.sub (Conversion.widen (predPrev.discountedLatent.get idx).value))
  let nextSlices ← CostedWith.mapFinIdx optModel.slices fun idx slice _ =>
    slice.applyTdCosted optModel.gamma stepSize traceCoeff termProb prevLatent
      (idx == action.val) deltaRew64 deltaGammaTau64 deltaLat64
  CostedWith.op .smdpModelStep
    { optModel with
      slices := nextSlices
      lastTraceCoeff := traceCoeff
      lastGammaTau := targetGammaTau.toStrictDiscount
      lastGammaTauLe := targetGammaTau.legal.2.2 }

@[expose] def smdpOptionModelUpdateWork (actionCount d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  smdpSlicePredictWork d κ +
    (smdpExpectedPredictWork actionCount d κ +
      (Library.ofFn.work (κ .visit) d (κ .smdpTarget) +
        (Library.mapFinIdx.work (κ .visit) actionCount (smdpSliceApplyTdWork d κ) +
          κ .smdpModelStep)))

theorem SmdpOptionModel.updateCosted_within {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (κ : CostsOf SmdpSite) :
    (optModel.updateCosted mode lambda stepSize piProb muProb termProb nextPolicyProbs
      prevLatent nextLatent action reward).Within κ (smdpOptionModelUpdateWork actionCount d κ) := by
  unfold SmdpOptionModel.updateCosted smdpOptionModelUpdateWork
  refine CostedWith.bind_within_all (optModel.predictCosted_within prevLatent action κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (optModel.expectedPredictCosted_within nextLatent nextPolicyProbs κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpTarget _ κ) fun deltaLat64 => ?_
  exact CostedWith.bind_within_all
    (CostedWith.mapFinIdx_within fun idx =>
      (optModel.slices.get idx).applyTdCosted_within optModel.gamma stepSize _ termProb
        prevLatent _ _ _ deltaLat64 κ)
    fun _ => CostedWith.op_within .smdpModelStep _ κ

theorem SmdpOptionModel.updateCosted_gamma {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward) :
    (optModel.updateCosted mode lambda stepSize piProb muProb termProb nextPolicyProbs
      prevLatent nextLatent action reward).val.gamma = optModel.gamma := by
  simp [SmdpOptionModel.updateCosted, CostedWith.bind_val, CostedWith.op_val]

@[expose] def smdpBellmanTargetCosted {d : Nat} {gamma : StrictDiscount}
    (head : LinearHead d) (pred : SmdpOptionPrediction d gamma) : SmdpCosted ValueScalar := do
  let dot64 ← (dotProductWideCosted head.weights pred.discountedLatent).mapSite SmdpSite.model
  let biasTerm64 := (Conversion.widen head.bias.value).mul (Conversion.widen pred.gammaTau.value)
  let total64 := ((Conversion.widen pred.reward.value).add dot64).add biasTerm64
  CostedWith.op .bellmanEval (Bounded32.project valueRange (Conversion.narrow total64))

@[expose] def smdpBellmanTargetWork (d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  dotProductWideWork d (fun s => κ (.model s)) + κ .bellmanEval

theorem smdpBellmanTargetCosted_within {d : Nat} {gamma : StrictDiscount}
    (head : LinearHead d) (pred : SmdpOptionPrediction d gamma) (κ : CostsOf SmdpSite) :
    (smdpBellmanTargetCosted head pred).Within κ (smdpBellmanTargetWork d κ) := by
  unfold smdpBellmanTargetCosted smdpBellmanTargetWork
  exact CostedWith.bind_mapSite_within_all
    (dotProductWideCosted_within head.weights pred.discountedLatent (fun s => κ (.model s)))
    fun _ => CostedWith.op_within .bellmanEval _ κ

@[expose] def maxValueScalar (left right : ValueScalar) : ValueScalar :=
  if left.value.less right.value then right else left

structure SmdpTransitionInput (cfg : ModelConfig) where
  prevLatent : LatentVec cfg.latentDim
  action : Fin cfg.actionCount
  reward : ModelReward
  nextLatent : LatentVec cfg.latentDim
  behaviorProb : UnitProb
  optionTargetProbs : Vector UnitProb cfg.optionCount
  optionTermProbs : Vector UnitProb cfg.optionCount
  optionNextPolicies : Vector (Vector UnitProb cfg.actionCount) cfg.optionCount
  gvfTargetProbs : Vector UnitProb cfg.gvfCount
  externalCumulants : Vector LatentScalar cfg.gvfCount
  trackEvent : TrackEvent cfg.optionCount

structure SmdpPlannerState (cfg : PlannerConfig) where
  transitions : Vector (TransitionSlice cfg.model.latentDim) cfg.model.actionCount
  smdpOptions : Vector (SmdpOptionModel cfg.model.latentDim cfg.model.actionCount) cfg.model.optionCount
  optionsGammaAligned : ∀ opt : Fin cfg.model.optionCount, (smdpOptions.get opt).gamma = cfg.gamma
  gvfs : Vector (GvfHeadState cfg.model.latentDim) cfg.model.gvfCount
  queries : QuerySet cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity
  stateValue : LinearHead cfg.model.latentDim
  actionValues : Vector (LinearHead cfg.model.latentDim) cfg.model.actionCount
  optionValues : Vector (LinearHead cfg.model.latentDim) cfg.model.optionCount
  track : OptionTrack
  trackValid : track.Valid cfg.model.optionCount
  stepsApplied : UInt64
  totalBackups : UInt64

@[expose] def SmdpPlannerState.initial (cfg : PlannerConfig) : SmdpPlannerState cfg where
  transitions := Vector.replicate cfg.model.actionCount (TransitionSlice.initial cfg.model.latentDim)
  smdpOptions := Vector.replicate cfg.model.optionCount
    (SmdpOptionModel.initial cfg.model.latentDim cfg.model.actionCount cfg.gamma)
  optionsGammaAligned := fun opt => by
    simp [SmdpOptionModel.initial, Vector.get]
  gvfs := Vector.replicate cfg.model.gvfCount (GvfHeadState.initial cfg.model.latentDim)
  queries := QuerySet.initial cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity
    cfg.model.actionCountPos cfg.queryCapacityPos
  stateValue := LinearHead.initial cfg.model.latentDim
  actionValues := Vector.replicate cfg.model.actionCount (LinearHead.initial cfg.model.latentDim)
  optionValues := Vector.replicate cfg.model.optionCount (LinearHead.initial cfg.model.latentDim)
  track := .idle
  trackValid := trivial
  stepsApplied := 0
  totalBackups := 0

@[expose] def pickBetterAction {α : Type} (acc : Option (α × ValueScalar))
    (cand : α) (candVal : ValueScalar) : Option (α × ValueScalar) :=
  match acc with
  | none => some (cand, candVal)
  | some prev => if prev.2.value.less candVal.value then some (cand, candVal) else some prev

@[expose] def smdpChooseFoldStep {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a] = true } × ValueScalar))
    (cand : Fin cfg.model.actionCount) :
    SmdpCosted (Option ({ a : Fin cfg.model.actionCount // allowed[a] = true } × ValueScalar)) :=
  CostedWith.dite (allowed[cand] = true)
    (fun hLegal => do
      let candVal ← ((state.actionValues.get cand).evalCosted z).mapSite SmdpSite.planner
      CostedWith.op .smdpChoose (pickBetterAction acc ⟨cand, hLegal⟩ candVal))
    (fun _ => CostedWith.op .smdpChoose acc)

theorem smdpChooseFold_isSome {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount) :
    ∀ (items : List (Fin cfg.model.actionCount))
      (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a] = true } × ValueScalar)),
      (acc.isSome = true ∨ ∃ a ∈ items, allowed[a] = true) →
      (items.foldl (fun a c => (smdpChooseFoldStep state z allowed a c).val) acc).isSome = true
  | [], acc, h => by
    rcases h with hSome | ⟨_, hMem, _⟩
    · exact hSome
    · exact nomatch hMem
  | head :: tail, acc, h => by
    apply smdpChooseFold_isSome state z allowed tail
    by_cases hHead : allowed[head] = true
    · left
      dsimp only
      unfold smdpChooseFoldStep
      rw [CostedWith.dite_val, dite_eq_left hHead, CostedWith.bind_val, CostedWith.op_val]
      cases acc with
      | none => rfl
      | some prev => dsimp only [pickBetterAction]; split <;> rfl
    · rcases h with hSome | ⟨a, hMem, hLegal⟩
      · left
        dsimp only
        unfold smdpChooseFoldStep
        rw [CostedWith.dite_val, dite_eq_right hHead, CostedWith.op_val]
        exact hSome
      · rcases List.mem_cons.mp hMem with rfl | hTail
        · exact absurd hLegal hHead
        · exact Or.inr ⟨a, hTail, hLegal⟩

@[expose] def smdpChooseActionCosted {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    SmdpCosted { a : Fin cfg.model.actionCount // allowed[a] = true } := do
  let idxs ← CostedWith.attach (CostedWith.finRange cfg.model.actionCount)
  let best ← CostedWith.attach (CostedWith.foldl (smdpChooseFoldStep state z allowed) none idxs.val)
  match hBest : best.val with
  | some pair => CostedWith.pure pair.1
  | none => False.elim (by
      have hIsSome := smdpChooseFold_isSome state z allowed (List.finRange cfg.model.actionCount) none
        (Or.inr (let ⟨a, ha⟩ := hNonempty; ⟨a, List.mem_finRange a, ha⟩))
      have hEq : best.val = (List.finRange cfg.model.actionCount).foldl
          (fun a c => (smdpChooseFoldStep state z allowed a c).val) none := by
        rw [best.property, CostedWith.foldl_val, idxs.property, CostedWith.finRange_val]
      rw [← hEq, hBest] at hIsSome; exact Bool.noConfusion hIsSome)

@[expose] def smdpChooseAction {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) : Fin cfg.model.actionCount :=
  (smdpChooseActionCosted state z allowed hNonempty).val.val

theorem smdpChooseAction_legal {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    allowed[smdpChooseAction state z allowed hNonempty] = true :=
  (smdpChooseActionCosted state z allowed hNonempty).val.property

@[expose] def smdpChooseActionWorkBound (cfg : PlannerConfig) (κ : CostsOf SmdpSite) : Nat :=
  Library.finRange.control (κ .visit) cfg.model.actionCount +
    (Library.foldl.work (κ .visit) cfg.model.actionCount
      (linearEvalWork cfg.model.latentDim (fun s => κ (.planner s)) + κ .smdpChoose) + 0)

theorem smdpChooseActionCosted_within {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) (κ : CostsOf SmdpSite) :
    (smdpChooseActionCosted state z allowed hNonempty).Within κ (smdpChooseActionWorkBound cfg κ) := by
  unfold smdpChooseActionCosted smdpChooseActionWorkBound
  refine CostedWith.bind_within (CostedWith.attach_within (CostedWith.finRange_within cfg.model.actionCount κ)) ?_
  refine CostedWith.bind_within_all ?_ (fun best => by
    split
    · exact CostedWith.pure_within _ κ
    · rename_i hNone; exfalso
      have hIsSome := smdpChooseFold_isSome state z allowed (List.finRange cfg.model.actionCount) none
        (Or.inr (let ⟨a, ha⟩ := hNonempty; ⟨a, List.mem_finRange a, ha⟩))
      have hEq : best.val = (List.finRange cfg.model.actionCount).foldl
          (fun a c => (smdpChooseFoldStep state z allowed a c).val) none := by
        rw [best.property, CostedWith.foldl_val, CostedWith.attach_val, CostedWith.finRange_val]
      rw [← hEq, hNone] at hIsSome; exact Bool.noConfusion hIsSome)
  apply CostedWith.attach_within; rw [CostedWith.attach_val, CostedWith.finRange_val]
  have hFold := CostedWith.foldl_within (step := smdpChooseFoldStep state z allowed) (init := none)
    (items := List.finRange cfg.model.actionCount) (κ := κ)
    (bound := linearEvalWork cfg.model.latentDim (fun s => κ (.planner s)) + κ .smdpChoose)
    (fun acc cand _ => CostedWith.dite_within
      (fun _ => CostedWith.bind_mapSite_within_all
        ((state.actionValues.get cand).evalCosted_within z (fun s => κ (.planner s)))
        fun _ => CostedWith.op_within .smdpChoose _ κ)
      (fun _ => (CostedWith.op_within .smdpChoose acc κ).mono (Nat.le_add_left _ _)))
  rw [List.length_finRange] at hFold; exact hFold

@[expose] def smdpChooseActionFromMask {cfg : PlannerConfig} {maxActions : Word.Count}
    (hActions : maxActions.word.toNat = cfg.model.actionCount)
    (state : SmdpPlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (mask : Acorn.Poly.ActionMask maxActions) : Fin maxActions.word.toNat :=
  let allowed : Vector Bool cfg.model.actionCount := mask.allowed.cast hActions
  have hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true :=
    let ⟨a, ha⟩ := mask.nonempty; ⟨a.cast hActions, by simpa [allowed] using ha⟩
  (smdpChooseAction state z allowed hNonempty).cast hActions.symm

theorem smdpChooseActionFromMask_legal {cfg : PlannerConfig} {maxActions : Word.Count}
    (hActions : maxActions.word.toNat = cfg.model.actionCount)
    (state : SmdpPlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (mask : Acorn.Poly.ActionMask maxActions) :
    mask.allowed[smdpChooseActionFromMask hActions state z mask] = true := by
  let allowed : Vector Bool cfg.model.actionCount := mask.allowed.cast hActions
  have hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true :=
    let ⟨a, ha⟩ := mask.nonempty; ⟨a.cast hActions, by simpa [allowed] using ha⟩
  simpa [smdpChooseActionFromMask, allowed] using smdpChooseAction_legal state z allowed hNonempty

@[expose] def smdpChooseOptionCosted {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount) :
    SmdpCosted (Fin cfg.model.optionCount × ValueScalar) := do
  let opt0 : Fin cfg.model.optionCount := ⟨0, hOpt⟩
  let val0 ← ((state.optionValues.get opt0).evalCosted z).mapSite SmdpSite.planner
  let idxs ← CostedWith.finRange cfg.model.optionCount
  CostedWith.foldl (fun best cand => do
    let candVal ← ((state.optionValues.get cand).evalCosted z).mapSite SmdpSite.planner
    CostedWith.op .smdpChoose (if best.2.value.less candVal.value then (cand, candVal) else best))
    (opt0, val0) idxs

@[expose] def smdpChooseOptionWorkBound (cfg : PlannerConfig) (κ : CostsOf SmdpSite) : Nat :=
  linearEvalWork cfg.model.latentDim (fun s => κ (.planner s)) +
    (Library.finRange.control (κ .visit) cfg.model.optionCount +
      Library.foldl.work (κ .visit) cfg.model.optionCount
        (linearEvalWork cfg.model.latentDim (fun s => κ (.planner s)) + κ .smdpChoose))

theorem smdpChooseOptionCosted_within {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount) (κ : CostsOf SmdpSite) :
    (smdpChooseOptionCosted state z hOpt).Within κ (smdpChooseOptionWorkBound cfg κ) := by
  unfold smdpChooseOptionCosted smdpChooseOptionWorkBound
  refine CostedWith.bind_mapSite_within_all
    ((state.optionValues.get ⟨0, hOpt⟩).evalCosted_within z (fun s => κ (.planner s))) fun val0 => ?_
  refine CostedWith.bind_within (CostedWith.finRange_within cfg.model.optionCount κ) ?_
  rw [CostedWith.finRange_val]
  have hF := CostedWith.foldl_within (κ := κ)
    (bound := linearEvalWork cfg.model.latentDim (fun s => κ (.planner s)) + κ .smdpChoose)
    (init := (⟨0, hOpt⟩, val0)) (items := List.finRange cfg.model.optionCount)
    (step := fun best cand => do
      let candVal ← ((state.optionValues.get cand).evalCosted z).mapSite SmdpSite.planner
      CostedWith.op .smdpChoose (if best.2.value.less candVal.value then (cand, candVal) else best))
    (fun _ cand _ => CostedWith.bind_mapSite_within_all
      ((state.optionValues.get cand).evalCosted_within z (fun s => κ (.planner s)))
      fun _ => CostedWith.op_within .smdpChoose _ κ)
  rw [List.length_finRange] at hF; exact hF

abbrev OptionPolicyFn (cfg : ModelConfig) : Type :=
  Fin cfg.optionCount → LatentVec cfg.latentDim → Vector UnitProb cfg.actionCount

@[expose] def smdpOptionBackupCosted {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (latent : LatentVec cfg.model.latentDim) :
    SmdpCosted (ValueScalar × Vector (LinearHead cfg.model.latentDim) cfg.model.optionCount × Bool) :=
  CostedWith.dite (0 < cfg.model.optionCount)
    (fun hOpt => do
      let opt : Fin cfg.model.optionCount :=
        ⟨state.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
      let policyProbs ← CostedWith.op .expectedBootstrap (optionPolicy opt latent)
      let pred ← (state.smdpOptions.get opt).expectedPredictCosted latent policyProbs
      let optTarget ← smdpBellmanTargetCosted state.stateValue pred
      let updatedOptHead ← ((state.optionValues.get opt).updateCosted
        cfg.planStepSize latent optTarget).mapSite SmdpSite.planner
      CostedWith.op .smdpBackupStep
        (optTarget, state.optionValues.set opt.val updatedOptHead opt.isLt, true))
    (fun _ => CostedWith.op .smdpBackupStep (zeroValue, state.optionValues, false))

@[expose] def smdpOptionBackupWork (actionCount d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  κ .expectedBootstrap +
    (smdpExpectedPredictWork actionCount d κ +
      (smdpBellmanTargetWork d κ +
        (linearUpdateWork d (fun s => κ (.planner s)) + κ .smdpBackupStep)))

theorem smdpOptionBackupCosted_within {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (latent : LatentVec cfg.model.latentDim)
    (κ : CostsOf SmdpSite) :
    (smdpOptionBackupCosted state optionPolicy latent).Within κ
      (smdpOptionBackupWork cfg.model.actionCount cfg.model.latentDim κ) := by
  unfold smdpOptionBackupCosted smdpOptionBackupWork
  refine CostedWith.dite_within (fun hOpt => ?_) (fun _ => ?_)
  · let opt : Fin cfg.model.optionCount :=
      ⟨state.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
    refine CostedWith.bind_within_all
      (CostedWith.op_within .expectedBootstrap (optionPolicy opt latent) κ) fun policyProbs => ?_
    refine CostedWith.bind_within_all
      ((state.smdpOptions.get opt).expectedPredictCosted_within latent policyProbs κ) fun pred => ?_
    refine CostedWith.bind_within_all
      (smdpBellmanTargetCosted_within state.stateValue pred κ) fun optTarget => ?_
    exact CostedWith.bind_mapSite_within_all
      ((state.optionValues.get opt).updateCosted_within cfg.planStepSize latent optTarget
        (fun s => κ (.planner s)))
      fun _ => CostedWith.op_within .smdpBackupStep _ κ
  · refine (CostedWith.op_within .smdpBackupStep (zeroValue, state.optionValues, false) κ).mono ?_
    omega

@[expose] def smdpDynaBackupStepCosted {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) :
    SmdpCosted (SmdpPlannerState cfg) :=
  CostedWith.dite (0 < state.queries.populatedCount)
    (fun hPop => do
      let pulled ← CostedWith.op .smdpBackupStep (state.queries.nextPopulatedQuery hPop)
      let query := pulled.2.1
      let nextQueries := pulled.2.2
      let primPred ← ((state.transitions.get query.action).predictCosted query.latent).mapSite
        SmdpSite.model
      let vNextPrim ← (state.stateValue.evalCosted primPred.nextLatent).mapSite SmdpSite.planner
      let primTarget := bellmanTarget cfg.gamma primPred.reward vNextPrim
      let updatedQ ← ((state.actionValues.get query.action).updateCosted
        cfg.planStepSize query.latent primTarget).mapSite SmdpSite.planner
      let optRes ← smdpOptionBackupCosted state optionPolicy query.latent
      let jointTarget := if optRes.2.2 then maxValueScalar primTarget optRes.1 else primTarget
      let updatedV ← (state.stateValue.updateCosted
        cfg.planStepSize query.latent jointTarget).mapSite SmdpSite.planner
      CostedWith.op .smdpBackupStep
        { state with
          queries := nextQueries
          stateValue := updatedV
          actionValues := state.actionValues.set query.action.val updatedQ query.action.isLt
          optionValues := optRes.2.1
          totalBackups := state.totalBackups + 1 })
    (fun _ => CostedWith.op .smdpBackupStep state)

@[expose] def smdpDynaBackupStep {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) : SmdpPlannerState cfg :=
  (smdpDynaBackupStepCosted state optionPolicy).val

@[expose] def smdpSingleBackupWork (actionCount d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  κ .smdpBackupStep +
    (transitionPredictWork d (fun s => κ (.model s)) +
      (linearEvalWork d (fun s => κ (.planner s)) +
        (linearUpdateWork d (fun s => κ (.planner s)) +
          (smdpOptionBackupWork actionCount d κ +
            (linearUpdateWork d (fun s => κ (.planner s)) + κ .smdpBackupStep)))))

theorem smdpDynaBackupStepCosted_within {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (κ : CostsOf SmdpSite) :
    (smdpDynaBackupStepCosted state optionPolicy).Within κ
      (smdpSingleBackupWork cfg.model.actionCount cfg.model.latentDim κ) := by
  unfold smdpDynaBackupStepCosted smdpSingleBackupWork
  refine CostedWith.dite_within (fun hPop => ?_) (fun _ => ?_)
  · refine CostedWith.bind_within_all (CostedWith.op_within .smdpBackupStep _ κ) fun pulled => ?_
    refine CostedWith.bind_mapSite_within_all
      ((state.transitions.get pulled.2.1.action).predictCosted_within pulled.2.1.latent
        (fun s => κ (.model s))) fun primPred => ?_
    refine CostedWith.bind_mapSite_within_all
      (state.stateValue.evalCosted_within primPred.nextLatent (fun s => κ (.planner s)))
      fun vNextPrim => ?_
    refine CostedWith.bind_mapSite_within_all
      ((state.actionValues.get pulled.2.1.action).updateCosted_within cfg.planStepSize
        pulled.2.1.latent (bellmanTarget cfg.gamma primPred.reward vNextPrim)
        (fun s => κ (.planner s))) fun _ => ?_
    refine CostedWith.bind_within_all
      (smdpOptionBackupCosted_within state optionPolicy pulled.2.1.latent κ) fun optRes => ?_
    exact CostedWith.bind_mapSite_within_all
      (state.stateValue.updateCosted_within cfg.planStepSize pulled.2.1.latent _
        (fun s => κ (.planner s)))
      fun _ => CostedWith.op_within .smdpBackupStep _ κ
  · refine (CostedWith.op_within .smdpBackupStep state κ).mono ?_
    omega

@[expose] def runSmdpBackupsCosted {cfg : PlannerConfig} (budget : Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model) :
    SmdpCosted (SmdpPlannerState cfg × Nat) := do
  let steps ← CostedWith.range budget
  CostedWith.foldl
    (fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
      CostedWith.dite (0 < acc.1.queries.populatedCount)
        (fun _ => do
          let next ← smdpDynaBackupStepCosted acc.1 optionPolicy
          CostedWith.pure (next, acc.2 + 1))
        (fun _ => CostedWith.pure acc))
    (state, 0) steps

@[expose] def runSmdpBackups {cfg : PlannerConfig} (budget : Nat) (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) : SmdpPlannerState cfg × Nat :=
  (runSmdpBackupsCosted budget state optionPolicy).val

@[expose] def smdpPlanBackupsWorkBound (budget actionCount d : Nat) (κ : CostsOf SmdpSite) : Nat :=
  Library.range.control (κ .visit) budget +
    Library.foldl.work (κ .visit) budget (smdpSingleBackupWork actionCount d κ + 0)

theorem runSmdpBackupsCosted_within {cfg : PlannerConfig} (budget : Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (κ : CostsOf SmdpSite) :
    (runSmdpBackupsCosted budget state optionPolicy).Within κ
      (smdpPlanBackupsWorkBound budget cfg.model.actionCount cfg.model.latentDim κ) := by
  unfold runSmdpBackupsCosted smdpPlanBackupsWorkBound
  refine CostedWith.bind_within (CostedWith.range_within budget κ) ?_
  rw [CostedWith.range_val]
  have hFold := CostedWith.foldl_within
    (step := fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
      CostedWith.dite (0 < acc.1.queries.populatedCount)
        (fun _ => do
          let next ← smdpDynaBackupStepCosted acc.1 optionPolicy
          CostedWith.pure (next, acc.2 + 1))
        (fun _ => CostedWith.pure acc))
    (init := (state, 0)) (items := List.range budget) (κ := κ)
    (bound := smdpSingleBackupWork cfg.model.actionCount cfg.model.latentDim κ + 0)
    (fun acc _ _ => CostedWith.dite_within
      (fun _ => CostedWith.bind_within_all
        (smdpDynaBackupStepCosted_within acc.1 optionPolicy κ) fun _ => CostedWith.pure_within _ κ)
      (fun _ => (CostedWith.pure_within acc κ).mono (Nat.zero_le _)))
  rw [List.length_range] at hFold; exact hFold

@[expose] def smdpModelLearnCosted {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (input : SmdpTransitionInput cfg.model) : SmdpCosted (SmdpPlannerState cfg) := do
  let updatedSlice ← ((state.transitions.get input.action).updateCosted
    cfg.model.stepSize input.prevLatent input.nextLatent input.reward).mapSite SmdpSite.model
  let nextTransitions := state.transitions.set input.action.val updatedSlice input.action.isLt
  let nextOptions ← CostedWith.attach (CostedWith.mapFinIdx state.smdpOptions
    fun idx optModel bound =>
      let optIdx : Fin cfg.model.optionCount := ⟨idx, bound⟩
      optModel.updateCosted cfg.model.traceMode cfg.model.lambda cfg.model.stepSize
        (input.optionTargetProbs.get optIdx) input.behaviorProb
        (input.optionTermProbs.get optIdx) (input.optionNextPolicies.get optIdx)
        input.prevLatent input.nextLatent input.action input.reward)
  let nextGvfPreds ← (CostedWith.mapVector (fun head => head.predictCosted input.nextLatent)
    state.gvfs).mapSite SmdpSite.model
  let nextGvfs ← (CostedWith.mapFinIdx state.gvfs fun idx head bound =>
    let gvfIdx : Fin cfg.model.gvfCount := ⟨idx, bound⟩
    let spec := cfg.model.gvfDag.get gvfIdx
    let rawCumulant := resolveCumulant gvfIdx spec.source input.nextLatent
      input.externalCumulants nextGvfPreds
    head.updateCosted spec.gamma cfg.model.stepSize cfg.model.traceMode cfg.model.lambda
      (input.gvfTargetProbs.get gvfIdx) input.behaviorProb
      input.prevLatent rawCumulant (nextGvfPreds.get gvfIdx)).mapSite SmdpSite.model
  let nextTrack ← CostedWith.op .trackStep
    (⟨advanceTrack state.track input.optionTermProbs input.trackEvent,
      advanceTrack_valid state.track state.trackValid input.optionTermProbs input.trackEvent⟩ :
      { t : OptionTrack // t.Valid cfg.model.optionCount })
  CostedWith.op .smdpModelStep
    { state with
      transitions := nextTransitions
      smdpOptions := nextOptions.val
      optionsGammaAligned := fun opt => by
        rw [nextOptions.property, CostedWith.mapFinIdx_val, vector_get_mapFinIdx]
        rw [SmdpOptionModel.updateCosted_gamma]
        exact state.optionsGammaAligned opt
      gvfs := nextGvfs
      track := nextTrack.val
      trackValid := nextTrack.property
      stepsApplied := state.stepsApplied + 1 }

@[expose] def smdpModelLearnWork (cfg : PlannerConfig) (κ : CostsOf SmdpSite) : Nat :=
  transitionUpdateWork cfg.model.latentDim (fun s => κ (.model s)) +
    (Library.mapFinIdx.work (κ .visit) cfg.model.optionCount
        (smdpOptionModelUpdateWork cfg.model.actionCount cfg.model.latentDim κ) +
      (Library.vectorMap.work (κ (.model .visit)) cfg.model.gvfCount
          (gvfPredictWork cfg.model.latentDim (fun s => κ (.model s))) +
        (Library.mapFinIdx.work (κ (.model .visit)) cfg.model.gvfCount
            (gvfHeadUpdateWork cfg.model.latentDim (fun s => κ (.model s))) +
          (κ .trackStep + κ .smdpModelStep))))

theorem smdpModelLearnCosted_within {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (input : SmdpTransitionInput cfg.model) (κ : CostsOf SmdpSite) :
    (smdpModelLearnCosted state input).Within κ (smdpModelLearnWork cfg κ) := by
  unfold smdpModelLearnCosted smdpModelLearnWork
  refine CostedWith.bind_mapSite_within_all
    ((state.transitions.get input.action).updateCosted_within cfg.model.stepSize
      input.prevLatent input.nextLatent input.reward (fun s => κ (.model s))) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.attach_within (CostedWith.mapFinIdx_within fun idx =>
      (state.smdpOptions.get idx).updateCosted_within cfg.model.traceMode cfg.model.lambda
        cfg.model.stepSize (input.optionTargetProbs.get idx) input.behaviorProb
        (input.optionTermProbs.get idx) (input.optionNextPolicies.get idx)
        input.prevLatent input.nextLatent input.action input.reward κ)) fun _ => ?_
  refine CostedWith.bind_mapSite_within_all
    (CostedWith.mapVector_within fun head _ =>
      head.predictCosted_within input.nextLatent (fun s => κ (.model s))) fun nextPreds => ?_
  refine CostedWith.bind_mapSite_within_all
    (CostedWith.mapFinIdx_within fun idx =>
      (state.gvfs.get idx).updateCosted_within (cfg.model.gvfDag.get idx).gamma cfg.model.stepSize
        cfg.model.traceMode cfg.model.lambda (input.gvfTargetProbs.get idx) input.behaviorProb
        input.prevLatent _ (nextPreds.get idx) (fun s => κ (.model s))) fun _ => ?_
  exact CostedWith.bind_within_all (CostedWith.op_within .trackStep _ κ) fun _ =>
    CostedWith.op_within .smdpModelStep _ κ

@[expose] def smdpLearnAndPlanCosted {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    SmdpCosted (SmdpPlannerState cfg × PlannerStepReceipt) := do
  let learned ← smdpModelLearnCosted state input
  let recordedQueries ← CostedWith.op .smdpBackupStep
    (learned.queries.push cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩)
  let vNextReal ← (learned.stateValue.evalCosted input.nextLatent).mapSite SmdpSite.planner
  let realTarget := bellmanTarget cfg.gamma input.reward vNextReal
  let updatedQ ← ((learned.actionValues.get input.action).updateCosted
    cfg.planStepSize input.prevLatent realTarget).mapSite SmdpSite.planner
  let updatedV ← (learned.stateValue.updateCosted
    cfg.planStepSize input.prevLatent realTarget).mapSite SmdpSite.planner
  let afterLearn : SmdpPlannerState cfg :=
    { learned with
      queries := recordedQueries
      stateValue := updatedV
      actionValues := learned.actionValues.set input.action.val updatedQ input.action.isLt }
  let planned ← runSmdpBackupsCosted cfg.planBudget afterLearn optionPolicy
  let receipt : PlannerStepReceipt :=
    ⟨planned.2, .learnCurrent :: List.replicate planned.2 .planBackup⟩
  CostedWith.op .smdpClose (planned.1, receipt)

@[expose] def smdpLearnAndPlan {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    SmdpPlannerState cfg × PlannerStepReceipt :=
  (smdpLearnAndPlanCosted state optionPolicy input).val

@[expose] def smdpLearnAndPlanWorkBound (cfg : PlannerConfig) (κ : CostsOf SmdpSite) : Nat :=
  smdpModelLearnWork cfg κ +
    (κ .smdpBackupStep +
      (linearEvalWork cfg.model.latentDim (fun s => κ (.planner s)) +
        (linearUpdateWork cfg.model.latentDim (fun s => κ (.planner s)) +
          (linearUpdateWork cfg.model.latentDim (fun s => κ (.planner s)) +
            (smdpPlanBackupsWorkBound cfg.planBudget cfg.model.actionCount cfg.model.latentDim κ +
              κ .smdpClose)))))

theorem smdpLearnAndPlanCosted_within {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model)
    (κ : CostsOf SmdpSite) :
    (smdpLearnAndPlanCosted state optionPolicy input).Within κ (smdpLearnAndPlanWorkBound cfg κ) := by
  unfold smdpLearnAndPlanCosted smdpLearnAndPlanWorkBound
  refine CostedWith.bind_within_all (smdpModelLearnCosted_within state input κ) fun learned => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .smdpBackupStep _ κ) fun _ => ?_
  refine CostedWith.bind_mapSite_within_all
    (learned.stateValue.evalCosted_within input.nextLatent (fun s => κ (.planner s)))
    fun vNextReal => ?_
  refine CostedWith.bind_mapSite_within_all
    ((learned.actionValues.get input.action).updateCosted_within cfg.planStepSize
      input.prevLatent (bellmanTarget cfg.gamma input.reward vNextReal)
      (fun s => κ (.planner s))) fun _ => ?_
  refine CostedWith.bind_mapSite_within_all
    (learned.stateValue.updateCosted_within cfg.planStepSize input.prevLatent
      (bellmanTarget cfg.gamma input.reward vNextReal) (fun s => κ (.planner s))) fun _ => ?_
  exact CostedWith.bind_within_all
    (runSmdpBackupsCosted_within cfg.planBudget _ optionPolicy κ) fun _ =>
    CostedWith.op_within .smdpClose _ κ

@[expose] def smdpParamCount (cfg : PlannerConfig) : Nat :=
  let d := cfg.model.latentDim
  let A := cfg.model.actionCount
  let O := cfg.model.optionCount
  let G := cfg.model.gvfCount
  A * (5 * d + 1) + O * A * (4 * d + 2) + G * (d + 1) + (1 + A + O) * (d + 1)

section Codecs
open Checkpoint Checkpoint.Format
@[expose] def smdpBinary32Format : Format Binary32 := binary32Codec.format
@[expose] def smdpBinary32Format_boundedExact : smdpBinary32Format.BoundedExact :=
  ofCodecBounded binary32Codec_boundedCanonical
@[expose] def smdpBounded32Format (range : Interval32) : Format (Bounded32 range) :=
  smdpBinary32Format.filterMap (Bounded32.admit range) Bounded32.value
@[expose] def smdpBounded32Format_boundedExact (range : Interval32) :
    (smdpBounded32Format range).BoundedExact :=
  filterMap_boundedExact smdpBinary32Format_boundedExact Bounded32.admit_self
    (fun raw value h => (Bounded32.admit_exact range raw value h).1)
@[expose] def smdpWeightFormat : Format ModelWeight := smdpBounded32Format weightRange
@[expose] def smdpTraceFormat : Format ModelTrace := smdpBounded32Format traceRange
@[expose] def smdpUnitProbFormat : Format UnitProb := smdpBounded32Format Acorn.Poly.unitInterval
@[expose] def smdpStrictDiscountFormat : Format StrictDiscount :=
  smdpBounded32Format strictDiscountRange
@[expose] def optionDiscountFormat (gamma : StrictDiscount) : Format (OptionDiscount gamma) :=
  smdpBounded32Format (optionDiscountRange gamma)
def optionDiscountFormat_boundedExact (gamma : StrictDiscount) :
    (optionDiscountFormat gamma).BoundedExact :=
  smdpBounded32Format_boundedExact (optionDiscountRange gamma)
@[expose] def smdpOptionSliceFormat (d : Nat) : Format (SmdpOptionSlice d) :=
  (((smdpWeightFormat.vector d).pair smdpWeightFormat).pair
    (((smdpWeightFormat.vector d).pair smdpWeightFormat).pair
      (((smdpWeightFormat.vector d).pair (smdpWeightFormat.vector d)).pair
        ((smdpTraceFormat.vector d).pair smdpTraceFormat)))).map
    (fun raw => ⟨raw.1.1, raw.1.2, raw.2.1.1, raw.2.1.2, raw.2.2.1.1, raw.2.2.1.2,
      raw.2.2.2.1, raw.2.2.2.2⟩)
    (fun s => ((s.rewardWeights, s.rewardBias), ((s.gammaTauWeights, s.gammaTauBias),
      ((s.outcomeDiag, s.outcomeBias), (s.trace, s.biasTrace)))))
@[expose] def smdpOptionSliceFormat_boundedExact (d : Nat) :
    (smdpOptionSliceFormat d).BoundedExact :=
  let wb := smdpBounded32Format_boundedExact weightRange
  let tb := smdpBounded32Format_boundedExact traceRange
  map_boundedExact
    (pair_boundedExact (pair_boundedExact (vector_boundedExact wb d) wb)
      (pair_boundedExact (pair_boundedExact (vector_boundedExact wb d) wb)
        (pair_boundedExact (pair_boundedExact (vector_boundedExact wb d) (vector_boundedExact wb d))
          (pair_boundedExact (vector_boundedExact tb d) tb))))
    (fun s => by cases s; rfl) (fun raw => by rcases raw with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl)
@[expose] def smdpOptionModelFormat (d actionCount : Nat) :
    Format (SmdpOptionModel d actionCount) :=
  (smdpStrictDiscountFormat.pair
    (((smdpOptionSliceFormat d).vector actionCount).pair
      (smdpUnitProbFormat.pair smdpStrictDiscountFormat))).filterMap
    (fun raw =>
      if h : raw.1.value.less raw.2.2.2.value = false then
        some ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2, by
          rw [Binary32.less_finite _ _ raw.1.legal.1 raw.2.2.2.legal.1,
            decide_eq_false_iff_not] at h; omega⟩
      else none)
    (fun m => (m.gamma, (m.slices, (m.lastTraceCoeff, m.lastGammaTau))))
@[expose] def smdpOptionModelFormat_boundedExact (d actionCount : Nat) :
    (smdpOptionModelFormat d actionCount).BoundedExact :=
  filterMap_boundedExact
    (pair_boundedExact (smdpBounded32Format_boundedExact strictDiscountRange)
      (pair_boundedExact (vector_boundedExact (smdpOptionSliceFormat_boundedExact d) actionCount)
        (pair_boundedExact (smdpBounded32Format_boundedExact Acorn.Poly.unitInterval)
          (smdpBounded32Format_boundedExact strictDiscountRange))))
    (fun m => by
      rcases m with ⟨g, sl, tc, gt, hLe⟩
      have hNotLess : g.value.less gt.value = false := by
        rw [Binary32.less_finite _ _ g.legal.1 gt.legal.1, decide_eq_false_iff_not]; omega
      simp only [hNotLess, ↓reduceDIte])
    (fun raw m hBuilt => by
      rcases raw with ⟨g, sl, tc, gt⟩; dsimp only at hBuilt
      split at hBuilt
      · cases hBuilt; rfl
      · contradiction)
@[expose] def smdpOptionModelWords (d actionCount : Nat) : Nat := actionCount * (5 * d + 3) + 3
@[expose] def smdpOptionModelMaxBytes (d actionCount : Nat) : Nat := 4 * smdpOptionModelWords d actionCount
theorem smdpOptionModelFormat_maxBytes (d actionCount : Nat) :
    (smdpOptionModelFormat_boundedExact d actionCount).bounds.maxBytes =
      smdpOptionModelMaxBytes d actionCount := by
  simp only [smdpOptionModelFormat_boundedExact, smdpOptionSliceFormat_boundedExact,
    smdpBounded32Format_boundedExact, smdpBinary32Format_boundedExact, filterMap_boundedExact,
    map_boundedExact, pair_boundedExact, vector_boundedExact, ofCodecBounded,
    binary32Codec_boundedCanonical, CodecResourceBounds.wrap, CodecResourceBounds.pair,
    CodecResourceBounds.repeatCount, CodecResourceBounds.fixedBytes,
    smdpOptionModelMaxBytes, smdpOptionModelWords]
  have h1 : d * 4 + 4 + (d * 4 + 4 + (d * 4 + d * 4 + (d * 4 + 4))) = 4 * (5 * d + 3) := by omega
  have h2 : actionCount * (4 * (5 * d + 3)) = 4 * (actionCount * (5 * d + 3)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm actionCount 4, Nat.mul_assoc]
  rw [h1, h2]; omega
@[expose] def smdpOptionModelSchemaTag : UInt64 := 0x534d44504f4d3231
@[expose] def smdpOptionModelEnvelopeSpec (d actionCount : Nat)
    (hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32) : EnvelopeSpec :=
  ⟨1, smdpOptionModelSchemaTag, smdpOptionModelMaxBytes d actionCount, hFits⟩
@[expose] def smdpOptionModelEnvelopeFormat (d actionCount : Nat)
    (hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32) :
    Format (SmdpOptionModel d actionCount) :=
  taggedFormat (smdpOptionModelEnvelopeSpec d actionCount hFits) (smdpOptionModelFormat d actionCount)
def smdpOptionModelEnvelopeFormat_boundedExact (d actionCount : Nat)
    (hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32) :
    (smdpOptionModelEnvelopeFormat d actionCount hFits).BoundedExact :=
  taggedFormat_boundedExact (smdpOptionModelEnvelopeSpec d actionCount hFits)
    (smdpOptionModelFormat_boundedExact d actionCount)
    (Nat.le_of_eq (smdpOptionModelFormat_maxBytes d actionCount))
@[expose] def alignedSmdpOptionFormat (d actionCount : Nat) (gamma : StrictDiscount) :
    Format { m : SmdpOptionModel d actionCount // m.gamma = gamma } :=
  (smdpOptionModelFormat d actionCount).filterMap
    (fun m => if h : m.gamma = gamma then some ⟨m, h⟩ else none) Subtype.val
def alignedSmdpOptionFormat_boundedExact (d actionCount : Nat) (gamma : StrictDiscount) :
    (alignedSmdpOptionFormat d actionCount gamma).BoundedExact :=
  filterMap_boundedExact (smdpOptionModelFormat_boundedExact d actionCount)
    (fun ⟨_, hm⟩ => by simp only [hm, ↓reduceDIte])
    (fun _ _ hBuilt => by
      split at hBuilt
      · cases hBuilt; rfl
      · contradiction)
@[expose] def alignedSmdpOptionsVecFormat (d actionCount optionCount : Nat)
    (gamma : StrictDiscount) :
    Format { opts : Vector (SmdpOptionModel d actionCount) optionCount //
      ∀ o : Fin optionCount, (opts.get o).gamma = gamma } :=
  ((alignedSmdpOptionFormat d actionCount gamma).vector optionCount).map
    (fun v => ⟨v.map Subtype.val, fun o => by rw [vector_get_map]; exact (v.get o).property⟩)
    (fun ⟨opts, hAligned⟩ => Vector.ofFn fun o => ⟨opts.get o, hAligned o⟩)
def alignedSmdpOptionsVecFormat_boundedExact (d actionCount optionCount : Nat)
    (gamma : StrictDiscount) :
    (alignedSmdpOptionsVecFormat d actionCount optionCount gamma).BoundedExact :=
  map_boundedExact
    (vector_boundedExact (alignedSmdpOptionFormat_boundedExact d actionCount gamma) optionCount)
    (fun ⟨_, _⟩ => by apply Subtype.ext; ext i hi; simp [Vector.get])
    (fun _ => by ext i hi; simp [Vector.get])
@[expose] def exactGammaFormat (gamma : StrictDiscount) : Format Unit :=
  smdpStrictDiscountFormat.filterMap (fun g => if g = gamma then some () else none) (fun _ => gamma)
def exactGammaFormat_boundedExact (gamma : StrictDiscount) :
    (exactGammaFormat gamma).BoundedExact :=
  filterMap_boundedExact (smdpBounded32Format_boundedExact strictDiscountRange)
    (fun u => by cases u; simp)
    (fun _ _ hBuilt => by
      split at hBuilt
      · rename_i hEq; cases hBuilt; exact hEq.symm
      · contradiction)

@[expose] def smdpModelsBundleFormat (cfg : PlannerConfig) :
    Format (Unit × Vector (TransitionSlice cfg.model.latentDim) cfg.model.actionCount ×
      { opts : Vector (SmdpOptionModel cfg.model.latentDim cfg.model.actionCount) cfg.model.optionCount //
        ∀ o : Fin cfg.model.optionCount, (opts.get o).gamma = cfg.gamma } ×
      Vector (GvfHeadState cfg.model.latentDim) cfg.model.gvfCount) :=
  (exactGammaFormat cfg.gamma).pair
    (((transitionSliceFormat cfg.model.latentDim).vector cfg.model.actionCount).pair
      ((alignedSmdpOptionsVecFormat cfg.model.latentDim cfg.model.actionCount
          cfg.model.optionCount cfg.gamma).pair
        ((gvfHeadStateFormat cfg.model.latentDim).vector cfg.model.gvfCount)))
def smdpModelsBundleFormat_boundedExact (cfg : PlannerConfig) :
    (smdpModelsBundleFormat cfg).BoundedExact :=
  pair_boundedExact (exactGammaFormat_boundedExact cfg.gamma)
    (pair_boundedExact
      (vector_boundedExact (transitionSliceFormat_boundedExact cfg.model.latentDim) cfg.model.actionCount)
      (pair_boundedExact
        (alignedSmdpOptionsVecFormat_boundedExact cfg.model.latentDim cfg.model.actionCount
          cfg.model.optionCount cfg.gamma)
        (vector_boundedExact (gvfHeadStateFormat_boundedExact cfg.model.latentDim) cfg.model.gvfCount)))
@[expose] def smdpValuesBundleFormat (cfg : PlannerConfig) :
    Format (QuerySet cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity ×
      LinearHead cfg.model.latentDim × Vector (LinearHead cfg.model.latentDim) cfg.model.actionCount ×
      Vector (LinearHead cfg.model.latentDim) cfg.model.optionCount ×
      { t : OptionTrack // t.Valid cfg.model.optionCount } × UInt64 × UInt64) :=
  (querySetFormat cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity).pair
    ((linearHeadFormat cfg.model.latentDim).pair
      (((linearHeadFormat cfg.model.latentDim).vector cfg.model.actionCount).pair
        (((linearHeadFormat cfg.model.latentDim).vector cfg.model.optionCount).pair
          ((validOptionTrackFormat cfg.model.optionCount).pair
            (u64Codec.format.pair u64Codec.format)))))
def smdpValuesBundleFormat_boundedExact (cfg : PlannerConfig) :
    (smdpValuesBundleFormat cfg).BoundedExact :=
  have hActFits : cfg.model.actionCount ≤ 256 ^ 4 := Nat.le_trans cfg.model.actionCountBound (by decide)
  have hCapFits : cfg.queryCapacity + 1 ≤ 256 ^ 4 :=
    Nat.le_trans (Nat.succ_le_succ cfg.queryCapacityBound) (by decide)
  have hOptFits : cfg.model.optionCount ≤ 256 ^ 4 := Nat.le_trans cfg.model.optionCountBound (by decide)
  let lh := linearHeadFormat_boundedExact cfg.model.latentDim
  let u64b := ofCodecBounded u64Codec_boundedCanonical
  pair_boundedExact
    (querySetFormat_boundedExact cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity hActFits hCapFits)
    (pair_boundedExact lh (pair_boundedExact (vector_boundedExact lh cfg.model.actionCount)
      (pair_boundedExact (vector_boundedExact lh cfg.model.optionCount)
        (pair_boundedExact (validOptionTrackFormat_boundedExact cfg.model.optionCount hOptFits)
          (pair_boundedExact u64b u64b)))))
@[expose] def smdpPlannerStateFormat (cfg : PlannerConfig) : Format (SmdpPlannerState cfg) :=
  ((smdpModelsBundleFormat cfg).pair (smdpValuesBundleFormat cfg)).map
    (fun raw => ⟨raw.1.2.1, raw.1.2.2.1.val, raw.1.2.2.1.property, raw.1.2.2.2,
      raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1,
      raw.2.2.2.2.2.1.val, raw.2.2.2.2.2.1.property, raw.2.2.2.2.2.2.1, raw.2.2.2.2.2.2.2⟩)
    (fun s => (((), (s.transitions, (⟨s.smdpOptions, s.optionsGammaAligned⟩, s.gvfs))),
      (s.queries, (s.stateValue, (s.actionValues, (s.optionValues,
        (⟨s.track, s.trackValid⟩, (s.stepsApplied, s.totalBackups))))))))
def smdpPlannerStateFormat_boundedExact (cfg : PlannerConfig) :
    (smdpPlannerStateFormat cfg).BoundedExact :=
  map_boundedExact
    (pair_boundedExact (smdpModelsBundleFormat_boundedExact cfg) (smdpValuesBundleFormat_boundedExact cfg))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨⟨⟨⟩, _, ⟨_, _⟩, _⟩, _, _, _, _, ⟨_, _⟩, _, _⟩; rfl)
theorem smdpPlannerStateFormat_maxBytes (cfg : PlannerConfig) :
    (smdpPlannerStateFormat_boundedExact cfg).bounds.maxBytes =
      cfg.model.actionCount * (20 * cfg.model.latentDim + 4) +
      cfg.model.optionCount * smdpOptionModelMaxBytes cfg.model.latentDim cfg.model.actionCount +
      cfg.model.gvfCount * (8 * cfg.model.latentDim + 8) +
      cfg.queryCapacity * (4 * cfg.model.latentDim + 4) +
      cfg.model.actionCount * (4 * cfg.model.latentDim + 4) +
      cfg.model.optionCount * (4 * cfg.model.latentDim + 4) + 4 * cfg.model.latentDim + 42 := by
  simp only [smdpPlannerStateFormat_boundedExact, smdpModelsBundleFormat_boundedExact,
    smdpValuesBundleFormat_boundedExact, exactGammaFormat_boundedExact,
    alignedSmdpOptionsVecFormat_boundedExact, alignedSmdpOptionFormat_boundedExact,
    smdpBounded32Format_boundedExact, smdpBinary32Format_boundedExact, map_boundedExact,
    pair_boundedExact, vector_boundedExact, filterMap_boundedExact, ofCodecBounded,
    binary32Codec_boundedCanonical, u64Codec_boundedCanonical, CodecResourceBounds.wrap,
    CodecResourceBounds.pair, CodecResourceBounds.repeatCount, CodecResourceBounds.fixedBytes,
    smdpOptionModelFormat_maxBytes, transitionSliceFormat_maxBytes, gvfHeadStateFormat_maxBytes,
    querySetFormat_maxBytes, linearHeadFormat_maxBytes, validOptionTrackFormat_maxBytes]; omega
@[expose] def smdpPlannerMaxBytes (cfg : PlannerConfig) : Nat :=
  (smdpPlannerStateFormat_boundedExact cfg).bounds.maxBytes
@[expose] def smdpPlannerSchemaTag : UInt64 := 0x534d445056323031
@[expose] def smdpPlannerEnvelopeSpec (cfg : PlannerConfig)
    (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32) : EnvelopeSpec :=
  ⟨1, smdpPlannerSchemaTag, smdpPlannerMaxBytes cfg, hFits⟩
@[expose] def smdpPlannerEnvelopeFormat (cfg : PlannerConfig)
    (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32) : Format (SmdpPlannerState cfg) :=
  taggedFormat (smdpPlannerEnvelopeSpec cfg hFits) (smdpPlannerStateFormat cfg)
def smdpPlannerEnvelopeFormat_boundedExact (cfg : PlannerConfig)
    (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32) :
    (smdpPlannerEnvelopeFormat cfg hFits).BoundedExact :=
  taggedFormat_boundedExact (smdpPlannerEnvelopeSpec cfg hFits)
    (smdpPlannerStateFormat_boundedExact cfg) (Nat.le_refl _)
end Codecs
end Acorn.V2.SmdpOptionPlanner
