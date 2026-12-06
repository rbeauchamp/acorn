module

public import AcornContracts.Envelope
public import AcornContracts.Format
public import AcornContracts.Rng
public import AcornPrimitives.AmortizedPlanner
public import AcornPrimitives.CompactTrunk
public import AcornPrimitives.DiagonalRtu
public import AcornPrimitives.LatentActionModel
public import AcornPrimitives.RealSwiftTd
public import AcornPrimitives.SmdpOptionPlanner
public import AcornAgentV2.Config

public section

namespace Acorn.V2.Agent

structure PrevStep (cfg : AgentConfig) where
  rtuFeats : Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim
  latent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim
  action : Fin cfg.maxActions.word.toNat
  behaviorProb : Acorn.V2.LatentActionModel.UnitProb
  targetProb : Acorn.V2.LatentActionModel.UnitProb
  optionTargetProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  deriving DecidableEq

structure State (cfg : AgentConfig) where
  rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim
  rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  trunk : Acorn.CompactTrunk.TrunkState cfg.trunkShape
  control : Acorn.RealSwiftTd.RealSwiftSarsaState cfg.sarsaCfg cfg.controlDim cfg.maxActions
  planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig
  controlRng : Acorn.CompactTrunk.NonZeroXoshiro
  prevStep : Option (PrevStep cfg)

@[expose] def controlRngSeedSalt : UInt64 := 0x9e3779b97f4a7c15

@[expose] def rtuRngSeedSalt : UInt64 := 0x517cc1b727220a95

@[expose] def rtuWeightBaseBits : UInt32 := 0x3f000000

@[expose] def trunkOffDiagInBaseBits : UInt32 := 0x3a000000

@[expose] def trunkOffDiagOutBaseBits : UInt32 := 0x38800000

@[expose] def signedBandWord32 (baseBits : UInt32) (word : UInt64) : Binary32 :=
  let signBit : UInt32 := if (word &&& 1) == 0 then 0 else 0x80000000
  let mantBits : UInt32 := ((word >>> 1) &&& 0xffff).toUInt32 * 128
  ⟨signBit + baseBits + mantBits⟩

theorem signedBandWord32_magnitude (baseBits : UInt32) (word : UInt64)
    (hBase : baseBits.toNat + 0x7fff80 < 2 ^ 31) :
    let w := signedBandWord32 baseBits word
    baseBits.toNat ≤ w.magnitude ∧ w.magnitude ≤ baseBits.toNat + 0x7fff80 := by
  have hMask64 : ((word >>> 1) &&& 0xffff).toNat ≤ 0xffff := by
    rw [UInt64.toNat_and]
    exact Nat.le_trans Nat.and_le_right (by decide)
  have hTo32 : (((word >>> 1) &&& 0xffff).toUInt32).toNat = ((word >>> 1) &&& 0xffff).toNat := by
    rw [UInt64.toNat_toUInt32]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMask64 (by decide))
  have hMant : (((word >>> 1) &&& 0xffff).toUInt32 * 128).toNat ≤ 0x7fff80 := by
    rw [UInt32.toNat_mul, hTo32]
    have h128 : (128 : UInt32).toNat = 128 := by decide
    rw [h128, Nat.mod_eq_of_lt (by omega)]
    omega
  have hMask31 : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
  have hMag : (signedBandWord32 baseBits word).magnitude =
      baseBits.toNat + (((word >>> 1) &&& 0xffff).toUInt32 * 128).toNat := by
    unfold signedBandWord32 Binary32.magnitude
    dsimp only
    rw [UInt32.toNat_and, hMask31, Nat.and_two_pow_sub_one_eq_mod]
    cases hS : ((word &&& 1) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hSign : (0x80000000 : UInt32).toNat = 2 ^ 31 := by decide
      have hSub : ((0x80000000 : UInt32) + baseBits).toNat = 2 ^ 31 + baseBits.toNat := by
        rw [UInt32.toNat_add, hSign]
        exact Nat.mod_eq_of_lt (by omega)
      have hTot : ((0x80000000 : UInt32) + baseBits +
          ((word >>> 1) &&& 0xffff).toUInt32 * 128).toNat =
          2 ^ 31 + baseBits.toNat + (((word >>> 1) &&& 0xffff).toUInt32 * 128).toNat := by
        rw [UInt32.toNat_add, hSub]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hTot]
      omega
    · simp only [↓reduceIte, UInt32.zero_add]
      have hTot : (baseBits + ((word >>> 1) &&& 0xffff).toUInt32 * 128).toNat =
          baseBits.toNat + (((word >>> 1) &&& 0xffff).toUInt32 * 128).toNat := by
        rw [UInt32.toNat_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hTot]
      exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [hMag]
  omega

theorem signedBandWord32_finite (baseBits : UInt32) (word : UInt64)
    (hBase : baseBits.toNat + 0x7fff80 < 0x7f800000) :
    (signedBandWord32 baseBits word).Finite := by
  have hM := signedBandWord32_magnitude baseBits word (by omega)
  unfold Binary32.Finite
  omega

theorem signedBandWord32_weightContains (baseBits : UInt32) (word : UInt64)
    (hBase : baseBits.toNat + 0x7fff80 ≤ 0x47800000) :
    Acorn.CompactTrunk.weightDomain.range.Contains (signedBandWord32 baseBits word) := by
  have hM := signedBandWord32_magnitude baseBits word (by omega)
  refine ⟨by unfold Binary32.Finite; omega, ?_, ?_⟩
  · have hLo : Acorn.CompactTrunk.weightDomain.range.lower.key = -(0x47800000 : Int) := by decide
    rw [hLo, Binary32.key_eq_negative]
    cases (signedBandWord32 baseBits word).negative <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      omega
  · have hHi : Acorn.CompactTrunk.weightDomain.range.upper.key = (0x47800000 : Int) := by decide
    rw [hHi, Binary32.key_eq_negative]
    cases (signedBandWord32 baseBits word).negative <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      omega

@[expose] def v2NonZeroRtuWeight (word : UInt64) : Acorn.DiagonalRtu.Finite32 :=
  ⟨signedBandWord32 rtuWeightBaseBits word, signedBandWord32_finite rtuWeightBaseBits word (by decide)⟩

@[expose] def v2DiagTrunkWeight (word : UInt64) : Acorn.CompactTrunk.Weight32 :=
  if (word &&& 1) == 0 then ⟨Binary32.one, by decide⟩ else ⟨Binary32.one.negate, by decide⟩

@[expose] def v2OffDiagInWeight (word : UInt64) : Acorn.CompactTrunk.Weight32 :=
  ⟨signedBandWord32 trunkOffDiagInBaseBits word,
    signedBandWord32_weightContains trunkOffDiagInBaseBits word (by decide)⟩

@[expose] def v2OffDiagOutWeight (word : UInt64) : Acorn.CompactTrunk.Weight32 :=
  ⟨signedBandWord32 trunkOffDiagOutBaseBits word,
    signedBandWord32_weightContains trunkOffDiagOutBaseBits word (by decide)⟩

private def drawRowAcc {α : Type} (entry : Nat → UInt64 → α) :
    (col rem : Nat) → Rng.Xoshiro256 → List α × Rng.Xoshiro256
  | _, 0, rng => ([], rng)
  | col, rem + 1, rng =>
    let pair := rng.next
    let rest := drawRowAcc entry (col + 1) rem pair.2
    (entry col pair.1 :: rest.1, rest.2)

private theorem drawRowAcc_length {α : Type} (entry : Nat → UInt64 → α)
    (col rem : Nat) (rng : Rng.Xoshiro256) :
    (drawRowAcc entry col rem rng).1.length = rem := by
  induction rem generalizing col rng with
  | zero => rfl
  | succ rem ih => simp [drawRowAcc, ih]

private theorem drawRowAcc_rng {α : Type} (entry : Nat → UInt64 → α)
    (col rem : Nat) (rng : Rng.Xoshiro256) :
    (drawRowAcc entry col rem rng).2 = Rng.advance rem rng := by
  induction rem generalizing col rng with
  | zero => rfl
  | succ rem ih => simp only [drawRowAcc, ih, Rng.advance]

private theorem drawRowAcc_getElem {α : Type} (entry : Nat → UInt64 → α)
    (col rem : Nat) (rng : Rng.Xoshiro256) (j : Nat) (hj : j < rem) :
    ∃ w : UInt64,
      (drawRowAcc entry col rem rng).1[j]'(by rw [drawRowAcc_length]; exact hj) =
        entry (col + j) w := by
  induction rem generalizing col rng j with
  | zero => omega
  | succ rem ih =>
    cases j with
    | zero =>
      exact ⟨rng.next.1, by simp [drawRowAcc]⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (col + 1) rng.next.2 j (by omega)
      refine ⟨w, ?_⟩
      simpa [drawRowAcc, Nat.add_assoc, Nat.add_comm 1 j] using hw

private def drawMatrixAcc {α : Type} (entry : Nat → Nat → UInt64 → α) (cols : Nat) :
    (row rem : Nat) → Rng.Xoshiro256 → List (Vector α cols) × Rng.Xoshiro256
  | _, 0, rng => ([], rng)
  | row, rem + 1, rng =>
    let drawnRow := drawRowAcc (entry row) 0 cols rng
    let vec : Vector α cols :=
      ⟨drawnRow.1.toArray, by simpa using drawRowAcc_length (entry row) 0 cols rng⟩
    let rest := drawMatrixAcc entry cols (row + 1) rem drawnRow.2
    (vec :: rest.1, rest.2)

private theorem drawMatrixAcc_length {α : Type} (entry : Nat → Nat → UInt64 → α)
    (cols row rem : Nat) (rng : Rng.Xoshiro256) :
    (drawMatrixAcc entry cols row rem rng).1.length = rem := by
  induction rem generalizing row rng with
  | zero => rfl
  | succ rem ih => simp [drawMatrixAcc, ih]

private theorem drawMatrixAcc_rng {α : Type} (entry : Nat → Nat → UInt64 → α)
    (cols row rem : Nat) (rng : Rng.Xoshiro256) :
    (drawMatrixAcc entry cols row rem rng).2 = Rng.advance (rem * cols) rng := by
  induction rem generalizing row rng with
  | zero => simp [drawMatrixAcc, Rng.advance]
  | succ rem ih =>
    simp only [drawMatrixAcc, ih, drawRowAcc_rng, ← Rng.advance_add, Nat.succ_mul, Nat.add_comm]

private theorem drawMatrixAcc_getElem {α : Type} (entry : Nat → Nat → UInt64 → α)
    (cols row rem : Nat) (rng : Rng.Xoshiro256) (i j : Nat) (hi : i < rem) (hj : j < cols) :
    ∃ w : UInt64,
      ((drawMatrixAcc entry cols row rem rng).1[i]'(by rw [drawMatrixAcc_length]; exact hi))[j]'hj =
        entry (row + i) j w := by
  induction rem generalizing row rng i with
  | zero => omega
  | succ rem ih =>
    cases i with
    | zero =>
      obtain ⟨w, hw⟩ := drawRowAcc_getElem (entry row) 0 cols rng j hj
      refine ⟨w, ?_⟩
      simpa [drawMatrixAcc] using hw
    | succ i =>
      obtain ⟨w, hw⟩ := ih (row + 1) (drawRowAcc (entry row) 0 cols rng).2 i (by omega)
      refine ⟨w, ?_⟩
      simpa [drawMatrixAcc, Nat.add_assoc, Nat.add_comm 1 i] using hw

def v2InitialRtuParams (units inputDim : Nat) (seed : UInt64) :
    Acorn.DiagonalRtu.Params units inputDim :=
  let rng0 := Rng.Xoshiro256.seed (seed ^^^ rtuRngSeedSalt)
  let d1 := drawMatrixAcc (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units rng0
  let d2 := drawMatrixAcc (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units d1.2
  let wx1 : Vector (Vector Acorn.DiagonalRtu.Finite32 inputDim) units :=
    ⟨d1.1.toArray, by simpa using drawMatrixAcc_length (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units rng0⟩
  let wx2 : Vector (Vector Acorn.DiagonalRtu.Finite32 inputDim) units :=
    ⟨d2.1.toArray, by simpa using drawMatrixAcc_length (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units d1.2⟩
  { nuLog := Vector.replicate units Acorn.DiagonalRtu.NuLogParam.default
    thetaLog := Vector.replicate units Acorn.DiagonalRtu.ThetaLogParam.default
    wx1 := wx1
    wx2 := wx2 }

def v2InitialTrunkState (shape : Acorn.CompactTrunk.Shape)
    (_ : Acorn.CompactTrunk.InitScale32) (seed : UInt64) :
    Acorn.CompactTrunk.TrunkState shape :=
  let rng0 := Rng.Xoshiro256.seed seed
  let inEntry := fun r c w => if r == c then v2DiagTrunkWeight w else v2OffDiagInWeight w
  let outEntry := fun r c w => if r == c then v2DiagTrunkWeight w else v2OffDiagOutWeight w
  let drawnIn := drawMatrixAcc inEntry shape.inputDim 0 shape.hiddenDim rng0
  let drawnOut := drawMatrixAcc outEntry shape.hiddenDim 0 shape.outputDim drawnIn.2
  let wIn : Vector (Vector Acorn.CompactTrunk.Weight32 shape.inputDim) shape.hiddenDim :=
    ⟨drawnIn.1.toArray, by simpa using drawMatrixAcc_length inEntry shape.inputDim 0 shape.hiddenDim rng0⟩
  let wOut : Vector (Vector Acorn.CompactTrunk.Weight32 shape.hiddenDim) shape.outputDim :=
    ⟨drawnOut.1.toArray, by simpa using drawMatrixAcc_length outEntry shape.hiddenDim 0 shape.outputDim drawnIn.2⟩
  let zeroIn := Vector.replicate shape.hiddenDim
    (Vector.replicate shape.inputDim Acorn.CompactTrunk.zeroWeight)
  let zeroHidden := Vector.replicate shape.hiddenDim Acorn.CompactTrunk.zeroWeight
  let zeroOutMat := Vector.replicate shape.outputDim
    (Vector.replicate shape.hiddenDim Acorn.CompactTrunk.zeroWeight)
  let zeroOut := Vector.replicate shape.outputDim Acorn.CompactTrunk.zeroWeight
  { wIn := wIn
    bHidden := zeroHidden
    wOut := wOut
    bOut := zeroOut
    eIn := zeroIn
    eBias := zeroHidden
    eOut := zeroOutMat
    eOutBias := zeroOut
    utility := Vector.replicate shape.hiddenDim Acorn.CompactTrunk.zeroUtility
    age := Vector.replicate shape.hiddenDim 0
    replacementAcc := Acorn.CompactTrunk.zeroUnitRate
    rng := drawnOut.2
    rngNonzero := by
      dsimp only [drawnOut, drawnIn]
      rw [drawMatrixAcc_rng, drawMatrixAcc_rng]
      exact Rng.advance_nonzero _ _ (Rng.advance_nonzero _ _ (Rng.seed_nonzero seed)) }

@[expose] def TrunkZeroBias {shape : Acorn.CompactTrunk.Shape}
    (trunk : Acorn.CompactTrunk.TrunkState shape) : Prop :=
  Acorn.CompactTrunk.ZeroBias trunk

@[expose] def RtuZeroHidden {units inputDim : Nat}
    (rtu : Acorn.DiagonalRtu.LinearState units inputDim) : Prop :=
  (∀ i : Fin units, (rtu.h1.get i).value = Binary32.zero ∨
    (rtu.h1.get i).value = Binary32.zero.negate) ∧
  (∀ i : Fin units, (rtu.h2.get i).value = Binary32.zero ∨
    (rtu.h2.get i).value = Binary32.zero.negate)

def State.initial (cfg : AgentConfig) (seed : UInt64) : State cfg where
  rtuParams := v2InitialRtuParams cfg.rtuUnits cfg.obsDim seed
  rtuState := Acorn.DiagonalRtu.LinearState.zero cfg.rtuUnits cfg.obsDim
  trunk := v2InitialTrunkState cfg.trunkShape cfg.trunkCfg.initScale seed
  control := Acorn.RealSwiftTd.RealSwiftSarsaState.initial cfg.sarsaCfg cfg.controlDim cfg.maxActions
  planner := Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial cfg.plannerConfig
  controlRng := ⟨Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt),
    Rng.seed_nonzero (seed ^^^ controlRngSeedSalt)⟩
  prevStep := none

theorem State.initial_trunkZeroBias (cfg : AgentConfig) (seed : UInt64) :
    TrunkZeroBias (State.initial cfg seed).trunk :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem State.initial_trunk_zeroTraces_and_age (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).trunk.eIn =
      Vector.replicate cfg.trunkShape.hiddenDim
        (Vector.replicate cfg.trunkShape.inputDim Acorn.CompactTrunk.zeroWeight) ∧
    (State.initial cfg seed).trunk.eOut =
      Vector.replicate cfg.trunkShape.outputDim
        (Vector.replicate cfg.trunkShape.hiddenDim Acorn.CompactTrunk.zeroWeight) ∧
    (State.initial cfg seed).trunk.age = Vector.replicate cfg.trunkShape.hiddenDim 0 ∧
    (State.initial cfg seed).trunk.replacementAcc = Acorn.CompactTrunk.zeroUnitRate :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem State.initial_rtuZeroHidden (cfg : AgentConfig) (seed : UInt64) :
    RtuZeroHidden (State.initial cfg seed).rtuState :=
  ⟨fun i => Or.inl (by
      change ((Vector.replicate cfg.rtuUnits Acorn.DiagonalRtu.Finite32.zero)[i.val]'i.isLt).value = _
      rw [Vector.getElem_replicate i.isLt]; rfl),
   fun i => Or.inl (by
      change ((Vector.replicate cfg.rtuUnits Acorn.DiagonalRtu.Finite32.zero)[i.val]'i.isLt).value = _
      rw [Vector.getElem_replicate i.isLt]; rfl)⟩

theorem State.initial_rtuParams_nuLog (cfg : AgentConfig) (seed : UInt64) (u : Fin cfg.rtuUnits) :
    (State.initial cfg seed).rtuParams.nuLog.get u = Acorn.DiagonalRtu.NuLogParam.default := by
  change (Vector.replicate cfg.rtuUnits Acorn.DiagonalRtu.NuLogParam.default)[u.val]'u.isLt = _
  exact Vector.getElem_replicate u.isLt

theorem State.initial_rtuParams_thetaLog (cfg : AgentConfig) (seed : UInt64) (u : Fin cfg.rtuUnits) :
    (State.initial cfg seed).rtuParams.thetaLog.get u = Acorn.DiagonalRtu.ThetaLogParam.default := by
  change (Vector.replicate cfg.rtuUnits Acorn.DiagonalRtu.ThetaLogParam.default)[u.val]'u.isLt = _
  exact Vector.getElem_replicate u.isLt

theorem State.initial_rtuParams_wx1_entry (cfg : AgentConfig) (seed : UInt64)
    (u : Fin cfg.rtuUnits) (j : Fin cfg.obsDim) :
    ∃ w : UInt64, ((State.initial cfg seed).rtuParams.wx1.get u).get j = v2NonZeroRtuWeight w := by
  exact drawMatrixAcc_getElem (fun _ _ w => v2NonZeroRtuWeight w) cfg.obsDim 0 cfg.rtuUnits
    (Rng.Xoshiro256.seed (seed ^^^ rtuRngSeedSalt)) u.val j.val u.isLt j.isLt

theorem State.initial_rtuParams_wx2_entry (cfg : AgentConfig) (seed : UInt64)
    (u : Fin cfg.rtuUnits) (j : Fin cfg.obsDim) :
    ∃ w : UInt64, ((State.initial cfg seed).rtuParams.wx2.get u).get j = v2NonZeroRtuWeight w := by
  exact drawMatrixAcc_getElem (fun _ _ w => v2NonZeroRtuWeight w) cfg.obsDim 0 cfg.rtuUnits
    (drawMatrixAcc (fun _ _ w => v2NonZeroRtuWeight w) cfg.obsDim 0 cfg.rtuUnits
      (Rng.Xoshiro256.seed (seed ^^^ rtuRngSeedSalt))).2 u.val j.val u.isLt j.isLt

theorem State.initial_trunk_wIn_entry (cfg : AgentConfig) (seed : UInt64)
    (i : Fin cfg.trunkShape.hiddenDim) (j : Fin cfg.trunkShape.inputDim) :
    ∃ w : UInt64, ((State.initial cfg seed).trunk.wIn[i])[j] =
      if i.val == j.val then v2DiagTrunkWeight w else v2OffDiagInWeight w := by
  have h := drawMatrixAcc_getElem
    (fun r c w => if r == c then v2DiagTrunkWeight w else v2OffDiagInWeight w)
    cfg.trunkShape.inputDim 0 cfg.trunkShape.hiddenDim (Rng.Xoshiro256.seed seed)
    i.val j.val i.isLt j.isLt
  simpa only [State.initial, v2InitialTrunkState, Nat.zero_add, Fin.getElem_fin,
    Vector.getElem_mk, List.getElem_toArray] using h

theorem State.initial_trunk_wOut_entry (cfg : AgentConfig) (seed : UInt64)
    (k : Fin cfg.trunkShape.outputDim) (i : Fin cfg.trunkShape.hiddenDim) :
    ∃ w : UInt64, ((State.initial cfg seed).trunk.wOut[k])[i] =
      if k.val == i.val then v2DiagTrunkWeight w else v2OffDiagOutWeight w := by
  have h := drawMatrixAcc_getElem
    (fun r c w => if r == c then v2DiagTrunkWeight w else v2OffDiagOutWeight w)
    cfg.trunkShape.hiddenDim 0 cfg.trunkShape.outputDim
    (drawMatrixAcc (fun r c w => if r == c then v2DiagTrunkWeight w else v2OffDiagInWeight w)
      cfg.trunkShape.inputDim 0 cfg.trunkShape.hiddenDim (Rng.Xoshiro256.seed seed)).2
    k.val i.val k.isLt i.isLt
  simpa only [State.initial, v2InitialTrunkState, Nat.zero_add, Fin.getElem_fin,
    Vector.getElem_mk, List.getElem_toArray] using h

theorem State.initial_control (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).control =
      Acorn.RealSwiftTd.RealSwiftSarsaState.initial cfg.sarsaCfg cfg.controlDim cfg.maxActions := by
  rfl

theorem State.initial_controlRng (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).controlRng.val =
      Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt) := by
  rfl

theorem State.initial_planner (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).planner =
      Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial cfg.plannerConfig := by
  rfl

theorem State.initial_stepsApplied (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).planner.stepsApplied = 0 := by
  unfold State.initial Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial
  rfl

theorem State.initial_prevStep (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).prevStep = none := by
  rfl

@[expose] def State.optionTrack {cfg : AgentConfig} (s : State cfg) :
    Acorn.V2.LatentActionModel.OptionTrack :=
  s.planner.track

theorem State.initial_optionTrack (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).optionTrack = .idle := by
  unfold State.optionTrack State.initial Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial
  rfl

theorem State.optionTrack_valid {cfg : AgentConfig} (s : State cfg) :
    s.optionTrack.Valid cfg.optionCount :=
  s.planner.trackValid

@[expose] def prevStepRawFormat (cfg : AgentConfig) :
    Checkpoint.Format
      (Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim ×
        (Acorn.V2.LatentActionModel.LatentVec cfg.latentDim ×
          (Fin cfg.maxActions.word.toNat ×
            (Acorn.V2.LatentActionModel.UnitProb ×
              (Acorn.V2.LatentActionModel.UnitProb ×
                Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount))))) :=
  let upf := Acorn.RealSwiftTd.bounded32Format Acorn.Poly.unitInterval
  let lf := Acorn.RealSwiftTd.bounded32Format Acorn.Poly.unitSigned
  (Acorn.DiagonalRtu.finite32Format.vector cfg.rtuFeatureDim).pair
    ((lf.vector cfg.latentDim).pair
      ((Checkpoint.Format.fin 4 cfg.maxActions.word.toNat).pair
        (upf.pair (upf.pair (upf.vector cfg.optionCount)))))

@[expose] def prevStepFormat (cfg : AgentConfig) : Checkpoint.Format (PrevStep cfg) :=
  (prevStepRawFormat cfg).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1, raw.2.2.2.2.2⟩)
    (fun p =>
      (p.rtuFeats, (p.latent, (p.action, (p.behaviorProb, (p.targetProb, p.optionTargetProbs))))))

def prevStepRawFormat_boundedExact (cfg : AgentConfig) :
    (prevStepRawFormat cfg).BoundedExact :=
  have hActFits : cfg.maxActions.word.toNat ≤ 256 ^ 4 :=
    Nat.le_trans cfg.maxActionsBound (by decide)
  let upBe := Acorn.RealSwiftTd.bounded32Format_boundedExact Acorn.Poly.unitInterval
  Checkpoint.Format.pair_boundedExact
    (Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact cfg.rtuFeatureDim)
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact
        (Acorn.RealSwiftTd.bounded32Format_boundedExact Acorn.Poly.unitSigned) cfg.latentDim)
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.fin_boundedExact 4 cfg.maxActions.word.toNat hActFits)
        (Checkpoint.Format.pair_boundedExact upBe
          (Checkpoint.Format.pair_boundedExact upBe
            (Checkpoint.Format.vector_boundedExact upBe cfg.optionCount)))))

def prevStepFormat_boundedExact (cfg : AgentConfig) :
    (prevStepFormat cfg).BoundedExact :=
  Checkpoint.Format.map_boundedExact (prevStepRawFormat_boundedExact cfg)
    (fun p => by cases p; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _, _, _⟩; rfl)

abbrev StatePrefix (cfg : AgentConfig) :=
  (Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim ×
      Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim) ×
    Acorn.CompactTrunk.TrunkState cfg.trunkShape

abbrev StateMid (cfg : AgentConfig) :=
  Acorn.RealSwiftTd.RealSwiftSarsaState cfg.sarsaCfg cfg.controlDim cfg.maxActions ×
    Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig

abbrev StateBody (cfg : AgentConfig) :=
  StatePrefix cfg × (StateMid cfg × Option (PrevStep cfg))

@[expose] def statePrefixFormat (cfg : AgentConfig) : Checkpoint.Format (StatePrefix cfg) :=
  (Acorn.DiagonalRtu.linearCheckpointFormat cfg.rtuUnits cfg.obsDim).pair
    (Acorn.CompactTrunk.trunkStateFormat cfg.trunkShape)

def statePrefixFormat_boundedExact (cfg : AgentConfig) :
    (statePrefixFormat cfg).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    (Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact cfg.rtuUnits cfg.obsDim)
    (Acorn.CompactTrunk.trunkStateFormat_boundedExact cfg.trunkShape)

@[expose] def stateMidFormat (cfg : AgentConfig) : Checkpoint.Format (StateMid cfg) :=
  (Acorn.RealSwiftTd.realSwiftSarsaFormat cfg.sarsaCfg cfg.controlDim cfg.maxActions).pair
    (Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat cfg.plannerConfig)

def stateMidFormat_boundedExact (cfg : AgentConfig) :
    (stateMidFormat cfg).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    (Acorn.RealSwiftTd.realSwiftSarsaFormat_boundedExact cfg.sarsaCfg cfg.controlDim cfg.maxActions)
    (Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact cfg.plannerConfig)

@[expose] def stateBodyFormat (cfg : AgentConfig) : Checkpoint.Format (StateBody cfg) :=
  (statePrefixFormat cfg).pair
    ((stateMidFormat cfg).pair (Checkpoint.Format.option (prevStepFormat cfg)))

def stateBodyFormat_boundedExact (cfg : AgentConfig) :
    (stateBodyFormat cfg).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    (statePrefixFormat_boundedExact cfg)
    (Checkpoint.Format.pair_boundedExact
      (stateMidFormat_boundedExact cfg)
      (Checkpoint.Format.option_boundedExact (prevStepFormat_boundedExact cfg)))

@[expose] def stateBodyOf {cfg : AgentConfig} (s : State cfg) : StateBody cfg :=
  (((s.rtuParams, s.rtuState), s.trunk), ((s.control, s.planner), s.prevStep))

@[expose] def stateOfBody {cfg : AgentConfig}
    (raw : StateBody cfg × Acorn.CompactTrunk.NonZeroXoshiro) : State cfg where
  rtuParams := raw.1.1.1.1
  rtuState := raw.1.1.1.2
  trunk := raw.1.1.2
  control := raw.1.2.1.1
  planner := raw.1.2.1.2
  controlRng := raw.2
  prevStep := raw.1.2.2

@[expose] def stateFormat (cfg : AgentConfig) : Checkpoint.Format (State cfg) :=
  ((stateBodyFormat cfg).pair Acorn.CompactTrunk.xoshiroFormat).map
    stateOfBody
    (fun s => (stateBodyOf s, s.controlRng))

def stateFormat_boundedExact (cfg : AgentConfig) : (stateFormat cfg).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (stateBodyFormat_boundedExact cfg)
      Acorn.CompactTrunk.xoshiroFormat_boundedExact)
    (fun s => by cases s; rfl)
    (fun raw => by
      rcases raw with ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, _⟩
      rfl)

private theorem rtuMaxBytes_le (cfg : AgentConfig) :
    (Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact cfg.rtuUnits cfg.obsDim).bounds.maxBytes ≤
      262144 := by
  rw [Acorn.DiagonalRtu.linearCheckpointFormat_maxBytes]
  have hr := cfg.rtuUnitsBound
  have ho := cfg.obsDimBound
  unfold maxRtuUnits at hr
  have hProd : cfg.rtuUnits * cfg.obsDim ≤ 64 * 192 := Nat.mul_le_mul hr ho
  unfold Acorn.DiagonalRtu.linearCheckpointMaxBytes Acorn.DiagonalRtu.linearCheckpointWords
  omega

private theorem trunkMaxBytes_le (cfg : AgentConfig) :
    (Acorn.CompactTrunk.trunkStateFormat_boundedExact cfg.trunkShape).bounds.maxBytes ≤
      262144 := by
  rw [Acorn.CompactTrunk.trunkStateFormat_maxBytes_eq]
  have hi := cfg.rtuFeatureDimBound
  have hh := cfg.trunkHiddenBound
  have ho := cfg.latentDimBound
  unfold maxTrunkHidden at hh
  unfold maxLatentDim at ho
  have h1 : cfg.trunkHidden * cfg.rtuFeatureDim ≤ 64 * 128 := Nat.mul_le_mul hh hi
  have h2 : cfg.latentDim * cfg.trunkHidden ≤ 64 * 64 := Nat.mul_le_mul ho hh
  unfold Acorn.CompactTrunk.trunkStateMaxBytes Acorn.CompactTrunk.Shape.paramCount
    AgentConfig.trunkShape
  dsimp only
  omega

private theorem sarsaMaxBytes_le (cfg : AgentConfig) :
    (Acorn.RealSwiftTd.realSwiftSarsaFormat_boundedExact cfg.sarsaCfg cfg.controlDim
      cfg.maxActions).bounds.maxBytes ≤ 16777216 := by
  rw [Acorn.RealSwiftTd.realSwiftSarsaFormat_maxBytes]
  have ha := cfg.maxActionsBound
  have hd := cfg.controlDimBound
  unfold maxAgentActions at ha
  have hTd : Acorn.RealSwiftTd.realSwiftTdMaxBytes cfg.controlDim ≤ 65 * 40 + 8 := by
    unfold Acorn.RealSwiftTd.realSwiftTdMaxBytes
    omega
  have hMul : cfg.maxActions.word.toNat * Acorn.RealSwiftTd.realSwiftTdMaxBytes cfg.controlDim ≤
      4096 * (65 * 40 + 8) := Nat.mul_le_mul ha hTd
  unfold Acorn.RealSwiftTd.realSwiftSarsaMaxBytes
  omega

private theorem plannerMaxBytes_le (cfg : AgentConfig) :
    (Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact cfg.plannerConfig).bounds.maxBytes ≤
      268435456 := by
  rw [Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_maxBytes]
  have ha := cfg.maxActionsBound
  have hd := cfg.latentDimBound
  have ho := cfg.optionCountBound
  have hg := cfg.gvfCountBound
  have hq := cfg.queryCapacityBound
  unfold maxAgentActions at ha
  unfold maxLatentDim at hd
  unfold maxAgentOptions at ho
  unfold maxAgentGvfs at hg
  unfold maxAgentQueryCap at hq
  simp only [AgentConfig.plannerConfig, AgentConfig.modelConfig,
    Acorn.V2.SmdpOptionPlanner.smdpOptionModelMaxBytes,
    Acorn.V2.SmdpOptionPlanner.smdpOptionModelWords]
  have hTr : cfg.maxActions.word.toNat * (20 * cfg.latentDim + 4) ≤ 4096 * (20 * 64 + 4) :=
    Nat.mul_le_mul ha (by omega)
  have hOptInner : cfg.maxActions.word.toNat * (8 * cfg.latentDim + 4) ≤ 4096 * (8 * 64 + 4) :=
    Nat.mul_le_mul ha (by omega)
  have hOpt : cfg.optionCount * (4 * (cfg.maxActions.word.toNat * (8 * cfg.latentDim + 4) + 3)) ≤
      16 * (4 * (4096 * (8 * 64 + 4) + 3)) :=
    Nat.mul_le_mul ho (by omega)
  have hGvf : cfg.gvfCount * (8 * cfg.latentDim + 8) ≤ 16 * (8 * 64 + 8) :=
    Nat.mul_le_mul hg (by omega)
  have hQs : cfg.queryCapacity * (4 * cfg.latentDim + 4) ≤ 64 * (4 * 64 + 4) :=
    Nat.mul_le_mul hq (by omega)
  have hAv : cfg.maxActions.word.toNat * (8 * cfg.latentDim + 8) ≤ 4096 * (8 * 64 + 8) :=
    Nat.mul_le_mul ha (by omega)
  have hOv : cfg.optionCount * (4 * cfg.latentDim + 4) ≤ 16 * (4 * 64 + 4) :=
    Nat.mul_le_mul ho (by omega)
  omega

private theorem prevStepMaxBytes_le (cfg : AgentConfig) :
    (Checkpoint.Format.option_boundedExact (prevStepFormat_boundedExact cfg)).bounds.maxBytes ≤
      4096 := by
  have hf := cfg.rtuFeatureDimBound
  have hd := cfg.latentDimBound
  have ho := cfg.optionCountBound
  unfold maxLatentDim at hd
  unfold maxAgentOptions at ho
  simp only [prevStepFormat_boundedExact, prevStepRawFormat_boundedExact,
    Acorn.RealSwiftTd.bounded32Format_boundedExact,
    Checkpoint.Format.option_boundedExact, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.fin_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.CodecResourceBounds.taggedOption, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.repeatCount,
    Checkpoint.CodecResourceBounds.fixedBytes, Acorn.DiagonalRtu.finite32Format_maxBytes]
  omega

theorem stateMaxBytes_lt_pow32 (cfg : AgentConfig) :
    (stateFormat_boundedExact cfg).bounds.maxBytes < 2 ^ 32 := by
  have hRtu := rtuMaxBytes_le cfg
  have hTrunk := trunkMaxBytes_le cfg
  have hSarsa := sarsaMaxBytes_le cfg
  have hPlan := plannerMaxBytes_le cfg
  have hPrev := prevStepMaxBytes_le cfg
  have hRng : Acorn.CompactTrunk.xoshiroFormat_boundedExact.bounds.maxBytes = 32 :=
    Acorn.CompactTrunk.xoshiroFormat_maxBytes
  simp only [stateFormat_boundedExact, stateBodyFormat_boundedExact, statePrefixFormat_boundedExact,
    stateMidFormat_boundedExact, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair]
  omega

@[expose] def v2SchemaTag : UInt64 := 0x4143563253543031

@[expose] def v2EnvelopeSpec (cfg : AgentConfig) : Checkpoint.EnvelopeSpec where
  version := 1
  schemaTag := v2SchemaTag
  maxPayloadBytes := (stateFormat_boundedExact cfg).bounds.maxBytes
  maxPayloadFits := stateMaxBytes_lt_pow32 cfg

@[expose] def v2EnvelopeFormat (cfg : AgentConfig) : Checkpoint.Format (State cfg) :=
  Checkpoint.taggedFormat (v2EnvelopeSpec cfg) (stateFormat cfg)

def v2EnvelopeFormat_boundedExact (cfg : AgentConfig) :
    (v2EnvelopeFormat cfg).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (v2EnvelopeSpec cfg)
    (stateFormat_boundedExact cfg)
    (Nat.le_refl _)

@[expose] def encodeState (cfg : AgentConfig) (s : State cfg) : List UInt8 :=
  Checkpoint.encodeEnvelope (v2EnvelopeSpec cfg) (stateFormat cfg) s

@[expose] def decodeState (cfg : AgentConfig) (bytes : List UInt8) :
    Except Checkpoint.EnvelopeError (State cfg) :=
  Checkpoint.decodeEnvelopeExact (v2EnvelopeSpec cfg) (stateFormat cfg) bytes

@[expose] def resumeState (cfg : AgentConfig) (s : State cfg) : State cfg :=
  match decodeState cfg (encodeState cfg s) with
  | .ok restored => restored
  | .error _ => State.initial cfg 0

@[expose] def v2MaxEnvelopeBytes (cfg : AgentConfig) : Nat :=
  Checkpoint.envelopeHeaderBytes + (v2EnvelopeSpec cfg).maxPayloadBytes

theorem v2MaxEnvelopeBytes_lt_u64 (cfg : AgentConfig) :
    v2MaxEnvelopeBytes cfg < UInt64.size := by
  have h := (v2EnvelopeSpec cfg).maxPayloadFits
  have hSz : UInt64.size = 18446744073709551616 := rfl
  unfold v2MaxEnvelopeBytes Checkpoint.envelopeHeaderBytes
  omega

theorem encodeState_length_le_maxEnvelopeBytes (cfg : AgentConfig) (s : State cfg) :
    (encodeState cfg s).length ≤ v2MaxEnvelopeBytes cfg := by
  have h := (v2EnvelopeFormat_boundedExact cfg).encodedBounded s
  simpa only [encodeState, Checkpoint.encodeEnvelope, v2EnvelopeFormat,
    v2EnvelopeFormat_boundedExact, v2MaxEnvelopeBytes, v2EnvelopeSpec,
    Checkpoint.taggedFormat_boundedExact, Checkpoint.CodecResourceBounds.framed,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.fixedBytes,
    Checkpoint.CodecResourceBounds.wrap] using h

theorem resumeState_eq (cfg : AgentConfig) (s : State cfg) :
    resumeState cfg s = s := by
  unfold resumeState decodeState encodeState
  rw [Checkpoint.decodeEnvelopeExact_roundtrip (v2EnvelopeSpec cfg)
    (stateFormat_boundedExact cfg) (Nat.le_refl _) s]

theorem stateFormat_replace_rtu_bounded (cfg : AgentConfig) (s : State cfg)
    (badRtu : List UInt8)
    (hLen : badRtu.length ≤ Acorn.DiagonalRtu.linearCheckpointMaxBytes cfg.rtuUnits cfg.obsDim) :
    (badRtu ++
      ((Acorn.CompactTrunk.trunkStateFormat cfg.trunkShape).encode s.trunk ++
        ((stateMidFormat cfg).pair (Checkpoint.Format.option (prevStepFormat cfg))).encode
          ((s.control, s.planner), s.prevStep) ++
        Acorn.CompactTrunk.xoshiroFormat.encode s.controlRng)).length ≤
      (v2EnvelopeSpec cfg).maxPayloadBytes := by
  have hRtuMax :
      (Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact cfg.rtuUnits cfg.obsDim).bounds.maxBytes =
        Acorn.DiagonalRtu.linearCheckpointMaxBytes cfg.rtuUnits cfg.obsDim :=
    Acorn.DiagonalRtu.linearCheckpointFormat_maxBytes cfg.rtuUnits cfg.obsDim
  have hT := (Acorn.CompactTrunk.trunkStateFormat_boundedExact cfg.trunkShape).encodedBounded s.trunk
  have hM := (stateMidFormat_boundedExact cfg).encodedBounded (s.control, s.planner)
  have hP := (Checkpoint.Format.option_boundedExact (prevStepFormat_boundedExact cfg)).encodedBounded s.prevStep
  have hR := Acorn.CompactTrunk.xoshiroFormat_boundedExact.encodedBounded s.controlRng
  have hMidPair :
      (((stateMidFormat cfg).pair (Checkpoint.Format.option (prevStepFormat cfg))).encode
        ((s.control, s.planner), s.prevStep)).length =
      ((stateMidFormat cfg).encode (s.control, s.planner)).length +
        ((Checkpoint.Format.option (prevStepFormat cfg)).encode s.prevStep).length := by
    simp only [Checkpoint.Format.pair, List.length_append]
  simp only [List.length_append, hMidPair, v2EnvelopeSpec, stateFormat_boundedExact,
    stateBodyFormat_boundedExact, statePrefixFormat_boundedExact,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair, hRtuMax]
  omega

end Acorn.V2.Agent
