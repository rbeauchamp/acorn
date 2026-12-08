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

@[expose] def v2InitialNuLog (u : Nat) : Acorn.DiagonalRtu.NuLogParam :=
  match u % 8 with
  | 0 => ⟨⟨0x3fc00000⟩, by decide⟩
  | 1 => ⟨⟨0x3f800000⟩, by decide⟩
  | 2 => ⟨⟨0x3f000000⟩, by decide⟩
  | 3 => ⟨⟨0x3e800000⟩, by decide⟩
  | 4 => ⟨⟨0xbf000000⟩, by decide⟩
  | 5 => ⟨⟨0xbf800000⟩, by decide⟩
  | 6 => ⟨⟨0xbfc00000⟩, by decide⟩
  | _ => ⟨⟨0xc0200000⟩, by decide⟩

def v2InitialRtuParams (units inputDim : Nat) (seed : UInt64) :
    Acorn.DiagonalRtu.Params units inputDim :=
  let rng0 := Rng.Xoshiro256.seed (seed ^^^ rtuRngSeedSalt)
  let d1 := drawMatrixAcc (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units rng0
  let d2 := drawMatrixAcc (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units d1.2
  let wx1 : Vector (Vector Acorn.DiagonalRtu.Finite32 inputDim) units :=
    ⟨d1.1.toArray, by simpa using drawMatrixAcc_length (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units rng0⟩
  let wx2 : Vector (Vector Acorn.DiagonalRtu.Finite32 inputDim) units :=
    ⟨d2.1.toArray, by simpa using drawMatrixAcc_length (fun _ _ w => v2NonZeroRtuWeight w) inputDim 0 units d1.2⟩
  { nuLog := Vector.ofFn (fun u : Fin units => v2InitialNuLog u.val)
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
      show ((Acorn.DiagonalRtu.LinearState.zero cfg.rtuUnits cfg.obsDim).h1.get i).value = Binary32.zero
      rw [Acorn.DiagonalRtu.LinearState.zero_h1]
      change ((Vector.replicate cfg.rtuUnits Acorn.DiagonalRtu.Finite32.zero)[i.val]'i.isLt).value = _
      rw [Vector.getElem_replicate i.isLt]; rfl),
   fun i => Or.inl (by
      show ((Acorn.DiagonalRtu.LinearState.zero cfg.rtuUnits cfg.obsDim).h2.get i).value = Binary32.zero
      rw [Acorn.DiagonalRtu.LinearState.zero_h2]
      change ((Vector.replicate cfg.rtuUnits Acorn.DiagonalRtu.Finite32.zero)[i.val]'i.isLt).value = _
      rw [Vector.getElem_replicate i.isLt]; rfl)⟩

theorem State.initial_rtuParams_nuLog (cfg : AgentConfig) (seed : UInt64) (u : Fin cfg.rtuUnits) :
    (State.initial cfg seed).rtuParams.nuLog.get u = v2InitialNuLog u.val := by
  change (Vector.ofFn (fun i : Fin cfg.rtuUnits => v2InitialNuLog i.val))[u.val]'u.isLt = _
  exact Vector.getElem_ofFn u.isLt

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
    (State.initial cfg seed).planner.stepsApplied = 0 :=
  Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial_stepsApplied cfg.plannerConfig

theorem State.initial_prevStep (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).prevStep = none := by
  rfl

@[expose] def State.optionTrack {cfg : AgentConfig} (s : State cfg) :
    Acorn.V2.LatentActionModel.OptionTrack :=
  s.planner.track

theorem State.initial_optionTrack (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).optionTrack = .idle :=
  Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial_track cfg.plannerConfig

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

@[expose] def prevStepRawFormat_boundedExact (cfg : AgentConfig) :
    (prevStepRawFormat cfg).BoundedExact :=
  have hActFits : cfg.maxActions.word.toNat ≤ 256 ^ 4 :=
    Nat.le_trans cfg.maxActionsBound (by decide)
  let upBe := Acorn.RealSwiftTd.bounded32FixedFormat_boundedExact Acorn.Poly.unitInterval
  Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact
      cfg.rtuFeatureDim).named 1)
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact
        (Acorn.RealSwiftTd.bounded32FixedFormat_boundedExact Acorn.Poly.unitSigned)
        cfg.latentDim).named 2)
      (Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.fin_boundedExact 4 cfg.maxActions.word.toNat hActFits).named 3)
        (Checkpoint.Format.pair_boundedExact (upBe.named 4)
          (Checkpoint.Format.pair_boundedExact (upBe.named 5)
            ((Checkpoint.Format.vector_boundedExact upBe cfg.optionCount).named 6)))))

@[expose] def prevStepFormat_boundedExact (cfg : AgentConfig) :
    (prevStepFormat cfg).BoundedExact :=
  Checkpoint.Format.map_boundedExact (prevStepRawFormat_boundedExact cfg)
    (fun p => by cases p; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _, _, _⟩; rfl)
    0x5632505245565354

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

@[expose] def statePrefixFormat_boundedExact (cfg : AgentConfig) :
    (statePrefixFormat cfg).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    ((Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact cfg.rtuUnits cfg.obsDim).named 1)
    ((Acorn.CompactTrunk.trunkStateFormat_boundedExact cfg.trunkShape).named 2)

@[expose] def stateMidFormat (cfg : AgentConfig) : Checkpoint.Format (StateMid cfg) :=
  (Acorn.RealSwiftTd.realSwiftSarsaFormat cfg.sarsaCfg cfg.controlDim cfg.maxActions).pair
    (Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat cfg.plannerConfig)

@[expose] def stateMidFormat_boundedExact (cfg : AgentConfig) :
    (stateMidFormat cfg).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    ((Acorn.RealSwiftTd.realSwiftSarsaFormat_boundedExact cfg.sarsaCfg cfg.controlDim
      cfg.maxActions).named 1)
    ((Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact cfg.plannerConfig).named 2)

@[expose] def stateBodyFormat (cfg : AgentConfig) : Checkpoint.Format (StateBody cfg) :=
  (statePrefixFormat cfg).pair
    ((stateMidFormat cfg).pair (Checkpoint.Format.option (prevStepFormat cfg)))

@[expose] def stateBodyFormat_boundedExact (cfg : AgentConfig) :
    (stateBodyFormat cfg).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    ((statePrefixFormat_boundedExact cfg).named 1)
    (Checkpoint.Format.pair_boundedExact
      ((stateMidFormat_boundedExact cfg).named 2)
      ((Checkpoint.Format.option_boundedExact (prevStepFormat_boundedExact cfg)).named 3))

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

@[expose] def stateFormat_boundedExact (cfg : AgentConfig) : (stateFormat cfg).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((stateBodyFormat_boundedExact cfg).named 1)
      (Acorn.CompactTrunk.xoshiroFormat_boundedExact.named 2))
    (fun s => by cases s; rfl)
    (fun raw => by
      rcases raw with ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, _⟩
      rfl)
    0x4143563253544154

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
    Acorn.RealSwiftTd.bounded32FixedFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.option_boundedExact, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.fin_boundedExact,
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
    stateMidFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair]
  omega

@[expose] def prevStepTailLayout : Checkpoint.WireLayout → Prop :=
  let up := Checkpoint.WireLayout.exact
    (.range32 Acorn.Poly.unitInterval.lower.bits Acorn.Poly.unitInterval.upper.bits .binary32)
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 4) up)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 5) up)
      (Checkpoint.WireLayout.map1 (.field 6) (Checkpoint.WireLayout.map1 .vector up)))

@[expose] def prevStepLayout : Checkpoint.WireLayout → Prop :=
  let ls := Checkpoint.WireLayout.exact
    (.range32 Acorn.Poly.unitSigned.lower.bits Acorn.Poly.unitSigned.upper.bits .binary32)
  Checkpoint.WireLayout.map1 (.iso 0x5632505245565354)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1)
        (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.map1 .vector ls))
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.exact (.fin 4)))
          prevStepTailLayout)))

@[expose] def v2StatePrefixLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) Acorn.DiagonalRtu.linearCheckpointLayout)
    (Checkpoint.WireLayout.map1 (.field 2) Acorn.CompactTrunk.trunkStateLayout)

@[expose] def v2StateMidLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) Acorn.RealSwiftTd.realSwiftSarsaLayout)
    (Checkpoint.WireLayout.map1 (.field 2) Acorn.V2.SmdpOptionPlanner.smdpPlannerLayout)

@[expose] def v2StateBodyLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) v2StatePrefixLayout)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) v2StateMidLayout)
      (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.map1 .option prevStepLayout)))

@[expose] def v2StateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x4143563253544154)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) v2StateBodyLayout)
      (Checkpoint.WireLayout.map1 (.field 2) Acorn.CompactTrunk.xoshiroLayout))

theorem prevStepFormat_layout_eq (cfg : AgentConfig) :
    (prevStepFormat_boundedExact cfg).layout = prevStepLayout := by
  simp only [prevStepLayout, prevStepTailLayout, prevStepFormat_boundedExact,
    prevStepRawFormat_boundedExact, Acorn.DiagonalRtu.finite32Format_layout_eq,
    Acorn.RealSwiftTd.bounded32FixedFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.fin_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact]

theorem stateFormat_layout_eq (cfg : AgentConfig) :
    (stateFormat_boundedExact cfg).layout = v2StateLayout := by
  simp only [v2StateLayout, v2StateBodyLayout, v2StatePrefixLayout, v2StateMidLayout,
    stateFormat_boundedExact, stateBodyFormat_boundedExact, statePrefixFormat_boundedExact,
    stateMidFormat_boundedExact, Acorn.DiagonalRtu.linearCheckpointFormat_layout_eq,
    Acorn.CompactTrunk.trunkStateFormat_layout_eq, Acorn.RealSwiftTd.realSwiftSarsaFormat_layout_eq,
    Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_layout_eq, prevStepFormat_layout_eq,
    Acorn.CompactTrunk.xoshiroFormat_layout_eq, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.option_boundedExact]

theorem prevStepTailLayout_specHash :
    Checkpoint.WireLayout.SpecHash prevStepTailLayout 0x4b31a5fbf322a378 := by
  have hUp : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.exact
        (.range32 Acorn.Poly.unitInterval.lower.bits Acorn.Poly.unitInterval.upper.bits .binary32))
      0x82236a3814ed1f61 := .of_exact (by decide)
  unfold prevStepTailLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((hUp.map1_field 4).map2_pair
      ((hUp.map1_field 5).map2_pair (hUp.map1_vector.map1_field 6))) (by decide)

theorem prevStepLayout_specHash :
    Checkpoint.WireLayout.SpecHash prevStepLayout 0xa939fb3794382107 := by
  have hLs : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.exact
        (.range32 Acorn.Poly.unitSigned.lower.bits Acorn.Poly.unitSigned.upper.bits .binary32))
      0xe9b8bdb0e8bc1bf5 := .of_exact (by decide)
  have hF4 := Checkpoint.WireLayout.SpecHash.of_exact (l := .fin 4) rfl
  unfold prevStepLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector.map1_field 1).map2_pair
      ((hLs.map1_vector.map1_field 2).map2_pair
        ((hF4.map1_field 3).map2_pair prevStepTailLayout_specHash))).map1_iso 0x5632505245565354)
    (by decide)

theorem v2StatePrefixLayout_specHash :
    Checkpoint.WireLayout.SpecHash v2StatePrefixLayout 0xd367339ca034b200 := by
  unfold v2StatePrefixLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((Acorn.DiagonalRtu.linearCheckpointLayout_specHash.map1_field 1).map2_pair
      (Acorn.CompactTrunk.trunkStateLayout_specHash.map1_field 2)) (by decide)

theorem v2StateMidLayout_specHash :
    Checkpoint.WireLayout.SpecHash v2StateMidLayout 0x3fd820cbae17a551 := by
  unfold v2StateMidLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((Acorn.RealSwiftTd.realSwiftSarsaLayout_specHash.map1_field 1).map2_pair
      (Acorn.V2.SmdpOptionPlanner.smdpPlannerLayout_specHash.map1_field 2)) (by decide)

theorem v2StateBodyLayout_specHash :
    Checkpoint.WireLayout.SpecHash v2StateBodyLayout 0xe6ba6ac34750c02e := by
  unfold v2StateBodyLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((v2StatePrefixLayout_specHash.map1_field 1).map2_pair
      ((v2StateMidLayout_specHash.map1_field 2).map2_pair
        (prevStepLayout_specHash.map1_option.map1_field 3))) (by decide)

theorem v2StateLayout_specHash :
    Checkpoint.WireLayout.SpecHash v2StateLayout 0xb4fd60ff42d479ca := by
  unfold v2StateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((v2StateBodyLayout_specHash.map1_field 1).map2_pair
      (Acorn.CompactTrunk.xoshiroLayout_specHash.map1_field 2)).map1_iso 0x4143563253544154)
    (by decide)

@[expose] def v2FamilyId : UInt64 := 0x4143563253543031

@[expose] def v2EnvelopeVersion : UInt32 := 2

@[expose] def v2SchemaTag : UInt64 := 0xaef20b90cdbf9221

@[expose] def v2EnvelopeSpec (cfg : AgentConfig) : Checkpoint.EnvelopeSpec where
  familyId := v2FamilyId
  version := v2EnvelopeVersion
  schemaTag := v2SchemaTag
  layout := v2StateLayout
  layoutExact := v2StateLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := (stateFormat_boundedExact cfg).bounds.maxBytes
  maxPayloadFits := stateMaxBytes_lt_pow32 cfg

@[expose] def v2EnvelopeFormat (cfg : AgentConfig) : Checkpoint.Format (State cfg) :=
  Checkpoint.taggedFormat (v2EnvelopeSpec cfg) (stateFormat cfg)

def v2EnvelopeFormat_boundedExact (cfg : AgentConfig) :
    (v2EnvelopeFormat cfg).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (v2EnvelopeSpec cfg)
    (stateFormat_boundedExact cfg)
    (Nat.le_refl _)
    (stateFormat_layout_eq cfg).symm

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
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair, hRtuMax]
  omega

theorem v2Envelope_rejects_v1 (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode 1 ++ rest) =
      .error .unsupportedVersion :=
  Checkpoint.decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg) 1 rest
    (show (1 : UInt32) ≠ v2EnvelopeVersion by decide)

theorem v2Envelope_rejects_legacySchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode v2FamilyId ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2FamilyId rest (show v2FamilyId ≠ v2SchemaTag by decide)

theorem v2StateLayout_has_smdpOptionSlice_ctx :
    ∃ (ctx : Checkpoint.WireLayout.Ctx) (curSlice : Checkpoint.WireLayout),
      Acorn.V2.SmdpOptionPlanner.smdpOptionSliceLayout = Checkpoint.WireLayout.exact curSlice ∧
      curSlice.hash = 0xe7fa1047c29e01a7 ∧
      v2StateLayout = Checkpoint.WireLayout.exact (ctx.fill curSlice) := by
  rcases v2StatePrefixLayout_specHash with ⟨lPref, hPref, _⟩
  rcases Acorn.RealSwiftTd.realSwiftSarsaLayout_specHash with ⟨lSarsa, hSarsa, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpStrictDiscountLayout_specHash with ⟨lGam, hGam, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpUnitProbLayout_specHash with ⟨lProb, hProb, _⟩
  rcases Acorn.V2.AmortizedPlanner.transitionSliceLayout_specHash with ⟨lTrans, hTrans, _⟩
  rcases Acorn.V2.AmortizedPlanner.gvfHeadStateLayout_specHash with ⟨lGvf, hGvf, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpValuesBundleLayout_specHash with ⟨lVals, hVals, _⟩
  rcases prevStepLayout_specHash with ⟨lPrev, hPrev, _⟩
  rcases Acorn.CompactTrunk.xoshiroLayout_specHash with ⟨lRng, hRng, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpOptionSliceLayout_specHash with ⟨lSlice, hSlice, hSliceHash⟩
  refine ⟨
    .iso 0x4143563253544154
      (.pairLeft
        (.field 1
          (.pairRight (.field 1 lPref)
            (.pairLeft
              (.field 2
                (.pairRight (.field 1 lSarsa)
                  (.field 2
                    (.iso 0x534d4450504c4e32
                      (.pairLeft
                        (.field 1
                          (.pairRight
                            (.field 1 (.refine 0x455841435447414d lGam))
                            (.pairRight
                              (.field 2 (.vector lTrans))
                              (.pairLeft
                                (.field 3
                                  (.iso 0x414c49474e564543
                                    (.vector
                                      (.refine 0x414c49474e47414d
                                        (.refine 0x534d44504f4d494e
                                          (.pairRight
                                            (.field 1 lGam)
                                            (.pairLeft
                                              (.field 2 (.vector .hole))
                                              (.pair
                                                (.field 3 lProb)
                                                (.field 4 lGam)))))))))
                                (.field 4 (.vector lGvf))))))
                        (.field 2 lVals))))))
              (.field 3 (.option lPrev)))))
        (.field 2 lRng)),
    lSlice, hSlice, hSliceHash, ?_⟩
  simp only [v2StateLayout, v2StateBodyLayout, v2StateMidLayout,
    Acorn.V2.SmdpOptionPlanner.smdpPlannerLayout,
    Acorn.V2.SmdpOptionPlanner.smdpModelsBundleLayout,
    Acorn.V2.SmdpOptionPlanner.smdpOptionModelLayout,
    hPref, hSarsa, hGam, hProb, hTrans, hGvf, hVals, hPrev, hRng, hSlice,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact,
    Checkpoint.WireLayout.Ctx.fill]

theorem v2Envelope_binds_smdpOptionSlice_for_any_config (cfg : AgentConfig) :
    ∃ (ctx : Checkpoint.WireLayout.Ctx) (curSlice : Checkpoint.WireLayout),
      Acorn.V2.SmdpOptionPlanner.smdpOptionSliceLayout = Checkpoint.WireLayout.exact curSlice ∧
      (stateFormat_boundedExact cfg).layout = Checkpoint.WireLayout.exact (ctx.fill curSlice) ∧
      ∀ (altSlice : Checkpoint.WireLayout),
        altSlice.hash ≠ curSlice.hash →
        Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill altSlice) ≠
          (v2EnvelopeSpec cfg).schemaTag := by
  rcases v2StateLayout_has_smdpOptionSlice_ctx with ⟨ctx, curSlice, hSlice, _, hFill⟩
  refine ⟨ctx, curSlice, hSlice, (stateFormat_layout_eq cfg).trans hFill, ?_⟩
  intro altSlice hHashNe
  have hTag : (v2EnvelopeSpec cfg).schemaTag =
      Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill curSlice) :=
    Checkpoint.EnvelopeSpec.schemaTag_eq_of_layout (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
      (ctx.fill curSlice) ((stateFormat_layout_eq cfg).trans hFill) (stateFormat_layout_eq cfg).symm
  rw [hTag]
  exact Checkpoint.schemaTagOf_ctx_ne v2FamilyId v2EnvelopeVersion ctx altSlice curSlice hHashNe

theorem v2Envelope_optionCount_zero_rejects_mutated_smdpOptionSlice (cfg : AgentConfig) :
    cfg.optionCount = 0 →
    ∃ (ctx : Checkpoint.WireLayout.Ctx) (curSlice : Checkpoint.WireLayout),
      Acorn.V2.SmdpOptionPlanner.smdpOptionSliceLayout = Checkpoint.WireLayout.exact curSlice ∧
      (stateFormat_boundedExact cfg).layout = Checkpoint.WireLayout.exact (ctx.fill curSlice) ∧
      ∀ (altSlice : Checkpoint.WireLayout),
        altSlice.hash ≠ curSlice.hash →
        ∀ (rest : List UInt8),
        decodeState cfg
          (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
            Checkpoint.u32Codec.encode v2EnvelopeVersion ++
            Checkpoint.u64Codec.encode
              (Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill altSlice)) ++
            rest) =
          .error .schemaMismatch := by
  intro _
  rcases v2Envelope_binds_smdpOptionSlice_for_any_config cfg with
    ⟨ctx, curSlice, hSlice, hLayout, hNe⟩
  exact ⟨ctx, curSlice, hSlice, hLayout, fun altSlice hHashNe rest =>
    Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
      (Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill altSlice)) rest
      (hNe altSlice hHashNe)⟩

@[expose] def pre528OptionSliceTailLayout : Checkpoint.WireLayout → Prop :=
  let wVec := Checkpoint.WireLayout.map1 .vector Acorn.V2.AmortizedPlanner.modelWeightLayout
  let tVec := Checkpoint.WireLayout.map1 .vector Acorn.V2.AmortizedPlanner.modelTraceLayout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 5) wVec)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 6) wVec)
      (Checkpoint.WireLayout.map1 (.field 7) tVec))

@[expose] def pre528OptionSliceLayout : Checkpoint.WireLayout → Prop :=
  let wVec := Checkpoint.WireLayout.map1 .vector Acorn.V2.AmortizedPlanner.modelWeightLayout
  Checkpoint.WireLayout.map1 (.iso 0x4f5054534c433031)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) wVec)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) Acorn.V2.AmortizedPlanner.modelWeightLayout)
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) wVec)
          (Checkpoint.WireLayout.map2 .pair
            (Checkpoint.WireLayout.map1 (.field 4) Acorn.V2.AmortizedPlanner.modelWeightLayout)
            pre528OptionSliceTailLayout))))

theorem pre528OptionSliceFormat_layout_eq (d : Nat) :
    (Acorn.V2.LatentActionModel.optionModelSliceFormat_boundedExact d).layout =
      pre528OptionSliceLayout := by
  simp only [pre528OptionSliceLayout, pre528OptionSliceTailLayout,
    Acorn.V2.AmortizedPlanner.modelWeightLayout, Acorn.V2.AmortizedPlanner.modelTraceLayout,
    Acorn.V2.LatentActionModel.optionModelSliceFormat_boundedExact,
    Acorn.V2.LatentActionModel.modelWeightFormat_boundedExact,
    Acorn.V2.LatentActionModel.modelTraceFormat_boundedExact,
    Acorn.V2.LatentActionModel.bounded32Format_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact,
    Checkpoint.WireLayout.map2_exact]

theorem pre528OptionSliceTailLayout_specHash :
    Checkpoint.WireLayout.SpecHash pre528OptionSliceTailLayout 0xb3e33c2115b79368 := by
  let wVec := Acorn.V2.AmortizedPlanner.modelWeightLayout_specHash.map1_vector
  let tVec := Acorn.V2.AmortizedPlanner.modelTraceLayout_specHash.map1_vector
  unfold pre528OptionSliceTailLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((wVec.map1_field 5).map2_pair ((wVec.map1_field 6).map2_pair (tVec.map1_field 7))) (by decide)

theorem pre528OptionSliceLayout_specHash :
    Checkpoint.WireLayout.SpecHash pre528OptionSliceLayout 0xa30895944abe9516 := by
  let wVec := Acorn.V2.AmortizedPlanner.modelWeightLayout_specHash.map1_vector
  unfold pre528OptionSliceLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((wVec.map1_field 1).map2_pair
      ((Acorn.V2.AmortizedPlanner.modelWeightLayout_specHash.map1_field 2).map2_pair
        ((wVec.map1_field 3).map2_pair
          ((Acorn.V2.AmortizedPlanner.modelWeightLayout_specHash.map1_field 4).map2_pair
            pre528OptionSliceTailLayout_specHash)))).map1_iso 0x4f5054534c433031)) (by decide)

theorem v2Envelope_rejects_pre528_smdpOptionSlice (cfg : AgentConfig) :
    ∃ (ctx : Checkpoint.WireLayout.Ctx) (curSlice preSlice : Checkpoint.WireLayout),
      Acorn.V2.SmdpOptionPlanner.smdpOptionSliceLayout = Checkpoint.WireLayout.exact curSlice ∧
      pre528OptionSliceLayout = Checkpoint.WireLayout.exact preSlice ∧
      (stateFormat_boundedExact cfg).layout = Checkpoint.WireLayout.exact (ctx.fill curSlice) ∧
      ∀ (rest : List UInt8),
        decodeState cfg
          (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
            Checkpoint.u32Codec.encode v2EnvelopeVersion ++
            Checkpoint.u64Codec.encode
              (Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill preSlice)) ++
            rest) =
          .error .schemaMismatch := by
  rcases v2StateLayout_has_smdpOptionSlice_ctx with ⟨ctx, curSlice, hSlice, hCurHash, hFill⟩
  rcases pre528OptionSliceLayout_specHash with ⟨preSlice, hPre, hPreHash⟩
  have hHashNe : preSlice.hash ≠ curSlice.hash := by rw [hPreHash, hCurHash]; decide
  have hTag : (v2EnvelopeSpec cfg).schemaTag =
      Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill curSlice) :=
    Checkpoint.EnvelopeSpec.schemaTag_eq_of_layout (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
      (ctx.fill curSlice) ((stateFormat_layout_eq cfg).trans hFill) (stateFormat_layout_eq cfg).symm
  have hTagNe : Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill preSlice) ≠
      (v2EnvelopeSpec cfg).schemaTag := by
    rw [hTag]
    exact Checkpoint.schemaTagOf_ctx_ne v2FamilyId v2EnvelopeVersion ctx preSlice curSlice hHashNe
  exact ⟨ctx, curSlice, preSlice, hSlice, hPre, (stateFormat_layout_eq cfg).trans hFill, fun rest =>
    Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
      (Checkpoint.schemaTagOf v2FamilyId v2EnvelopeVersion (ctx.fill preSlice)) rest hTagNe⟩

@[expose] def allActiveSchemaTags : List UInt64 :=
  [Acorn.CompactTrunk.trunkSchemaTag,
   Acorn.DiagonalRtu.linearCheckpointSchemaTag,
   Acorn.DiagonalRtu.nonLinearCheckpointSchemaTag,
   Acorn.RealSwiftTd.realSwiftTdSchemaTag,
   Acorn.RealSwiftTd.realSwiftSarsaSchemaTag,
   Acorn.V2.SmdpOptionPlanner.smdpOptionModelSchemaTag,
   Acorn.V2.SmdpOptionPlanner.smdpPlannerSchemaTag,
   v2SchemaTag]

@[expose] def retiredLegacySchemaTags : List UInt64 :=
  [Acorn.CompactTrunk.trunkFamilyId,
   Acorn.DiagonalRtu.linearCheckpointFamilyId,
   Acorn.DiagonalRtu.nonLinearCheckpointFamilyId,
   Acorn.RealSwiftTd.realSwiftTdFamilyId,
   Acorn.RealSwiftTd.realSwiftSarsaFamilyId,
   Acorn.V2.SmdpOptionPlanner.smdpOptionModelFamilyId,
   Acorn.V2.SmdpOptionPlanner.smdpPlannerFamilyId,
   v2FamilyId]

theorem allEnvelopeSchemas_unique_and_pinned :
    allActiveSchemaTags =
      [0xf12316316f3e6577, 0x57730d0b21148a6f, 0x18a18ab94420fd9b, 0x50bf7fc37ae3361e,
       0xfd583d2f7e91e273, 0xfae19c0e9996349f, 0x802c54adedb9a162, 0xaef20b90cdbf9221] ∧
    [Acorn.CompactTrunk.trunkEnvelopeVersion,
      Acorn.DiagonalRtu.linearCheckpointVersion,
      Acorn.DiagonalRtu.nonLinearCheckpointVersion,
      Acorn.RealSwiftTd.realSwiftTdVersion,
      Acorn.RealSwiftTd.realSwiftSarsaVersion,
      Acorn.V2.SmdpOptionPlanner.smdpOptionModelVersion,
      Acorn.V2.SmdpOptionPlanner.smdpPlannerVersion,
      v2EnvelopeVersion] = [1, 1, 1, 1, 1, 2, 2, 2] ∧
    allActiveSchemaTags.Nodup ∧
    ∀ t ∈ allActiveSchemaTags, t ∉ retiredLegacySchemaTags := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  intro t ht
  simp only [allActiveSchemaTags, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold retiredLegacySchemaTags; decide)

end Acorn.V2.Agent
