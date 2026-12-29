module

public import AcornPrimitives.Or3WfPart1
public import AcornPrimitives.RealSwiftTd
public import AcornAgentV2.Config

public section

namespace Acorn.V2.Agent

structure PrevStep (cfg : AgentConfig) where
  latent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim
  action : Fin cfg.maxActions.word.toNat
  optionTargetProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  deriving DecidableEq

structure State (cfg : AgentConfig) where
  cslu : Acorn.Cslu.CsluSnapshot cfg.wire
  or2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed cfg.wire s }
  or3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed cfg.wire s }
  rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim
  rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig
  prevStep : Option (PrevStep cfg)

@[expose] def rtuRngSeedSalt : UInt64 := 0x517cc1b727220a95

@[expose] def rtuWeightBaseBits : UInt32 := 0x3f000000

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

@[expose] def v2NonZeroRtuWeight (word : UInt64) : Acorn.DiagonalRtu.Finite32 :=
  ⟨signedBandWord32 rtuWeightBaseBits word, signedBandWord32_finite rtuWeightBaseBits word (by decide)⟩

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

@[expose] def fallbackCsluSnapshot (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    Acorn.Cslu.CsluSnapshot w :=
  let actCount := w.iface.maxActions.word.toNat
  let zFin := Acorn.DiagonalRtu.Finite32.zero
  let zNn : Acorn.R2A2Cap.NonnegFinite32 := ⟨Binary32.zero, by decide, by decide⟩
  let bLin0 : Bounded32 Acorn.R2A2Cap.r2a2CapBetaLinRange :=
    ⟨Acorn.R2A2Cap.defaultBetaMin, by decide⟩
  let bBias0 : Bounded32 Acorn.R2A2Cap.r2a2CapBetaBiasRange :=
    ⟨Acorn.R2A2Cap.defaultBetaMin, by decide⟩
  let bg0 : Bounded32 Acorn.Cslu.csluBgRange := ⟨Acorn.Cslu.defaultBgMin, by decide⟩
  let bv0 : Bounded32 Acorn.Cslu.csluBvRange := ⟨Binary32.zero, by decide⟩
  let nLin := actCount * Acorn.R2A2Cap.r2a2CapObsDim
  let nNl := actCount * Acorn.R2A2Cap.r2a2CapBankSize
  let nMem := actCount * Acorn.Cslu.csluMemUnits
  { coreMeta :=
      (seed, (⟨Rng.Xoshiro256.seed seed, Rng.seed_nonzero seed⟩,
        (⟨0, by decide⟩, (zFin, (zFin, zNn)))))
    sparse :=
      { valW := Vector.replicate Acorn.R2A2Cap.r2a2CapSparseCount zFin
        valB := Vector.replicate Acorn.R2A2Cap.r2a2CapBankSize zFin
        gateW := Vector.replicate Acorn.R2A2Cap.r2a2CapSparseCount zFin
        gateB := Vector.replicate Acorn.R2A2Cap.r2a2CapBankSize zFin
        vSp := Vector.replicate Acorn.R2A2Cap.r2a2CapBankSize zNn }
    cross :=
      (Vector.replicate Acorn.Cslu.csluHalfBank ⟨0, by decide⟩,
        (Vector.replicate Acorn.R2A2Cap.r2a2CapSparseCount zFin,
          (Vector.replicate Acorn.Cslu.csluHalfBank false,
            Vector.replicate Acorn.Cslu.csluBankSize 0)))
    head :=
      { wLin := Vector.replicate nLin zFin
        betaLin := Vector.replicate nLin bLin0
        hLin := Vector.replicate nLin zFin
        vLin := Vector.replicate nLin zNn
        wNl := Vector.replicate nNl zFin
        betaNl := Vector.replicate nNl bLin0
        hNl := Vector.replicate nNl zFin
        vNl := Vector.replicate nNl zNn
        wBias := Vector.replicate actCount zFin
        betaBias := Vector.replicate actCount bBias0
        hBias := Vector.replicate actCount zFin
        vBias := Vector.replicate actCount zNn }
    memHead :=
      (Vector.replicate nMem zFin,
        (Vector.replicate nMem bLin0,
          (Vector.replicate nMem zFin, Vector.replicate nMem zNn)))
    stats :=
      { fMean := Vector.replicate Acorn.R2A2Cap.r2a2CapBankSize zFin
        fVar := Vector.replicate Acorn.R2A2Cap.r2a2CapBankSize zFin
        rankUtil := Vector.replicate Acorn.R2A2Cap.r2a2CapBankSize zFin
        unitAge := Vector.replicate Acorn.R2A2Cap.r2a2CapBankSize ⟨0, by decide⟩ }
    mem :=
      (((Vector.replicate Acorn.Cslu.csluMemUnits bg0,
          (Vector.replicate Acorn.Cslu.csluMemUnits bv0,
            (Vector.replicate Acorn.Cslu.csluMemSlots zFin,
              Vector.replicate Acorn.Cslu.csluMemSlots zFin))),
        ((Vector.replicate Acorn.Cslu.csluMemUnits zFin,
            (Vector.replicate Acorn.Cslu.csluMemUnits zFin,
              (Vector.replicate Acorn.Cslu.csluMemSlots zFin,
                Vector.replicate Acorn.Cslu.csluMemSlots zFin))),
          (Vector.replicate Acorn.Cslu.csluMemUnits zNn,
            (Vector.replicate Acorn.Cslu.csluMemUnits zNn,
              (Vector.replicate Acorn.Cslu.csluMemSlots zNn,
                Vector.replicate Acorn.Cslu.csluMemSlots zNn))))),
       (((Vector.replicate Acorn.Cslu.csluMemUnits zFin,
            (Vector.replicate Acorn.Cslu.csluMemUnits zFin,
              Vector.replicate Acorn.Cslu.csluMemUnits zFin)),
          (Vector.replicate Acorn.Cslu.csluMemUnits zNn,
            (Vector.replicate Acorn.Cslu.csluMemUnits zNn,
              Vector.replicate Acorn.Cslu.csluMemUnits ⟨0, by decide⟩))),
        (Vector.replicate Acorn.Cslu.csluMemSlots ⟨0, by decide⟩,
          (Vector.replicate Acorn.Cslu.csluMemSlots zNn,
            (Vector.replicate Acorn.Cslu.csluMemSlots ⟨0, by decide⟩,
              Vector.replicate Acorn.Cslu.csluMemUnits 0)))))
    prop :=
      ((((Vector.replicate Acorn.Cslu.csluObsDim zFin,
            (Vector.replicate Acorn.Cslu.csluObsDim zFin,
              Vector.replicate Acorn.Cslu.csluObsDim zNn)),
          ((Vector.replicate nLin zFin, Vector.replicate nLin zNn),
            (Vector.replicate nLin zFin, Vector.replicate nLin zNn))),
        (Vector.replicate Acorn.Cslu.csluObsDim zFin,
          (Vector.replicate Acorn.Cslu.csluObsDim zNn,
            (Vector.replicate Acorn.Cslu.csluObsDim zNn,
              (Vector.replicate Acorn.Cslu.csluObsDim zNn,
                Vector.replicate Acorn.Cslu.csluObsDim zNn))))),
       (((zNn, (zNn, (zNn, ⟨0, by decide⟩))),
          (Vector.replicate actCount zFin,
            (Vector.replicate actCount zNn, Vector.replicate actCount ⟨0, by decide⟩))),
        ((Vector.replicate Acorn.Cslu.csluObsDim zNn,
            (Vector.replicate Acorn.Cslu.csluObsDim zNn,
              Vector.replicate Acorn.Cslu.csluObsDim zNn)),
          (Vector.replicate Acorn.Cslu.csluTopChans ⟨0, by decide⟩,
            (Vector.replicate Acorn.Cslu.csluTopVar ⟨0, by decide⟩, ⟨0, by decide⟩)))))
    prev := none }

@[expose, noinline] def initCsluSnapshot (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    Acorn.Cslu.CsluSnapshot w :=
  (Acorn.Cslu.CsluSnapshot.ofState w (Acorn.Cslu.csluWireFactory.init w seed)).getD
    (fallbackCsluSnapshot w seed)

theorem initCsluSnapshot_eq_of_some (w : Acorn.Wire.WireInterface) (seed : UInt64)
    (snap : Acorn.Cslu.CsluSnapshot w)
    (h : Acorn.Cslu.CsluSnapshot.ofState w (Acorn.Cslu.csluWireFactory.init w seed) =
      some snap) :
    initCsluSnapshot w seed = snap :=
  (congrArg (fun o => o.getD (fallbackCsluSnapshot w seed)) h).trans rfl

@[expose] def RtuZeroHidden {units inputDim : Nat}
    (rtu : Acorn.DiagonalRtu.LinearState units inputDim) : Prop :=
  (∀ i : Fin units, (rtu.h1.get i).value = Binary32.zero ∨
    (rtu.h1.get i).value = Binary32.zero.negate) ∧
  (∀ i : Fin units, (rtu.h2.get i).value = Binary32.zero ∨
    (rtu.h2.get i).value = Binary32.zero.negate)

def State.initial (cfg : AgentConfig) (seed : UInt64) : State cfg where
  cslu := initCsluSnapshot cfg.wire seed
  or2 := ⟨Acorn.Or2.or2Init cfg.wire seed, Acorn.Or2.or2Init_wellFormed cfg.wire seed⟩
  or3 := ⟨Acorn.Or3.or3Init cfg.wire, Acorn.Or3.or3Init_wellFormed cfg.wire⟩
  rtuParams := v2InitialRtuParams cfg.rtuUnits cfg.obsDim seed
  rtuState := Acorn.DiagonalRtu.LinearState.zero cfg.rtuUnits cfg.obsDim
  planner := Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial cfg.plannerConfig
  prevStep := none

theorem State.initial_cslu (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).cslu = initCsluSnapshot cfg.wire seed := by
  rfl

theorem State.initial_or2 (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).or2.val = Acorn.Or2.or2Init cfg.wire seed := by
  rfl

theorem State.initial_or3 (cfg : AgentConfig) (seed : UInt64) :
    (State.initial cfg seed).or3.val = Acorn.Or3.or3Init cfg.wire := by
  rfl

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
      (Acorn.V2.LatentActionModel.LatentVec cfg.latentDim ×
        (Fin cfg.maxActions.word.toNat ×
          Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount)) :=
  (Acorn.V2.LatentActionModel.latentScalarFormat.vector cfg.latentDim).pair
    ((Checkpoint.Format.fin 4 cfg.maxActions.word.toNat).pair
      (Acorn.V2.LatentActionModel.unitProbFormat.vector cfg.optionCount))

@[expose] def prevStepFormat (cfg : AgentConfig) : Checkpoint.Format (PrevStep cfg) :=
  (prevStepRawFormat cfg).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2⟩)
    (fun p => (p.latent, (p.action, p.optionTargetProbs)))

@[expose] def prevStepRawFormat_boundedExact (cfg : AgentConfig) :
    (prevStepRawFormat cfg).BoundedExact :=
  have hActFits : cfg.maxActions.word.toNat ≤ 256 ^ 4 :=
    Nat.le_trans cfg.maxActionsBound (by decide)
  Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.vector_boundedExact
      Acorn.V2.LatentActionModel.latentScalarFormat_boundedExact cfg.latentDim).named 1)
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.fin_boundedExact 4 cfg.maxActions.word.toNat hActFits).named 2)
      ((Checkpoint.Format.vector_boundedExact
        Acorn.V2.LatentActionModel.unitProbFormat_boundedExact cfg.optionCount).named 3))

@[expose] def prevStepFormat_boundedExact (cfg : AgentConfig) :
    (prevStepFormat cfg).BoundedExact :=
  Checkpoint.Format.map_boundedExact (prevStepRawFormat_boundedExact cfg)
    (fun p => by cases p; rfl)
    (fun raw => by rcases raw with ⟨_, _, _⟩; rfl)
    0x5632505245565332

abbrev StateSeam (cfg : AgentConfig) :=
  (Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim ×
      Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim) ×
    (Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig × Option (PrevStep cfg))

@[expose] def stateSeamFormat (cfg : AgentConfig) : Checkpoint.Format (StateSeam cfg) :=
  (Acorn.DiagonalRtu.linearCheckpointFormat cfg.rtuUnits cfg.obsDim).pair
    ((Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat cfg.plannerConfig).pair
      (Checkpoint.Format.option (prevStepFormat cfg)))

@[expose] def stateSeamFormat_boundedExact (cfg : AgentConfig) :
    (stateSeamFormat cfg).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    ((Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact cfg.rtuUnits cfg.obsDim).named 1)
    (Checkpoint.Format.pair_boundedExact
      ((Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact cfg.plannerConfig).named 2)
      ((Checkpoint.Format.option_boundedExact (prevStepFormat_boundedExact cfg)).named 3))

@[expose] def stateSeamOf {cfg : AgentConfig} (s : State cfg) : StateSeam cfg :=
  ((s.rtuParams, s.rtuState), (s.planner, s.prevStep))

@[expose] def stateOfRaw {cfg : AgentConfig}
    (raw : Acorn.Or3.CsluOr2Or3Snapshot cfg.wire × StateSeam cfg) : State cfg where
  cslu := raw.1.1
  or2 := raw.1.2.1
  or3 := raw.1.2.2
  rtuParams := raw.2.1.1
  rtuState := raw.2.1.2
  planner := raw.2.2.1
  prevStep := raw.2.2.2

@[expose] def stateFormat (cfg : AgentConfig) : Checkpoint.Format (State cfg) :=
  ((Acorn.Or3.csluOr2Or3StateFormat cfg.wire).pair (stateSeamFormat cfg)).map
    stateOfRaw
    (fun s => ((s.cslu, (s.or2, s.or3)), stateSeamOf s))

@[expose] def stateFormat_boundedExact (cfg : AgentConfig) : (stateFormat cfg).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Acorn.Or3.csluOr2Or3StateFormat_boundedExact cfg.wire).named 1)
      ((stateSeamFormat_boundedExact cfg).named 2))
    (fun s => by cases s; rfl)
    (fun raw => by
      rcases raw with ⟨⟨_, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
      rfl)
    0x4143563253544f36

private theorem csluOr2Or3MaxBytes_le (cfg : AgentConfig) :
    (Acorn.Or3.csluOr2Or3StateFormat_boundedExact cfg.wire).bounds.maxBytes ≤ 164000000 := by
  rw [Acorn.Or3.csluOr2Or3StateFormat_maxBytes_eq cfg.wire]
  exact Acorn.Or3.csluOr2Or3MaxPayloadBytes_le_164mb cfg.wire

private theorem rtuMaxBytes_le (cfg : AgentConfig) :
    (Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact cfg.rtuUnits cfg.obsDim).bounds.maxBytes ≤
      262144 := by
  rw [Acorn.DiagonalRtu.linearCheckpointFormat_maxBytes]
  have hr := cfg.rtuUnitsBound
  have ho := cfg.obsDimBound
  unfold maxRtuUnits at hr
  have hProd : cfg.rtuUnits * cfg.obsDim ≤ 32 * 192 := Nat.mul_le_mul hr ho
  unfold Acorn.DiagonalRtu.linearCheckpointMaxBytes Acorn.DiagonalRtu.linearCheckpointWords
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
  have hd := cfg.latentDimBound
  have ho := cfg.optionCountBound
  unfold maxLatentDim at hd
  unfold maxAgentOptions at ho
  simp only [prevStepFormat_boundedExact, prevStepRawFormat_boundedExact,
    Acorn.V2.LatentActionModel.latentScalarFormat_boundedExact,
    Acorn.V2.LatentActionModel.unitProbFormat_boundedExact,
    Acorn.V2.LatentActionModel.bounded32Format_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.option_boundedExact,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact,
    Checkpoint.Format.fin_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.CodecResourceBounds.taggedOption,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair,
    Checkpoint.CodecResourceBounds.repeatCount, Checkpoint.CodecResourceBounds.fixedBytes]
  omega

theorem stateMaxBytes_lt_pow32 (cfg : AgentConfig) :
    (stateFormat_boundedExact cfg).bounds.maxBytes < 2 ^ 32 := by
  have hCore := csluOr2Or3MaxBytes_le cfg
  have hRtu := rtuMaxBytes_le cfg
  have hPlan := plannerMaxBytes_le cfg
  have hPrev := prevStepMaxBytes_le cfg
  simp only [stateFormat_boundedExact, stateSeamFormat_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair]
  omega

@[expose] def prevStepLayout : Checkpoint.WireLayout → Prop :=
  let ls := Checkpoint.WireLayout.exact
    (.range32 Acorn.Poly.unitSigned.lower.bits Acorn.Poly.unitSigned.upper.bits .binary32)
  let up := Checkpoint.WireLayout.exact
    (.range32 Acorn.Poly.unitInterval.lower.bits Acorn.Poly.unitInterval.upper.bits .binary32)
  Checkpoint.WireLayout.map1 (.iso 0x5632505245565332)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector ls))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.exact (.fin 4)))
        (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.map1 .vector up))))

@[expose] def v2StateSeamLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) Acorn.DiagonalRtu.linearCheckpointLayout)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) Acorn.V2.SmdpOptionPlanner.smdpPlannerLayout)
      (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.map1 .option prevStepLayout)))

@[expose] def v2StateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x4143563253544f36)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) Acorn.Or3.csluOr2Or3StateLayout)
      (Checkpoint.WireLayout.map1 (.field 2) v2StateSeamLayout))

theorem prevStepFormat_layout_eq (cfg : AgentConfig) :
    (prevStepFormat_boundedExact cfg).layout = prevStepLayout := by
  simp only [prevStepLayout, prevStepFormat_boundedExact, prevStepRawFormat_boundedExact,
    Acorn.V2.LatentActionModel.latentScalarFormat_boundedExact,
    Acorn.V2.LatentActionModel.unitProbFormat_boundedExact,
    Acorn.V2.LatentActionModel.bounded32Format_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.fin_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact]

theorem stateFormat_layout_eq (cfg : AgentConfig) :
    (stateFormat_boundedExact cfg).layout = v2StateLayout := by
  simp only [v2StateLayout, v2StateSeamLayout, stateFormat_boundedExact,
    stateSeamFormat_boundedExact, Acorn.Or3.csluOr2Or3StateFormat_layout_eq,
    Acorn.DiagonalRtu.linearCheckpointFormat_layout_eq,
    Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_layout_eq, prevStepFormat_layout_eq,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.option_boundedExact]

theorem prevStepLayout_specHash :
    Checkpoint.WireLayout.SpecHash prevStepLayout 0x6ae28b45a678ca2e := by
  have hLs : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.exact
        (.range32 Acorn.Poly.unitSigned.lower.bits Acorn.Poly.unitSigned.upper.bits .binary32))
      0xe9b8bdb0e8bc1bf5 := .of_exact (by decide)
  have hUp : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.exact
        (.range32 Acorn.Poly.unitInterval.lower.bits Acorn.Poly.unitInterval.upper.bits .binary32))
      0x82236a3814ed1f61 := .of_exact (by decide)
  have hF4 := Checkpoint.WireLayout.SpecHash.of_exact (l := .fin 4) rfl
  unfold prevStepLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hLs.map1_vector.map1_field 1).map2_pair
      ((hF4.map1_field 2).map2_pair (hUp.map1_vector.map1_field 3))).map1_iso 0x5632505245565332))
    (by decide)

theorem v2StateSeamLayout_specHash :
    Checkpoint.WireLayout.SpecHash v2StateSeamLayout 0x4cd44fe36f8c06fb := by
  unfold v2StateSeamLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((Acorn.DiagonalRtu.linearCheckpointLayout_specHash.map1_field 1).map2_pair
      ((Acorn.V2.SmdpOptionPlanner.smdpPlannerLayout_specHash.map1_field 2).map2_pair
        (prevStepLayout_specHash.map1_option.map1_field 3))) (by decide)

theorem v2StateLayout_specHash :
    Checkpoint.WireLayout.SpecHash v2StateLayout 0x8beb29f1fe88ab38 := by
  unfold v2StateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((Acorn.Or3.csluOr2Or3StateLayout_specHash.map1_field 1).map2_pair
      (v2StateSeamLayout_specHash.map1_field 2)).map1_iso 0x4143563253544f36)) (by decide)

@[expose] def v2FamilyId : UInt64 := 0x4143563253543031

@[expose] def v2EnvelopeVersion : UInt32 := 6

@[expose] def v2PreOr4EnvelopeVersion : UInt32 := 2

@[expose] def v2PreOr4SchemaTag : UInt64 := 0xaef20b90cdbf9221

@[expose] def v2PreOr1EnvelopeVersion : UInt32 := 3

@[expose] def v2PreOr1SchemaTag : UInt64 := 0x1567f8c2e38a565b

@[expose] def v2PreOr2Or3EnvelopeVersion : UInt32 := 4

@[expose] def v2PreOr2Or3SchemaTag : UInt64 := 0xe9177e6408c87c17

@[expose] def v2PreStage1BEnvelopeVersion : UInt32 := 5

@[expose] def v2PreStage1BSchemaTag : UInt64 := 0xb633ffc6f638668f

@[expose] def v2SchemaTag : UInt64 := 0xa7d1d6579c22ed42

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

theorem v2Envelope_rejects_v1 (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode 1 ++ rest) =
      .error .unsupportedVersion :=
  Checkpoint.decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg) 1 rest
    (show (1 : UInt32) ≠ v2EnvelopeVersion by decide)

theorem v2Envelope_rejects_preOr4Version (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2PreOr4EnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  Checkpoint.decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreOr4EnvelopeVersion rest (show v2PreOr4EnvelopeVersion ≠ v2EnvelopeVersion by decide)

theorem v2Envelope_rejects_preOr4SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode v2PreOr4SchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreOr4SchemaTag rest (show v2PreOr4SchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_preOr1Version (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2PreOr1EnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  Checkpoint.decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreOr1EnvelopeVersion rest (show v2PreOr1EnvelopeVersion ≠ v2EnvelopeVersion by decide)

theorem v2Envelope_rejects_preOr1SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode v2PreOr1SchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreOr1SchemaTag rest (show v2PreOr1SchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_preOr2Or3Version (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2PreOr2Or3EnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  Checkpoint.decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreOr2Or3EnvelopeVersion rest
    (show v2PreOr2Or3EnvelopeVersion ≠ v2EnvelopeVersion by decide)

theorem v2Envelope_rejects_preOr2Or3SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode v2PreOr2Or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreOr2Or3SchemaTag rest (show v2PreOr2Or3SchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_preStage1BVersion (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2PreStage1BEnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  Checkpoint.decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreStage1BEnvelopeVersion rest
    (show v2PreStage1BEnvelopeVersion ≠ v2EnvelopeVersion by decide)

theorem v2Envelope_rejects_preStage1BSchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode v2PreStage1BSchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    v2PreStage1BSchemaTag rest (show v2PreStage1BSchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_or2SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode Acorn.Or2.or2SchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    Acorn.Or2.or2SchemaTag rest (show Acorn.Or2.or2SchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_or3SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode Acorn.Or3.or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    Acorn.Or3.or3SchemaTag rest (show Acorn.Or3.or3SchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_csluOr2Or3SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode Acorn.Or3.csluOr2Or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    Acorn.Or3.csluOr2Or3SchemaTag rest
    (show Acorn.Or3.csluOr2Or3SchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_csluSchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode Acorn.Cslu.csluSchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    Acorn.Cslu.csluSchemaTag rest (show Acorn.Cslu.csluSchemaTag ≠ v2SchemaTag by decide)

theorem v2Envelope_rejects_r2a2CapSchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (Checkpoint.u64Codec.encode Checkpoint.envelopeMagicWord ++
        Checkpoint.u32Codec.encode v2EnvelopeVersion ++
        Checkpoint.u64Codec.encode Acorn.R2A2Cap.r2a2CapSchemaTag ++ rest) =
      .error .schemaMismatch :=
  Checkpoint.decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    Acorn.R2A2Cap.r2a2CapSchemaTag rest (show Acorn.R2A2Cap.r2a2CapSchemaTag ≠ v2SchemaTag by decide)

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
  rcases Acorn.Or3.csluOr2Or3StateLayout_specHash with ⟨lCore, hCore, _⟩
  rcases Acorn.DiagonalRtu.linearCheckpointLayout_specHash with ⟨lRtu, hRtu, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpStrictDiscountLayout_specHash with ⟨lGam, hGam, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpUnitProbLayout_specHash with ⟨lProb, hProb, _⟩
  rcases Acorn.V2.AmortizedPlanner.transitionSliceLayout_specHash with ⟨lTrans, hTrans, _⟩
  rcases Acorn.V2.AmortizedPlanner.gvfHeadStateLayout_specHash with ⟨lGvf, hGvf, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpValuesBundleLayout_specHash with ⟨lVals, hVals, _⟩
  rcases prevStepLayout_specHash with ⟨lPrev, hPrev, _⟩
  rcases Acorn.V2.SmdpOptionPlanner.smdpOptionSliceLayout_specHash with ⟨lSlice, hSlice, hSliceHash⟩
  refine ⟨
    .iso 0x4143563253544f36
      (.pairRight (.field 1 lCore)
        (.field 2
          (.pairRight (.field 1 lRtu)
            (.pairLeft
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
                    (.field 2 lVals))))
              (.field 3 (.option lPrev)))))),
    lSlice, hSlice, hSliceHash, ?_⟩
  simp only [v2StateLayout, v2StateSeamLayout,
    Acorn.V2.SmdpOptionPlanner.smdpPlannerLayout,
    Acorn.V2.SmdpOptionPlanner.smdpModelsBundleLayout,
    Acorn.V2.SmdpOptionPlanner.smdpOptionModelLayout,
    hCore, hRtu, hGam, hProb, hTrans, hGvf, hVals, hPrev, hSlice,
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
   v2FamilyId,
   v2PreOr4SchemaTag,
   v2PreOr1SchemaTag,
   v2PreOr2Or3SchemaTag,
   v2PreStage1BSchemaTag]

theorem allEnvelopeSchemas_unique_and_pinned :
    allActiveSchemaTags =
      [0xf12316316f3e6577, 0x57730d0b21148a6f, 0x18a18ab94420fd9b, 0x50bf7fc37ae3361e,
       0xfd583d2f7e91e273, 0xfae19c0e9996349f, 0x802c54adedb9a162, 0xa7d1d6579c22ed42] ∧
    [Acorn.CompactTrunk.trunkEnvelopeVersion,
      Acorn.DiagonalRtu.linearCheckpointVersion,
      Acorn.DiagonalRtu.nonLinearCheckpointVersion,
      Acorn.RealSwiftTd.realSwiftTdVersion,
      Acorn.RealSwiftTd.realSwiftSarsaVersion,
      Acorn.V2.SmdpOptionPlanner.smdpOptionModelVersion,
      Acorn.V2.SmdpOptionPlanner.smdpPlannerVersion,
      v2EnvelopeVersion] = [1, 1, 1, 1, 1, 2, 2, 6] ∧
    allActiveSchemaTags.Nodup ∧
    ∀ t ∈ allActiveSchemaTags, t ∉ retiredLegacySchemaTags := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  intro t ht
  simp only [allActiveSchemaTags, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold retiredLegacySchemaTags; decide)

end Acorn.V2.Agent
