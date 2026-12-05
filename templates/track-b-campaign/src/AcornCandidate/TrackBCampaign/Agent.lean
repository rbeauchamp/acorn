module

public import AcornContracts.Composition
public import AcornContracts.Cost
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornContracts.Wire.Session

@[expose] public section

namespace AcornCandidate.TrackBCampaign

open Acorn Acorn.Checkpoint Acorn.Composition Acorn.Poly Acorn.Wire

inductive CandidateSite where
  | choose
  | update
  | codecOp
  deriving DecidableEq

structure CandidateState where
  phase : Bool
  selectAlt : Bool
  deriving DecidableEq

def CandidateState.initial : CandidateState where
  phase := false
  selectAlt := false

def preferredAction {iface : PolyInterface} (state : CandidateState)
    (mask : ActionMask iface.maxActions) : PolyAction iface :=
  if h : 1 < iface.maxActions.word.toNat then
    if state.selectAlt then ⟨1, h⟩ else ⟨0, iface.maxActions.positive⟩
  else
    mask.firstLegal

def selectLegalAction {iface : PolyInterface} (state : CandidateState)
    (mask : ActionMask iface.maxActions) : PolyAction iface :=
  let preferred := preferredAction state mask
  if mask.allowed[preferred] = true then preferred else mask.firstLegal

theorem selectLegalAction_legal {iface : PolyInterface} (state : CandidateState)
    (mask : ActionMask iface.maxActions) :
    PolyAction.Legal mask (selectLegalAction state mask) := by
  unfold selectLegalAction PolyAction.Legal
  dsimp only
  split
  · assumption
  · exact mask.firstLegal_allowed

def candidateStepCosted {iface : PolyInterface} (state : CandidateState)
    (percept : PolyPercept iface) :
    CostedWith CandidateSite (PolyAction iface × CandidateState) :=
  CostedWith.charge .choose <|
    let action := selectLegalAction state percept.available
    let hit := percept.reward == Binary32.one
    let nextAlt :=
      if state.phase then
        if hit then state.selectAlt else !state.selectAlt
      else
        state.selectAlt
    CostedWith.op .update (action, ⟨!state.phase, nextAlt⟩)

def candidateStep {iface : PolyInterface} (state : CandidateState)
    (percept : PolyPercept iface) : PolyAction iface × CandidateState :=
  (candidateStepCosted state percept).val

theorem candidateStep_legal {iface : PolyInterface} (state : CandidateState)
    (percept : PolyPercept iface) :
    PolyAction.Legal percept.available (candidateStep state percept).1 := by
  unfold candidateStep candidateStepCosted
  simp only [CostedWith.charge_val, CostedWith.op_val]
  exact selectLegalAction_legal state percept.available

def candidateStepWork (κ : CostsOf CandidateSite) : Nat :=
  κ .choose + κ .update

theorem candidateStepCosted_within {iface : PolyInterface} (κ : CostsOf CandidateSite)
    (state : CandidateState) (percept : PolyPercept iface) :
    (candidateStepCosted state percept).Within κ (candidateStepWork κ) := by
  unfold candidateStepCosted candidateStepWork
  exact CostedWith.charge_within (CostedWith.op_within .update _ κ)

def candidateFormat : Format CandidateState :=
  (Format.bool.pair Format.bool).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun state => (state.phase, state.selectAlt))

theorem candidateFormat_exact : candidateFormat.Exact :=
  Format.map_exact
    (Format.pair_exact Format.bool_exact Format.bool_exact)
    (fun state => by cases state; rfl)
    (fun raw => by cases raw; rfl)

theorem candidateFormat_length (state : CandidateState) :
    (candidateFormat.encode state).length = 2 := by
  cases state with
  | mk p a => cases p <;> cases a <;> decide

def candidateCodec : ExactCodec CandidateState CandidateSite where
  format := candidateFormat
  exact := candidateFormat_exact
  budget :=
    { maxBytes := 2
      encodeWorkBound := 2
      decodeWorkBound := 2
      memoryBoundBytes := 2 }
  encodedBounded state := Nat.le_of_eq (candidateFormat_length state)
  encodeCosted state :=
    CostedWith.charge .codecOp (CostedWith.op .codecOp (candidateFormat.encode state))
  decodeCosted bytes :=
    CostedWith.charge .codecOp (CostedWith.op .codecOp (candidateFormat.decode bytes))
  encodeMatches state :=
    (CostedWith.charge_val CandidateSite.codecOp _).trans
      (CostedWith.op_val CandidateSite.codecOp _)
  decodeMatches bytes :=
    (CostedWith.charge_val CandidateSite.codecOp _).trans
      (CostedWith.op_val CandidateSite.codecOp _)
  encodeWork κ := κ .codecOp + κ .codecOp
  decodeWork κ := κ .codecOp + κ .codecOp
  encodeWithin κ state :=
    CostedWith.charge_within (CostedWith.op_within CandidateSite.codecOp _ κ)
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.op_within CandidateSite.codecOp _ κ)
  encodeUnitBound := by decide
  decodeUnitBound := by decide

def candidatePartition : StatePartition CandidateState where
  learned := ⟨Bool, CandidateState.selectAlt⟩
  auxiliary := ⟨Bool, CandidateState.phase⟩
  reconstruct := fun selectAlt phase => ⟨phase, selectAlt⟩
  splitReconstruct := fun state => by cases state; rfl
  learnedReconstruct := fun _ _ => rfl
  auxiliaryReconstruct := fun _ _ => rfl

def candidateStatefulContract (iface : PolyInterface) :
    StatefulContract CandidateState (PolyPercept iface) (PolyAction iface) CandidateSite where
  Invariant _ := True
  initial := CandidateState.initial
  initialValid := trivial
  step := candidateStepCosted
  stepPreserves := fun _ _ _ => trivial
  maxBytes := 2
  codec := candidateCodec
  codecBytesFit := by decide
  stepWork := candidateStepWork
  stepWithin := fun κ state percept _ => candidateStepCosted_within κ state percept
  partition := candidatePartition
  departures := []

def candidateAgentId : BoundedBytes maxAgentIdBytes :=
  ⟨[97, 99, 111, 114, 110, 45, 116, 114, 97, 99, 107, 45, 98, 45, 115, 116, 97, 114, 116, 101, 114],
    by decide⟩

def candidateBuildId : BoundedBytes maxAgentIdBytes :=
  ⟨[118, 48, 46, 49, 46, 48], by decide⟩

def candidateEnvelope (_w : WireInterface) : ResourceEnvelope where
  maxStateBytes := 2
  maxStepWorkUnits := 2

abbrev WireState (_w : WireInterface) := CandidateState

def candidateWireFactory : PolyWireFactory WireState where
  agentId := candidateAgentId
  buildId := candidateBuildId
  envelope := candidateEnvelope
  admitInterface _ := true
  init _ _ := CandidateState.initial
  step _ state percept := candidateStep state percept

end AcornCandidate.TrackBCampaign
