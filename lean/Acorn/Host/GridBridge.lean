module

public import Acorn.Handcrafted.GridWorld
public import Acorn.Handcrafted.PredictionControl
public import Acorn.Handcrafted.TemporalProfile

@[expose] public section

namespace Acorn.Handcrafted
open Features Host

def encodeObservation (dimension : Dimension) {config : Features.Config}
    (bank : Bank patchShape config) (obs : Observation) (predictions : Predictions)
    (mode : TaskFeatureMode := .complete) : SwiftTd.ActiveSet dimension :=
  encode dimension bank (observationWords obs predictions mode) (observationPatch obs mode)

def feedbackPredictions (cache : PredictionCache demonLayout) : Predictions :=
  ⟨cache.words, by
    rw [cache.length, demonLayout_signals]
    simp [cumulantOrder]⟩

theorem feedback_words (cache : PredictionCache demonLayout) :
    (feedbackPredictions cache).values = cache.words := rfl

def FeatureProfile.taskMode (profile : FeatureProfile) : TaskFeatureMode :=
  if profile.mode == .withoutReachRelation then .withoutReachRelation else .complete

def FeatureProfile.encode (profile : FeatureProfile) (dimension : Dimension)
    {config : Features.Config} (bank : Bank Host.patchShape config) (observation : Host.Observation)
    (predictions : Predictions) : SwiftTd.ActiveSet dimension :=
  encodeObservation dimension bank observation predictions profile.taskMode

theorem Grid.declared_eq (mode : TaskFeatureMode) (obs : Observation) (achieved : Bool) :
    (Grid.frame mode obs achieved).declared = spatialPotentials obs := rfl

variable {profile : FeatureProfile} {criterion : Criterion} {dimension : Dimension}

def PredictionControl.encode (state : PredictionControl Grid.interface profile criterion dimension)
    {config : Features.Config} (bank : Bank patchShape config) (obs : Observation) :
    SwiftTd.ActiveSet dimension :=
  profile.encode dimension bank obs (feedbackPredictions state.predictions)

def PredictionControl.advanceRaw (state : PredictionControl Grid.interface profile criterion dimension)
    {config : Features.Config} (bank : Bank patchShape config) (obs : Observation)
    (reward : Binary32) (raw : Nat) (own : Bool) :
    Option (PredictionControl Grid.interface profile criterion dimension) :=
  (Action.admit Acorn.FeatureConstants.primitiveCount raw).map fun action =>
    state.advance (state.encode bank obs) (Grid.frame profile.taskMode obs false) reward action own

theorem PredictionControl.raw_refusal (state : PredictionControl Grid.interface profile criterion dimension)
    {config : Features.Config} (bank : Bank patchShape config) (obs : Observation)
    (reward : Binary32) (raw : Nat) (own : Bool) (outside : Acorn.FeatureConstants.primitiveCount ≤ raw) :
    state.advanceRaw bank obs reward raw own = none := by
  simp only [PredictionControl.advanceRaw, Action.admit, Nat.not_lt.mpr outside, dite_false]
  rfl

theorem PredictionControl.feedback_input (state : PredictionControl Grid.interface profile criterion dimension)
    {config : Features.Config} (bank : Bank patchShape config) (obs : Observation) :
    state.encode bank obs = profile.encode dimension bank obs (feedbackPredictions state.predictions) := rfl

end Acorn.Handcrafted
