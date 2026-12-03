module

public import Lean
public import AcornContracts.Provenance

@[expose] public section

namespace AcornDepartureAudit.Blessed
open Lean Acorn

def key : Departure → String
  | .featureChannels => "D1"
  | .spatialPotentials => "D2"
  | .explorationDuration => "D3"
  | .learnerParameters => "D4"
  | .cumulants => "D5"
  | .explorationRate => "D6"
  | .featureTester => "D7"
  | .achievementEvent => "D8"

def allDepartures : List Departure :=
  [.featureChannels, .spatialPotentials, .explorationDuration, .learnerParameters,
    .cumulants, .explorationRate, .featureTester, .achievementEvent]

def keys : List String :=
  allDepartures.map key

def modules : List (Name × List Departure) :=
  [(`Acorn.Handcrafted.Signals, [.featureChannels, .cumulants]),
   (`Acorn.Handcrafted.Observation, [.featureChannels, .spatialPotentials, .cumulants]),
   (`Acorn.Handcrafted.Cumulants, [.cumulants]),
   (`Acorn.Handcrafted.GridWorld, [.featureChannels, .spatialPotentials, .cumulants,
     .achievementEvent]),
   (`Acorn.Handcrafted.Microduck, [.featureChannels, .cumulants, .achievementEvent]),
   (`Acorn.Handcrafted.FeatureProfile, [.featureChannels, .spatialPotentials, .explorationRate,
     .featureTester]),
   (`Acorn.Handcrafted.TemporalProfile, [.spatialPotentials, .explorationRate]),
   (`Acorn.Handcrafted.PredictionControl, [.featureChannels, .cumulants, .learnerParameters]),
   (`Acorn.Handcrafted.TemporalControl, [.spatialPotentials, .explorationDuration,
     .learnerParameters, .cumulants, .explorationRate, .achievementEvent]),
   (`Acorn.Handcrafted.AgentAlignment, [.spatialPotentials, .achievementEvent]),
   (`Acorn.Handcrafted.AgentEpisodes, [.spatialPotentials, .achievementEvent]),
   (`Acorn.Handcrafted.DrawFirst, [.spatialPotentials, .explorationDuration,
     .learnerParameters, .explorationRate, .achievementEvent]),
   (`Acorn.Handcrafted.Agent, [.featureChannels, .spatialPotentials, .explorationDuration,
     .learnerParameters, .cumulants, .explorationRate, .featureTester, .achievementEvent]),
   (`Acorn.Handcrafted.StepParts, [.featureChannels, .spatialPotentials, .explorationDuration,
     .learnerParameters, .cumulants, .explorationRate, .featureTester, .achievementEvent])]

def types : List Name :=
  [`Acorn.Handcrafted.TaskFeatureMode, `Acorn.Handcrafted.Predictions,
   `Acorn.Handcrafted.SpatialInterest, `Acorn.Handcrafted.EvaluationMode,
   `Acorn.Handcrafted.ControlCredit, `Acorn.Handcrafted.RatePolicy,
   `Acorn.Handcrafted.SubtaskPolicy, `Acorn.Handcrafted.FeatureProfile,
   `Acorn.Handcrafted.PredictionControl, `Acorn.Handcrafted.RateState,
   `Acorn.Handcrafted.TemporalControl, `Acorn.Handcrafted.EpisodeTrace,
   `Acorn.Handcrafted.Agent, `Acorn.Handcrafted.AgentImage, `Acorn.Handcrafted.Chosen,
   `Acorn.Handcrafted.StartDraw, `Acorn.Handcrafted.Owed]

end AcornDepartureAudit.Blessed
