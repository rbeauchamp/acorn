module

public import Init

public section

namespace AcornOwnership.Host
open Lean

def anchors : Array (Name × Name × Name) := #[
  (`Acorn.Host.AgentConstruction, `Acorn.Handcrafted.AgentConstruction.admit_iff,
    `Acorn.Handcrafted.AgentConstruction.admit),
  (`Acorn.Host.AgentPrefix, `Acorn.Handcrafted.Agent.prefix_path,
    `Acorn.Handcrafted.Agent.runPrefix),
  (`Acorn.Host.AgentPrefix, `Acorn.Handcrafted.Agent.act_execution, `Acorn.Handcrafted.Agent.act),
  (`AcornWorlds.Attempt, `Acorn.Host.DecisionInput.chooseOwned_release,
    `Acorn.Host.DecisionInput.chooseOwned),
  (`AcornWorlds.Attempt, `Acorn.Host.DecisionInput.chooseOwned_release, `Acorn.Host.Released.learn),
  (`Acorn.Host.AgentAdmission, `Acorn.Handcrafted.AgentConstruction.callbacks_act,
    `Acorn.Handcrafted.AgentConstruction.callbacks),
  (`Acorn.Host.AgentAdmission, `Acorn.Handcrafted.DefaultConstruction.runPrefix_agent,
    `Acorn.Handcrafted.DefaultConstruction.runPrefix),
  (`Acorn.Host.Cli, `Acorn.Host.Cli.profile_spelled, `Acorn.Host.Cli.profile),
  (`Acorn.Host.Cli, `Acorn.Host.Cli.value_absent, `Acorn.Host.Cli.value),
  (`Acorn.Host.Cli, `Acorn.Host.Cli.value_follows, `Acorn.Host.Cli.value),
  (`Acorn.Host.Cli, `Acorn.Host.Cli.value_missing, `Acorn.Host.Cli.value),
  (`Acorn.Host.Cli, `Acorn.Host.Cli.stepOrderValue_iff, `Acorn.Host.Cli.stepOrderValue),
  (`Acorn.Host.Cli, `Acorn.Host.Cli.stepOrder_iff, `Acorn.Host.Cli.stepOrder),
  (`Acorn.Host.Cli, `Acorn.Host.Cli.stepOrder_refused, `Acorn.Host.Cli.stepOrder),
  (`Acorn.Host.Checkpoint.Admission, `Acorn.Checkpoint.admitHeader_iff,
    `Acorn.Checkpoint.admitHeader),
  (`Acorn.Host.Checkpoint.Admission, `Acorn.Checkpoint.loadCandidate_header,
    `Acorn.Checkpoint.loadCandidate),
  (`Acorn.Host.Checkpoint.Load, `Acorn.Checkpoint.load_candidate, `Acorn.Checkpoint.load),
  (`AcornWorlds.Attempt, `Acorn.Host.Attempt.complete_learned, `Acorn.Host.Attempt.complete),
  (`Acorn.Host.Runner, `Acorn.Host.runAttemptSteps_complete, `Acorn.Host.runAttemptSteps),
  (`Acorn.Host.Runner, `Acorn.Host.runReleasedSteps_complete, `Acorn.Host.runReleasedSteps),
  (`Acorn.Host.Runner, `Acorn.Host.campaignStep_attempt, `Acorn.Host.campaignStep),
  (`Acorn.Host.AgentInterface, `Acorn.Handcrafted.Agent.callbacks_act,
    `Acorn.Handcrafted.Agent.callbacks),
  (`Acorn.Host.AgentInterface, `Acorn.Handcrafted.Agent.observe_predictions,
    `Acorn.Handcrafted.Agent.observe),
  (`Acorn.Host.AgentInterface, `Acorn.Handcrafted.Agent.grid_inputs, `Acorn.Handcrafted.Grid.frame),
  (`Acorn.Host.Checkpoint.Frame, `Acorn.Checkpoint.roundtrip, `Acorn.Checkpoint.encode),
  (`Acorn.Host.Checkpoint.Frame, `Acorn.Checkpoint.roundtrip, `Acorn.Checkpoint.decode),
  (`Acorn.Host.Checkpoint.Load, `Acorn.Checkpoint.load_nonmutation, `Acorn.Checkpoint.load),
  (`NativeApp.MutationAudit, `NativeApp.AuditArm.incumbent_profile,
    `NativeApp.AuditArm.construction),
  (`Acorn.Host.ZeroJs, `Acorn.Host.Viewer.Html.admitZeroJsFile_spec,
    `Acorn.Host.Viewer.Html.admitZeroJsFile),
  (`AcornWorlds.GridAdapter, `Acorn.Host.gridStructuredObs_injective,
    `Acorn.Host.gridStructuredObs),
  (`AcornWorlds.GridAdapter, `Acorn.Host.gridAdapter_injective, `Acorn.Host.gridAdapter),
  (`AcornWorlds.GridAdapter, `Acorn.Host.gridAdapterWithReward_injective,
    `Acorn.Host.gridAdapterWithReward),
  (`AcornWorlds.GridAdapter, `Acorn.Host.gridAction_roundtrip, `Acorn.Host.gridActionToPoly),
  (`AcornWorlds.MicroduckAdapter, `Acorn.Host.microduckStructuredObs_injective,
    `Acorn.Host.microduckStructuredObs),
  (`AcornWorlds.MicroduckAdapter, `Acorn.Host.microduckAdapter_injective,
    `Acorn.Host.microduckAdapter),
  (`AcornWorlds.MicroduckAdapter, `Acorn.Host.microduckAdapterWithReward_injective,
    `Acorn.Host.microduckAdapterWithReward),
  (`AcornWorlds.MicroduckAdapter, `Acorn.Host.microduckAction_roundtrip,
    `Acorn.Host.microduckActionToPoly),
  (`Acorn.Host.Wire.Transport, `Acorn.Host.Wire.Transport.baselineStep_legal,
    `Acorn.Host.Wire.Transport.baselineStep),
  (`Acorn.Host.Wire.Transport, `Acorn.Host.Wire.Transport.wireTokenChannel_clear,
    `Acorn.Host.Wire.Transport.wireTokenChannel)
]

end AcornOwnership.Host
