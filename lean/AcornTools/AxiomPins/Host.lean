module

import AcornTools.AxiomPins.Core
import Acorn.Host.AgentAdmission
import Acorn.Host.AgentInterface
import AcornWorlds.Attempt
import Acorn.Host.Checkpoint.Admission
import Acorn.Host.Checkpoint.Format
import Acorn.Host.Checkpoint.Frame
import Acorn.Host.Checkpoint.Load
import Acorn.Host.Cli
import AcornWorlds.GridAdapter
import AcornWorlds.MicroduckAdapter
import Acorn.Host.Runner
import AcornWorlds.Terrain
import Acorn.Host.Telemetry.GoalAchievement
import AcornVerif.AgreementInterpretation
import AcornVerif.AgreementLifecycle
import AcornVerif.AgreementPrecision
import AcornVerif.AgreementTelemetryPrecision
import AcornVerif.Checkpoint
import AcornVerif.CurrentAgreement
import AcornVerif.CurrentCheckpoint
import AcornVerif.CurrentCheckpointSize
import AcornVerif.CurrentImage
import AcornVerif.FilesystemSecurity
import AcornVerif.IpcJsonSecurity

public meta section

namespace AcornTools.AxiomPins.Host

private def pins01 : Array (Lean.Name × Array Lean.Name) := #[
  (`Acorn.Host.Viewer.GoalAchievement.State.observe_resolution,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Viewer.GoalAchievement.Pass.permille_precision,
    #[`propext]),
  (`AcornVerif.AgreementLifecycle.observe_invariant,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.AgreementLifecycle.settlement_available,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentAgreement.aggregateAll_value,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.AgreementPrecision.agreement_precision,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.AgreementInterpretation.conditional_mean_minimizes,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.AgreementTelemetryPrecision.precision_available,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Checkpoint.identity_accepted_iff,
    #[`propext]),
  (`AcornVerif.Checkpoint.identity_mismatch_refused,
    #[`propext]),
  (`AcornVerif.Checkpoint.appended_name_longer,
    #[`propext]),
  (`AcornVerif.Checkpoint.appended_name_ne,
    #[`propext]),
  (`AcornVerif.Checkpoint.writes_iff,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Checkpoint.due_iff,
    #[`propext]),
  (`AcornVerif.Checkpoint.refused_never_writes,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Checkpoint.load_only_never_writes,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Checkpoint.stop_permission_iff,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Checkpoint.campaign_goals_exact,
    #[]),
  (`AcornVerif.Checkpoint.campaign_unbounded_nonempty,
    #[]),
  (`AcornVerif.Checkpoint.campaign_finite_accepted,
    #[]),
  (`AcornVerif.Checkpoint.campaign_empty_accepted_iff,
    #[`propext]),
  (`Acorn.Checkpoint.roundtrip,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Checkpoint.load_nonmutation,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.candidate_roundtrip,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.load_saved,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.loader_reaches,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.unresumable_unloaded,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.previous_generation_unloaded,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentImage.imageFormat_exact,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Checkpoint.Format.natural_exact,
    #[`propext, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.save_load,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpointSize.snapshot_size_bound,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.floor32_eq_spec,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Handcrafted.Agent.grid_inputs,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.DecisionInput.chooseOwned_release,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.runAttemptSteps_complete,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.runReleasedSteps_complete,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Attempt.complete_learned,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.order_edit_refused,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.order_edit_unloaded,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.relabeled_unloaded,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Checkpoint.admitHeader_order,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Checkpoint.loadCandidate_header,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Checkpoint.load_candidate,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.saved_header,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.saved_admitted_order,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.campaignStep_attempt,
    #[`propext, `Classical.choice, `Quot.sound])
]

private def pins02 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornVerif.CurrentCheckpoint.relabeled_payload,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.relabeled_admitted,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCheckpoint.relabeled_loaded,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Handcrafted.AgentConstruction.callbacks_act,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Handcrafted.DefaultConstruction.runPrefix_agent,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Cli.stepOrderValue_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Cli.stepOrderValue_refused,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Cli.stepOrder_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Checkpoint.admitHeader_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Checkpoint.admitHeader_checks,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Cli.value_absent,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Cli.value_follows,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Cli.value_missing,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.Cli.stepOrder_refused,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAction_roundtrip,
    #[`propext]),
  (`Acorn.Host.gridAction_poly_roundtrip,
    #[`propext, `Quot.sound]),
  (`Acorn.Host.dispWord_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridStructuredObs_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAdapter_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAdapterWithReward_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAdapter_distinguishes_tile_food,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAdapter_distinguishes_tile_deer,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAdapter_distinguishes_energy,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAdapter_distinguishes_day,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.gridAdapter_distinguishes_inventory,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.microduckAction_roundtrip,
    #[`propext]),
  (`Acorn.Host.microduckAction_poly_roundtrip,
    #[`propext]),
  (`Acorn.Host.microduckStructuredObs_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.microduckAdapter_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.microduckBoundedAdapter_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.microduckAdapterWithReward_injective,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.microduckAdapter_distinguishes_joint,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.microduckAdapter_distinguishes_depth_distance,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`Acorn.Host.microduckAdapter_distinguishes_depth_status,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.FilesystemSecurity.checkpointFileRights_spec,
    #[]),
  (`AcornVerif.FilesystemSecurity.admitCheckpointFileType_iff,
    #[`propext]),
  (`AcornVerif.FilesystemSecurity.admitCheckpointFileType_refuses_symlinks_and_special,
    #[`propext]),
  (`AcornVerif.IpcJsonSecurity.control_discard_then_newline_recovers,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.IpcJsonSecurity.control_stop_after_oversized,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.IpcJsonSecurity.json_keyset_logarithmic_height,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.IpcJsonSecurity.json_parseBounded_sound_and_equiv,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.IpcJsonSecurity.json_parseBounded_refuses_large_container,
    #[`propext, `Classical.choice, `Quot.sound])
]

def pins : Array (Lean.Name × Array Lean.Name) := #[
  pins01, pins02
].flatten

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.Host
