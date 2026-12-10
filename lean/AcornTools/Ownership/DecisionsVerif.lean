module

public import Init

public section

namespace AcornOwnership.DecisionsVerif
open Lean

def anchors : Array (Name × Name × Name) := #[
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.baseline_corresponds,
    `Acorn.Host.BaselineAttempt.tick),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.campaign_finishes,
    `Acorn.Host.runBaselineCampaign),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.random_baseline_finishes,
    `Acorn.Host.runRandomBaseline),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.spawn_count_value,
    `Acorn.Host.countKindNear),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.spawn_consider_value,
    `Acorn.Host.considerSpawn),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.spawn_select, `Acorn.Host.selectSpawn),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.world_initial_accepts,
    `Acorn.Host.World.initial),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.world_step_accepts,
    `Acorn.Host.World.step),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.advance_actions_value,
    `Acorn.Host.World.advanceActions),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.terrain_read, `Acorn.Host.terrain),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.tile_kind, `Acorn.Host.World.tileKind),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.pay_and_act, `Acorn.Host.payAndAct),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.perform_action,
    `Acorn.Host.performAction),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.world_enterable,
    `Acorn.Host.World.enterable),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.task_observed,
    `Acorn.Host.TaskObservation.satisfied),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.stance_certified_refused,
    `Acorn.Host.stanceCertified),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.stance_check_refused,
    `Acorn.Host.StanceCertificate.check),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.blocked_check_refused,
    `Acorn.Host.BlockedCertificate.check),
  (`AcornVerif.CurrentWorld.Decisions, `AcornVerif.Decisions.world_observe_accepts,
    `Acorn.Host.World.observe),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.attempt_finish_accepts,
    `Acorn.Host.Attempt.finish),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.attempt_complete_accepts,
    `Acorn.Host.Attempt.complete),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.facing_position,
    `Acorn.Host.BoxPosition.facingPosition),
  (`AcornVerif.HostEndurance.Decisions, `AcornVerif.Decisions.direction_delta,
    `Acorn.Host.Direction.delta)
]

end AcornOwnership.DecisionsVerif
