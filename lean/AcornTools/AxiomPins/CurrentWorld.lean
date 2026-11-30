module

import AcornTools.AxiomPins.Core
import AcornVerif.CurrentCertificates
import AcornVerif.CurrentConcealedTarget
import AcornVerif.CurrentCurriculum
import AcornVerif.CurrentGoals
import AcornVerif.CurrentGridWorld
import AcornVerif.CurrentHashes
import AcornVerif.CurrentRunner
import AcornVerif.CurrentSpawn
import AcornVerif.CurrentStep
import AcornVerif.GridCorrespondence
import AcornVerif.WorldGoals

public meta section

namespace AcornTools.AxiomPins.CurrentWorld

private def pins01 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornVerif.reach_remaining_zero_iff,
    #[`propext]),
  (`AcornVerif.collect_remaining_zero_iff,
    #[`propext]),
  (`AcornVerif.craft_remaining_zero_iff,
    #[`propext]),
  (`AcornVerif.survive_remaining_zero_iff,
    #[`propext]),
  (`AcornVerif.goal_remaining_zero_iff_satisfied,
    #[`propext]),
  (`AcornVerif.chebyshev_reduces_when_x_reduces,
    #[`propext]),
  (`AcornVerif.CurrentStep.step_retains,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentStep.trace_moves,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentStep.enterable_static,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGoals.absorbing_revisit,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGoals.survive_tick,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGoals.reach_satisfied_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCurriculum.reach_targets,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCurriculum.coordinate_seed_count,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentHashes.unit_not_tiled,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentHashes.unit_tag_tiling,
    #[`propext, `Quot.sound]),
  (`AcornVerif.CurrentHashes.wood_not_stone,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentHashes.reach_not_find_cue,
    #[`propext, `Quot.sound]),
  (`AcornVerif.CurrentHashes.moisture_not_elevation,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentHashes.tree_not_ore_draw,
    #[`propext, `Quot.sound]),
  (`AcornVerif.CurrentHashes.sample_not_xor,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentSpawn.selectSpawn_post,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGridWorld.feasible_iff_replay,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGridWorld.feasible_iff_certificate,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGridWorld.comparator_openLoop,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGridWorld.step_physical,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGridWorld.reach_covered,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGridWorld.far_window_unsolved,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentGoals.find_satisfied_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_conceals,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_covered,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_need,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_visits_need,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_visits_first_success,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.achieved_decodes,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_replay,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.far_window_visits,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.witness_walk,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.witness_separation,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_replay_separates,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentConcealedTarget.find_replay_learns,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.GridCorrespondence.initial_eq,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.GridCorrespondence.act_eq,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.GridCorrespondence.callback_eq,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentStep.step_adjacent,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCertificates.replay_feasible,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCertificates.blocked_outside,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCertificates.blocked_infeasible,
    #[`propext, `Classical.choice, `Quot.sound])
]

private def pins02 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornVerif.CurrentCertificates.stance_enter,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentCertificates.stance_harvest,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CurrentRunner.complete_parts,
    #[`propext, `Classical.choice, `Quot.sound])
]

def pins : Array (Lean.Name × Array Lean.Name) := #[
  pins01, pins02
].flatten

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.CurrentWorld
