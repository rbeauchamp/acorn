module

import AcornTools.AxiomPins.Core
import AcornVerif.Comparators
import AcornVerif.CompositionLaws
import AcornVerif.Concealment
import AcornVerif.Coverage
import AcornVerif.DrawFirst
import AcornVerif.Frame2
import AcornVerif.NonInterference
import AcornVerif.PolyKernel
import AcornVerif.Replay
import AcornVerif.Resource.WordKernel
import AcornVerif.StepParts
import AcornVerif.Targets.TrackBRung
import AcornVerif.Visits
import AcornVerif.WorldClass

public meta section

namespace AcornTools.AxiomPins.Kernel

private def pins01 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornVerif.Resource.WordTree.exec_le_bound,
    #[`propext]),
  (`AcornVerif.Resource.BudgetedTree.exec_le_limit,
    #[`propext]),
  (`AcornVerif.Resource.WordTree.costExec_le_cost,
    #[`propext]),
  (`AcornVerif.Resource.InitExec.credit_bound,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Resource.HalvingExec.cost_bound,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Kernel.need_iff_infeasible,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Kernel.covered_iff_need,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Coverage.card_swept,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.Conceals.need,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.visits_need,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.visits_first_success,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.visits_ever,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.replay_keeps,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.replay_solves,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.park_keeps,
    #[]),
  (`AcornVerif.Kernel.replay_explored,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.replay_separates,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.replay_not_experienceFree,
    #[`propext]),
  (`AcornVerif.StepParts.loop_unplanned,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.selectWithOperations_settle,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.actThenLearn_planAfterAct,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.drawBoundary_start,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.dispatchMeta_start,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.atBoundary_form,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.drawBoundary_form,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.selectWithOperations_form,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.drawFirst_form,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.boundaryForm_frozen,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.drawBoundary_meta,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.drawBoundary_unplanned,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.DrawFirst.drawFirst_assigns,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Kernel.memory_parts,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Kernel.Moving.loop_memory,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Kernel.Moving.loop_waits,
    #[]),
  (`AcornVerif.Kernel.Moving.interact_commutes,
    #[`propext]),
  (`AcornVerif.StepParts.executedParts_agent,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.PolyKernel.loop_ofKernel_toKernel,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.PolyKernel.loop_ofKernel_ofKernelWith,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Comparators.twoPhaseSwitch_stopsLearning_separated,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Comparators.cuedBit_rewardOnly_separated,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Comparators.poly_twoPhaseSwitch_separated,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Frame2.inhabited_monolithic,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Frame2.inhabited_compositional,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Frame2.inhabited_highProb,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Frame2.inhabited_expectedRegret,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Frame2.StochasticExpectedRegretResult.refuses_experienceFree,
    #[]),
  (`AcornVerif.Frame2.StochasticExpectedRegretResult.refuses_reactive,
    #[]),
  (`AcornVerif.Frame2.StochasticExpectedRegretResult.refuses_frozen,
    #[]),
  (`AcornVerif.Frame2.StochasticExpectedRegretResult.refuses_factorizedGoal,
    #[]),
  (`AcornVerif.Frame2.StochasticHighProbResult.refuses_experienceFree,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Frame2.StochasticHighProbResult.refuses_reactive,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Frame2.StochasticHighProbResult.refuses_frozen,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Frame2.StochasticHighProbResult.refuses_factorizedProductGoal,
    #[`propext, `Quot.sound]),
  (`AcornVerif.Frame2.PolyResult.refuses_factorizedProductGoal,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.NonInterference.equiToggleLearner_equivariant,
    #[`propext, `Quot.sound]),
  (`AcornVerif.NonInterference.hardcodedCue_fails_obsRelabelInvariant,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.NonInterference.equiToggleLearner_obsRelabelInvariant,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.NonInterference.hardcodedCue_fails_rewardedTarget_obsRelabelInvariant,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.CompositionLaws.PublishedScalarSeat.producer_output_independent,
    #[]),
  (`AcornVerif.CompositionLaws.ExactCodec.roundtrip_exact,
    #[]),
  (`AcornVerif.Targets.TrackBRung.inhabited_draft,
    #[`propext, `Classical.choice, `Quot.sound])
]

def pins : Array (Lean.Name × Array Lean.Name) := pins01

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.Kernel
