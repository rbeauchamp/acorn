module

import AcornTools.AxiomPins.Core
import AcornVerif.V2.RealSwiftTd
import AcornVerif.V2.CompactTrunk
import AcornVerif.V2.ModelPlanWorlds
import AcornVerif.Targets.Layer1V2Certificates

public meta section

namespace AcornTools.AxiomPins.V2Primitives

private def pins01 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornVerif.V2.RealSwiftTd.retraceCoeff_finite_bounds,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.treeBackupCoeff_finite_bounds,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.retraceCoeff_ge_treeBackupCoeff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.realSwiftTd_step_finite_nanFree,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.realSwiftSarsa_selectAction_legal,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.realSwiftSarsa_step_finite_nanFree,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.realSwiftTd_checkpoint_exact,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.realSwiftSarsa_checkpoint_exact,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.realSwiftSarsa_stepCosted_unit_linear,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.RealSwiftTd.realSwiftTd_slice1_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.rmsNorm_output_finite,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.rmsNormReal_abs_le_sqrt_d,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.obgdEffectiveStep_finite_and_bounds,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.obgdEffectiveStep_overshoot_unconditional,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.obgdEffectiveStep_overshoot_normal,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.replaceUnit_output_invariant_of_zero_outgoing,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.trunkEnvelope_roundtrip,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.trunkEnvelope_canonical,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.CompactTrunk.step_work_linear,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.optionTrack_exclusive,
    #[`propext]),
  (`AcornVerif.V2.ModelPlanWorlds.streamingTraceRat_eq_munosEq25,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.gvfDag_acyclic,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.optionEffectiveDiscount_strict_contraction,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.amortizedPlanner_choose_legal,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.coupledPlanner_oneStream_clauses,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.planBackupsWork_within_linear,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.microduckAdapter_injective_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.microduckAction_bijection_certified,
    #[`propext]),
  (`AcornVerif.V2.ModelPlanWorlds.latentModelStateFormat_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.plannerStateFormat_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.V2.ModelPlanWorlds.plannerStateEnvelope_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Targets.Layer1V2Certificates.realSwiftTd_slice1_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Targets.Layer1V2Certificates.compactTrunk_slice2_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Targets.Layer1V2Certificates.modelPlanWorlds_slice4_certified,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Targets.Layer1V2Certificates.realSwiftTd_layer1_linked,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Targets.Layer1V2Certificates.compactTrunk_layer1_linked,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.Targets.Layer1V2Certificates.modelPlanWorlds_layer1_linked,
    #[`propext, `Classical.choice, `Quot.sound])
]

def pins : Array (Lean.Name × Array Lean.Name) := #[
  pins01
].flatten

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.V2Primitives
