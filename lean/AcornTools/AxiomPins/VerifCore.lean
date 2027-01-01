module

import AcornTools.AxiomPins.Core
import AcornTools.Corpus.StudiesSelfCheck
import AcornTools.Native.RuntimeResources.CostedCheck
import AcornTools.Native.RuntimeResources.CostedIR
import AcornTools.Native.RuntimeResources.CostedIRSelfCheck
import AcornTools.Native.RuntimeResources.CostedSelfCheckCore
import AcornTools.Native.RuntimeResources.CostedSelfCheckHardening
import AcornVerif.Rng

public meta section

namespace AcornTools.AxiomPins.VerifCore

private def pins01 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornVerif.next_below_in_range,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.natCeilDiv_le_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.lt_natCeilDiv_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.next_below_bin_iff,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.next_below_bin_eq_Ico,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.next_below_bin_card,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.natCeilDiv_add_sub,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.next_below_bins_within_one,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.next_below_word_bins_within_one,
    #[`propext, `Classical.choice, `Quot.sound])
]

private def pins02 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornNativeRuntimeResources.selfCheck_costed_closedSubset,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_op_closedSubset,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_correspondence_tightened,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_b1_b4_hardening,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_r2_b1_b4_hardening,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_r3_b1_b2_hardening,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_v1_functor_and_existential,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_591_sort_and_containers,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_591_allowlist_and_poly,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_591_nested_unfold_and_induct,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_596_first_order_pure,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costed_596_first_order_memo,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornStudyAudit.selfCheck_studyAudit_charConstants,
    #[]),
  (`AcornStudyAudit.selfCheck_studyAudit_primitives,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornStudyAudit.selfCheck_studyAudit_orphan_and_auth,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornStudyAudit.selfCheck_studyAudit_historical_seed_pins,
    #[`propext, `Classical.choice, `Quot.sound])
]

private def pins03 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornNativeRuntimeResources.checkCostedExprAux_eq_audit_map,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.isAllowedEnvExternal_rejects_extern_nonAllowlisted,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.isAllowedEnvExternal_rejects_implementedBy_nonAllowlisted,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.assembleCostedAuditPieces_rejects_oob,
    #[`propext]),
  (`AcornNativeRuntimeResources.assembleCostedAuditPieces_rejects_duplicate,
    #[`propext, `Quot.sound]),
  (`AcornNativeRuntimeResources.assembleCostedAuditPieces_rejects_missing,
    #[`propext, `Quot.sound]),
  (`AcornNativeRuntimeResources.IRMetrics.le_refl,
    #[]),
  (`AcornNativeRuntimeResources.IRMetrics.le_trans,
    #[]),
  (`AcornNativeRuntimeResources.IRMetrics.zero_le,
    #[]),
  (`AcornNativeRuntimeResources.IRMetrics.le_seq_left,
    #[]),
  (`AcornNativeRuntimeResources.IRMetrics.le_seq_right,
    #[]),
  (`AcornNativeRuntimeResources.IRMetrics.seq_mono,
    #[]),
  (`AcornNativeRuntimeResources.IRMetrics.le_altMax_left,
    #[`propext]),
  (`AcornNativeRuntimeResources.IRMetrics.le_altMax_right,
    #[`propext]),
  (`AcornNativeRuntimeResources.IRMetrics.altMax_le,
    #[`propext]),
  (`AcornNativeRuntimeResources.IRMetrics.altMax_mono,
    #[`propext]),
  (`AcornNativeRuntimeResources.IRMetrics.scale_mono,
    #[]),
  (`AcornNativeRuntimeResources.IRMetrics.le_scale,
    #[]),
  (`AcornNativeRuntimeResources.checkBudget_ok_iff,
    #[`propext]),
  (`AcornNativeRuntimeResources.checkBudget_mono,
    #[`propext]),
  (`AcornNativeRuntimeResources.verifyIRDeclAgainstC_rejects_extern,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.verifyIRDeclAgainstC_fnVerified_corresponds,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpFnAux_rejects_cycle,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpFnAux_rejects_missing,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpFnAux_rejects_extern,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpBodyWith_rejects_self_recursion,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpBodyWith_rejects_pap_self_recursion,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpBodyWith_rejects_unallowed_external_fap,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpBodyWith_rejects_unallowed_external_pap,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.isAllowedO1ExternalIRCore_rejects_forbidden_linear,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.legacyCostedIR_zero_clean_ratchets,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.verifyCostedDeclIR_rejects_missing_moduleDecls,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.buildEnvCostedIRLookup_isAllowedExternalIR_eq,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractOpFnAux_sound,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractTransitiveOpMetrics_sound,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.extractTransitiveOpMetrics_budget_sound,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costedIR_missing_and_extern,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costedIR_c_correspondence,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costedIR_recursion_and_cycles,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costedIR_budgets_and_multiplicity,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costedIR_external_allowlist_and_parent_aux,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costedIR_positive_and_structured_audit,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornNativeRuntimeResources.selfCheck_costedIR_extern_ctor_proj_and_slots,
    #[`propext, `Classical.choice, `Quot.sound])
]

def pins : Array (Lean.Name × Array Lean.Name) := #[
  pins01,
  pins02,
  pins03
].flatten

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.VerifCore
