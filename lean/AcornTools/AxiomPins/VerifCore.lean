module

import AcornTools.AxiomPins.Core
import AcornTools.Corpus.StudiesSelfCheck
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

def pins : Array (Lean.Name × Array Lean.Name) := #[
  pins01,
  pins02
].flatten

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.VerifCore
