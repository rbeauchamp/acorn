module

import AcornTools.AxiomPins.Core
import AcornVerif.Rng

public meta section

namespace AcornTools.AxiomPins.VerifCore

private def pins01 : Array (Lean.Name × Array Lean.Name) := #[
  (`AcornVerif.next_below_in_range,
    #[`propext, `Classical.choice, `Quot.sound]),
  (`AcornVerif.natCeilDiv_le_iff,
    #[`propext, `Quot.sound]),
  (`AcornVerif.lt_natCeilDiv_iff,
    #[`propext, `Quot.sound]),
  (`AcornVerif.next_below_bin_iff,
    #[`propext, `Quot.sound]),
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

def pins : Array (Lean.Name × Array Lean.Name) := #[
  pins01
].flatten

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.VerifCore
