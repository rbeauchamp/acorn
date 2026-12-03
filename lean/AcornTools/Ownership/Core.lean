module

public import Init

public section

namespace AcornOwnership.Core
open Lean

def anchors : Array (Name × Name × Name) := #[
  (`AcornPrimitives.Options, `Acorn.Features.Skill.optionStep_credit, `Acorn.Features.Skill.optionStep),
  (`AcornPrimitives.Options, `Acorn.Features.Skill.optionStep_credit, `Acorn.Features.Skill.optionCredit),
  (`AcornPrimitives.Temporal, `Acorn.Features.Skill.stepTemporal_credit, `Acorn.Features.Skill.stepTemporal),
  (`AcornPrimitives.Temporal, `Acorn.Features.Skill.stepTemporal_credit,
    `Acorn.Features.Skill.creditTemporal),
  (`AcornPrimitives.Temporal, `Acorn.Features.Skill.startTemporal_step, `Acorn.Features.Skill.startTemporal),
  (`AcornContracts.Timing, `Acorn.StepOrder.parse_spelled, `Acorn.StepOrder.parse),
  (`AcornContracts.Timing, `Acorn.StepOrder.tag_stored, `Acorn.StepOrder.tag),
  (`AcornPrimitives.Options, `Acorn.Features.Skill.optionCredit_frozen, `Acorn.Features.Skill.optionCredit),
  (`AcornPrimitives.Options, `Acorn.Features.Skill.decide_frozen, `Acorn.Features.Skill.frozenPolicy),
  (`AcornContracts.Timing, `Acorn.Pace.meets_index, `Acorn.Pace.index),
  (`AcornContracts.Timing, `Acorn.Pace.outcome_fault, `Acorn.Pace.outcome),
  (`AcornContracts.Timing, `Acorn.Pace.step_fault, `Acorn.Pace.outcome),
  (`AcornContracts.Timing, `Acorn.Pace.step_fault, `Acorn.Standing.during),
  (`AcornContracts.Timing, `Acorn.Pace.step_holds, `Acorn.Pace.outcome),
  (`AcornContracts.Timing, `Acorn.Pace.step_faultless, `Acorn.Pace.meets),
  (`AcornContracts.Json, `Acorn.Json.Numeral.scan_formed, `Acorn.Json.Numeral.scan),
  (`AcornContracts.Json, `Acorn.Json.Numeral.scan_chars, `Acorn.Json.Numeral.scan),
  (`AcornContracts.Json, `Acorn.Json.Value.numeral_iff, `Acorn.Json.Value.numeral),
  (`AcornContracts.Json, `Acorn.Json.Value.member_iff, `Acorn.Json.Value.member),
  (`AcornContracts.Json, `Acorn.Json.parse_request, `Acorn.Json.parse),
  (`AcornContracts.Json, `Acorn.Json.Numeral.scan_append, `Acorn.Json.Numeral.scan),
  (`AcornContracts.Json, `Acorn.Json.Numeral.natural_formed, `Acorn.Json.Numeral.natural),
  (`AcornContracts.Timing, `Acorn.Pace.step_lapsed, `Acorn.Pace.outcome),
  (`AcornContracts.Timing, `Acorn.Pace.first_starts, `Acorn.Pace.first),
  (`AcornContracts.Rng, `Acorn.Rng.fnv_byte, `Acorn.Rng.fnv),
  (`AcornContracts.Envelope, `Acorn.Checkpoint.envelopeFormat_exact,
    `Acorn.Checkpoint.envelopeFormat),
  (`AcornContracts.Envelope, `Acorn.Checkpoint.taggedFormat_exact,
    `Acorn.Checkpoint.taggedFormat),
  (`AcornContracts.Envelope, `Acorn.Checkpoint.decodeEnvelopeExact_roundtrip,
    `Acorn.Checkpoint.encodeEnvelope),
  (`AcornContracts.Envelope, `Acorn.Checkpoint.decodeEnvelopeExact_canonical,
    `Acorn.Checkpoint.decodeEnvelopeExact),
  (`AcornContracts.Poly, `Acorn.Poly.ActionMask.admit_self, `Acorn.Poly.ActionMask.admit),
  (`AcornContracts.Poly, `Acorn.Poly.ActionMask.firstLegal_allowed, `Acorn.Poly.ActionMask.firstLegal),
  (`AcornContracts.Poly, `Acorn.Poly.polyPerceptFormat_exact, `Acorn.Poly.polyPerceptFormat),
  (`AcornContracts.Wire.Protocol, `Acorn.Wire.WireInterface.admit_self, `Acorn.Wire.WireInterface.admit),
  (`AcornContracts.Wire.Protocol, `Acorn.Wire.hostMessageMaxPayloadBytes_le,
    `Acorn.Wire.hostMessageMaxPayloadBytes),
  (`AcornContracts.PortableTrig, `Acorn.PortableTrig.expWide64_in_range,
    `Acorn.PortableTrig.expWide64),
  (`AcornContracts.PortableTrig, `Acorn.PortableTrig.cosTailSeries_eq,
    `Acorn.PortableTrig.cosTailSeries),
  (`AcornContracts.PortableTrig, `Acorn.PortableTrig.sinTailSeries_eq,
    `Acorn.PortableTrig.sinTailSeries),
  (`AcornContracts.PortableTrig, `Acorn.PortableTrig.quadrantMod4_exact,
    `Acorn.PortableTrig.quadrantMod4),
  (`AcornDocument, `AcornDocument.external_listed, `AcornDocument.external)
]

end AcornOwnership.Core
