module

public import AcornTools.Native.IRCheck

public section

namespace AcornNativeRoutes.Codecs
open AcornNativeIRCheck

def routes : Array RouteSpec := #[
  { owner := `AcornContracts.Codec,
    subject := .logical `Acorn.Checkpoint.decodeList,
    calls := #[.decl `Acorn.Checkpoint.decodeListInto] },
  { owner := `AcornContracts.Format,
    subject := .logical `Acorn.Checkpoint.Format.encodeNatural,
    calls := #[.decl `Acorn.Checkpoint.Format.encodeNaturalInto] },
  { owner := `AcornContracts.Format,
    subject := .logical `Acorn.Checkpoint.Format.decodeNatural,
    calls := #[.decl `Acorn.Checkpoint.Format.decodeNaturalInto] },
  { owner := `AcornContracts.Format,
    subject := .logical `Acorn.Checkpoint.Format.decodeNaturalBounded,
    calls := #[.decl `Acorn.Checkpoint.Format.decodeNaturalBoundedInto] },
  { owner := `AcornContracts.Envelope,
    subject := .logical `Acorn.Checkpoint.decodeEnvelopeBytes,
    calls := #[
      .decl `Acorn.Checkpoint.decodeEnvelopeHeader,
      .decl `Acorn.Checkpoint.Format.decodeInto] },
  { owner := `AcornContracts.Envelope,
    subject := .logical `Acorn.Checkpoint.decodeEnvelopeExact,
    calls := #[
      .decl `Acorn.Checkpoint.decodeEnvelopeBytes,
      .decl `Acorn.Checkpoint.decodeEnvelopePayloadExact] },
  { owner := `AcornContracts.Poly,
    subject := .logical `Acorn.Poly.findLegal,
    calls := #[.decl `Acorn.Poly.findLegalFrom] },
  { owner := `AcornContracts.Poly,
    subject := .logical `Acorn.Poly.ActionMask.firstLegal,
    calls := #[.decl `Acorn.Poly.findLegal] },
  { owner := `AcornContracts.Poly,
    subject := .logical `Acorn.Poly.ActionMask.admit,
    calls := #[.decl `Acorn.Poly.findLegal] },
  { owner := `AcornContracts.Wire.Codec,
    subject := .logical `Acorn.Wire.decodeFrameBytes,
    calls := #[.decl `Acorn.Wire.decodeFrameHeader] },
  { owner := `AcornContracts.Wire.Codec,
    subject := .logical `Acorn.Wire.decodeFramedExact,
    calls := #[
      .decl `Acorn.Wire.decodeFrameBytes,
      .decl `Acorn.Wire.decodePayloadExact] },
  { owner := `AcornContracts.Wire.Codec,
    subject := .logical `Acorn.Wire.encodeFramedHostMessage,
    calls := #[
      .decl `Acorn.Wire.framedHostMessageFormat,
      .apply 1] },
  { owner := `AcornContracts.Wire.Codec,
    subject := .logical `Acorn.Wire.decodeFramedHostMessage,
    calls := #[
      .decl `Acorn.Wire.hostMessageFormat,
      .decl `Acorn.Wire.decodeFramedExact] },
  { owner := `AcornContracts.Wire.Codec,
    subject := .logical `Acorn.Wire.encodeFramedAgentMessage,
    calls := #[
      .decl `Acorn.Wire.framedAgentMessageFormat,
      .apply 1] },
  { owner := `AcornContracts.Wire.Codec,
    subject := .logical `Acorn.Wire.decodeFramedAgentMessage,
    calls := #[
      .decl `Acorn.Wire.agentMessageFormat,
      .decl `Acorn.Wire.decodeFramedExact] },
  { owner := `AcornContracts.Wire.Session,
    subject := .logical `Acorn.Wire.Session.handlePayload,
    calls := #[
      .decl `Acorn.Wire.hostMessageFormat,
      .decl `Acorn.Wire.decodePayloadExact,
      .decl `Acorn.Wire.Session.step,
      .decl `Acorn.Wire.agentMessageFormat,
      .apply 1] },
  { owner := `AcornContracts.Wire.Session,
    subject := .logical `Acorn.Wire.Session.openPayload,
    calls := #[
      .decl `Acorn.Wire.decodePayloadExact,
      .decl `Acorn.Wire.Session.step,
      .decl `Acorn.Wire.agentMessageFormat,
      .decl `Acorn.Wire.sessionClosePayload] },
  { owner := `Acorn.Host.Wire.Transport,
    subject := .logical `Acorn.Host.Wire.Transport.baselineInit,
    calls := #[
      .decl `Acorn.Host.Wire.Transport.wireFeaturesInterface,
      .decl `Acorn.Host.Wire.Transport.baselineConfig,
      .decl `Acorn.Handcrafted.TemporalControl.initial] },
  { owner := `Acorn.Host.Wire.Transport,
    subject := .logical `Acorn.Host.Wire.Transport.baselineStep,
    calls := #[
      .decl `Acorn.Host.Wire.Transport.wirePercept,
      .decl `Acorn.Handcrafted.Agent.act,
      .decl `Acorn.Host.Wire.Transport.selectLegalAction] },
  { owner := `Acorn.Host.Wire.Transport,
    subject := .logical `Acorn.Host.Wire.Transport.run,
    calls := #[.decl `Acorn.Host.Wire.Transport.runWithStreams] },
  { owner := `Acorn.Host.Wire.Transport,
    subject := .logical `Acorn.Host.Wire.Transport.main,
    calls := #[.decl `Acorn.Host.Wire.Transport.run] }
]

def closures : Array ClosureSpec := #[]

def selfTailJumps : Array SelfTailJumpSpec := #[
  { owner := `AcornContracts.Codec,
    subject := .logical `Acorn.Checkpoint.decodeListInto },
  { owner := `AcornContracts.Format,
    subject := .logical `Acorn.Checkpoint.Format.decodeInto },
  { owner := `AcornContracts.Format,
    subject := .logical `Acorn.Checkpoint.Format.encodeNaturalInto },
  { owner := `AcornContracts.Format,
    subject := .logical `Acorn.Checkpoint.Format.decodeNaturalInto },
  { owner := `AcornContracts.Format,
    subject := .logical `Acorn.Checkpoint.Format.decodeNaturalBoundedInto },
  { owner := `AcornContracts.Poly,
    subject := .logical `Acorn.Poly.findLegalFrom },
  { owner := `AcornContracts.Wire.Codec,
    subject := .exact `List.beq._at_.Acorn.Wire.decodeFrameHeader.spec_0 }
]

end AcornNativeRoutes.Codecs
