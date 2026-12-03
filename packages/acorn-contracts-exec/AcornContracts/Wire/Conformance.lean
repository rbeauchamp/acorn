module

public import AcornContracts.Wire.Session

@[expose] public section

namespace Acorn.Wire.Conformance

structure WireCodecInterface where
  decodeHeader : List UInt8 → Except WireError (Nat × List UInt8)
  encodeHost : (w : WireInterface) → HostMessage w.iface → List UInt8
  decodeHost : (w : WireInterface) → List UInt8 → Except WireError (HostMessage w.iface)
  encodeAgent : (w : WireInterface) → AgentMessage w.iface → List UInt8
  decodeAgent : (w : WireInterface) → List UInt8 → Except WireError (AgentMessage w.iface)

structure WireCodecConforms (codec : WireCodecInterface) : Prop where
  hostRoundtrip : ∀ (w : WireInterface) (msg : HostMessage w.iface),
    (codec.encodeHost w msg).length ≤ maxWireFrameBytes ∧
      codec.decodeHost w (codec.encodeHost w msg) = .ok msg
  hostCanonical : ∀ (w : WireInterface) (frame : List UInt8) (msg : HostMessage w.iface),
    codec.decodeHost w frame = .ok msg →
      frame = codec.encodeHost w msg ∧ frame.length ≤ maxWireFrameBytes
  agentRoundtrip : ∀ (w : WireInterface) (msg : AgentMessage w.iface),
    (codec.encodeAgent w msg).length ≤ maxWireFrameBytes ∧
      codec.decodeAgent w (codec.encodeAgent w msg) = .ok msg
  agentCanonical : ∀ (w : WireInterface) (frame : List UInt8) (msg : AgentMessage w.iface),
    codec.decodeAgent w frame = .ok msg →
      frame = codec.encodeAgent w msg ∧ frame.length ≤ maxWireFrameBytes
  rejectsShortHeader : ∀ (bytes : List UInt8),
    bytes.length < wireFrameHeaderBytes →
      codec.decodeHeader bytes = .error .malformedFrame
  rejectsBadMagic : ∀ (bytes : List UInt8),
    bytes.take wireMagicBytes ≠ wireMagic →
      codec.decodeHeader bytes = .error .malformedFrame
  rejectsOversizedHeader : ∀ (lenWord : UInt32) (rest : List UInt8),
    maxWirePayloadBytes < lenWord.toNat →
      codec.decodeHeader (wireMagic ++ Checkpoint.u32Codec.encode lenWord ++ rest) =
        .error .frameTooLarge
  rejectsOversizedHost : ∀ (w : WireInterface) (payload : List UInt8),
    maxWirePayloadBytes < payload.length → payload.length < 2 ^ 32 →
      codec.decodeHost w (encodeFrameBytes payload) = .error .frameTooLarge
  rejectsOversizedAgent : ∀ (w : WireInterface) (payload : List UInt8),
    maxWirePayloadBytes < payload.length → payload.length < 2 ^ 32 →
      codec.decodeAgent w (encodeFrameBytes payload) = .error .frameTooLarge
  rejectsTruncatedHost : ∀ (w : WireInterface) (declaredLen : Nat) (tail : List UInt8),
    declaredLen ≤ maxWirePayloadBytes → tail.length < declaredLen →
      codec.decodeHost w
        (wireMagic ++ Checkpoint.u32Codec.encode declaredLen.toUInt32 ++ tail) =
        .error .malformedFrame
  rejectsTruncatedAgent : ∀ (w : WireInterface) (declaredLen : Nat) (tail : List UInt8),
    declaredLen ≤ maxWirePayloadBytes → tail.length < declaredLen →
      codec.decodeAgent w
        (wireMagic ++ Checkpoint.u32Codec.encode declaredLen.toUInt32 ++ tail) =
        .error .malformedFrame
  rejectsOuterTrailingHost : ∀ (w : WireInterface) (payload extra : List UInt8),
    payload.length ≤ maxWirePayloadBytes → extra ≠ [] →
      codec.decodeHost w (encodeFrameBytes payload ++ extra) = .error .trailingBytes
  rejectsOuterTrailingAgent : ∀ (w : WireInterface) (payload extra : List UInt8),
    payload.length ≤ maxWirePayloadBytes → extra ≠ [] →
      codec.decodeAgent w (encodeFrameBytes payload ++ extra) = .error .trailingBytes
  rejectsInnerTrailingHost : ∀ (w : WireInterface) (msg : HostMessage w.iface)
    (extra : List UInt8),
    ((hostMessageFormat w).encode msg ++ extra).length ≤ maxWirePayloadBytes →
      extra ≠ [] →
      codec.decodeHost w (encodeFrameBytes ((hostMessageFormat w).encode msg ++ extra)) =
        .error .trailingBytes
  rejectsInnerTrailingAgent : ∀ (w : WireInterface) (msg : AgentMessage w.iface)
    (extra : List UInt8),
    ((agentMessageFormat w).encode msg ++ extra).length ≤ maxWirePayloadBytes →
      extra ≠ [] →
      codec.decodeAgent w (encodeFrameBytes ((agentMessageFormat w).encode msg ++ extra)) =
        .error .trailingBytes

structure WireSessionInterface where
  step : ∀ {w : WireInterface} {AgentState : Type},
    WireAgentOps w AgentState → SessionPhase AgentState → HostMessage w.iface →
      Except WireError (AgentMessage w.iface × SessionPhase AgentState)
  handlePayload : ∀ {w : WireInterface} {AgentState : Type},
    WireAgentOps w AgentState → SessionPhase AgentState → List UInt8 →
      Except WireError (List UInt8 × SessionPhase AgentState)
  openPayload : ∀ {AgentState : WireInterface → Type},
    PolyWireFactory AgentState → List UInt8 →
      Except WireError (Session.OpenOutcome AgentState)

structure WireSessionConforms (session : WireSessionInterface) : Prop where
  rejectsBadVersion : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (h : Handshake),
    h.version ≠ currentProtocolVersion →
      session.step ops .awaitingHandshake (.handshake h) = .error .unsupportedVersion
  rejectsInterfaceMismatch : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (h : Handshake),
    h.version = currentProtocolVersion → h.wireInterface ≠ w →
      session.step ops .awaitingHandshake (.handshake h) = .error .interfaceMismatch
  activatesOnHandshake : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (h : Handshake),
    h.version = currentProtocolVersion → h.wireInterface = w →
      session.step ops .awaitingHandshake (.handshake h) =
        .ok (.handshakeAck ⟨currentProtocolVersion, ops.agentId, ops.buildId, ops.envelope⟩,
          .active (ops.init h.seed) 0)
  requiresHandshake : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (p : StepPercept w.iface),
    session.step ops .awaitingHandshake (.stepPercept p) = .error .handshakeRequired
  rejectsDuplicateHandshake : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat) (h : Handshake),
    session.step ops (.active agent n) (.handshake h) = .error .unexpectedHandshake
  enforcesStepIndex : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat)
    (p : StepPercept w.iface),
    p.stepIndex.toNat ≠ n →
      session.step ops (.active agent n) (.stepPercept p) = .error .stepIndexMismatch
  enforcesLegalAction : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat)
    (p : StepPercept w.iface) (act : StepAction w.iface) (next : SessionPhase AgentState),
    session.step ops (.active agent n) (.stepPercept p) = .ok (.stepAction act, next) →
      Poly.PolyAction.Legal p.percept.available act.action ∧
        act.stepIndex = p.stepIndex ∧
        p.stepIndex.toNat = n ∧
        next = .active (ops.step agent p.percept).2 (n + 1)
  rejectsIllegalAction : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat)
    (p : StepPercept w.iface),
    p.stepIndex.toNat = n →
      ¬ Poly.PolyAction.Legal p.percept.available (ops.step agent p.percept).1 →
        session.step ops (.active agent n) (.stepPercept p) = .error .illegalAction
  closesFromAwaiting : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (c : SessionClose),
    session.step ops .awaitingHandshake (.close c) =
      .ok (.close ⟨0, c.reason⟩, .closed 0 c.reason)
  closesFromActive : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat) (c : SessionClose),
    session.step ops (.active agent n) (.close c) =
      .ok (.close ⟨n.toUInt64, c.reason⟩, .closed n c.reason)
  refusesAfterClose : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (completed : Nat) (reason : CloseReason)
    (msg : HostMessage w.iface),
    session.step ops (.closed completed reason) msg = .error .sessionClosed
  handlePayloadRejectsInvalid : ∀ {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (phase : SessionPhase AgentState)
    (payload : List UInt8) (err : WireError),
    decodePayloadExact (hostMessageFormat w) payload = .error err →
      session.handlePayload ops phase payload = .error err
  openPayloadRejectsStepPercept : ∀ {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (rest : List UInt8),
    (tagStepPercept :: rest).length ≤ maxWirePayloadBytes →
      session.openPayload factory (tagStepPercept :: rest) = .error .handshakeRequired

structure Tier0Conformance (codec : WireCodecInterface) (session : WireSessionInterface) : Prop where
  codecConforms : WireCodecConforms codec
  sessionConforms : WireSessionConforms session

end Acorn.Wire.Conformance
