module

public import Acorn.Wire.Codec

@[expose] public section

namespace Acorn.Wire

structure WireAgentOps (w : WireInterface) (AgentState : Type) where
  agentId : BoundedBytes maxAgentIdBytes
  buildId : BoundedBytes maxAgentIdBytes
  envelope : ResourceEnvelope
  init : UInt64 → AgentState
  step : AgentState → Poly.PolyPercept w.iface → Poly.PolyAction w.iface × AgentState

structure PolyWireFactory (AgentState : WireInterface → Type) where
  agentId : BoundedBytes maxAgentIdBytes
  buildId : BoundedBytes maxAgentIdBytes
  envelope : WireInterface → ResourceEnvelope
  admitInterface : WireInterface → Bool
  init : (w : WireInterface) → UInt64 → AgentState w
  step : (w : WireInterface) → AgentState w → Poly.PolyPercept w.iface →
    Poly.PolyAction w.iface × AgentState w

def PolyWireFactory.opsFor {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) :
    WireAgentOps w (AgentState w) where
  agentId := factory.agentId
  buildId := factory.buildId
  envelope := factory.envelope w
  init := factory.init w
  step := factory.step w

inductive SessionPhase (AgentState : Type) where
  | awaitingHandshake
  | active (agent : AgentState) (nextStep : Nat)
  | closed (completedSteps : Nat) (reason : CloseReason)
  deriving DecidableEq

def SessionPhase.completedSteps {AgentState : Type} : SessionPhase AgentState → UInt64
  | .awaitingHandshake => 0
  | .active _ nextStep => nextStep.toUInt64
  | .closed steps _ => steps.toUInt64

namespace Session

@[noinline] def step {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (phase : SessionPhase AgentState)
    (msg : HostMessage w.iface) :
    Except WireError (AgentMessage w.iface × SessionPhase AgentState) :=
  match phase, msg with
  | .awaitingHandshake, .handshake h =>
    if h.version != currentProtocolVersion then
      .error .unsupportedVersion
    else if h.wireInterface != w then
      .error .interfaceMismatch
    else
      let agent := ops.init h.seed
      let ack : HandshakeAck := ⟨currentProtocolVersion, ops.agentId, ops.buildId, ops.envelope⟩
      .ok (.handshakeAck ack, .active agent 0)
  | .awaitingHandshake, .stepPercept _ =>
    .error .handshakeRequired
  | .awaitingHandshake, .close c =>
    .ok (.close ⟨0, c.reason⟩, .closed 0 c.reason)
  | .active _ _, .handshake _ =>
    .error .unexpectedHandshake
  | .active agent nextStep, .stepPercept p =>
    if p.stepIndex.toNat != nextStep then
      .error .stepIndexMismatch
    else
      let (action, nextAgent) := ops.step agent p.percept
      if p.percept.available.allowed[action] = true then
        .ok (.stepAction ⟨p.stepIndex, action⟩, .active nextAgent (nextStep + 1))
      else
        .error .illegalAction
  | .active _ nextStep, .close c =>
    .ok (.close ⟨nextStep.toUInt64, c.reason⟩, .closed nextStep c.reason)
  | .closed _ _, _ =>
    .error .sessionClosed

@[noinline] def handlePayload {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (phase : SessionPhase AgentState)
    (payload : List UInt8) :
    Except WireError (List UInt8 × SessionPhase AgentState) := do
  let msg ← decodePayloadExact (hostMessageFormat w) payload
  let (reply, nextPhase) ← step ops phase msg
  .ok ((agentMessageFormat w).encode reply, nextPhase)

@[noinline] def handleFrame {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (phase : SessionPhase AgentState)
    (frame : List UInt8) :
    Except WireError (List UInt8 × SessionPhase AgentState) := do
  let msg ← decodeFramedHostMessage w frame
  let (reply, nextPhase) ← step ops phase msg
  .ok (encodeFramedAgentMessage w reply, nextPhase)

inductive OpenOutcome (AgentState : WireInterface → Type) where
  | closed (replyPayload : List UInt8)
  | opened (w : WireInterface) (ackPayload : List UInt8) (phase : SessionPhase (AgentState w))

@[noinline] def openPayload {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (payload : List UInt8) :
    Except WireError (OpenOutcome AgentState) :=
  if maxWirePayloadBytes < payload.length then
    .error .frameTooLarge
  else
    match payload with
    | [] => .error .malformedFrame
    | tag :: _ =>
      if tag == tagStepPercept then
        .error .handshakeRequired
      else
        match decodePayloadExact openingMessageFormat payload with
        | .error e => .error e
        | .ok (.close c) =>
          .ok (.closed (sessionClosePayload 0 c.reason))
        | .ok (.handshake h) =>
          if h.version != currentProtocolVersion then
            .error .unsupportedVersion
          else if !factory.admitInterface h.wireInterface then
            .error .interfaceMismatch
          else
            let w := h.wireInterface
            let ops := factory.opsFor w
            match step ops .awaitingHandshake (.handshake h) with
            | .error e => .error e
            | .ok (reply, nextPhase) =>
              .ok (.opened w ((agentMessageFormat w).encode reply) nextPhase)

end Session

end Acorn.Wire
