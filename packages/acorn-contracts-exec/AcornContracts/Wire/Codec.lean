module

public import AcornContracts.Wire.Protocol

@[expose] public section

namespace Acorn.Wire

open Acorn.Checkpoint

def protocolVersionFormat : Format ProtocolVersion :=
  (u16Codec.format.pair u16Codec.format).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun version => (version.major, version.minor))

def boundedBytesFormat (cap : Nat) : Format (BoundedBytes cap) where
  encode value := u32Codec.encode value.bytes.length.toUInt32 ++ value.bytes
  decode bytes := do
    let (lenWord, rest) ← u32Codec.decode bytes
    if lenWord.toNat ≤ cap then
      let (read, tail) ← Format.decodeInto Format.byte lenWord.toNat rest []
      if hLen : read.length ≤ cap then
        some (⟨read, hLen⟩, tail)
      else none
    else none

def wireInterfaceFormat : Format WireInterface :=
  (u32Codec.format.pair
    (u32Codec.format.pair
      (u32Codec.format.pair u32Codec.format))).filterMap
    (fun raw =>
      let maxActionsWord := raw.1
      let maxTokensWord := raw.2.1
      let maxScalarsWord := raw.2.2.1
      let signalCountWord := raw.2.2.2
      if hPos : 0 < maxActionsWord.toNat then
        let count : Word.Count := ⟨maxActionsWord.toUInt64, by
          simpa [UInt32.toNat_toUInt64] using hPos⟩
        WireInterface.admit ⟨count, maxTokensWord.toNat, maxScalarsWord.toNat,
          signalCountWord.toNat⟩
      else none)
    (fun w =>
      (w.iface.maxActions.word.toUInt32,
        (w.iface.maxTokens.toUInt32,
          (w.iface.maxScalars.toUInt32, w.iface.signalCount.toUInt32))))

def resourceEnvelopeFormat : Format ResourceEnvelope :=
  (u64Codec.format.pair u64Codec.format).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun env => (env.maxStateBytes, env.maxStepWorkUnits))

def handshakeFormat : Format Handshake :=
  (protocolVersionFormat.pair (wireInterfaceFormat.pair u64Codec.format)).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2⟩)
    (fun msg => (msg.version, (msg.wireInterface, msg.seed)))

def handshakeAckFormat : Format HandshakeAck :=
  (protocolVersionFormat.pair
    ((boundedBytesFormat maxAgentIdBytes).pair
      ((boundedBytesFormat maxAgentIdBytes).pair resourceEnvelopeFormat))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun msg => (msg.version, (msg.agentId, (msg.buildId, msg.envelope))))

def stepPerceptFormat (w : WireInterface) : Format (StepPercept w.iface) :=
  (u64Codec.format.pair (Poly.polyPerceptFormat w.iface)).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun msg => (msg.stepIndex, msg.percept))

def stepActionFormat (w : WireInterface) : Format (StepAction w.iface) :=
  (u64Codec.format.pair (Format.fin 4 w.iface.maxActions.word.toNat)).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun msg => (msg.stepIndex, msg.action))

def closeReasonValues : List CloseReason := [.normal, .hostRequested, .protocolError]

def closeReasonFormat : Format CloseReason :=
  Format.enum closeReasonValues CloseReason.code

def sessionCloseFormat : Format SessionClose :=
  (u64Codec.format.pair closeReasonFormat).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun msg => (msg.completedSteps, msg.reason))

def hostMessageFormat (w : WireInterface) : Format (HostMessage w.iface) where
  encode
    | .handshake msg => tagHandshake :: handshakeFormat.encode msg
    | .stepPercept msg => tagStepPercept :: (stepPerceptFormat w).encode msg
    | .close msg => tagSessionClose :: sessionCloseFormat.encode msg
  decode
    | [] => none
    | tag :: rest =>
      if tag = tagHandshake then
        (handshakeFormat.decode rest).map fun (msg, tail) => (.handshake msg, tail)
      else if tag = tagStepPercept then
        ((stepPerceptFormat w).decode rest).map fun (msg, tail) => (.stepPercept msg, tail)
      else if tag = tagSessionClose then
        (sessionCloseFormat.decode rest).map fun (msg, tail) => (.close msg, tail)
      else none

def agentMessageFormat (w : WireInterface) : Format (AgentMessage w.iface) where
  encode
    | .handshakeAck msg => tagHandshakeAck :: handshakeAckFormat.encode msg
    | .stepAction msg => tagStepAction :: (stepActionFormat w).encode msg
    | .close msg => tagSessionClose :: sessionCloseFormat.encode msg
  decode
    | [] => none
    | tag :: rest =>
      if tag = tagHandshakeAck then
        (handshakeAckFormat.decode rest).map fun (msg, tail) => (.handshakeAck msg, tail)
      else if tag = tagStepAction then
        ((stepActionFormat w).decode rest).map fun (msg, tail) => (.stepAction msg, tail)
      else if tag = tagSessionClose then
        (sessionCloseFormat.decode rest).map fun (msg, tail) => (.close msg, tail)
      else none

def openingMessageFormat : Format OpeningMessage where
  encode
    | .handshake msg => tagHandshake :: handshakeFormat.encode msg
    | .close msg => tagSessionClose :: sessionCloseFormat.encode msg
  decode
    | [] => none
    | tag :: rest =>
      if tag = tagHandshake then
        (handshakeFormat.decode rest).map fun (msg, tail) => (.handshake msg, tail)
      else if tag = tagSessionClose then
        (sessionCloseFormat.decode rest).map fun (msg, tail) => (.close msg, tail)
      else none

def encodeFrameBytes (payload : List UInt8) : List UInt8 :=
  wireMagic ++ u32Codec.encode payload.length.toUInt32 ++ payload

def decodeFrameHeader (bytes : List UInt8) : Except WireError (Nat × List UInt8) :=
  if bytes.length < wireFrameHeaderBytes then
    .error .malformedFrame
  else if bytes.take wireMagicBytes != wireMagic then
    .error .malformedFrame
  else
    match u32Codec.decode (bytes.drop wireMagicBytes) with
    | none => .error .malformedFrame
    | some (lenWord, rest) =>
      if maxWirePayloadBytes < lenWord.toNat then
        .error .frameTooLarge
      else
        .ok (lenWord.toNat, rest)

def decodeFrameBytes (bytes : List UInt8) : Except WireError (List UInt8 × List UInt8) := do
  let (payloadLen, rest) ← decodeFrameHeader bytes
  if rest.length < payloadLen then
    .error .malformedFrame
  else
    .ok (rest.take payloadLen, rest.drop payloadLen)

def framedFormat {α : Type} (inner : Format α) : Format α where
  encode value := encodeFrameBytes (inner.encode value)
  decode bytes :=
    match decodeFrameBytes bytes with
    | .error _ => none
    | .ok (payload, rest) =>
      match inner.decode payload with
      | some (value, []) => some (value, rest)
      | _ => none

def framedHostMessageFormat (w : WireInterface) : Format (HostMessage w.iface) :=
  framedFormat (hostMessageFormat w)

def framedAgentMessageFormat (w : WireInterface) : Format (AgentMessage w.iface) :=
  framedFormat (agentMessageFormat w)

def framedOpeningMessageFormat : Format OpeningMessage :=
  framedFormat openingMessageFormat

def decodePayloadExact {α : Type} (inner : Format α) (payload : List UInt8) :
    Except WireError α :=
  if maxWirePayloadBytes < payload.length then
    .error .frameTooLarge
  else
    match inner.decode payload with
    | none => .error .malformedFrame
    | some (value, []) => .ok value
    | some (_, _ :: _) => .error .trailingBytes

def decodeFramedExact {α : Type} (inner : Format α) (frame : List UInt8) :
    Except WireError α := do
  let (payload, rest) ← decodeFrameBytes frame
  if !rest.isEmpty then
    .error .trailingBytes
  else
    decodePayloadExact inner payload

def encodeFramedHostMessage (w : WireInterface) (msg : HostMessage w.iface) : List UInt8 :=
  (framedHostMessageFormat w).encode msg

def decodeFramedHostMessage (w : WireInterface) (frame : List UInt8) :
    Except WireError (HostMessage w.iface) :=
  decodeFramedExact (hostMessageFormat w) frame

def encodeFramedAgentMessage (w : WireInterface) (msg : AgentMessage w.iface) : List UInt8 :=
  (framedAgentMessageFormat w).encode msg

def decodeFramedAgentMessage (w : WireInterface) (frame : List UInt8) :
    Except WireError (AgentMessage w.iface) :=
  decodeFramedExact (agentMessageFormat w) frame

def sessionClosePayload (completedSteps : UInt64) (reason : CloseReason) : List UInt8 :=
  tagSessionClose :: sessionCloseFormat.encode ⟨completedSteps, reason⟩

end Acorn.Wire
