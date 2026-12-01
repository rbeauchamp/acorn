module

public import Acorn.Wire.Session

@[expose] public section

namespace Acorn.Wire.Conformance

def tier0Interface : WireInterface where
  iface :=
    { maxActions := ⟨2, by decide⟩
      maxTokens := 2
      maxScalars := 1
      signalCount := 1 }
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

def stubAgentId : BoundedBytes maxAgentIdBytes :=
  ⟨[115, 116, 117, 98], by decide⟩

def stubBuildId : BoundedBytes maxAgentIdBytes :=
  ⟨[118, 49], by decide⟩

def stubEnvelope : ResourceEnvelope := ⟨4096, 1024⟩

def firstLegalStubOps (w : WireInterface) : WireAgentOps w Unit where
  agentId := stubAgentId
  buildId := stubBuildId
  envelope := stubEnvelope
  init _ := ()
  step _ percept := (percept.available.firstLegal, ())

def constantActionStubOps (w : WireInterface) (fixed : Poly.PolyAction w.iface) :
    WireAgentOps w Unit where
  agentId := stubAgentId
  buildId := stubBuildId
  envelope := stubEnvelope
  init _ := ()
  step _ _ := (fixed, ())

def expectError {α : Type} (res : Except WireError α) (expected : WireError) : Bool :=
  match res with
  | .error e => e == expected
  | .ok _ => false

def expectOk {α : Type} [DecidableEq α] (res : Except WireError α) (expected : α) : Bool :=
  match res with
  | .ok v => decide (v = expected)
  | .error _ => false

def checkCanonicalRoundtrip (w : WireInterface) (h : Handshake) (ack : HandshakeAck)
    (p : StepPercept w.iface) (a : StepAction w.iface) (c : SessionClose) : Bool :=
  let hostMsgs : List (HostMessage w.iface) := [.handshake h, .stepPercept p, .close c]
  let agentMsgs : List (AgentMessage w.iface) := [.handshakeAck ack, .stepAction a, .close c]
  let hostOk := hostMsgs.all fun msg =>
    let frame := encodeFramedHostMessage w msg
    frame.length ≤ maxWireFrameBytes &&
      expectOk (decodeFramedHostMessage w frame) msg
  let agentOk := agentMsgs.all fun msg =>
    let frame := encodeFramedAgentMessage w msg
    frame.length ≤ maxWireFrameBytes &&
      expectOk (decodeFramedAgentMessage w frame) msg
  hostOk && agentOk

def checkVersionMismatchRejected (w : WireInterface) (badVersion : ProtocolVersion)
    (seed : UInt64) : Bool :=
  let ops := firstLegalStubOps w
  let h : Handshake := ⟨badVersion, w, seed⟩
  expectError (Session.step ops .awaitingHandshake (.handshake h)) .unsupportedVersion

def oversizedHeaderFrame : List UInt8 :=
  wireMagic ++ Checkpoint.u32Codec.encode (maxWirePayloadBytes + 1).toUInt32

def badMagicFrame : List UInt8 :=
  [0, 0, 0, 0] ++ Checkpoint.u32Codec.encode 1 ++ [tagSessionClose]

def checkMalformedFramesRejected (w : WireInterface) (validPayload : List UInt8) : Bool :=
  let validFrame := encodeFrameBytes validPayload
  let badMagicOk := expectError (decodeFramedHostMessage w badMagicFrame) .malformedFrame
  let shortHeaderOk := expectError (decodeFramedHostMessage w [65, 67]) .malformedFrame
  let truncatedPayloadOk :=
    let truncated := validFrame.take (validFrame.length - 1)
    expectError (decodeFramedHostMessage w truncated) .malformedFrame
  let oversizedOk := expectError (decodeFramedHostMessage w oversizedHeaderFrame) .frameTooLarge
  let outerTrailingOk :=
    expectError (decodeFramedHostMessage w (validFrame ++ [0])) .trailingBytes
  let innerTrailingOk :=
    expectError (decodeFramedHostMessage w (encodeFrameBytes (validPayload ++ [0]))) .trailingBytes
  badMagicOk && shortHeaderOk && truncatedPayloadOk && oversizedOk &&
    outerTrailingOk && innerTrailingOk

def checkHandshakeBeforeStep (w : WireInterface) (p : StepPercept w.iface) : Bool :=
  let ops := firstLegalStubOps w
  match Session.step ops .awaitingHandshake (.stepPercept p) with
  | .error .handshakeRequired => true
  | _ => false

def checkStepIndexMonotonicity (w : WireInterface) (seed : UInt64)
    (p0 pWrong : StepPercept w.iface) : Bool :=
  let ops := firstLegalStubOps w
  let h : Handshake := ⟨currentProtocolVersion, w, seed⟩
  match Session.step ops .awaitingHandshake (.handshake h) with
  | .ok (.handshakeAck _, phase1) =>
    match Session.step ops phase1 (.stepPercept p0) with
    | .ok (.stepAction act0, phase2) =>
      let actOk := act0.stepIndex == p0.stepIndex
      let wrongRejected :=
        match Session.step ops phase2 (.stepPercept pWrong) with
        | .error .stepIndexMismatch => true
        | _ => false
      actOk && wrongRejected
    | _ => false
  | _ => false

def checkActionMaskEnforced (w : WireInterface) (seed : UInt64)
    (p : StepPercept w.iface) (illegal : Poly.PolyAction w.iface) : Bool :=
  let h : Handshake := ⟨currentProtocolVersion, w, seed⟩
  let badOps := constantActionStubOps w illegal
  let goodOps := firstLegalStubOps w
  let badRejected :=
    match Session.step badOps .awaitingHandshake (.handshake h) with
    | .ok (.handshakeAck _, phase1) =>
      match Session.step badOps phase1 (.stepPercept p) with
      | .error .illegalAction => true
      | _ => false
    | _ => false
  let goodAccepted :=
    match Session.step goodOps .awaitingHandshake (.handshake h) with
    | .ok (.handshakeAck _, phase1) =>
      match Session.step goodOps phase1 (.stepPercept p) with
      | .ok (.stepAction act, _) => p.percept.available.allowed[act.action]
      | _ => false
    | _ => false
  badRejected && goodAccepted

def checkClosedAfterClose (w : WireInterface) (seed : UInt64) (c : SessionClose)
    (afterMsg : HostMessage w.iface) : Bool :=
  let ops := firstLegalStubOps w
  let h : Handshake := ⟨currentProtocolVersion, w, seed⟩
  match Session.step ops .awaitingHandshake (.handshake h) with
  | .ok (.handshakeAck _, phase1) =>
    match Session.step ops phase1 (.close c) with
    | .ok (.close _, closedPhase) =>
      match Session.step ops closedPhase afterMsg with
      | .error .sessionClosed => true
      | _ => false
    | _ => false
  | _ => false

structure ConformanceReport where
  canonicalRoundtrip : Bool
  versionMismatchRejected : Bool
  malformedFramesRejected : Bool
  handshakeBeforeStep : Bool
  stepIndexMonotonicity : Bool
  actionMaskEnforced : Bool
  closedAfterClose : Bool
  deriving DecidableEq, Repr

def ConformanceReport.allPassed (report : ConformanceReport) : Bool :=
  report.canonicalRoundtrip &&
    report.versionMismatchRejected &&
    report.malformedFramesRejected &&
    report.handshakeBeforeStep &&
    report.stepIndexMonotonicity &&
    report.actionMaskEnforced &&
    report.closedAfterClose

def tier0Percept (stepIndex : UInt64) : StepPercept tier0Interface.iface where
  stepIndex := stepIndex
  percept :=
    { obs :=
        { tokens := [⟨1, 42⟩]
          tokensBounded := by decide
          scalars := #v[⟨Binary32.zero, by decide⟩]
          scalarMask := #v[true] }
      available := ⟨#v[false, true], ⟨⟨1, by decide⟩, by decide⟩⟩
      reward := Binary32.one
      signals := #v[Binary32.zero] }

def runTier0Suite : ConformanceReport :=
  let w := tier0Interface
  let h : Handshake := ⟨currentProtocolVersion, w, 7⟩
  let ack : HandshakeAck := ⟨currentProtocolVersion, stubAgentId, stubBuildId, stubEnvelope⟩
  let p0 := tier0Percept 0
  let pBad := tier0Percept 0
  let a0 : StepAction w.iface := ⟨0, ⟨1, by decide⟩⟩
  let closeMsg : SessionClose := ⟨0, .normal⟩
  let validClosePayload := (hostMessageFormat w).encode (.close closeMsg)
  { canonicalRoundtrip := checkCanonicalRoundtrip w h ack p0 a0 closeMsg
    versionMismatchRejected := checkVersionMismatchRejected w ⟨2, 0⟩ 7
    malformedFramesRejected := checkMalformedFramesRejected w validClosePayload
    handshakeBeforeStep := checkHandshakeBeforeStep w p0
    stepIndexMonotonicity := checkStepIndexMonotonicity w 7 p0 pBad
    actionMaskEnforced := checkActionMaskEnforced w 7 p0 ⟨0, by decide⟩
    closedAfterClose := checkClosedAfterClose w 7 closeMsg (.stepPercept p0) }

end Acorn.Wire.Conformance
