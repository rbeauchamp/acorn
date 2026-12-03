module

public import AcornContracts.Poly

@[expose] public section

namespace Acorn.Wire

def wireMagic : List UInt8 := [65, 67, 87, 80]

def wireMagicBytes : Nat := 4

def wireLengthBytes : Nat := 4

def wireFrameHeaderBytes : Nat := 8

def maxWirePayloadBytes : Nat := 1048576

def maxWireFrameBytes : Nat := wireFrameHeaderBytes + maxWirePayloadBytes

def maxAgentIdBytes : Nat := 128

def maxWireActions : Nat := 4096

def maxWireTokens : Nat := 32768

def maxWireScalars : Nat := 32768

def maxWireSignals : Nat := 4096

def tagHandshake : UInt8 := 1

def tagHandshakeAck : UInt8 := 2

def tagStepPercept : UInt8 := 3

def tagStepAction : UInt8 := 4

def tagSessionClose : UInt8 := 5

structure ProtocolVersion where
  major : UInt16
  minor : UInt16
  deriving DecidableEq, Repr

def currentProtocolVersion : ProtocolVersion := ⟨1, 0⟩

structure BoundedBytes (cap : Nat) where
  bytes : List UInt8
  bounded : bytes.length ≤ cap

instance instDecidableEqBoundedBytes {cap : Nat} : DecidableEq (BoundedBytes cap) :=
  fun left right =>
    match decEq left.bytes right.bytes with
    | isTrue h => isTrue (by cases left; cases right; cases h; rfl)
    | isFalse h => isFalse (fun same => h (congrArg BoundedBytes.bytes same))

def BoundedBytes.admit (cap : Nat) (bytes : List UInt8) : Option (BoundedBytes cap) :=
  if h : bytes.length ≤ cap then some ⟨bytes, h⟩ else none

theorem BoundedBytes.admit_self {cap : Nat} (value : BoundedBytes cap) :
    BoundedBytes.admit cap value.bytes = some value := by
  simp [BoundedBytes.admit, value.bounded]

theorem BoundedBytes.admit_exact {cap : Nat} (raw : List UInt8) (value : BoundedBytes cap)
    (h : BoundedBytes.admit cap raw = some value) : value.bytes = raw := by
  unfold BoundedBytes.admit at h
  split at h
  · cases h
    rfl
  · contradiction

structure WireInterface where
  iface : Poly.PolyInterface
  actionsBounded : iface.maxActions.word.toNat ≤ maxWireActions
  tokensBounded : iface.maxTokens ≤ maxWireTokens
  scalarsBounded : iface.maxScalars ≤ maxWireScalars
  signalsBounded : iface.signalCount ≤ maxWireSignals

instance instDecidableEqWireInterface : DecidableEq WireInterface :=
  fun left right =>
    match decEq left.iface right.iface with
    | isTrue h => isTrue (by cases left; cases right; cases h; rfl)
    | isFalse h => isFalse (fun same => h (congrArg WireInterface.iface same))

def WireInterface.admit (iface : Poly.PolyInterface) : Option WireInterface :=
  if ha : iface.maxActions.word.toNat ≤ maxWireActions then
    if ht : iface.maxTokens ≤ maxWireTokens then
      if hs : iface.maxScalars ≤ maxWireScalars then
        if hg : iface.signalCount ≤ maxWireSignals then
          some ⟨iface, ha, ht, hs, hg⟩
        else none
      else none
    else none
  else none

theorem WireInterface.admit_self (w : WireInterface) :
    WireInterface.admit w.iface = some w := by
  simp [WireInterface.admit, w.actionsBounded, w.tokensBounded, w.scalarsBounded, w.signalsBounded]

theorem WireInterface.admit_exact (iface : Poly.PolyInterface) (w : WireInterface)
    (h : WireInterface.admit iface = some w) : w.iface = iface := by
  unfold WireInterface.admit at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          rfl
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem WireInterface.tokens_lt_u64 (w : WireInterface) : w.iface.maxTokens < 2 ^ 64 := by
  have h := w.tokensBounded
  unfold maxWireTokens at h
  omega

theorem WireInterface.actions_le_u32 (w : WireInterface) :
    w.iface.maxActions.word.toNat ≤ 256 ^ 4 := by
  have h := w.actionsBounded
  unfold maxWireActions at h
  omega

structure ResourceEnvelope where
  maxStateBytes : UInt64
  maxStepWorkUnits : UInt64
  deriving DecidableEq, Repr

structure Handshake where
  version : ProtocolVersion
  wireInterface : WireInterface
  seed : UInt64
  deriving DecidableEq

structure HandshakeAck where
  version : ProtocolVersion
  agentId : BoundedBytes maxAgentIdBytes
  buildId : BoundedBytes maxAgentIdBytes
  envelope : ResourceEnvelope
  deriving DecidableEq

structure StepPercept (iface : Poly.PolyInterface) where
  stepIndex : UInt64
  percept : Poly.PolyPercept iface
  deriving DecidableEq

structure StepAction (iface : Poly.PolyInterface) where
  stepIndex : UInt64
  action : Poly.PolyAction iface
  deriving DecidableEq

inductive CloseReason where
  | normal
  | hostRequested
  | protocolError
  deriving DecidableEq, Repr

def CloseReason.code : CloseReason → Nat
  | .normal => 0
  | .hostRequested => 1
  | .protocolError => 2

structure SessionClose where
  completedSteps : UInt64
  reason : CloseReason
  deriving DecidableEq, Repr

inductive HostMessage (iface : Poly.PolyInterface) where
  | handshake (msg : Handshake)
  | stepPercept (msg : StepPercept iface)
  | close (msg : SessionClose)
  deriving DecidableEq

inductive AgentMessage (iface : Poly.PolyInterface) where
  | handshakeAck (msg : HandshakeAck)
  | stepAction (msg : StepAction iface)
  | close (msg : SessionClose)
  deriving DecidableEq

inductive OpeningMessage where
  | handshake (msg : Handshake)
  | close (msg : SessionClose)
  deriving DecidableEq

inductive WireError where
  | malformedFrame
  | frameTooLarge
  | trailingBytes
  | unsupportedVersion
  | unexpectedHandshake
  | handshakeRequired
  | sessionClosed
  | stepIndexMismatch
  | illegalAction
  | interfaceMismatch
  deriving DecidableEq, Repr

def WireError.label : WireError → String
  | .malformedFrame => "malformed-frame"
  | .frameTooLarge => "frame-too-large"
  | .trailingBytes => "trailing-bytes"
  | .unsupportedVersion => "unsupported-version"
  | .unexpectedHandshake => "unexpected-handshake"
  | .handshakeRequired => "handshake-required"
  | .sessionClosed => "session-closed"
  | .stepIndexMismatch => "step-index-mismatch"
  | .illegalAction => "illegal-action"
  | .interfaceMismatch => "interface-mismatch"

def protocolVersionBytes : Nat := 4

def wireInterfaceBytes : Nat := 16

def handshakeBytes : Nat := 28

def resourceEnvelopeBytes : Nat := 16

def handshakeAckMaxBytes : Nat :=
  protocolVersionBytes + (4 + maxAgentIdBytes) + (4 + maxAgentIdBytes) + resourceEnvelopeBytes

def stepPerceptMaxBytes (iface : Poly.PolyInterface) : Nat :=
  8 + Poly.polyPerceptMaxBytes iface

def stepActionBytes : Nat := 12

def sessionCloseBytes : Nat := 9

def hostMessageMaxPayloadBytes (w : WireInterface) : Nat :=
  1 + max (max handshakeBytes (stepPerceptMaxBytes w.iface)) sessionCloseBytes

def agentMessageMaxPayloadBytes : Nat :=
  1 + max (max handshakeAckMaxBytes stepActionBytes) sessionCloseBytes

def openingMessageMaxPayloadBytes : Nat :=
  1 + max handshakeBytes sessionCloseBytes

theorem stepPerceptMaxBytes_le (w : WireInterface) :
    1 + stepPerceptMaxBytes w.iface ≤ maxWirePayloadBytes := by
  have ha := w.actionsBounded
  have ht := w.tokensBounded
  have hs := w.scalarsBounded
  have hg := w.signalsBounded
  unfold maxWireActions at ha
  unfold maxWireTokens at ht
  unfold maxWireScalars at hs
  unfold maxWireSignals at hg
  simp only [stepPerceptMaxBytes, Poly.polyPerceptMaxBytes, Poly.structuredObsMaxBytes,
    maxWirePayloadBytes]
  omega

theorem hostMessageMaxPayloadBytes_le (w : WireInterface) :
    hostMessageMaxPayloadBytes w ≤ maxWirePayloadBytes := by
  have hp := stepPerceptMaxBytes_le w
  unfold maxWirePayloadBytes at hp
  simp only [hostMessageMaxPayloadBytes, handshakeBytes, sessionCloseBytes, maxWirePayloadBytes]
  omega

theorem agentMessageMaxPayloadBytes_le :
    agentMessageMaxPayloadBytes ≤ maxWirePayloadBytes := by
  decide

theorem openingMessageMaxPayloadBytes_le :
    openingMessageMaxPayloadBytes ≤ maxWirePayloadBytes := by
  decide

end Acorn.Wire
