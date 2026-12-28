module

public import AcornContracts.Wire.Session
public import Acorn.Host.Forever
public import Acorn.Handcrafted.Agent

@[expose] public section

namespace Acorn.Host.Wire.Transport

open Acorn Acorn.Wire

def wirePatchShape : Features.PatchShape where
  inputs := 1
  positive := by decide
  bounded := by decide

def wireSignals (count : Nat) : List Discount :=
  List.replicate count .g99

def wireFeaturesInterface (w : WireInterface) : Features.Interface where
  symbols := wirePatchShape
  signals := wireSignals w.iface.signalCount
  actions := w.iface.maxActions
  words := w.iface.maxTokens + w.iface.maxScalars
  feedback := 0
  timing := .synchronized

def wireTokenChannel (raw : UInt64) : UInt64 :=
  raw ||| 0x8000000000000000

def wireScalarChannel (idx : Nat) : UInt64 :=
  0x4000000000000000 + idx.toUInt64

theorem wireTokenChannel_ge (raw : UInt64) : 2 ^ 63 ≤ (wireTokenChannel raw).toNat :=
  Nat.le_of_not_lt fun hLt => by
    have hFalse : (wireTokenChannel raw).toNat.testBit 63 = false :=
      Nat.testBit_lt_two_pow hLt
    have hTrue : (wireTokenChannel raw).toNat.testBit 63 = true := by
      simp only [wireTokenChannel, UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]
      right
      decide
    rw [hTrue] at hFalse
    contradiction

theorem wireTokenChannel_clear (w : WireInterface) (raw : UInt64) :
    (wireFeaturesInterface w).reserved (wireTokenChannel raw) = false := by
  have hGe := wireTokenChannel_ge raw
  have hSig := w.signalsBounded
  unfold maxWireSignals at hSig
  unfold Features.Interface.reserved Features.Interface.layout wireFeaturesInterface wireSignals
  simp only [UInt64.sub_zero, List.length_cons, List.length_replicate]
  exact decide_eq_false (by omega)

theorem wireScalarChannel_clear (w : WireInterface) (idx : Nat)
    (hIdx : idx < w.iface.maxScalars) :
    (wireFeaturesInterface w).reserved (wireScalarChannel idx) = false := by
  have hScal := w.scalarsBounded
  have hSig := w.signalsBounded
  unfold maxWireScalars at hScal
  unfold maxWireSignals at hSig
  have hNat : (wireScalarChannel idx).toNat = 0x4000000000000000 + idx := by
    unfold wireScalarChannel
    rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    simp only [UInt64.toNat_ofNat]
    omega
  unfold Features.Interface.reserved Features.Interface.layout wireFeaturesInterface wireSignals
  simp only [UInt64.sub_zero, List.length_cons, List.length_replicate, hNat]
  exact decide_eq_false (by omega)

def wireCumulantsOfList : (xs : List Binary32) → Features.Cumulants (wireSignals xs.length)
  | [] => .nil
  | value :: rest => .cons none value (wireCumulantsOfList rest)

def wireCumulants (w : WireInterface) (signals : Vector Binary32 w.iface.signalCount) :
    Features.Cumulants (wireSignals w.iface.signalCount) :=
  Eq.ndrec (motive := fun n => Features.Cumulants (wireSignals n))
    (wireCumulantsOfList signals.toList) signals.length_toList

def wireScalarWords (w : WireInterface)
    (obs : Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    List Features.SensorWord :=
  (List.finRange w.iface.maxScalars).filterMap fun idx =>
    if obs.scalarMask[idx] = true then
      some ⟨wireScalarChannel idx.val, obs.scalars[idx].value.bits.toUInt64⟩
    else none

theorem wireScalarWords_length (w : WireInterface)
    (obs : Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    (wireScalarWords w obs).length ≤ w.iface.maxScalars := by
  unfold wireScalarWords
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

theorem wireScalarWords_clear (w : WireInterface)
    (obs : Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    ∀ word ∈ wireScalarWords w obs, (wireFeaturesInterface w).reserved word.channel = false := by
  intro word hMem
  unfold wireScalarWords at hMem
  obtain ⟨idx, _, hFound⟩ := List.mem_filterMap.mp hMem
  split at hFound
  · cases hFound
    exact wireScalarChannel_clear w idx.val idx.isLt
  · contradiction

def wireTokenWords (tokens : List Features.SensorWord) : List Features.SensorWord :=
  tokens.map fun tok => ⟨wireTokenChannel tok.channel, tok.value⟩

def wireFrame (w : WireInterface) (percept : Poly.PolyPercept w.iface) :
    Features.Frame (wireFeaturesInterface w) where
  words := wireTokenWords percept.obs.tokens ++ wireScalarWords w percept.obs
  bounded := by
    have hTok := percept.obs.tokensBounded
    have hScal := wireScalarWords_length w percept.obs
    simp only [wireTokenWords, wireFeaturesInterface, List.length_append, List.length_map]
    omega
  clear := by
    intro word hMem
    rcases List.mem_append.mp hMem with hTok | hScal
    · obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hTok
      exact wireTokenChannel_clear w orig.channel
    · exact wireScalarWords_clear w percept.obs word hScal
  symbols := #v[percept.obs.tokens.length.toUInt64]
  signals := wireCumulants w percept.signals
  potentials := Vector.replicate Acorn.FeatureConstants.skillCount false
  achieved := false

def wirePercept (w : WireInterface) (percept : Poly.PolyPercept w.iface) :
    Features.Percept (wireFeaturesInterface w) :=
  ⟨wireFrame w percept, percept.reward⟩

def baselineProfile : Handcrafted.FeatureProfile :=
  ⟨.final, .perStep, .declared, .learned⟩

def baselineDimension : Dimension where
  capacity := Acorn.FeatureConstants.defaultWeightSpace
  positive := by decide
  powerOfTwo := ⟨14, rfl⟩
  wordBound := by decide

def baselineConfig (seed : UInt64) : Features.Config where
  seed := seed
  tilings := Acorn.FeatureConstants.defaultTilings.toUInt64
  tilingsPositive := by decide
  units := ⟨Acorn.FeatureConstants.defaultImprintUnits, by decide, by decide⟩
  tester := Handcrafted.declaredTester

structure BaselineAgentState (w : WireInterface) where
  seed : UInt64
  agent : Handcrafted.Agent (wireFeaturesInterface w) baselineProfile (baselineConfig seed)
    .discounted baselineDimension .none

@[noinline] def baselineInit (w : WireInterface) (seed : UInt64) : BaselineAgentState w :=
  ⟨seed, Handcrafted.Agent.initial (wireFeaturesInterface w) baselineProfile (baselineConfig seed)
    .discounted baselineDimension .none⟩

def selectLegalAction {maxActions : Word.Count} (mask : Poly.ActionMask maxActions)
    (chosen : Fin maxActions.word.toNat) : Fin maxActions.word.toNat :=
  if mask.allowed[chosen] = true then chosen else mask.firstLegal

theorem selectLegalAction_allowed {maxActions : Word.Count} (mask : Poly.ActionMask maxActions)
    (chosen : Fin maxActions.word.toNat) :
    mask.allowed[selectLegalAction mask chosen] = true := by
  by_cases hAllowed : mask.allowed[chosen] = true
  · have hEq : selectLegalAction mask chosen = chosen := by
      simp [selectLegalAction, hAllowed]
    simp only [hEq]
    exact hAllowed
  · have hEq : selectLegalAction mask chosen = mask.firstLegal := by
      simp [selectLegalAction, hAllowed]
    simp only [hEq]
    exact Poly.ActionMask.firstLegal_allowed mask

@[noinline] def baselineStep (w : WireInterface) (state : BaselineAgentState w)
    (percept : Poly.PolyPercept w.iface) :
    Poly.PolyAction w.iface × BaselineAgentState w :=
  let (nextAgent, decision) := state.agent.act (wirePercept w percept)
  let legalAction := selectLegalAction percept.available decision.action
  (legalAction, ⟨state.seed, nextAgent⟩)

theorem baselineStep_legal (w : WireInterface) (state : BaselineAgentState w)
    (percept : Poly.PolyPercept w.iface) :
    Poly.PolyAction.Legal percept.available (baselineStep w state percept).1 :=
  selectLegalAction_allowed percept.available _

def baselineAgentId : BoundedBytes maxAgentIdBytes :=
  ⟨[97, 99, 111, 114, 110, 45, 98, 97, 115, 101, 108, 105, 110, 101], by decide⟩

def baselineBuildId : BoundedBytes maxAgentIdBytes :=
  ⟨[119, 105, 114, 101, 45, 118, 49, 46, 48], by decide⟩

def baselineEnvelope (_ : WireInterface) : ResourceEnvelope :=
  ⟨16777216, 1000000⟩

def baselineFactory : PolyWireFactory BaselineAgentState where
  agentId := baselineAgentId
  buildId := baselineBuildId
  envelope := baselineEnvelope
  admitInterface _ := true
  init := baselineInit
  step := baselineStep

end Acorn.Host.Wire.Transport

end

public section

namespace Acorn.Host.Wire.Transport

open Acorn Acorn.Wire

private inductive ReadFrameResult where
  | eof
  | ok (payload : List UInt8)
  | err (code : WireError)

private def readExact (loop : Host.Forever) (input : IO.FS.Stream) (count : Nat) :
    IO (Option (List UInt8)) := do
  if count == 0 then
    return some []
  let mut acc : ByteArray := ByteArray.emptyWithCapacity count
  let mut reachedEof := false
  for _ in loop do
    let remaining := count - acc.size
    if remaining == 0 then
      break
    let chunk ← input.read remaining.toUSize
    if chunk.isEmpty then
      reachedEof := true
      break
    acc := acc ++ chunk
  if reachedEof || acc.size != count then
    return none
  return some acc.toList

private def readFrame (loop : Host.Forever) (input : IO.FS.Stream) : IO ReadFrameResult := do
  let first ← input.read 1
  if first.isEmpty then
    return .eof
  let restCount := wireFrameHeaderBytes - first.size
  match ← readExact loop input restCount with
  | none => return .err .malformedFrame
  | some restHeader =>
    let headerBytes := first.toList ++ restHeader
    match decodeFrameHeader headerBytes with
    | .error code => return .err code
    | .ok (payloadLen, _) =>
      match ← readExact loop input payloadLen with
      | none => return .err .malformedFrame
      | some payload => return .ok payload

private def writeFrame (output : IO.FS.Stream) (payload : List UInt8) : IO Unit := do
  let framed := encodeFrameBytes payload
  output.write (ByteArray.mk framed.toArray)
  output.flush

private def reportError (errStream : IO.FS.Stream) (message : String) : IO Unit := do
  try
    errStream.write (message ++ "\n").toUTF8
    errStream.flush
  catch _ =>
    pure ()

private def sendProtocolErrorClose (output : IO.FS.Stream) (steps : UInt64) : IO Unit := do
  try
    writeFrame output (sessionClosePayload steps .protocolError)
  catch _ =>
    pure ()

@[noinline] def runWithStreams {AgentState : WireInterface → Type}
    (loop : Host.Forever) (factory : PolyWireFactory AgentState)
    (input output errStream : IO.FS.Stream) : IO UInt32 := do
  match ← readFrame loop input with
  | .eof =>
    reportError errStream "wire-agent: unexpected EOF before handshake"
    return 1
  | .err code =>
    sendProtocolErrorClose output 0
    reportError errStream s!"wire-agent: opening frame rejected ({code.label})"
    return 1
  | .ok openPayload =>
    match Session.openPayload factory openPayload with
    | .error code =>
      sendProtocolErrorClose output 0
      reportError errStream s!"wire-agent: handshake rejected ({code.label})"
      return 1
    | .ok (.closed replyPayload) =>
      writeFrame output replyPayload
      return 0
    | .ok (.opened w ackPayload initialPhase) =>
      writeFrame output ackPayload
      let ops := factory.opsFor w
      let mut phase := initialPhase
      let mut exitCode : UInt32 := 0
      for _ in loop do
        match phase with
        | .closed _ _ => break
        | _ =>
          match ← readFrame loop input with
          | .eof =>
            reportError errStream "wire-agent: unexpected EOF before close"
            exitCode := 1
            break
          | .err code =>
            sendProtocolErrorClose output phase.completedSteps
            reportError errStream s!"wire-agent: frame rejected ({code.label})"
            exitCode := 1
            break
          | .ok payload =>
            let completed := phase.completedSteps
            let curPhase := phase
            phase := .closed completed.toNat .protocolError
            match Session.handlePayload ops curPhase payload with
            | .error code =>
              sendProtocolErrorClose output completed
              reportError errStream s!"wire-agent: protocol error ({code.label})"
              exitCode := 1
              break
            | .ok (replyPayload, nextPhase) =>
              writeFrame output replyPayload
              phase := nextPhase
              match nextPhase with
              | .closed _ _ => break
              | _ => pure ()
      return exitCode

@[noinline] def runFactory {AgentState : WireInterface → Type}
    (loop : Host.Forever) (factory : PolyWireFactory AgentState) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let errStream ← IO.getStderr
  runWithStreams loop factory input output errStream

@[noinline] def run (loop : Host.Forever) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let errStream ← IO.getStderr
  runWithStreams loop baselineFactory input output errStream

@[noinline] def main (loop : Host.Forever) (arguments : List String) : IO UInt32 := do
  if arguments.isEmpty then
    run loop
  else
    let errStream ← IO.getStderr
    reportError errStream "usage: wire-agent [--agent v2]"
    return 2

end Acorn.Host.Wire.Transport
