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

private theorem flatMap_byte_encode : ∀ bytes : List UInt8, bytes.flatMap Format.byte.encode = bytes
  | [] => rfl
  | head :: tail => by
    show head :: tail.flatMap Format.byte.encode = head :: tail
    rw [flatMap_byte_encode tail]

def protocolVersionFormat_boundedExact : protocolVersionFormat.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact
      (Format.ofCodecBounded u16Codec_boundedCanonical)
      (Format.ofCodecBounded u16Codec_boundedCanonical))
    (fun v => by cases v; rfl)
    (fun raw => by cases raw; rfl)

theorem protocolVersionFormat_bounds_maxBytes :
    protocolVersionFormat_boundedExact.bounds.maxBytes = protocolVersionBytes := rfl

def boundedBytesFormat_boundedExact (cap : Nat) (fits : cap < 2 ^ 32) :
    (boundedBytesFormat cap).BoundedExact where
  exact := by
    constructor
    · intro value suffix
      have hBound := value.bounded
      have hExactLen : value.bytes.length.toUInt32.toNat = value.bytes.length := by
        simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
        omega
      have hDecode := Format.decodeInto_lawful Format.byte_exact.lawful value.bytes suffix []
      simp only [flatMap_byte_encode, List.reverse_nil, List.nil_append] at hDecode
      simp only [boundedBytesFormat, List.append_assoc, u32Codec.roundtrip, bind, Option.bind,
        hExactLen, hBound, ↓reduceIte, ↓reduceDIte, hDecode]
    · intro bytes value rest decoded
      cases counted : u32Codec.decode bytes with
      | none => simp [boundedBytesFormat, counted] at decoded
      | some found =>
        obtain ⟨lenWord, tail⟩ := found
        simp only [boundedBytesFormat, counted, bind, Option.bind] at decoded
        split at decoded
        · cases readEq : Format.decodeInto Format.byte lenWord.toNat tail [] with
          | none => simp [readEq] at decoded
          | some pair =>
            obtain ⟨read, rem⟩ := pair
            simp only [readEq] at decoded
            split at decoded
            · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
              obtain ⟨rfl, rfl⟩ := decoded
              have hLen := Format.decodeInto_length Format.byte lenWord.toNat tail [] read rem readEq
              obtain ⟨written, hReadEq, hTailEq⟩ :=
                Format.decodeInto_written Format.byte_exact.canonical lenWord.toNat tail [] read rem
                  readEq
              simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at hLen hReadEq
              subst hReadEq
              rw [flatMap_byte_encode] at hTailEq
              have hWord : read.length.toUInt32 = lenWord := by
                rw [hLen]
                apply UInt32.toNat_inj.mp
                simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
                exact Nat.mod_eq_of_lt lenWord.toNat_lt
              rw [u32Codec_canonical _ _ _ counted, hTailEq]
              simp only [boundedBytesFormat, hWord, List.append_assoc]
            · contradiction
        · contradiction
  bounds := CodecResourceBounds.lengthPrefixed 4 cap (CodecResourceBounds.fixedBytes 1)
  layout := WireLayout.exact (.boundedBytes 4)
  encodedBounded value := by
    have hBound := value.bounded
    simp only [boundedBytesFormat, List.length_append, Codec.u32Codec_length,
      CodecResourceBounds.lengthPrefixed, CodecResourceBounds.pair,
      CodecResourceBounds.fixedBytes, CodecResourceBounds.repeatCount]
    omega

def wireInterfaceFormat_boundedExact : wireInterfaceFormat.BoundedExact :=
  Format.filterMap_boundedExact
    (Format.pair_boundedExact
      (Format.ofCodecBounded u32Codec_boundedCanonical)
      (Format.pair_boundedExact
        (Format.ofCodecBounded u32Codec_boundedCanonical)
        (Format.pair_boundedExact
          (Format.ofCodecBounded u32Codec_boundedCanonical)
          (Format.ofCodecBounded u32Codec_boundedCanonical))))
    (fun w => by
      rcases w with ⟨⟨⟨aWord, aPos⟩, t, s, g⟩, ha, ht, hs, hg⟩
      dsimp only at ha ht hs hg
      unfold maxWireActions at ha
      unfold maxWireTokens at ht
      unfold maxWireScalars at hs
      unfold maxWireSignals at hg
      have haNat : aWord.toUInt32.toNat = aWord.toNat := by
        rw [UInt64.toNat_toUInt32]
        omega
      have htNat : t.toUInt32.toNat = t := by
        simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
        omega
      have hsNat : s.toUInt32.toNat = s := by
        simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
        omega
      have hgNat : g.toUInt32.toNat = g := by
        simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
        omega
      have hPos32 : 0 < aWord.toUInt32.toNat := by omega
      have hWordEq : aWord.toUInt32.toUInt64 = aWord := by
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64]
        exact haNat
      have hCountEq : (⟨aWord.toUInt32.toUInt64, by
          simpa [UInt32.toNat_toUInt64] using hPos32⟩ : Word.Count) = ⟨aWord, aPos⟩ := by
        simp only [Word.Count.mk.injEq]
        exact hWordEq
      have hIfaceEq :
          ({ maxActions := ⟨aWord.toUInt32.toUInt64, by
                simpa [UInt32.toNat_toUInt64] using hPos32⟩
             maxTokens := t.toUInt32.toNat
             maxScalars := s.toUInt32.toNat
             signalCount := g.toUInt32.toNat } : Poly.PolyInterface) =
            ⟨⟨aWord, aPos⟩, t, s, g⟩ := by
        simp only [Poly.PolyInterface.mk.injEq]
        exact ⟨hCountEq, htNat, hsNat, hgNat⟩
      dsimp only
      simp only [hPos32, ↓reduceDIte, hIfaceEq]
      exact WireInterface.admit_self ⟨⟨⟨aWord, aPos⟩, t, s, g⟩, ha, ht, hs, hg⟩)
    (fun raw w built => by
      rcases raw with ⟨aWord, tWord, sWord, gWord⟩
      dsimp only at built
      split at built
      · have hEq := WireInterface.admit_exact _ w built
        rw [hEq]
        have haEq : aWord.toUInt64.toUInt32 = aWord := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
          exact Nat.mod_eq_of_lt aWord.toNat_lt
        have htEq : tWord.toNat.toUInt32 = tWord := by
          apply UInt32.toNat_inj.mp
          simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
          exact Nat.mod_eq_of_lt tWord.toNat_lt
        have hsEq : sWord.toNat.toUInt32 = sWord := by
          apply UInt32.toNat_inj.mp
          simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
          exact Nat.mod_eq_of_lt sWord.toNat_lt
        have hgEq : gWord.toNat.toUInt32 = gWord := by
          apply UInt32.toNat_inj.mp
          simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
          exact Nat.mod_eq_of_lt gWord.toNat_lt
        simp [haEq, htEq, hsEq, hgEq]
      · contradiction)

theorem wireInterfaceFormat_bounds_maxBytes :
    wireInterfaceFormat_boundedExact.bounds.maxBytes = wireInterfaceBytes := rfl

def resourceEnvelopeFormat_boundedExact : resourceEnvelopeFormat.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact
      (Format.ofCodecBounded u64Codec_boundedCanonical)
      (Format.ofCodecBounded u64Codec_boundedCanonical))
    (fun env => by cases env; rfl)
    (fun raw => by cases raw; rfl)

theorem resourceEnvelopeFormat_bounds_maxBytes :
    resourceEnvelopeFormat_boundedExact.bounds.maxBytes = resourceEnvelopeBytes := rfl

def handshakeFormat_boundedExact : handshakeFormat.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact protocolVersionFormat_boundedExact
      (Format.pair_boundedExact wireInterfaceFormat_boundedExact
        (Format.ofCodecBounded u64Codec_boundedCanonical)))
    (fun msg => by cases msg; rfl)
    (fun raw => by rcases raw with ⟨v, w, s⟩; rfl)

theorem handshakeFormat_bounds_maxBytes :
    handshakeFormat_boundedExact.bounds.maxBytes = handshakeBytes := rfl

def handshakeAckFormat_boundedExact : handshakeAckFormat.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact protocolVersionFormat_boundedExact
      (Format.pair_boundedExact (boundedBytesFormat_boundedExact maxAgentIdBytes (by decide))
        (Format.pair_boundedExact (boundedBytesFormat_boundedExact maxAgentIdBytes (by decide))
          resourceEnvelopeFormat_boundedExact)))
    (fun msg => by cases msg; rfl)
    (fun raw => by rcases raw with ⟨v, a, b, e⟩; rfl)

theorem handshakeAckFormat_bounds_maxBytes :
    handshakeAckFormat_boundedExact.bounds.maxBytes = handshakeAckMaxBytes := by
  simp only [handshakeAckFormat_boundedExact, Format.map_boundedExact, Format.pair_boundedExact,
    boundedBytesFormat_boundedExact, protocolVersionFormat_bounds_maxBytes,
    resourceEnvelopeFormat_bounds_maxBytes, CodecResourceBounds.wrap, CodecResourceBounds.pair,
    CodecResourceBounds.lengthPrefixed, CodecResourceBounds.fixedBytes,
    CodecResourceBounds.repeatCount, handshakeAckMaxBytes, protocolVersionBytes, maxAgentIdBytes,
    resourceEnvelopeBytes]

def polyPerceptResourceBounds (iface : Poly.PolyInterface) : CodecResourceBounds :=
  let obsBounds := CodecResourceBounds.wrap
    (CodecResourceBounds.pair
      (CodecResourceBounds.lengthPrefixed 8 iface.maxTokens (CodecResourceBounds.fixedBytes 16))
      (CodecResourceBounds.pair
        (CodecResourceBounds.repeatCount iface.maxScalars (CodecResourceBounds.fixedBytes 4))
        (CodecResourceBounds.repeatCount iface.maxScalars (CodecResourceBounds.fixedBytes 1))))
    1 1 16
  let maskBounds := CodecResourceBounds.wrap
    (CodecResourceBounds.repeatCount iface.maxActions.word.toNat (CodecResourceBounds.fixedBytes 1))
    1 1 16
  CodecResourceBounds.wrap
    (CodecResourceBounds.pair obsBounds
      (CodecResourceBounds.pair maskBounds
        (CodecResourceBounds.pair (CodecResourceBounds.fixedBytes 4)
          (CodecResourceBounds.repeatCount iface.signalCount (CodecResourceBounds.fixedBytes 4)))))
    1 1 16

theorem polyPerceptResourceBounds_maxBytes (iface : Poly.PolyInterface) :
    (polyPerceptResourceBounds iface).maxBytes = Poly.polyPerceptMaxBytes iface := by
  simp only [polyPerceptResourceBounds, Poly.polyPerceptMaxBytes, Poly.structuredObsMaxBytes,
    CodecResourceBounds.wrap, CodecResourceBounds.pair, CodecResourceBounds.lengthPrefixed,
    CodecResourceBounds.fixedBytes, CodecResourceBounds.repeatCount]
  omega

def polyPerceptFormat_boundedExact (iface : Poly.PolyInterface) (fits : iface.maxTokens < 2 ^ 64) :
    (Poly.polyPerceptFormat iface).BoundedExact where
  exact := Poly.polyPerceptFormat_exact iface fits
  bounds := polyPerceptResourceBounds iface
  layout := WireLayout.exact (WireLayout.iso 0x504f4c5950455243
    (WireLayout.pair
      (WireLayout.iso 0x53545255434f4253
        (WireLayout.pair
          (WireLayout.boundedList (WireLayout.pair .u64 .u64))
          (WireLayout.pair (WireLayout.vector .binary32) (WireLayout.vector .bool))))
      (WireLayout.pair
        (WireLayout.refine 0x4143544d41534b31 (WireLayout.vector .bool))
        (WireLayout.pair .binary32 (WireLayout.vector .binary32)))))
  encodedBounded percept := by
    rw [polyPerceptResourceBounds_maxBytes]
    exact Poly.polyPerceptFormat_length_le percept

def stepPerceptFormat_boundedExact (w : WireInterface) : (stepPerceptFormat w).BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact (Format.ofCodecBounded u64Codec_boundedCanonical)
      (polyPerceptFormat_boundedExact w.iface w.tokens_lt_u64))
    (fun msg => by cases msg; rfl)
    (fun raw => by cases raw; rfl)

theorem stepPerceptFormat_bounds_maxBytes (w : WireInterface) :
    (stepPerceptFormat_boundedExact w).bounds.maxBytes = stepPerceptMaxBytes w.iface := by
  simp only [stepPerceptFormat_boundedExact, Format.map_boundedExact, Format.pair_boundedExact,
    Format.ofCodecBounded, u64Codec_boundedCanonical, polyPerceptFormat_boundedExact,
    CodecResourceBounds.wrap, CodecResourceBounds.pair, CodecResourceBounds.fixedBytes,
    polyPerceptResourceBounds_maxBytes, stepPerceptMaxBytes]

def stepActionFormat_boundedExact (w : WireInterface) : (stepActionFormat w).BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact (Format.ofCodecBounded u64Codec_boundedCanonical)
      (Format.fin_boundedExact 4 w.iface.maxActions.word.toNat w.actions_le_u32))
    (fun msg => by cases msg; rfl)
    (fun raw => by cases raw; rfl)

theorem stepActionFormat_bounds_maxBytes (w : WireInterface) :
    (stepActionFormat_boundedExact w).bounds.maxBytes = stepActionBytes := rfl

def closeReasonFormat_boundedExact : closeReasonFormat.BoundedExact :=
  Format.enum_boundedExact closeReasonValues CloseReason.code
    (fun value => by cases value <;> rfl)
    (fun index inside => by
      match index with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [closeReasonValues] at inside; omega)
    (by decide)

def sessionCloseFormat_boundedExact : sessionCloseFormat.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact (Format.ofCodecBounded u64Codec_boundedCanonical)
      closeReasonFormat_boundedExact)
    (fun msg => by cases msg; rfl)
    (fun raw => by cases raw; rfl)

theorem sessionCloseFormat_bounds_maxBytes :
    sessionCloseFormat_boundedExact.bounds.maxBytes = sessionCloseBytes := rfl

def hostMessageFormat_boundedExact (w : WireInterface) : (hostMessageFormat w).BoundedExact where
  exact := by
    have hH := handshakeFormat_boundedExact.exact
    have hP := (stepPerceptFormat_boundedExact w).exact
    have hC := sessionCloseFormat_boundedExact.exact
    constructor
    · intro msg suffix
      cases msg with
      | handshake m => simp [hostMessageFormat, tagHandshake, hH.lawful]
      | stepPercept m => simp [hostMessageFormat, tagStepPercept, tagHandshake, hP.lawful]
      | close m => simp [hostMessageFormat, tagSessionClose, tagStepPercept, tagHandshake, hC.lawful]
    · intro bytes msg rest decoded
      cases bytes with
      | nil => simp [hostMessageFormat] at decoded
      | cons tag tail =>
        by_cases h1 : tag = tagHandshake
        · subst h1
          cases inner : handshakeFormat.decode tail with
          | none => simp [hostMessageFormat, inner] at decoded
          | some found =>
            obtain ⟨m, rem⟩ := found
            simp only [hostMessageFormat, ↓reduceIte, inner, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl⟩ := decoded
            rw [hH.canonical _ _ _ inner]
            rfl
        · by_cases h3 : tag = tagStepPercept
          · subst h3
            cases inner : (stepPerceptFormat w).decode tail with
            | none => simp [hostMessageFormat, h1, inner] at decoded
            | some found =>
              obtain ⟨m, rem⟩ := found
              simp only [hostMessageFormat, h1, ↓reduceIte, inner, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at decoded
              obtain ⟨rfl, rfl⟩ := decoded
              rw [hP.canonical _ _ _ inner]
              rfl
          · by_cases h5 : tag = tagSessionClose
            · subst h5
              cases inner : sessionCloseFormat.decode tail with
              | none => simp [hostMessageFormat, h1, h3, inner] at decoded
              | some found =>
                obtain ⟨m, rem⟩ := found
                simp only [hostMessageFormat, h1, h3, ↓reduceIte, inner, Option.map_some,
                  Option.some.injEq, Prod.mk.injEq] at decoded
                obtain ⟨rfl, rfl⟩ := decoded
                rw [hC.canonical _ _ _ inner]
                rfl
            · simp [hostMessageFormat, h1, h3, h5] at decoded
  bounds := CodecResourceBounds.tagged3
    handshakeFormat_boundedExact.bounds
    (stepPerceptFormat_boundedExact w).bounds
    sessionCloseFormat_boundedExact.bounds
  layout := WireLayout.map3 .tagged3
    handshakeFormat_boundedExact.layout
    (stepPerceptFormat_boundedExact w).layout
    sessionCloseFormat_boundedExact.layout
  encodedBounded msg := by
    cases msg with
    | handshake m =>
      have h := handshakeFormat_boundedExact.encodedBounded m
      simp only [hostMessageFormat, List.length_cons, CodecResourceBounds.tagged3]
      omega
    | stepPercept m =>
      have h := (stepPerceptFormat_boundedExact w).encodedBounded m
      simp only [hostMessageFormat, List.length_cons, CodecResourceBounds.tagged3]
      omega
    | close m =>
      have h := sessionCloseFormat_boundedExact.encodedBounded m
      simp only [hostMessageFormat, List.length_cons, CodecResourceBounds.tagged3]
      omega

theorem hostMessageFormat_bounds_maxBytes (w : WireInterface) :
    (hostMessageFormat_boundedExact w).bounds.maxBytes = hostMessageMaxPayloadBytes w := by
  simp only [hostMessageFormat_boundedExact, CodecResourceBounds.tagged3,
    handshakeFormat_bounds_maxBytes, stepPerceptFormat_bounds_maxBytes,
    sessionCloseFormat_bounds_maxBytes, hostMessageMaxPayloadBytes]

def agentMessageFormat_boundedExact (w : WireInterface) : (agentMessageFormat w).BoundedExact where
  exact := by
    have hA := handshakeAckFormat_boundedExact.exact
    have hS := (stepActionFormat_boundedExact w).exact
    have hC := sessionCloseFormat_boundedExact.exact
    constructor
    · intro msg suffix
      cases msg with
      | handshakeAck m => simp [agentMessageFormat, tagHandshakeAck, hA.lawful]
      | stepAction m => simp [agentMessageFormat, tagStepAction, tagHandshakeAck, hS.lawful]
      | close m => simp [agentMessageFormat, tagSessionClose, tagStepAction, tagHandshakeAck, hC.lawful]
    · intro bytes msg rest decoded
      cases bytes with
      | nil => simp [agentMessageFormat] at decoded
      | cons tag tail =>
        by_cases h2 : tag = tagHandshakeAck
        · subst h2
          cases inner : handshakeAckFormat.decode tail with
          | none => simp [agentMessageFormat, inner] at decoded
          | some found =>
            obtain ⟨m, rem⟩ := found
            simp only [agentMessageFormat, ↓reduceIte, inner, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl⟩ := decoded
            rw [hA.canonical _ _ _ inner]
            rfl
        · by_cases h4 : tag = tagStepAction
          · subst h4
            cases inner : (stepActionFormat w).decode tail with
            | none => simp [agentMessageFormat, h2, inner] at decoded
            | some found =>
              obtain ⟨m, rem⟩ := found
              simp only [agentMessageFormat, h2, ↓reduceIte, inner, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at decoded
              obtain ⟨rfl, rfl⟩ := decoded
              rw [hS.canonical _ _ _ inner]
              rfl
          · by_cases h5 : tag = tagSessionClose
            · subst h5
              cases inner : sessionCloseFormat.decode tail with
              | none => simp [agentMessageFormat, h2, h4, inner] at decoded
              | some found =>
                obtain ⟨m, rem⟩ := found
                simp only [agentMessageFormat, h2, h4, ↓reduceIte, inner, Option.map_some,
                  Option.some.injEq, Prod.mk.injEq] at decoded
                obtain ⟨rfl, rfl⟩ := decoded
                rw [hC.canonical _ _ _ inner]
                rfl
            · simp [agentMessageFormat, h2, h4, h5] at decoded
  bounds := CodecResourceBounds.tagged3
    handshakeAckFormat_boundedExact.bounds
    (stepActionFormat_boundedExact w).bounds
    sessionCloseFormat_boundedExact.bounds
  layout := WireLayout.map3 .tagged3
    handshakeAckFormat_boundedExact.layout
    (stepActionFormat_boundedExact w).layout
    sessionCloseFormat_boundedExact.layout
  encodedBounded msg := by
    cases msg with
    | handshakeAck m =>
      have h := handshakeAckFormat_boundedExact.encodedBounded m
      simp only [agentMessageFormat, List.length_cons, CodecResourceBounds.tagged3]
      omega
    | stepAction m =>
      have h := (stepActionFormat_boundedExact w).encodedBounded m
      simp only [agentMessageFormat, List.length_cons, CodecResourceBounds.tagged3]
      omega
    | close m =>
      have h := sessionCloseFormat_boundedExact.encodedBounded m
      simp only [agentMessageFormat, List.length_cons, CodecResourceBounds.tagged3]
      omega

theorem agentMessageFormat_bounds_maxBytes (w : WireInterface) :
    (agentMessageFormat_boundedExact w).bounds.maxBytes = agentMessageMaxPayloadBytes := by
  simp only [agentMessageFormat_boundedExact, CodecResourceBounds.tagged3,
    handshakeAckFormat_bounds_maxBytes, stepActionFormat_bounds_maxBytes,
    sessionCloseFormat_bounds_maxBytes, agentMessageMaxPayloadBytes]

def openingMessageFormat_boundedExact : openingMessageFormat.BoundedExact where
  exact := by
    have hH := handshakeFormat_boundedExact.exact
    have hC := sessionCloseFormat_boundedExact.exact
    constructor
    · intro msg suffix
      cases msg with
      | handshake m => simp [openingMessageFormat, tagHandshake, hH.lawful]
      | close m => simp [openingMessageFormat, tagSessionClose, tagHandshake, hC.lawful]
    · intro bytes msg rest decoded
      cases bytes with
      | nil => simp [openingMessageFormat] at decoded
      | cons tag tail =>
        by_cases h1 : tag = tagHandshake
        · subst h1
          cases inner : handshakeFormat.decode tail with
          | none => simp [openingMessageFormat, inner] at decoded
          | some found =>
            obtain ⟨m, rem⟩ := found
            simp only [openingMessageFormat, ↓reduceIte, inner, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl⟩ := decoded
            rw [hH.canonical _ _ _ inner]
            rfl
        · by_cases h5 : tag = tagSessionClose
          · subst h5
            cases inner : sessionCloseFormat.decode tail with
            | none => simp [openingMessageFormat, h1, inner] at decoded
            | some found =>
              obtain ⟨m, rem⟩ := found
              simp only [openingMessageFormat, h1, ↓reduceIte, inner, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at decoded
              obtain ⟨rfl, rfl⟩ := decoded
              rw [hC.canonical _ _ _ inner]
              rfl
          · simp [openingMessageFormat, h1, h5] at decoded
  bounds := CodecResourceBounds.taggedSum
    handshakeFormat_boundedExact.bounds
    sessionCloseFormat_boundedExact.bounds
  layout := WireLayout.map2 .sum
    handshakeFormat_boundedExact.layout
    sessionCloseFormat_boundedExact.layout
  encodedBounded msg := by
    cases msg with
    | handshake m =>
      have h := handshakeFormat_boundedExact.encodedBounded m
      simp only [openingMessageFormat, List.length_cons, CodecResourceBounds.taggedSum]
      omega
    | close m =>
      have h := sessionCloseFormat_boundedExact.encodedBounded m
      simp only [openingMessageFormat, List.length_cons, CodecResourceBounds.taggedSum]
      omega

theorem openingMessageFormat_bounds_maxBytes :
    openingMessageFormat_boundedExact.bounds.maxBytes = openingMessageMaxPayloadBytes := rfl

theorem wireEncodeFrameBytes_length (payload : List UInt8) :
    (encodeFrameBytes payload).length = wireFrameHeaderBytes + payload.length := by
  simp only [encodeFrameBytes, List.length_append, wireMagic, List.length_cons, List.length_nil,
    Codec.u32Codec_length, wireFrameHeaderBytes]

private theorem wireDecodeFrameHeader_exact (lenWord : UInt32) (rest : List UInt8) :
    decodeFrameHeader (wireMagic ++ u32Codec.encode lenWord ++ rest) =
      if maxWirePayloadBytes < lenWord.toNat then
        .error .frameTooLarge
      else
        .ok (lenWord.toNat, rest) := by
  have hMagicLen : wireMagic.length = wireMagicBytes := rfl
  have hLenGe : ¬ (wireMagic ++ u32Codec.encode lenWord ++ rest).length < wireFrameHeaderBytes := by
    simp only [List.length_append, hMagicLen, Codec.u32Codec_length, wireMagicBytes,
      wireFrameHeaderBytes]
    omega
  have hTake : (wireMagic ++ u32Codec.encode lenWord ++ rest).take wireMagicBytes = wireMagic := by
    rw [List.append_assoc, ← hMagicLen, List.take_left]
  have hDrop : (wireMagic ++ u32Codec.encode lenWord ++ rest).drop wireMagicBytes =
      u32Codec.encode lenWord ++ rest := by
    rw [List.append_assoc, ← hMagicLen, List.drop_left]
  unfold decodeFrameHeader
  simp only [hLenGe, ↓reduceIte, hTake, bne_self_eq_false, Bool.false_eq_true, hDrop,
    u32Codec.roundtrip]

private theorem wireDecodeFrameHeader_written (bytes : List UInt8) (payloadLen : Nat)
    (rest : List UInt8) (decoded : decodeFrameHeader bytes = .ok (payloadLen, rest)) :
    payloadLen ≤ maxWirePayloadBytes ∧
      bytes = wireMagic ++ u32Codec.encode payloadLen.toUInt32 ++ rest := by
  unfold decodeFrameHeader at decoded
  split at decoded
  · contradiction
  · split at decoded
    · contradiction
    · rename_i hNotShort hMagic
      have hTake : bytes.take wireMagicBytes = wireMagic := by simpa using hMagic
      cases hU32 : u32Codec.decode (bytes.drop wireMagicBytes) with
      | none => simp [hU32] at decoded
      | some found =>
        obtain ⟨lenWord, tail⟩ := found
        simp only [hU32] at decoded
        split at decoded
        · contradiction
        · simp only [Except.ok.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          have hWritten := u32Codec_canonical _ _ _ hU32
          have hWordEq : lenWord.toNat.toUInt32 = lenWord := by
            apply UInt32.toNat_inj.mp
            simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
            exact Nat.mod_eq_of_lt lenWord.toNat_lt
          refine ⟨by omega, ?_⟩
          rw [← List.take_append_drop wireMagicBytes bytes, hTake, hWritten, hWordEq,
            List.append_assoc]

private theorem wireDecodeFrameBytes_exact (payload suffix : List UInt8)
    (hBound : payload.length ≤ maxWirePayloadBytes) :
    decodeFrameBytes (encodeFrameBytes payload ++ suffix) = .ok (payload, suffix) := by
  have hLenExact : payload.length.toUInt32.toNat = payload.length := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    unfold maxWirePayloadBytes at hBound
    omega
  have hHdr := wireDecodeFrameHeader_exact payload.length.toUInt32 (payload ++ suffix)
  rw [hLenExact] at hHdr
  have hNotOver : ¬ maxWirePayloadBytes < payload.length := by omega
  simp only [hNotOver, ↓reduceIte] at hHdr
  have hNotShort : ¬ (payload ++ suffix).length < payload.length := by simp
  unfold decodeFrameBytes encodeFrameBytes
  rw [List.append_assoc (wireMagic ++ u32Codec.encode payload.length.toUInt32) payload suffix]
  simp only [hHdr, bind, Except.bind, hNotShort, ↓reduceIte, List.take_left, List.drop_left]

private theorem wireDecodeFrameBytes_written (bytes payload rest : List UInt8)
    (decoded : decodeFrameBytes bytes = .ok (payload, rest)) :
    payload.length ≤ maxWirePayloadBytes ∧ bytes = encodeFrameBytes payload ++ rest := by
  unfold decodeFrameBytes at decoded
  cases hHdr : decodeFrameHeader bytes with
  | error e => simp [hHdr, bind, Except.bind] at decoded
  | ok found =>
    obtain ⟨payloadLen, tail⟩ := found
    simp only [hHdr, bind, Except.bind] at decoded
    split at decoded
    · contradiction
    · simp only [Except.ok.injEq, Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl⟩ := decoded
      obtain ⟨hBound, hBytes⟩ := wireDecodeFrameHeader_written bytes payloadLen tail hHdr
      have hTakeLen : (tail.take payloadLen).length = payloadLen := by
        rw [List.length_take]
        omega
      refine ⟨by omega, ?_⟩
      unfold encodeFrameBytes
      rw [hBytes, hTakeLen, List.append_assoc, List.append_assoc, List.take_append_drop,
        ← List.append_assoc]

def framedFormat_boundedExact {α : Type} {inner : Format α} (be : inner.BoundedExact)
    (hFits : be.bounds.maxBytes ≤ maxWirePayloadBytes) : (framedFormat inner).BoundedExact where
  exact := by
    constructor
    · intro value suffix
      have hBound := Nat.le_trans (be.encodedBounded value) hFits
      have hFrame := wireDecodeFrameBytes_exact (inner.encode value) suffix hBound
      have hInner := be.exact.lawful value []
      rw [List.append_nil] at hInner
      simp [framedFormat, hFrame, hInner]
    · intro bytes value rest decoded
      simp only [framedFormat] at decoded
      cases hFrame : decodeFrameBytes bytes with
      | error _ => simp [hFrame] at decoded
      | ok found =>
        obtain ⟨payload, tail⟩ := found
        simp only [hFrame] at decoded
        cases hInner : inner.decode payload with
        | none => simp [hInner] at decoded
        | some parsed =>
          obtain ⟨val, rem⟩ := parsed
          cases rem with
          | cons _ _ => simp [hInner] at decoded
          | nil =>
            simp only [hInner, Option.some.injEq, Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl⟩ := decoded
            obtain ⟨_, hBytes⟩ := wireDecodeFrameBytes_written bytes payload tail hFrame
            have hPayload := be.exact.canonical payload val [] hInner
            rw [List.append_nil] at hPayload
            rw [hBytes, hPayload]
            rfl
  bounds := CodecResourceBounds.framed wireFrameHeaderBytes be.bounds
  layout := WireLayout.map1 (.framed wireFrameHeaderBytes 0 0) be.layout
  encodedBounded value := by
    have hEnc := be.encodedBounded value
    have hFrameLen := wireEncodeFrameBytes_length (inner.encode value)
    simp only [framedFormat, CodecResourceBounds.framed, CodecResourceBounds.pair,
      CodecResourceBounds.fixedBytes, CodecResourceBounds.wrap]
    omega

def framedHostMessageFormat_boundedExact (w : WireInterface) :
    (framedHostMessageFormat w).BoundedExact :=
  framedFormat_boundedExact (hostMessageFormat_boundedExact w)
    (by rw [hostMessageFormat_bounds_maxBytes]; exact hostMessageMaxPayloadBytes_le w)

def framedAgentMessageFormat_boundedExact (w : WireInterface) :
    (framedAgentMessageFormat w).BoundedExact :=
  framedFormat_boundedExact (agentMessageFormat_boundedExact w)
    (by rw [agentMessageFormat_bounds_maxBytes]; exact agentMessageMaxPayloadBytes_le)

def framedOpeningMessageFormat_boundedExact : framedOpeningMessageFormat.BoundedExact :=
  framedFormat_boundedExact openingMessageFormat_boundedExact
    (by rw [openingMessageFormat_bounds_maxBytes]; exact openingMessageMaxPayloadBytes_le)

theorem framedHostMessageFormat_bounds_le_maxFrame (w : WireInterface) :
    (framedHostMessageFormat_boundedExact w).bounds.maxBytes ≤ maxWireFrameBytes := by
  have hPayload := hostMessageMaxPayloadBytes_le w
  simp only [framedHostMessageFormat_boundedExact, framedFormat_boundedExact,
    CodecResourceBounds.framed, CodecResourceBounds.pair, CodecResourceBounds.fixedBytes,
    CodecResourceBounds.wrap, hostMessageFormat_bounds_maxBytes, maxWireFrameBytes]
  omega

theorem framedAgentMessageFormat_bounds_le_maxFrame (w : WireInterface) :
    (framedAgentMessageFormat_boundedExact w).bounds.maxBytes ≤ maxWireFrameBytes := by
  have hPayload := agentMessageMaxPayloadBytes_le
  simp only [framedAgentMessageFormat_boundedExact, framedFormat_boundedExact,
    CodecResourceBounds.framed, CodecResourceBounds.pair, CodecResourceBounds.fixedBytes,
    CodecResourceBounds.wrap, agentMessageFormat_bounds_maxBytes, maxWireFrameBytes]
  omega

theorem framedOpeningMessageFormat_bounds_le_maxFrame :
    framedOpeningMessageFormat_boundedExact.bounds.maxBytes ≤ maxWireFrameBytes := by
  have hPayload := openingMessageMaxPayloadBytes_le
  simp only [framedOpeningMessageFormat_boundedExact, framedFormat_boundedExact,
    CodecResourceBounds.framed, CodecResourceBounds.pair, CodecResourceBounds.fixedBytes,
    CodecResourceBounds.wrap, openingMessageFormat_bounds_maxBytes, maxWireFrameBytes]
  omega

end Acorn.Wire
