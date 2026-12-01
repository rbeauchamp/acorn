module

public import Acorn.Wire.Protocol
public import Acorn.Wire.Codec
public import Acorn.Wire.Session
public import Acorn.Wire.Conformance

@[expose] public section

namespace AcornVerif.WireCodec

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire

theorem u16Codec_length (value : UInt16) : (u16Codec.encode value).length = 2 := by
  simp [u16Codec, Codec.iso, wordCodec, Poly.encodeNat_length]

theorem u32Codec_length (value : UInt32) : (u32Codec.encode value).length = 4 := by
  simp [u32Codec, Codec.iso, wordCodec, Poly.encodeNat_length]

theorem u64Codec_length (value : UInt64) : (u64Codec.encode value).length = 8 := by
  simp [u64Codec, Codec.iso, wordCodec, Poly.encodeNat_length]

theorem list_flatMap_byte_encode : ∀ bytes : List UInt8, bytes.flatMap Format.byte.encode = bytes
  | [] => rfl
  | head :: tail => by
    show head :: tail.flatMap Format.byte.encode = head :: tail
    rw [list_flatMap_byte_encode tail]

theorem protocolVersionFormat_exact : protocolVersionFormat.Exact :=
  Format.map_exact
    (Format.pair_exact
      (Codec.format_exact u16Codec_canonical)
      (Codec.format_exact u16Codec_canonical))
    (fun v => by cases v; rfl)
    (fun raw => by cases raw; rfl)

theorem protocolVersionFormat_length (v : ProtocolVersion) :
    (protocolVersionFormat.encode v).length = protocolVersionBytes := by
  simp [protocolVersionFormat, Format.map, Format.filterMap, Format.pair, Codec.format,
    u16Codec_length, protocolVersionBytes]

theorem boundedBytesFormat_exact (cap : Nat) (fits : cap < 2 ^ 32) :
    (boundedBytesFormat cap).Exact := by
  constructor
  · intro value suffix
    have hBound := value.bounded
    have hExactLen : value.bytes.length.toUInt32.toNat = value.bytes.length := by
      simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
      omega
    have hDecode := Format.decodeInto_lawful Format.byte_exact.lawful value.bytes suffix []
    simp only [list_flatMap_byte_encode, List.reverse_nil, List.nil_append] at hDecode
    simp only [boundedBytesFormat, List.append_assoc, u32Codec.roundtrip, bind, Option.bind,
      hExactLen, hBound, ↓reduceIte, ↓reduceDIte, hDecode]
  · intro bytes value rest decoded
    cases counted : u32Codec.decode bytes with
    | none => simp [boundedBytesFormat, counted] at decoded
    | some found =>
      obtain ⟨lenWord, tail⟩ := found
      simp only [boundedBytesFormat, counted, bind, Option.bind] at decoded
      split at decoded
      · rename_i hCap
        cases readEq : Format.decodeInto Format.byte lenWord.toNat tail [] with
        | none => simp [readEq] at decoded
        | some pair =>
          obtain ⟨read, rem⟩ := pair
          simp only [readEq] at decoded
          split at decoded
          · rename_i hReadCap
            simp only [Option.some.injEq, Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl⟩ := decoded
            have hLen := Format.decodeInto_length Format.byte lenWord.toNat tail [] read rem readEq
            obtain ⟨written, hReadEq, hTailEq⟩ :=
              Format.decodeInto_written Format.byte_exact.canonical lenWord.toNat tail [] read rem readEq
            simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at hLen hReadEq
            subst hReadEq
            rw [list_flatMap_byte_encode] at hTailEq
            have hWord : read.length.toUInt32 = lenWord := by
              rw [hLen]
              apply UInt32.toNat_inj.mp
              simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
              exact Nat.mod_eq_of_lt lenWord.toNat_lt
            rw [u32Codec_canonical _ _ _ counted, hTailEq]
            simp only [boundedBytesFormat, hWord, List.append_assoc]
          · contradiction
      · contradiction

theorem boundedBytesFormat_length_le {cap : Nat} (value : BoundedBytes cap) :
    ((boundedBytesFormat cap).encode value).length ≤ 4 + cap := by
  have hBound := value.bounded
  simp only [boundedBytesFormat, List.length_append, u32Codec_length]
  omega

theorem wireInterfaceFormat_exact : wireInterfaceFormat.Exact := by
  refine Format.filterMap_exact
    (Format.pair_exact
      (Codec.format_exact u32Codec_canonical)
      (Format.pair_exact
        (Codec.format_exact u32Codec_canonical)
        (Format.pair_exact
          (Codec.format_exact u32Codec_canonical)
          (Codec.format_exact u32Codec_canonical))))
    ?_ ?_
  · intro w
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
           signalCount := g.toUInt32.toNat } : PolyInterface) =
          ⟨⟨aWord, aPos⟩, t, s, g⟩ := by
      simp only [PolyInterface.mk.injEq]
      exact ⟨hCountEq, htNat, hsNat, hgNat⟩
    dsimp only
    simp only [hPos32, ↓reduceDIte, hIfaceEq]
    exact WireInterface.admit_self ⟨⟨⟨aWord, aPos⟩, t, s, g⟩, ha, ht, hs, hg⟩
  · intro raw w built
    rcases raw with ⟨aWord, tWord, sWord, gWord⟩
    dsimp only at built
    split at built
    · rename_i hPos
      have hEq := WireInterface.admit_exact _ w built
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
    · contradiction

theorem wireInterfaceFormat_length (w : WireInterface) :
    (wireInterfaceFormat.encode w).length = wireInterfaceBytes := by
  simp [wireInterfaceFormat, Format.filterMap, Format.pair, Codec.format,
    u32Codec_length, wireInterfaceBytes]

theorem resourceEnvelopeFormat_exact : resourceEnvelopeFormat.Exact :=
  Format.map_exact
    (Format.pair_exact
      (Codec.format_exact u64Codec_canonical)
      (Codec.format_exact u64Codec_canonical))
    (fun env => by cases env; rfl)
    (fun raw => by cases raw; rfl)

theorem resourceEnvelopeFormat_length (env : ResourceEnvelope) :
    (resourceEnvelopeFormat.encode env).length = resourceEnvelopeBytes := by
  simp [resourceEnvelopeFormat, Format.map, Format.filterMap, Format.pair, Codec.format,
    u64Codec_length, resourceEnvelopeBytes]

theorem handshakeFormat_exact : handshakeFormat.Exact :=
  Format.map_exact
    (Format.pair_exact protocolVersionFormat_exact
      (Format.pair_exact wireInterfaceFormat_exact (Codec.format_exact u64Codec_canonical)))
    (fun msg => by cases msg; rfl)
    (fun raw => by rcases raw with ⟨v, w, s⟩; rfl)

theorem handshakeFormat_length (msg : Handshake) :
    (handshakeFormat.encode msg).length = handshakeBytes := by
  simp [handshakeFormat, Format.map, Format.filterMap, Format.pair, Codec.format,
    protocolVersionFormat_length, wireInterfaceFormat_length, u64Codec_length,
    protocolVersionBytes, wireInterfaceBytes, handshakeBytes]

theorem handshakeAckFormat_exact : handshakeAckFormat.Exact :=
  Format.map_exact
    (Format.pair_exact protocolVersionFormat_exact
      (Format.pair_exact (boundedBytesFormat_exact maxAgentIdBytes (by decide))
        (Format.pair_exact (boundedBytesFormat_exact maxAgentIdBytes (by decide))
          resourceEnvelopeFormat_exact)))
    (fun msg => by cases msg; rfl)
    (fun raw => by rcases raw with ⟨v, a, b, e⟩; rfl)

theorem handshakeAckFormat_length_le (msg : HandshakeAck) :
    (handshakeAckFormat.encode msg).length ≤ handshakeAckMaxBytes := by
  have hAid := boundedBytesFormat_length_le msg.agentId
  have hBid := boundedBytesFormat_length_le msg.buildId
  simp only [handshakeAckFormat, Format.map, Format.filterMap, Format.pair, List.length_append,
    protocolVersionFormat_length, resourceEnvelopeFormat_length, handshakeAckMaxBytes]
  omega

theorem stepPerceptFormat_exact (w : WireInterface) : (stepPerceptFormat w).Exact :=
  Format.map_exact
    (Format.pair_exact (Codec.format_exact u64Codec_canonical)
      (Poly.polyPerceptFormat_exact w.iface w.tokens_lt_u64))
    (fun msg => by cases msg; rfl)
    (fun raw => by cases raw; rfl)

theorem stepPerceptFormat_length_le (w : WireInterface) (msg : StepPercept w.iface) :
    ((stepPerceptFormat w).encode msg).length ≤ stepPerceptMaxBytes w.iface := by
  have hP := Poly.polyPerceptFormat_length_le msg.percept
  simp only [stepPerceptFormat, Format.map, Format.filterMap, Format.pair, Codec.format,
    List.length_append, u64Codec_length, stepPerceptMaxBytes]
  omega

theorem stepActionFormat_exact (w : WireInterface) : (stepActionFormat w).Exact :=
  Format.map_exact
    (Format.pair_exact (Codec.format_exact u64Codec_canonical)
      (Format.fin_exact 4 w.iface.maxActions.word.toNat w.actions_le_u32))
    (fun msg => by cases msg; rfl)
    (fun raw => by cases raw; rfl)

theorem stepActionFormat_length (w : WireInterface) (msg : StepAction w.iface) :
    ((stepActionFormat w).encode msg).length = stepActionBytes := by
  simp [stepActionFormat, Format.map, Format.filterMap, Format.pair, Format.fin,
    Codec.format, u64Codec_length, wordCodec, Poly.encodeNat_length, stepActionBytes]

theorem closeReasonFormat_exact : closeReasonFormat.Exact :=
  Format.enum_exact closeReasonValues CloseReason.code
    (fun value => by cases value <;> rfl)
    (fun index inside => by
      match index with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [closeReasonValues] at inside; omega)
    (by decide)

theorem closeReasonFormat_length (reason : CloseReason) :
    (closeReasonFormat.encode reason).length = 1 := by
  cases reason <;> rfl

theorem sessionCloseFormat_exact : sessionCloseFormat.Exact :=
  Format.map_exact
    (Format.pair_exact (Codec.format_exact u64Codec_canonical) closeReasonFormat_exact)
    (fun msg => by cases msg; rfl)
    (fun raw => by cases raw; rfl)

theorem sessionCloseFormat_length (msg : SessionClose) :
    (sessionCloseFormat.encode msg).length = sessionCloseBytes := by
  simp [sessionCloseFormat, Format.map, Format.filterMap, Format.pair, Codec.format,
    u64Codec_length, closeReasonFormat_length, sessionCloseBytes]

theorem hostMessageFormat_exact (w : WireInterface) : (hostMessageFormat w).Exact := by
  have hH := handshakeFormat_exact
  have hP := stepPerceptFormat_exact w
  have hC := sessionCloseFormat_exact
  constructor
  · intro msg suffix
    cases msg with
    | handshake m =>
      simp [hostMessageFormat, tagHandshake, hH.lawful]
    | stepPercept m =>
      simp [hostMessageFormat, tagStepPercept, tagHandshake, hP.lawful]
    | close m =>
      simp [hostMessageFormat, tagSessionClose, tagStepPercept, tagHandshake, hC.lawful]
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

theorem hostMessageFormat_length_le (w : WireInterface) (msg : HostMessage w.iface) :
    ((hostMessageFormat w).encode msg).length ≤ hostMessageMaxPayloadBytes w := by
  cases msg with
  | handshake m =>
    have hLen := handshakeFormat_length m
    simp only [hostMessageFormat, List.length_cons, hLen, hostMessageMaxPayloadBytes]
    omega
  | stepPercept m =>
    have hLen := stepPerceptFormat_length_le w m
    simp only [hostMessageFormat, List.length_cons, hostMessageMaxPayloadBytes]
    omega
  | close m =>
    have hLen := sessionCloseFormat_length m
    simp only [hostMessageFormat, List.length_cons, hLen, hostMessageMaxPayloadBytes]
    omega

theorem hostMessageFormat_payload_bounded (w : WireInterface) (msg : HostMessage w.iface) :
    ((hostMessageFormat w).encode msg).length ≤ maxWirePayloadBytes :=
  Nat.le_trans (hostMessageFormat_length_le w msg) (hostMessageMaxPayloadBytes_le w)

theorem agentMessageFormat_exact (w : WireInterface) : (agentMessageFormat w).Exact := by
  have hA := handshakeAckFormat_exact
  have hS := stepActionFormat_exact w
  have hC := sessionCloseFormat_exact
  constructor
  · intro msg suffix
    cases msg with
    | handshakeAck m =>
      simp [agentMessageFormat, tagHandshakeAck, hA.lawful]
    | stepAction m =>
      simp [agentMessageFormat, tagStepAction, tagHandshakeAck, hS.lawful]
    | close m =>
      simp [agentMessageFormat, tagSessionClose, tagStepAction, tagHandshakeAck, hC.lawful]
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

theorem agentMessageFormat_length_le (w : WireInterface) (msg : AgentMessage w.iface) :
    ((agentMessageFormat w).encode msg).length ≤ agentMessageMaxPayloadBytes := by
  cases msg with
  | handshakeAck m =>
    have hLen := handshakeAckFormat_length_le m
    simp only [agentMessageFormat, List.length_cons, agentMessageMaxPayloadBytes]
    omega
  | stepAction m =>
    have hLen := stepActionFormat_length w m
    simp only [agentMessageFormat, List.length_cons, hLen, agentMessageMaxPayloadBytes]
    omega
  | close m =>
    have hLen := sessionCloseFormat_length m
    simp only [agentMessageFormat, List.length_cons, hLen, agentMessageMaxPayloadBytes]
    omega

theorem agentMessageFormat_payload_bounded (w : WireInterface) (msg : AgentMessage w.iface) :
    ((agentMessageFormat w).encode msg).length ≤ maxWirePayloadBytes :=
  Nat.le_trans (agentMessageFormat_length_le w msg) agentMessageMaxPayloadBytes_le

theorem openingMessageFormat_exact : openingMessageFormat.Exact := by
  have hH := handshakeFormat_exact
  have hC := sessionCloseFormat_exact
  constructor
  · intro msg suffix
    cases msg with
    | handshake m =>
      simp [openingMessageFormat, tagHandshake, hH.lawful]
    | close m =>
      simp [openingMessageFormat, tagSessionClose, tagHandshake, hC.lawful]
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

theorem openingMessageFormat_length_le (msg : OpeningMessage) :
    (openingMessageFormat.encode msg).length ≤ openingMessageMaxPayloadBytes := by
  cases msg with
  | handshake m =>
    have hLen := handshakeFormat_length m
    simp only [openingMessageFormat, List.length_cons, hLen, openingMessageMaxPayloadBytes]
    omega
  | close m =>
    have hLen := sessionCloseFormat_length m
    simp only [openingMessageFormat, List.length_cons, hLen, openingMessageMaxPayloadBytes]
    omega

theorem openingMessageFormat_payload_bounded (msg : OpeningMessage) :
    (openingMessageFormat.encode msg).length ≤ maxWirePayloadBytes :=
  Nat.le_trans (openingMessageFormat_length_le msg) openingMessageMaxPayloadBytes_le

theorem encodeFrameBytes_length (payload : List UInt8) :
    (encodeFrameBytes payload).length = wireFrameHeaderBytes + payload.length := by
  simp [encodeFrameBytes, wireMagic, u32Codec_length, wireFrameHeaderBytes]
  omega

theorem decodeFrameHeader_exact (lenWord : UInt32) (rest : List UInt8) :
    decodeFrameHeader (wireMagic ++ u32Codec.encode lenWord ++ rest) =
      if maxWirePayloadBytes < lenWord.toNat then
        .error .frameTooLarge
      else
        .ok (lenWord.toNat, rest) := by
  have hMagicLen : wireMagic.length = wireMagicBytes := rfl
  have hLenGe : ¬ (wireMagic ++ u32Codec.encode lenWord ++ rest).length < wireFrameHeaderBytes := by
    simp only [List.length_append, hMagicLen, u32Codec_length, wireMagicBytes, wireFrameHeaderBytes]
    omega
  have hTake : (wireMagic ++ u32Codec.encode lenWord ++ rest).take wireMagicBytes = wireMagic := by
    rw [List.append_assoc, ← hMagicLen, List.take_left]
  have hDrop : (wireMagic ++ u32Codec.encode lenWord ++ rest).drop wireMagicBytes =
      u32Codec.encode lenWord ++ rest := by
    rw [List.append_assoc, ← hMagicLen, List.drop_left]
  unfold decodeFrameHeader
  simp only [hLenGe, ↓reduceIte, hTake, bne_self_eq_false, Bool.false_eq_true, hDrop,
    u32Codec.roundtrip]

theorem decodeFrameHeader_written (bytes : List UInt8) (payloadLen : Nat) (rest : List UInt8)
    (decoded : decodeFrameHeader bytes = .ok (payloadLen, rest)) :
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
        · rename_i hSmall
          simp only [Except.ok.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          have hWritten := u32Codec_canonical _ _ _ hU32
          have hWordEq : lenWord.toNat.toUInt32 = lenWord := by
            apply UInt32.toNat_inj.mp
            simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
            exact Nat.mod_eq_of_lt lenWord.toNat_lt
          refine ⟨by omega, ?_⟩
          rw [← List.take_append_drop wireMagicBytes bytes, hTake, hWritten, hWordEq,
            List.append_assoc]

theorem decodeFrameBytes_exact (payload suffix : List UInt8)
    (hBound : payload.length ≤ maxWirePayloadBytes) :
    decodeFrameBytes (encodeFrameBytes payload ++ suffix) = .ok (payload, suffix) := by
  have hLenExact : payload.length.toUInt32.toNat = payload.length := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    unfold maxWirePayloadBytes at hBound
    omega
  have hHdr := decodeFrameHeader_exact payload.length.toUInt32 (payload ++ suffix)
  rw [hLenExact] at hHdr
  have hNotOver : ¬ maxWirePayloadBytes < payload.length := by omega
  simp only [hNotOver, ↓reduceIte] at hHdr
  have hNotShort : ¬ (payload ++ suffix).length < payload.length := by simp
  unfold decodeFrameBytes encodeFrameBytes
  rw [List.append_assoc (wireMagic ++ u32Codec.encode payload.length.toUInt32) payload suffix]
  simp only [hHdr, bind, Except.bind, hNotShort, ↓reduceIte, List.take_left, List.drop_left]

theorem decodeFrameBytes_written (bytes payload rest : List UInt8)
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
    · rename_i hEnough
      simp only [Except.ok.injEq, Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl⟩ := decoded
      obtain ⟨hBound, hBytes⟩ := decodeFrameHeader_written bytes payloadLen tail hHdr
      have hTakeLen : (tail.take payloadLen).length = payloadLen := by
        rw [List.length_take]
        omega
      refine ⟨by omega, ?_⟩
      unfold encodeFrameBytes
      rw [hBytes, hTakeLen, List.append_assoc, List.append_assoc, List.take_append_drop,
        ← List.append_assoc]

theorem framedFormat_exact {α : Type} {inner : Format α} (hExact : inner.Exact)
    (hBounded : ∀ value, (inner.encode value).length ≤ maxWirePayloadBytes) :
    (framedFormat inner).Exact := by
  constructor
  · intro value suffix
    have hFrame := decodeFrameBytes_exact (inner.encode value) suffix (hBounded value)
    have hInner := hExact.lawful value []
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
          obtain ⟨_, hBytes⟩ := decodeFrameBytes_written bytes payload tail hFrame
          have hPayload := hExact.canonical payload val [] hInner
          rw [List.append_nil] at hPayload
          rw [hBytes, hPayload]
          rfl

theorem framedHostMessageFormat_exact (w : WireInterface) :
    (framedHostMessageFormat w).Exact :=
  framedFormat_exact (hostMessageFormat_exact w) (hostMessageFormat_payload_bounded w)

theorem framedHostMessageFormat_length_le (w : WireInterface) (msg : HostMessage w.iface) :
    ((framedHostMessageFormat w).encode msg).length ≤ maxWireFrameBytes := by
  have hP := hostMessageFormat_payload_bounded w msg
  have hF := encodeFrameBytes_length ((hostMessageFormat w).encode msg)
  show (encodeFrameBytes ((hostMessageFormat w).encode msg)).length ≤ maxWireFrameBytes
  rw [hF]
  unfold maxWireFrameBytes
  omega

theorem framedAgentMessageFormat_exact (w : WireInterface) :
    (framedAgentMessageFormat w).Exact :=
  framedFormat_exact (agentMessageFormat_exact w) (agentMessageFormat_payload_bounded w)

theorem framedAgentMessageFormat_length_le (w : WireInterface) (msg : AgentMessage w.iface) :
    ((framedAgentMessageFormat w).encode msg).length ≤ maxWireFrameBytes := by
  have hP := agentMessageFormat_payload_bounded w msg
  have hF := encodeFrameBytes_length ((agentMessageFormat w).encode msg)
  show (encodeFrameBytes ((agentMessageFormat w).encode msg)).length ≤ maxWireFrameBytes
  rw [hF]
  unfold maxWireFrameBytes
  omega

theorem framedOpeningMessageFormat_exact : framedOpeningMessageFormat.Exact :=
  framedFormat_exact openingMessageFormat_exact openingMessageFormat_payload_bounded

theorem framedOpeningMessageFormat_length_le (msg : OpeningMessage) :
    (framedOpeningMessageFormat.encode msg).length ≤ maxWireFrameBytes := by
  have hP := openingMessageFormat_payload_bounded msg
  have hF := encodeFrameBytes_length (openingMessageFormat.encode msg)
  show (encodeFrameBytes (openingMessageFormat.encode msg)).length ≤ maxWireFrameBytes
  rw [hF]
  unfold maxWireFrameBytes
  omega

theorem decodeFramedExact_roundtrip {α : Type} {inner : Format α} (hLawful : inner.Lawful)
    (value : α) (hBound : (inner.encode value).length ≤ maxWirePayloadBytes) :
    decodeFramedExact inner (encodeFrameBytes (inner.encode value)) = .ok value := by
  have hFrame := decodeFrameBytes_exact (inner.encode value) [] hBound
  rw [List.append_nil] at hFrame
  have hInner := hLawful value []
  rw [List.append_nil] at hInner
  have hNotOver : ¬ maxWirePayloadBytes < (inner.encode value).length := by omega
  simp only [decodeFramedExact, decodePayloadExact, hFrame, bind, Except.bind,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotOver, hInner]

theorem decodeFramedExact_canonical {α : Type} {inner : Format α} (hCanon : inner.Canonical)
    (frame : List UInt8) (value : α) (decoded : decodeFramedExact inner frame = .ok value) :
    frame = encodeFrameBytes (inner.encode value) ∧ frame.length ≤ maxWireFrameBytes := by
  unfold decodeFramedExact at decoded
  cases hFrame : decodeFrameBytes frame with
  | error e => simp [hFrame, bind, Except.bind] at decoded
  | ok found =>
    obtain ⟨payload, rest⟩ := found
    simp only [hFrame, bind, Except.bind] at decoded
    cases rest with
    | cons _ _ => simp at decoded
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at decoded
      unfold decodePayloadExact at decoded
      split at decoded
      · contradiction
      · cases hInner : inner.decode payload with
        | none => simp [hInner] at decoded
        | some parsed =>
          obtain ⟨v, rem⟩ := parsed
          cases rem with
          | cons _ _ => simp [hInner] at decoded
          | nil =>
            simp only [hInner, Except.ok.injEq] at decoded
            subst decoded
            obtain ⟨hBound, hFrameEq⟩ := decodeFrameBytes_written frame payload [] hFrame
            have hPayloadEq := hCanon payload v [] hInner
            rw [List.append_nil] at hPayloadEq hFrameEq
            refine ⟨by rw [hFrameEq, hPayloadEq], ?_⟩
            rw [hFrameEq, encodeFrameBytes_length]
            unfold maxWireFrameBytes
            omega

theorem decodeFrameHeader_rejects_short (bytes : List UInt8)
    (hShort : bytes.length < wireFrameHeaderBytes) :
    decodeFrameHeader bytes = .error .malformedFrame := by
  simp [decodeFrameHeader, hShort]

theorem decodeFrameHeader_rejects_badMagic (bytes : List UInt8)
    (hBad : bytes.take wireMagicBytes ≠ wireMagic) :
    decodeFrameHeader bytes = .error .malformedFrame := by
  unfold decodeFrameHeader
  by_cases hShort : bytes.length < wireFrameHeaderBytes
  · simp [hShort]
  · simp [hShort, hBad]

theorem decodeFrameHeader_rejects_oversized (lenWord : UInt32) (rest : List UInt8)
    (hOver : maxWirePayloadBytes < lenWord.toNat) :
    decodeFrameHeader (wireMagic ++ u32Codec.encode lenWord ++ rest) = .error .frameTooLarge := by
  rw [decodeFrameHeader_exact]
  simp [hOver]

theorem decodeFramedExact_rejects_oversized {α : Type} (inner : Format α) (payload : List UInt8)
    (hOver : maxWirePayloadBytes < payload.length) (hFit : payload.length < 2 ^ 32) :
    decodeFramedExact inner (encodeFrameBytes payload) = .error .frameTooLarge := by
  have hLenExact : payload.length.toUInt32.toNat = payload.length := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hFit
  have hHdr := decodeFrameHeader_rejects_oversized payload.length.toUInt32 payload
    (by rw [hLenExact]; exact hOver)
  unfold decodeFramedExact decodeFrameBytes encodeFrameBytes
  rw [hHdr]
  rfl

theorem decodeFramedExact_rejects_truncated {α : Type} (inner : Format α)
    (declaredLen : Nat) (tail : List UInt8)
    (hBound : declaredLen ≤ maxWirePayloadBytes) (hShort : tail.length < declaredLen) :
    decodeFramedExact inner (wireMagic ++ u32Codec.encode declaredLen.toUInt32 ++ tail) =
      .error .malformedFrame := by
  have hLenExact : declaredLen.toUInt32.toNat = declaredLen := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    unfold maxWirePayloadBytes at hBound
    omega
  have hHdr := decodeFrameHeader_exact declaredLen.toUInt32 tail
  rw [hLenExact] at hHdr
  have hNotOver : ¬ maxWirePayloadBytes < declaredLen := by omega
  simp only [hNotOver, ↓reduceIte] at hHdr
  unfold decodeFramedExact decodeFrameBytes
  rw [hHdr]
  simp only [bind, Except.bind, hShort, ↓reduceIte]

theorem decodeFramedExact_rejects_outerTrailing {α : Type} (inner : Format α)
    (payload extra : List UInt8) (hBound : payload.length ≤ maxWirePayloadBytes)
    (hNonEmpty : extra ≠ []) :
    decodeFramedExact inner (encodeFrameBytes payload ++ extra) = .error .trailingBytes := by
  have hFrame := decodeFrameBytes_exact payload extra hBound
  cases extra with
  | nil => exact absurd rfl hNonEmpty
  | cons _ _ =>
    unfold decodeFramedExact
    rw [hFrame]
    rfl

theorem decodeFramedExact_rejects_innerTrailing {α : Type} {inner : Format α}
    (hLawful : inner.Lawful) (value : α) (extra : List UInt8)
    (hBound : (inner.encode value ++ extra).length ≤ maxWirePayloadBytes)
    (hNonEmpty : extra ≠ []) :
    decodeFramedExact inner (encodeFrameBytes (inner.encode value ++ extra)) =
      .error .trailingBytes := by
  have hFrame := decodeFrameBytes_exact (inner.encode value ++ extra) [] hBound
  rw [List.append_nil] at hFrame
  have hInner := hLawful value extra
  have hNotOver : ¬ maxWirePayloadBytes < (inner.encode value ++ extra).length := by omega
  cases extra with
  | nil => exact absurd rfl hNonEmpty
  | cons _ _ =>
    unfold decodeFramedExact decodePayloadExact
    rw [hFrame]
    simp only [bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hNotOver, hInner]

theorem session_handshake_rejects_badVersion {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (h : Handshake)
    (hBad : h.version ≠ currentProtocolVersion) :
    Session.step ops .awaitingHandshake (.handshake h) = .error .unsupportedVersion := by
  simp [Session.step, hBad]

theorem session_handshake_rejects_interfaceMismatch {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (h : Handshake)
    (hVer : h.version = currentProtocolVersion) (hBad : h.wireInterface ≠ w) :
    Session.step ops .awaitingHandshake (.handshake h) = .error .interfaceMismatch := by
  simp [Session.step, hVer, hBad]

theorem session_handshake_activates {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (h : Handshake)
    (hVer : h.version = currentProtocolVersion) (hIface : h.wireInterface = w) :
    Session.step ops .awaitingHandshake (.handshake h) =
      .ok (.handshakeAck ⟨currentProtocolVersion, ops.agentId, ops.buildId, ops.envelope⟩,
        .active (ops.init h.seed) 0) := by
  simp [Session.step, hVer, hIface]

theorem session_requires_handshake {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (p : StepPercept w.iface) :
    Session.step ops .awaitingHandshake (.stepPercept p) = .error .handshakeRequired := rfl

theorem session_rejects_duplicate_handshake {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat) (h : Handshake) :
    Session.step ops (.active agent n) (.handshake h) = .error .unexpectedHandshake := rfl

theorem session_enforces_stepIndex {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat)
    (p : StepPercept w.iface) (hMismatch : p.stepIndex.toNat ≠ n) :
    Session.step ops (.active agent n) (.stepPercept p) = .error .stepIndexMismatch := by
  simp [Session.step, hMismatch]

theorem session_enforces_legalAction {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat)
    (p : StepPercept w.iface) (act : StepAction w.iface) (next : SessionPhase AgentState)
    (hOk : Session.step ops (.active agent n) (.stepPercept p) = .ok (.stepAction act, next)) :
    PolyAction.Legal p.percept.available act.action ∧
      act.stepIndex = p.stepIndex ∧
      p.stepIndex.toNat = n ∧
      next = .active (ops.step agent p.percept).2 (n + 1) := by
  unfold Session.step at hOk
  dsimp only at hOk
  split at hOk
  · contradiction
  · rename_i hMatch
    have hIdx : p.stepIndex.toNat = n := by simpa using hMatch
    split at hOk
    · rename_i hLegal
      simp only [Except.ok.injEq, Prod.mk.injEq, AgentMessage.stepAction.injEq] at hOk
      obtain ⟨rfl, rfl⟩ := hOk
      exact ⟨hLegal, rfl, hIdx, rfl⟩
    · contradiction

theorem session_rejects_illegalAction {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (agent : AgentState) (n : Nat)
    (p : StepPercept w.iface) (hIdx : p.stepIndex.toNat = n)
    (hIllegal : ¬ PolyAction.Legal p.percept.available (ops.step agent p.percept).1) :
    Session.step ops (.active agent n) (.stepPercept p) = .error .illegalAction := by
  unfold Session.step
  simp only [hIdx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold PolyAction.Legal at hIllegal
  simp [hIllegal]

theorem session_refuses_after_close {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (completed : Nat) (reason : CloseReason)
    (msg : HostMessage w.iface) :
    Session.step ops (.closed completed reason) msg = .error .sessionClosed := rfl

theorem session_handleFrame_rejects_invalid_before_step {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (phase : SessionPhase AgentState)
    (frame : List UInt8) (err : WireError)
    (hBad : decodeFramedHostMessage w frame = .error err) :
    Session.handleFrame ops phase frame = .error err := by
  unfold Session.handleFrame
  rw [hBad]
  rfl

theorem session_openPayload_rejects_stepPercept {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (rest : List UInt8)
    (hBound : (tagStepPercept :: rest).length ≤ maxWirePayloadBytes) :
    Session.openPayload factory (tagStepPercept :: rest) = .error .handshakeRequired := by
  have hNotOver : ¬ maxWirePayloadBytes < (tagStepPercept :: rest).length := by omega
  unfold Session.openPayload
  simp only [hNotOver, ↓reduceIte, beq_self_eq_true]

theorem conformance_canonicalRoundtrip_universal (w : WireInterface) (h : Handshake)
    (ack : HandshakeAck) (p : StepPercept w.iface) (a : StepAction w.iface)
    (c : SessionClose) :
    Conformance.checkCanonicalRoundtrip w h ack p a c = true := by
  have hHost : ∀ msg : HostMessage w.iface,
      (encodeFramedHostMessage w msg).length ≤ maxWireFrameBytes ∧
        decodeFramedHostMessage w (encodeFramedHostMessage w msg) = .ok msg := fun msg =>
    ⟨framedHostMessageFormat_length_le w msg,
      decodeFramedExact_roundtrip (hostMessageFormat_exact w).lawful msg
        (hostMessageFormat_payload_bounded w msg)⟩
  have hAgent : ∀ msg : AgentMessage w.iface,
      (encodeFramedAgentMessage w msg).length ≤ maxWireFrameBytes ∧
        decodeFramedAgentMessage w (encodeFramedAgentMessage w msg) = .ok msg := fun msg =>
    ⟨framedAgentMessageFormat_length_le w msg,
      decodeFramedExact_roundtrip (agentMessageFormat_exact w).lawful msg
        (agentMessageFormat_payload_bounded w msg)⟩
  simp [Conformance.checkCanonicalRoundtrip, Conformance.expectOk, hHost, hAgent]

theorem conformance_versionMismatch_universal (w : WireInterface) (badVersion : ProtocolVersion)
    (seed : UInt64) (hBad : badVersion ≠ currentProtocolVersion) :
    Conformance.checkVersionMismatchRejected w badVersion seed = true := by
  simp [Conformance.checkVersionMismatchRejected, Conformance.expectError,
    session_handshake_rejects_badVersion _ ⟨badVersion, w, seed⟩ hBad]

theorem conformance_handshakeBeforeStep_universal (w : WireInterface) (p : StepPercept w.iface) :
    Conformance.checkHandshakeBeforeStep w p = true := by
  simp [Conformance.checkHandshakeBeforeStep, session_requires_handshake]

theorem conformance_closedAfterClose_universal (w : WireInterface) (seed : UInt64)
    (c : SessionClose) (afterMsg : HostMessage w.iface) :
    Conformance.checkClosedAfterClose w seed c afterMsg = true := by
  simp [Conformance.checkClosedAfterClose, Session.step]

theorem conformance_tier0Suite_allPassed :
    Conformance.runTier0Suite.allPassed = true := by
  have hCanon := conformance_canonicalRoundtrip_universal Conformance.tier0Interface
    ⟨currentProtocolVersion, Conformance.tier0Interface, 7⟩
    ⟨currentProtocolVersion, Conformance.stubAgentId, Conformance.stubBuildId,
      Conformance.stubEnvelope⟩
    (Conformance.tier0Percept 0) ⟨0, ⟨1, by decide⟩⟩ ⟨0, .normal⟩
  have hVer := conformance_versionMismatch_universal Conformance.tier0Interface ⟨2, 0⟩ 7 (by decide)
  have hMal : Conformance.checkMalformedFramesRejected Conformance.tier0Interface
      ((hostMessageFormat Conformance.tier0Interface).encode (.close ⟨0, .normal⟩)) = true := by
    decide
  have hHbs := conformance_handshakeBeforeStep_universal Conformance.tier0Interface
    (Conformance.tier0Percept 0)
  have hFirst := Poly.ActionMask.firstLegal_allowed (Conformance.tier0Percept 0).percept.available
  have hIllegal :
      (Conformance.tier0Percept 0).percept.available.allowed[(⟨0, by decide⟩ :
        PolyAction Conformance.tier0Interface.iface)] = false := rfl
  have hMono : Conformance.checkStepIndexMonotonicity Conformance.tier0Interface 7
      (Conformance.tier0Percept 0) (Conformance.tier0Percept 0) = true := by
    simp only [Conformance.checkStepIndexMonotonicity, Session.step,
      Conformance.firstLegalStubOps, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hFirst]
    rfl
  have hStep0 : (Conformance.tier0Percept 0).stepIndex.toNat = 0 := rfl
  have hMask : Conformance.checkActionMaskEnforced Conformance.tier0Interface 7
      (Conformance.tier0Percept 0) ⟨0, by decide⟩ = true := by
    simp only [Conformance.checkActionMaskEnforced, Session.step,
      Conformance.constantActionStubOps, Conformance.firstLegalStubOps,
      hStep0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hIllegal, hFirst]
    rfl
  have hClose := conformance_closedAfterClose_universal Conformance.tier0Interface 7
    ⟨0, .normal⟩ (.stepPercept (Conformance.tier0Percept 0))
  simp only [Conformance.runTier0Suite, Conformance.ConformanceReport.allPassed,
    hCanon, hVer, hMal, hHbs, hMono, hMask, hClose, Bool.and_self]

end AcornVerif.WireCodec
