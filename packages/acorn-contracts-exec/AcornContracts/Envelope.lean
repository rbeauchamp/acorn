module

public import AcornContracts.Format

@[expose] public section

namespace Acorn.Checkpoint

def envelopeMagicWord : UInt64 := 0x313030564e454341

def envelopeMagicBytes : Nat := 8

def envelopeHeaderBytes : Nat := 24

theorem envelopeMagic_bytes :
    u64Codec.encode envelopeMagicWord = [65, 67, 69, 78, 86, 48, 48, 49] := by
  decide

structure EnvelopeHeader where
  version : UInt32
  schemaTag : UInt64
  payloadLength : UInt32
  deriving DecidableEq, Repr

structure EnvelopeSpec where
  version : UInt32
  schemaTag : UInt64
  maxPayloadBytes : Nat
  maxPayloadFits : maxPayloadBytes < 2 ^ 32
  deriving DecidableEq

structure AdmittedEnvelopeHeader (spec : EnvelopeSpec) where
  payloadLength : UInt32
  lengthBounded : payloadLength.toNat ≤ spec.maxPayloadBytes
  deriving DecidableEq

structure Envelope (spec : EnvelopeSpec) where
  payload : List UInt8
  payloadBounded : payload.length ≤ spec.maxPayloadBytes
  deriving DecidableEq

inductive EnvelopeError where
  | truncatedHeader
  | invalidMagic
  | unsupportedVersion
  | schemaMismatch
  | payloadTooLarge
  | truncatedPayload
  | invalidPayload
  | trailingBytes
  deriving DecidableEq, Repr

def envelopeMagicFormat : Format Unit :=
  u64Codec.format.filterMap
    (fun word => if word = envelopeMagicWord then some () else none)
    (fun _ => envelopeMagicWord)

def envelopeMagicFormat_boundedExact : envelopeMagicFormat.BoundedExact :=
  Format.filterMap_boundedExact
    (Format.ofCodecBounded u64Codec_boundedCanonical)
    (fun value => by cases value; simp)
    (fun raw value built => by
      by_cases h : raw = envelopeMagicWord
      · subst h
        simp only [↓reduceIte] at built
        cases built
        rfl
      · simp [h] at built)

def envelopeHeaderFormat : Format EnvelopeHeader :=
  (envelopeMagicFormat.pair
    (u32Codec.format.pair (u64Codec.format.pair u32Codec.format))).map
    (fun raw => ⟨raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun header => ((), (header.version, (header.schemaTag, header.payloadLength))))

def envelopeHeaderFormat_boundedExact : envelopeHeaderFormat.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact envelopeMagicFormat_boundedExact
      (Format.pair_boundedExact
        (Format.ofCodecBounded u32Codec_boundedCanonical)
        (Format.pair_boundedExact
          (Format.ofCodecBounded u64Codec_boundedCanonical)
          (Format.ofCodecBounded u32Codec_boundedCanonical))))
    (fun header => by cases header; rfl)
    (fun raw => by
      rcases raw with ⟨u, v, t, l⟩
      cases u
      rfl)

theorem envelopeHeaderFormat_encode_length (header : EnvelopeHeader) :
    (envelopeHeaderFormat.encode header).length = envelopeHeaderBytes := by
  simp only [envelopeHeaderFormat, Format.map, Format.filterMap, Format.pair, envelopeMagicFormat,
    Codec.format, List.length_append, Codec.u64Codec_length, Codec.u32Codec_length,
    envelopeHeaderBytes]

def admitEnvelopeHeader (spec : EnvelopeSpec) (header : EnvelopeHeader) :
    Option (AdmittedEnvelopeHeader spec) :=
  if header.version = spec.version then
    if header.schemaTag = spec.schemaTag then
      if h : header.payloadLength.toNat ≤ spec.maxPayloadBytes then
        some ⟨header.payloadLength, h⟩
      else none
    else none
  else none

def admittedEnvelopeHeaderFormat (spec : EnvelopeSpec) : Format (AdmittedEnvelopeHeader spec) :=
  envelopeHeaderFormat.filterMap
    (admitEnvelopeHeader spec)
    (fun header => ⟨spec.version, spec.schemaTag, header.payloadLength⟩)

def admittedEnvelopeHeaderFormat_boundedExact (spec : EnvelopeSpec) :
    (admittedEnvelopeHeaderFormat spec).BoundedExact :=
  Format.filterMap_boundedExact
    envelopeHeaderFormat_boundedExact
    (fun header => by
      simp [admitEnvelopeHeader, header.lengthBounded])
    (fun raw header built => by
      unfold admitEnvelopeHeader at built
      split at built
      · rename_i hVer
        split at built
        · rename_i hTag
          split at built
          · cases built
            cases raw
            simp only [EnvelopeHeader.mk.injEq] at hVer hTag ⊢
            exact ⟨hVer.symm, hTag.symm, trivial⟩
          · contradiction
        · contradiction
      · contradiction)

theorem admittedEnvelopeHeaderFormat_encode_length (spec : EnvelopeSpec)
    (header : AdmittedEnvelopeHeader spec) :
    ((admittedEnvelopeHeaderFormat spec).encode header).length = envelopeHeaderBytes :=
  envelopeHeaderFormat_encode_length ⟨spec.version, spec.schemaTag, header.payloadLength⟩

private theorem flatMap_byte_encode :
    ∀ bytes : List UInt8, bytes.flatMap Format.byte.encode = bytes
  | [] => rfl
  | head :: tail => by
    show head :: tail.flatMap Format.byte.encode = head :: tail
    rw [flatMap_byte_encode tail]

def envelopeFormat (spec : EnvelopeSpec) : Format (Envelope spec) where
  encode env :=
    let header : AdmittedEnvelopeHeader spec :=
      ⟨env.payload.length.toUInt32, by
        have hFits := Nat.lt_of_le_of_lt env.payloadBounded spec.maxPayloadFits
        have hMod : env.payload.length.toUInt32.toNat = env.payload.length := by
          simp only [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' hFits]
        rw [hMod]
        exact env.payloadBounded⟩
    (admittedEnvelopeHeaderFormat spec).encode header ++ env.payload
  decode bytes := do
    let (header, rest) ← (admittedEnvelopeHeaderFormat spec).decode bytes
    match hDec : Format.decodeInto Format.byte header.payloadLength.toNat rest [] with
    | none => none
    | some (payload, tail) =>
      have hLen : payload.length = header.payloadLength.toNat := by
        simpa using Format.decodeInto_length Format.byte header.payloadLength.toNat rest [] payload
          tail hDec
      some (⟨payload, hLen ▸ header.lengthBounded⟩, tail)

theorem envelopeFormat_exact (spec : EnvelopeSpec) : (envelopeFormat spec).Exact := by
  have hHdr := (admittedEnvelopeHeaderFormat_boundedExact spec).exact
  constructor
  · intro env suffix
    have hFits := Nat.lt_of_le_of_lt env.payloadBounded spec.maxPayloadFits
    have hMod : env.payload.length.toUInt32.toNat = env.payload.length := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' hFits]
    have hPayload := Format.decodeInto_lawful Format.byte_exact.lawful env.payload suffix []
    rw [flatMap_byte_encode, List.reverse_nil, List.nil_append] at hPayload
    simp only [envelopeFormat, List.append_assoc, hHdr.lawful, bind, Option.bind]
    split <;> rename_i res
    · rw [hMod, hPayload] at res
      contradiction
    · rw [hMod, hPayload] at res
      cases res
      cases env
      rfl
  · intro bytes env rest hDec
    simp only [envelopeFormat] at hDec
    cases h1 : (admittedEnvelopeHeaderFormat spec).decode bytes with
    | none => simp [h1] at hDec
    | some found =>
      obtain ⟨header, mid⟩ := found
      simp only [h1, bind, Option.bind] at hDec
      split at hDec
      · contradiction
      · rename_i payload tail h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hDec
        obtain ⟨rfl, rfl⟩ := hDec
        have hLen : payload.length = header.payloadLength.toNat := by
          simpa using Format.decodeInto_length Format.byte header.payloadLength.toNat mid [] payload
            tail h2
        obtain ⟨read, hRead, hMid⟩ := Format.decodeInto_written Format.byte_exact.canonical
          header.payloadLength.toNat mid [] payload tail h2
        simp only [List.reverse_nil, List.nil_append] at hRead
        subst hRead
        rw [flatMap_byte_encode] at hMid
        have hHdrBytes := hHdr.canonical bytes header mid h1
        have hWord : payload.length.toUInt32 = header.payloadLength := by
          apply UInt32.toNat_inj.mp
          have hSmall : payload.length < 2 ^ 32 :=
            Nat.lt_of_le_of_lt (hLen ▸ header.lengthBounded) spec.maxPayloadFits
          simpa [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' hSmall] using hLen
        have hHeaderEq :
            (⟨payload.length.toUInt32, by
              have hSmall := Nat.lt_of_le_of_lt (hLen ▸ header.lengthBounded) spec.maxPayloadFits
              have hMod : payload.length.toUInt32.toNat = payload.length := by
                simp only [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' hSmall]
              rw [hMod]
              exact hLen ▸ header.lengthBounded⟩ : AdmittedEnvelopeHeader spec) = header := by
          cases header
          simp only [AdmittedEnvelopeHeader.mk.injEq]
          exact hWord
        calc
          bytes = (admittedEnvelopeHeaderFormat spec).encode header ++ mid := hHdrBytes
          _ = (admittedEnvelopeHeaderFormat spec).encode header ++ (payload ++ tail) := by rw [hMid]
          _ = ((admittedEnvelopeHeaderFormat spec).encode header ++ payload) ++ tail :=
            (List.append_assoc _ _ _).symm
          _ = (envelopeFormat spec).encode ⟨payload, hLen ▸ header.lengthBounded⟩ ++ tail := by
            simp only [envelopeFormat, hHeaderEq]

def envelopeFormat_boundedExact (spec : EnvelopeSpec) : (envelopeFormat spec).BoundedExact where
  exact := envelopeFormat_exact spec
  bounds := CodecResourceBounds.framed envelopeHeaderBytes
    (CodecResourceBounds.boundedVariable spec.maxPayloadBytes)
  encodedBounded env := by
    have hLen := admittedEnvelopeHeaderFormat_encode_length spec
      ⟨env.payload.length.toUInt32, by
        have hFits := Nat.lt_of_le_of_lt env.payloadBounded spec.maxPayloadFits
        have hMod : env.payload.length.toUInt32.toNat = env.payload.length := by
          simp only [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' hFits]
        rw [hMod]
        exact env.payloadBounded⟩
    have hPay := env.payloadBounded
    simp only [envelopeFormat, List.length_append, hLen, CodecResourceBounds.framed,
      CodecResourceBounds.pair, CodecResourceBounds.fixedBytes, CodecResourceBounds.wrap,
      CodecResourceBounds.boundedVariable]
    omega

def taggedFormat {α : Type} (spec : EnvelopeSpec) (inner : Format α) : Format α where
  encode value :=
    let payload := inner.encode value
    envelopeHeaderFormat.encode ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩ ++ payload
  decode bytes := do
    let (env, rest) ← (envelopeFormat spec).decode bytes
    match inner.decode env.payload with
    | some (value, []) => some (value, rest)
    | _ => none

theorem taggedFormat_exact {α : Type} (spec : EnvelopeSpec) {inner : Format α}
    (be : inner.BoundedExact) (fits : be.bounds.maxBytes ≤ spec.maxPayloadBytes) :
    (taggedFormat spec inner).Exact := by
  have hEnv := envelopeFormat_exact spec
  constructor
  · intro value suffix
    have hPayBounded : (inner.encode value).length ≤ spec.maxPayloadBytes :=
      Nat.le_trans (be.encodedBounded value) fits
    let env : Envelope spec := ⟨inner.encode value, hPayBounded⟩
    have hEncEq : (taggedFormat spec inner).encode value = (envelopeFormat spec).encode env := rfl
    have hInner : inner.decode (inner.encode value) = some (value, []) := by
      simpa using be.exact.lawful value []
    rw [hEncEq]
    simp only [taggedFormat, hEnv.lawful env suffix, bind, Option.bind, env, hInner]
  · intro bytes value rest hDec
    simp only [taggedFormat] at hDec
    cases h1 : (envelopeFormat spec).decode bytes with
    | none => simp [h1] at hDec
    | some found =>
      obtain ⟨env, tail⟩ := found
      simp only [h1, bind, Option.bind] at hDec
      cases h2 : inner.decode env.payload with
      | none => simp [h2] at hDec
      | some innerFound =>
        obtain ⟨decodedVal, innerRest⟩ := innerFound
        cases innerRest with
        | nil =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at hDec
          obtain ⟨rfl, rfl⟩ := hDec
          have hPayEq : env.payload = inner.encode decodedVal := by
            simpa using be.exact.canonical env.payload decodedVal [] h2
          have hBytesEq := hEnv.canonical bytes env tail h1
          have hEncEq : (envelopeFormat spec).encode env =
              (taggedFormat spec inner).encode decodedVal := by
            simp only [envelopeFormat, taggedFormat, admittedEnvelopeHeaderFormat,
              Format.filterMap, hPayEq]
          rw [hBytesEq, hEncEq]
        | cons _ _ =>
          simp [h2] at hDec

def taggedFormat_boundedExact {α : Type} (spec : EnvelopeSpec) {inner : Format α}
    (be : inner.BoundedExact) (fits : be.bounds.maxBytes ≤ spec.maxPayloadBytes) :
    (taggedFormat spec inner).BoundedExact where
  exact := taggedFormat_exact spec be fits
  bounds := CodecResourceBounds.framed envelopeHeaderBytes be.bounds
  encodedBounded value := by
    have hHdr := envelopeHeaderFormat_encode_length
      ⟨spec.version, spec.schemaTag, (inner.encode value).length.toUInt32⟩
    have hPay := be.encodedBounded value
    simp only [taggedFormat, List.length_append, hHdr, CodecResourceBounds.framed,
      CodecResourceBounds.pair, CodecResourceBounds.fixedBytes, CodecResourceBounds.wrap]
    omega

def decodeEnvelopeHeader (spec : EnvelopeSpec) (bytes : List UInt8) :
    Except EnvelopeError (AdmittedEnvelopeHeader spec × List UInt8) :=
  match u64Codec.decode bytes with
  | none => .error .truncatedHeader
  | some (magic, r1) =>
    if magic = envelopeMagicWord then
      match u32Codec.decode r1 with
      | none => .error .truncatedHeader
      | some (ver, r2) =>
        if ver = spec.version then
          match u64Codec.decode r2 with
          | none => .error .truncatedHeader
          | some (tag, r3) =>
            if tag = spec.schemaTag then
              match u32Codec.decode r3 with
              | none => .error .truncatedHeader
              | some (len, r4) =>
                if h : len.toNat ≤ spec.maxPayloadBytes then
                  .ok (⟨len, h⟩, r4)
                else
                  .error .payloadTooLarge
            else
              .error .schemaMismatch
        else
          .error .unsupportedVersion
    else
      .error .invalidMagic

def decodeEnvelopeBytes (spec : EnvelopeSpec) (bytes : List UInt8) :
    Except EnvelopeError (Envelope spec × List UInt8) := do
  let (header, rest) ← decodeEnvelopeHeader spec bytes
  match hDec : Format.decodeInto Format.byte header.payloadLength.toNat rest [] with
  | none => .error .truncatedPayload
  | some (payload, tail) =>
    have hLen : payload.length = header.payloadLength.toNat := by
      simpa using Format.decodeInto_length Format.byte header.payloadLength.toNat rest [] payload
        tail hDec
    .ok (⟨payload, hLen ▸ header.lengthBounded⟩, tail)

def decodeEnvelopePayloadExact {α : Type} (inner : Format α) (payload : List UInt8) :
    Except EnvelopeError α :=
  match inner.decode payload with
  | none => .error .invalidPayload
  | some (value, []) => .ok value
  | some (_, _ :: _) => .error .trailingBytes

def encodeEnvelope {α : Type} (spec : EnvelopeSpec) (inner : Format α) (value : α) : List UInt8 :=
  (taggedFormat spec inner).encode value

def decodeEnvelopeExact {α : Type} (spec : EnvelopeSpec) (inner : Format α) (bytes : List UInt8) :
    Except EnvelopeError α := do
  let (env, rest) ← decodeEnvelopeBytes spec bytes
  if rest.isEmpty then
    decodeEnvelopePayloadExact inner env.payload
  else
    .error .trailingBytes

theorem decodeEnvelopeHeader_ok_iff (spec : EnvelopeSpec) (bytes : List UInt8)
    (header : AdmittedEnvelopeHeader spec) (rest : List UInt8) :
    decodeEnvelopeHeader spec bytes = .ok (header, rest) ↔
      (admittedEnvelopeHeaderFormat spec).decode bytes = some (header, rest) := by
  unfold decodeEnvelopeHeader admittedEnvelopeHeaderFormat envelopeHeaderFormat envelopeMagicFormat
    admitEnvelopeHeader
  simp only [Format.filterMap, Format.map, Format.pair, Codec.format, bind, Option.bind]
  cases h1 : u64Codec.decode bytes with
  | none => simp
  | some p1 =>
    obtain ⟨magic, r1⟩ := p1
    by_cases hM : magic = envelopeMagicWord
    · simp only [hM, ↓reduceIte]
      cases h2 : u32Codec.decode r1 with
      | none => simp
      | some p2 =>
        obtain ⟨ver, r2⟩ := p2
        by_cases hV : ver = spec.version
        · simp only [hV, ↓reduceIte]
          cases h3 : u64Codec.decode r2 with
          | none => simp
          | some p3 =>
            obtain ⟨tag, r3⟩ := p3
            by_cases hT : tag = spec.schemaTag
            · simp only [hT, ↓reduceIte]
              cases h4 : u32Codec.decode r3 with
              | none => simp
              | some p4 =>
                obtain ⟨len, r4⟩ := p4
                by_cases hL : len.toNat ≤ spec.maxPayloadBytes <;> simp [hL]
            · simp only [hT, ↓reduceIte]
              cases h4 : u32Codec.decode r3 <;> simp [hT]
        · simp only [hV, ↓reduceIte]
          cases h3 : u64Codec.decode r2 with
          | none => simp
          | some p3 =>
            cases h4 : u32Codec.decode p3.2 with
            | none => simp [h4]
            | some _ => simp [h4, hV]
    · simp [hM]

theorem decodeEnvelopeBytes_ok_iff (spec : EnvelopeSpec) (bytes : List UInt8)
    (env : Envelope spec) (rest : List UInt8) :
    decodeEnvelopeBytes spec bytes = .ok (env, rest) ↔
      (envelopeFormat spec).decode bytes = some (env, rest) := by
  unfold decodeEnvelopeBytes envelopeFormat
  cases hH : decodeEnvelopeHeader spec bytes with
  | error err =>
    have hNone : (admittedEnvelopeHeaderFormat spec).decode bytes = none := by
      cases hF : (admittedEnvelopeHeaderFormat spec).decode bytes with
      | none => rfl
      | some found =>
        have hOk := (decodeEnvelopeHeader_ok_iff spec bytes found.1 found.2).mpr hF
        rw [hH] at hOk
        contradiction
    simp [hNone, bind, Except.bind, Option.bind]
  | ok found =>
    obtain ⟨header, mid⟩ := found
    have hSome := (decodeEnvelopeHeader_ok_iff spec bytes header mid).mp hH
    simp only [hSome, bind, Except.bind, Option.bind]
    split <;> simp

theorem decodeEnvelopeExact_ok_iff {α : Type} (spec : EnvelopeSpec) (inner : Format α)
    (bytes : List UInt8) (value : α) :
    decodeEnvelopeExact spec inner bytes = .ok value ↔
      (taggedFormat spec inner).decode bytes = some (value, []) := by
  unfold decodeEnvelopeExact taggedFormat
  cases hE : decodeEnvelopeBytes spec bytes with
  | error err =>
    have hNone : (envelopeFormat spec).decode bytes = none := by
      cases hF : (envelopeFormat spec).decode bytes with
      | none => rfl
      | some found =>
        have hOk := (decodeEnvelopeBytes_ok_iff spec bytes found.1 found.2).mpr hF
        rw [hE] at hOk
        contradiction
    simp [hNone, bind, Except.bind, Option.bind]
  | ok found =>
    obtain ⟨env, rest⟩ := found
    have hSome := (decodeEnvelopeBytes_ok_iff spec bytes env rest).mp hE
    simp only [hSome, bind, Except.bind, Option.bind]
    cases rest with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, decodeEnvelopePayloadExact]
      cases inner.decode env.payload with
      | none => simp
      | some innerFound =>
        obtain ⟨decodedVal, tail⟩ := innerFound
        cases tail <;> simp
    | cons head tail =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      cases inner.decode env.payload with
      | none => simp
      | some innerFound =>
        obtain ⟨_, innerTail⟩ := innerFound
        cases innerTail <;> simp

theorem decodeEnvelopeExact_roundtrip {α : Type} (spec : EnvelopeSpec) {inner : Format α}
    (be : inner.BoundedExact) (fits : be.bounds.maxBytes ≤ spec.maxPayloadBytes) (value : α) :
    decodeEnvelopeExact spec inner (encodeEnvelope spec inner value) = .ok value := by
  rw [decodeEnvelopeExact_ok_iff]
  have hLaw := (taggedFormat_exact spec be fits).lawful value []
  simpa [encodeEnvelope] using hLaw

theorem decodeEnvelopeExact_canonical {α : Type} (spec : EnvelopeSpec) {inner : Format α}
    (be : inner.BoundedExact) (fits : be.bounds.maxBytes ≤ spec.maxPayloadBytes)
    (bytes : List UInt8) (value : α)
    (decoded : decodeEnvelopeExact spec inner bytes = .ok value) :
    bytes = encodeEnvelope spec inner value := by
  have hSome := (decodeEnvelopeExact_ok_iff spec inner bytes value).mp decoded
  have hCan := (taggedFormat_exact spec be fits).canonical bytes value [] hSome
  simpa [encodeEnvelope] using hCan

theorem decodeEnvelopeExact_rejects_badMagic {α : Type} (spec : EnvelopeSpec) (inner : Format α)
    (magic : UInt64) (rest : List UInt8) (hBad : magic ≠ envelopeMagicWord) :
    decodeEnvelopeExact spec inner (u64Codec.encode magic ++ rest) = .error .invalidMagic := by
  have hDec := u64Codec.roundtrip magic rest
  simp [decodeEnvelopeExact, decodeEnvelopeBytes, decodeEnvelopeHeader, hDec, hBad, bind,
    Except.bind]

theorem decodeEnvelopeExact_rejects_badVersion {α : Type} (spec : EnvelopeSpec) (inner : Format α)
    (version : UInt32) (rest : List UInt8) (hBad : version ≠ spec.version) :
    decodeEnvelopeExact spec inner
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion := by
  have hM := u64Codec.roundtrip envelopeMagicWord (u32Codec.encode version ++ rest)
  have hV := u32Codec.roundtrip version rest
  simp [decodeEnvelopeExact, decodeEnvelopeBytes, decodeEnvelopeHeader, List.append_assoc, hM, hV,
    hBad, bind, Except.bind]

theorem decodeEnvelopeExact_rejects_badSchemaTag {α : Type} (spec : EnvelopeSpec)
    (inner : Format α) (schemaTag : UInt64) (rest : List UInt8)
    (hBad : schemaTag ≠ spec.schemaTag) :
    decodeEnvelopeExact spec inner
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode spec.version ++
        u64Codec.encode schemaTag ++ rest) =
      .error .schemaMismatch := by
  have hM := u64Codec.roundtrip envelopeMagicWord
    (u32Codec.encode spec.version ++ (u64Codec.encode schemaTag ++ rest))
  have hV := u32Codec.roundtrip spec.version (u64Codec.encode schemaTag ++ rest)
  have hT := u64Codec.roundtrip schemaTag rest
  simp [decodeEnvelopeExact, decodeEnvelopeBytes, decodeEnvelopeHeader, List.append_assoc, hM, hV,
    hT, hBad, bind, Except.bind]

theorem decodeEnvelopeExact_rejects_oversizedPayload {α : Type} (spec : EnvelopeSpec)
    (inner : Format α) (payloadLen : UInt32) (rest : List UInt8)
    (hBig : spec.maxPayloadBytes < payloadLen.toNat) :
    decodeEnvelopeExact spec inner
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode spec.version ++
        u64Codec.encode spec.schemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge := by
  have hM := u64Codec.roundtrip envelopeMagicWord
    (u32Codec.encode spec.version ++
      (u64Codec.encode spec.schemaTag ++ (u32Codec.encode payloadLen ++ rest)))
  have hV := u32Codec.roundtrip spec.version
    (u64Codec.encode spec.schemaTag ++ (u32Codec.encode payloadLen ++ rest))
  have hT := u64Codec.roundtrip spec.schemaTag (u32Codec.encode payloadLen ++ rest)
  have hL := u32Codec.roundtrip payloadLen rest
  have hNotLe : ¬ payloadLen.toNat ≤ spec.maxPayloadBytes := by omega
  simp [decodeEnvelopeExact, decodeEnvelopeBytes, decodeEnvelopeHeader, List.append_assoc, hM, hV,
    hT, hL, hNotLe, bind, Except.bind]

theorem decodeEnvelopeExact_rejects_truncatedPayload {α : Type} (spec : EnvelopeSpec)
    (inner : Format α) (payloadLen : UInt32) (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ spec.maxPayloadBytes) (hShort : short.length < payloadLen.toNat) :
    decodeEnvelopeExact spec inner
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode spec.version ++
        u64Codec.encode spec.schemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload := by
  have hM := u64Codec.roundtrip envelopeMagicWord
    (u32Codec.encode spec.version ++
      (u64Codec.encode spec.schemaTag ++ (u32Codec.encode payloadLen ++ short)))
  have hV := u32Codec.roundtrip spec.version
    (u64Codec.encode spec.schemaTag ++ (u32Codec.encode payloadLen ++ short))
  have hT := u64Codec.roundtrip spec.schemaTag (u32Codec.encode payloadLen ++ short)
  have hL := u32Codec.roundtrip payloadLen short
  have hNone : Format.decodeInto Format.byte payloadLen.toNat short [] = none := by
    cases hD : Format.decodeInto Format.byte payloadLen.toNat short [] with
    | none => rfl
    | some found =>
      obtain ⟨read, hRead, hBytes⟩ :=
        Format.decodeInto_written Format.byte_exact.canonical payloadLen.toNat short [] found.1
          found.2 hD
      have hLen := Format.decodeInto_length Format.byte payloadLen.toNat short [] found.1 found.2 hD
      simp only [List.reverse_nil, List.nil_append] at hRead
      subst hRead
      rw [flatMap_byte_encode] at hBytes
      have hEq := congrArg List.length hBytes
      simp only [List.length_append, List.length_nil, Nat.zero_add] at hEq hLen
      omega
  have hBytes : decodeEnvelopeBytes spec
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode spec.version ++
        u64Codec.encode spec.schemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload := by
    simp only [decodeEnvelopeBytes, decodeEnvelopeHeader, List.append_assoc,
      hM, hV, hT, hL, hAdmit, ↓reduceIte, ↓reduceDIte, bind, Except.bind]
    split
    · rfl
    · rename_i payload tail hD
      rw [hNone] at hD
      contradiction
  simp only [decodeEnvelopeExact, hBytes, bind, Except.bind]

theorem decodeEnvelopeExact_rejects_trailingBytes {α : Type} (spec : EnvelopeSpec)
    {inner : Format α} (be : inner.BoundedExact) (fits : be.bounds.maxBytes ≤ spec.maxPayloadBytes)
    (value : α) (extra : List UInt8) (hNonempty : extra ≠ []) :
    decodeEnvelopeExact spec inner (encodeEnvelope spec inner value ++ extra) =
      .error .trailingBytes := by
  have hPayBounded : (inner.encode value).length ≤ spec.maxPayloadBytes :=
    Nat.le_trans (be.encodedBounded value) fits
  let env : Envelope spec := ⟨inner.encode value, hPayBounded⟩
  have hEncEq : encodeEnvelope spec inner value = (envelopeFormat spec).encode env := rfl
  have hFmt : (envelopeFormat spec).decode ((envelopeFormat spec).encode env ++ extra) =
      some (env, extra) :=
    (envelopeFormat_exact spec).lawful env extra
  have hBytes := (decodeEnvelopeBytes_ok_iff spec
    ((envelopeFormat spec).encode env ++ extra) env extra).mpr hFmt
  rw [hEncEq]
  cases extra with
  | nil => exact False.elim (hNonempty rfl)
  | cons head tail =>
    simp only [decodeEnvelopeExact, hBytes, bind, Except.bind, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte]

end Acorn.Checkpoint
