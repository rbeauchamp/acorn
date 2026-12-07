module

public import AcornContracts.Format
public import AcornContracts.Rng

@[expose] public section

namespace Acorn.Checkpoint

def envelopeMagicWord : UInt64 := 0x313030564e454341

def envelopeMagicBytes : Nat := 8

def envelopeHeaderBytes : Nat := 24

private theorem rotateLeft_injective_const (k : UInt64) (hk : k.toNat < 64) (left right : UInt64)
    (h : Rng.rotateLeft left k = Rng.rotateLeft right k) : left = right := by
  apply UInt64.toBitVec_inj.mp
  apply Word.rotate_injective (rotation := k.toNat) hk
  have hb := congrArg UInt64.toBitVec h
  rw [Rng.rotateLeft_toBitVec, Rng.rotateLeft_toBitVec, Nat.mod_eq_of_lt hk] at hb
  exact hb

private theorem hash2_inj_x (x₁ x₂ y seed : UInt64)
    (h : Rng.hash2 x₁ y seed = Rng.hash2 x₂ y seed) : x₁ = x₂ := by
  have hx := (Rng.hash2_eq_iff x₁ y seed x₂ seed).mp h
  rw [UInt64.xor_comm _ x₁, UInt64.xor_comm _ x₂] at hx
  exact Word.xor_word_injective x₁ x₂ (Rng.mix64 (seed ^^^ Rng.increment)) hx

private theorem hash2_inj_y (x y₁ y₂ seed : UInt64)
    (h : Rng.hash2 x y₁ seed = Rng.hash2 x y₂ seed) : y₁ = y₂ := by
  have h1 := Rng.mix64_injective _ _ (Rng.mix64_injective _ _ h)
  rw [UInt64.xor_comm _ (Rng.rotateLeft y₁ 32), UInt64.xor_comm _ (Rng.rotateLeft y₂ 32)] at h1
  exact rotateLeft_injective_const 32 (by decide) y₁ y₂ (Word.xor_word_injective _ _ _ h1)

private theorem hash3_inj_a (a₁ a₂ b c : UInt64)
    (h : Rng.hash3 a₁ b c = Rng.hash3 a₂ b c) : a₁ = a₂ := by
  have h1 := (Rng.hash3_eq_iff a₁ b a₂ b c).mp h
  exact Word.xor_word_injective a₁ a₂ Rng.increment
    (Rng.mix64_injective _ _ (Word.xor_word_injective _ _ b h1))

private theorem hash3_inj_b (a b₁ b₂ c : UInt64)
    (h : Rng.hash3 a b₁ c = Rng.hash3 a b₂ c) : b₁ = b₂ := by
  have h1 := (Rng.hash3_eq_iff a b₁ a b₂ c).mp h
  rw [UInt64.xor_comm _ b₁, UInt64.xor_comm _ b₂] at h1
  exact Word.xor_word_injective b₁ b₂ (Rng.mix64 (a ^^^ Rng.increment)) h1

private theorem hash3_inj_c (a b c₁ c₂ : UInt64)
    (h : Rng.hash3 a b c₁ = Rng.hash3 a b c₂) : c₁ = c₂ := by
  have h1 := Rng.mix64_injective _ _ h
  rw [UInt64.xor_comm _ (Rng.rotateLeft c₁ 17), UInt64.xor_comm _ (Rng.rotateLeft c₂ 17)] at h1
  exact rotateLeft_injective_const 17 (by decide) c₁ c₂ (Word.xor_word_injective _ _ _ h1)

def WireLayout.hash : WireLayout → UInt64
  | .unit => Rng.mix64 0x01
  | .byte => Rng.mix64 0x02
  | .word width => Rng.hash2 0x03 width.toUInt64 0x101
  | .u16 => Rng.mix64 0x04
  | .u32 => Rng.mix64 0x05
  | .u64 => Rng.mix64 0x06
  | .binary32 => Rng.mix64 0x07
  | .binary64 => Rng.mix64 0x08
  | .bool => Rng.mix64 0x09
  | .enum count => Rng.hash2 0x0a count.toUInt64 0x102
  | .fin width => Rng.hash2 0x0b width.toUInt64 0x103
  | .option elem => Rng.hash2 elem.hash 0x0c 0x104
  | .sum left right => Rng.hash3 0x0d left.hash right.hash
  | .pair left right => Rng.hash3 0x0e left.hash right.hash
  | .vector elem => Rng.hash2 elem.hash 0x0f 0x105
  | .boundedList elem => Rng.hash2 elem.hash 0x10 0x106
  | .naturalBounded extraDigits => Rng.hash2 0x11 extraDigits.toUInt64 0x107
  | .boundedBytes lenWidth => Rng.hash2 0x12 lenWidth.toUInt64 0x108
  | .tagged3 a b c => Rng.hash3 a.hash b.hash (Rng.hash2 c.hash 0x13 0x109)
  | .refine tag inner => Rng.hash3 0x14 tag inner.hash
  | .iso tag inner => Rng.hash3 0x15 tag inner.hash
  | .field tag inner => Rng.hash3 0x16 tag inner.hash
  | .range32 loBits hiBits inner =>
    Rng.hash3 0x17 ((loBits.toUInt64 <<< 32) ||| hiBits.toUInt64) inner.hash
  | .framed headerBytes familyId version inner =>
    Rng.hash3 (Rng.hash2 headerBytes.toUInt64 version.toUInt64 0x18) familyId inner.hash

inductive WireLayout.Ctx where
  | hole
  | option (parent : Ctx)
  | sumLeft (parent : Ctx) (right : WireLayout)
  | sumRight (left : WireLayout) (parent : Ctx)
  | pairLeft (parent : Ctx) (right : WireLayout)
  | pairRight (left : WireLayout) (parent : Ctx)
  | vector (parent : Ctx)
  | boundedList (parent : Ctx)
  | tagged3A (parent : Ctx) (b c : WireLayout)
  | tagged3B (a : WireLayout) (parent : Ctx) (c : WireLayout)
  | tagged3C (a b : WireLayout) (parent : Ctx)
  | refine (tag : UInt64) (parent : Ctx)
  | iso (tag : UInt64) (parent : Ctx)
  | field (tag : UInt64) (parent : Ctx)
  | range32 (loBits hiBits : UInt32) (parent : Ctx)
  | framed (headerBytes : Nat) (familyId : UInt64) (version : UInt32) (parent : Ctx)

def WireLayout.Ctx.fill : WireLayout.Ctx → WireLayout → WireLayout
  | .hole, x => x
  | .option p, x => .option (p.fill x)
  | .sumLeft p r, x => .sum (p.fill x) r
  | .sumRight l p, x => .sum l (p.fill x)
  | .pairLeft p r, x => .pair (p.fill x) r
  | .pairRight l p, x => .pair l (p.fill x)
  | .vector p, x => .vector (p.fill x)
  | .boundedList p, x => .boundedList (p.fill x)
  | .tagged3A p b c, x => .tagged3 (p.fill x) b c
  | .tagged3B a p c, x => .tagged3 a (p.fill x) c
  | .tagged3C a b p, x => .tagged3 a b (p.fill x)
  | .refine tag p, x => .refine tag (p.fill x)
  | .iso tag p, x => .iso tag (p.fill x)
  | .field tag p, x => .field tag (p.fill x)
  | .range32 lo hi p, x => .range32 lo hi (p.fill x)
  | .framed hb fid ver p, x => .framed hb fid ver (p.fill x)

theorem WireLayout.Ctx.hash_inj (ctx : WireLayout.Ctx) (x₁ x₂ : WireLayout)
    (hEq : (ctx.fill x₁).hash = (ctx.fill x₂).hash) : x₁.hash = x₂.hash := by
  induction ctx with
  | hole => exact hEq
  | option p ih => exact ih (hash2_inj_x _ _ _ _ hEq)
  | sumLeft p _ ih => exact ih (hash3_inj_b _ _ _ _ hEq)
  | sumRight _ p ih => exact ih (hash3_inj_c _ _ _ _ hEq)
  | pairLeft p _ ih => exact ih (hash3_inj_b _ _ _ _ hEq)
  | pairRight _ p ih => exact ih (hash3_inj_c _ _ _ _ hEq)
  | vector p ih => exact ih (hash2_inj_x _ _ _ _ hEq)
  | boundedList p ih => exact ih (hash2_inj_x _ _ _ _ hEq)
  | tagged3A p _ _ ih => exact ih (hash3_inj_a _ _ _ _ hEq)
  | tagged3B _ p _ ih => exact ih (hash3_inj_b _ _ _ _ hEq)
  | tagged3C _ _ p ih => exact ih (hash2_inj_x _ _ _ _ (hash3_inj_c _ _ _ _ hEq))
  | refine _ p ih => exact ih (hash3_inj_c _ _ _ _ hEq)
  | iso _ p ih => exact ih (hash3_inj_c _ _ _ _ hEq)
  | field _ p ih => exact ih (hash3_inj_c _ _ _ _ hEq)
  | range32 _ _ p ih => exact ih (hash3_inj_c _ _ _ _ hEq)
  | framed _ _ _ p ih => exact ih (hash3_inj_c _ _ _ _ hEq)

def schemaTagPreimage (familyId : UInt64) (version : UInt32) (layout : WireLayout) :
    List UInt8 :=
  u64Codec.encode familyId ++ u32Codec.encode version ++ layout.encode

def schemaTagOf (familyId : UInt64) (version : UInt32) (layout : WireLayout) : UInt64 :=
  Rng.hash3 familyId version.toUInt64 layout.hash

theorem schemaTagPreimage_injective (f₁ f₂ : UInt64) (v₁ v₂ : UInt32) (l₁ l₂ : WireLayout)
    (hEq : schemaTagPreimage f₁ v₁ l₁ = schemaTagPreimage f₂ v₂ l₂) :
    f₁ = f₂ ∧ v₁ = v₂ ∧ l₁ = l₂ := by
  unfold schemaTagPreimage at hEq
  rw [List.append_assoc, List.append_assoc] at hEq
  have h1 := u64Codec.roundtrip f₁ (u32Codec.encode v₁ ++ l₁.encode)
  have h2 := u64Codec.roundtrip f₂ (u32Codec.encode v₂ ++ l₂.encode)
  rw [hEq] at h1
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨hf, hRest⟩ := h2
  have h3 := u32Codec.roundtrip v₁ l₁.encode
  have h4 := u32Codec.roundtrip v₂ l₂.encode
  rw [hRest] at h3
  rw [h3] at h4
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨hv, hLay⟩ := h4
  exact ⟨hf, hv, WireLayout.encode_injective l₁ l₂ hLay⟩

theorem schemaTagOf_inj_familyId (f₁ f₂ : UInt64) (v : UInt32) (l : WireLayout)
    (hEq : schemaTagOf f₁ v l = schemaTagOf f₂ v l) : f₁ = f₂ :=
  hash3_inj_a f₁ f₂ v.toUInt64 l.hash hEq

theorem schemaTagOf_inj_version (f : UInt64) (v₁ v₂ : UInt32) (l : WireLayout)
    (hEq : schemaTagOf f v₁ l = schemaTagOf f v₂ l) : v₁ = v₂ := by
  have hU64 : v₁.toUInt64 = v₂.toUInt64 := hash3_inj_b f v₁.toUInt64 v₂.toUInt64 l.hash hEq
  apply UInt32.toNat_inj.mp
  have hNat := congrArg UInt64.toNat hU64
  simpa only [UInt32.toNat_toUInt64] using hNat

theorem schemaTagOf_inj_layoutHash (f : UInt64) (v : UInt32) (l₁ l₂ : WireLayout)
    (hEq : schemaTagOf f v l₁ = schemaTagOf f v l₂) : l₁.hash = l₂.hash :=
  hash3_inj_c f v.toUInt64 l₁.hash l₂.hash hEq

theorem schemaTagOf_ctx_ne (f : UInt64) (v : UInt32) (ctx : WireLayout.Ctx)
    (x₁ x₂ : WireLayout) (hNe : x₁.hash ≠ x₂.hash) :
    schemaTagOf f v (ctx.fill x₁) ≠ schemaTagOf f v (ctx.fill x₂) :=
  fun hEq => hNe (ctx.hash_inj x₁ x₂ (schemaTagOf_inj_layoutHash f v _ _ hEq))

theorem envelopeMagic_bytes :
    u64Codec.encode envelopeMagicWord = [65, 67, 69, 78, 86, 48, 48, 49] := by
  decide

def WireLayout.SpecHash (p : WireLayout → Prop) (h : UInt64) : Prop :=
  ∃ l, p = WireLayout.exact l ∧ l.hash = h

theorem WireLayout.SpecHash.of_exact {l : WireLayout} {h : UInt64} (hh : l.hash = h) :
    WireLayout.SpecHash (WireLayout.exact l) h :=
  ⟨l, rfl, hh⟩

theorem WireLayout.SpecHash.of_eq {p : WireLayout → Prop} {h₁ h₂ : UInt64}
    (hp : WireLayout.SpecHash p h₁) (heq : h₁ = h₂) : WireLayout.SpecHash p h₂ :=
  heq ▸ hp

theorem WireLayout.SpecHash.map1_field (tag : UInt64) {p : WireLayout → Prop} {h : UInt64}
    (hp : WireLayout.SpecHash p h) :
    WireLayout.SpecHash (WireLayout.map1 (.field tag) p) (Rng.hash3 0x16 tag h) := by
  obtain ⟨l, rfl, hl⟩ := hp
  exact ⟨.field tag l, WireLayout.map1_exact (.field tag) l, by simp only [WireLayout.hash, hl]⟩

theorem WireLayout.SpecHash.map1_vector {p : WireLayout → Prop} {h : UInt64}
    (hp : WireLayout.SpecHash p h) :
    WireLayout.SpecHash (WireLayout.map1 .vector p) (Rng.hash2 h 0x0f 0x105) := by
  obtain ⟨l, rfl, hl⟩ := hp
  exact ⟨.vector l, WireLayout.map1_exact .vector l, by simp only [WireLayout.hash, hl]⟩

theorem WireLayout.SpecHash.map1_option {p : WireLayout → Prop} {h : UInt64}
    (hp : WireLayout.SpecHash p h) :
    WireLayout.SpecHash (WireLayout.map1 .option p) (Rng.hash2 h 0x0c 0x104) := by
  obtain ⟨l, rfl, hl⟩ := hp
  exact ⟨.option l, WireLayout.map1_exact .option l, by simp only [WireLayout.hash, hl]⟩

theorem WireLayout.SpecHash.map1_iso (tag : UInt64) {p : WireLayout → Prop} {h : UInt64}
    (hp : WireLayout.SpecHash p h) :
    WireLayout.SpecHash (WireLayout.map1 (.iso tag) p) (Rng.hash3 0x15 tag h) := by
  obtain ⟨l, rfl, hl⟩ := hp
  exact ⟨.iso tag l, WireLayout.map1_exact (.iso tag) l, by simp only [WireLayout.hash, hl]⟩

theorem WireLayout.SpecHash.map1_refine (tag : UInt64) {p : WireLayout → Prop} {h : UInt64}
    (hp : WireLayout.SpecHash p h) :
    WireLayout.SpecHash (WireLayout.map1 (.refine tag) p) (Rng.hash3 0x14 tag h) := by
  obtain ⟨l, rfl, hl⟩ := hp
  exact ⟨.refine tag l, WireLayout.map1_exact (.refine tag) l, by simp only [WireLayout.hash, hl]⟩

theorem WireLayout.SpecHash.map2_pair {p q : WireLayout → Prop} {hp hq : UInt64}
    (h1 : WireLayout.SpecHash p hp) (h2 : WireLayout.SpecHash q hq) :
    WireLayout.SpecHash (WireLayout.map2 .pair p q) (Rng.hash3 0x0e hp hq) := by
  obtain ⟨lp, rfl, hlp⟩ := h1
  obtain ⟨lq, rfl, hlq⟩ := h2
  exact ⟨.pair lp lq, WireLayout.map2_exact .pair lp lq, by simp only [WireLayout.hash, hlp, hlq]⟩

theorem WireLayout.SpecHash.toLayoutExact {p : WireLayout → Prop} {h : UInt64}
    (familyId : UInt64) (version : UInt32) (tag : UInt64) (hp : WireLayout.SpecHash p h)
    (hTag : tag = Rng.hash3 familyId version.toUInt64 h) :
    ∃ l, p = WireLayout.exact l ∧ tag = schemaTagOf familyId version l := by
  obtain ⟨l, rfl, hl⟩ := hp
  exact ⟨l, rfl, by unfold schemaTagOf; rw [hl]; exact hTag⟩

structure EnvelopeHeader where
  version : UInt32
  schemaTag : UInt64
  payloadLength : UInt32
  deriving DecidableEq, Repr

structure EnvelopeSpec where
  familyId : UInt64
  version : UInt32
  schemaTag : UInt64
  layout : WireLayout → Prop
  layoutExact : ∃ l, layout = WireLayout.exact l ∧ schemaTag = schemaTagOf familyId version l
  maxPayloadBytes : Nat
  maxPayloadFits : maxPayloadBytes < 2 ^ 32

theorem EnvelopeSpec.schemaTag_eq_of_layout {α : Type} (spec : EnvelopeSpec)
    {inner : Format α} (be : inner.BoundedExact) (l : WireLayout)
    (hBe : be.layout = WireLayout.exact l) (hLayout : spec.layout = be.layout) :
    spec.schemaTag = schemaTagOf spec.familyId spec.version l := by
  obtain ⟨l₀, hEq, hTag⟩ := spec.layoutExact
  have hSame : l₀ = l := WireLayout.exact_injective (hEq.symm.trans (hLayout.trans hBe))
  exact hSame ▸ hTag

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
  layout := WireLayout.map1 (.framed envelopeHeaderBytes spec.familyId spec.version) spec.layout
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
    spec.layout = be.layout → (taggedFormat spec inner).BoundedExact := fun _ =>
  { exact := taggedFormat_exact spec be fits
    bounds := CodecResourceBounds.framed envelopeHeaderBytes be.bounds
    layout := WireLayout.map1 (.framed envelopeHeaderBytes spec.familyId spec.version) be.layout
    encodedBounded := fun value => by
      have hHdr := envelopeHeaderFormat_encode_length
        ⟨spec.version, spec.schemaTag, (inner.encode value).length.toUInt32⟩
      have hPay := be.encodedBounded value
      simp only [taggedFormat, List.length_append, hHdr, CodecResourceBounds.framed,
        CodecResourceBounds.pair, CodecResourceBounds.fixedBytes, CodecResourceBounds.wrap]
      omega }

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

theorem decodeEnvelopeExact_rejects_stale_spec {α : Type} (current stale : EnvelopeSpec)
    (inner : Format α) (payloadLen : UInt32) (payload : List UInt8)
    (hDiff : stale.version ≠ current.version ∨ stale.schemaTag ≠ current.schemaTag) :
    decodeEnvelopeExact current inner
      (envelopeHeaderFormat.encode ⟨stale.version, stale.schemaTag, payloadLen⟩ ++ payload) =
      if stale.version ≠ current.version then .error .unsupportedVersion
      else .error .schemaMismatch := by
  have hEnc :
      envelopeHeaderFormat.encode ⟨stale.version, stale.schemaTag, payloadLen⟩ ++ payload =
        u64Codec.encode envelopeMagicWord ++ u32Codec.encode stale.version ++
          (u64Codec.encode stale.schemaTag ++ (u32Codec.encode payloadLen ++ payload)) := by
    simp only [envelopeHeaderFormat, Format.map, Format.filterMap, Format.pair,
      envelopeMagicFormat, Codec.format, List.append_assoc]
  rw [hEnc]
  by_cases hVer : stale.version ≠ current.version
  · rw [ite_eq_left hVer]
    exact decodeEnvelopeExact_rejects_badVersion current inner stale.version
      (u64Codec.encode stale.schemaTag ++ (u32Codec.encode payloadLen ++ payload)) hVer
  · have hVerEq : stale.version = current.version := Decidable.not_not.mp hVer
    have hTag : stale.schemaTag ≠ current.schemaTag := by
      rcases hDiff with hV | hT
      · exact absurd hVerEq hV
      · exact hT
    rw [ite_eq_right hVer, hVerEq]
    rw [← List.append_assoc (u64Codec.encode envelopeMagicWord ++ u32Codec.encode current.version)]
    exact decodeEnvelopeExact_rejects_badSchemaTag current inner stale.schemaTag
      (u32Codec.encode payloadLen ++ payload) hTag

end Acorn.Checkpoint
