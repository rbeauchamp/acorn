module

public import AcornContracts.Encoding

@[expose] public section

namespace Acorn.Checkpoint

structure Codec (α : Type) where
  encode : α → List UInt8
  decode : List UInt8 → Option (α × List UInt8)
  roundtrip : ∀ value suffix, decode (encode value ++ suffix) = some (value, suffix)

def Codec.pair {α β : Type} (left : Codec α) (right : Codec β) : Codec (α × β) where
  encode value := left.encode value.1 ++ right.encode value.2
  decode bytes := do
    let (first, rest) ← left.decode bytes
    let (second, rest) ← right.decode rest
    some ((first, second), rest)
  roundtrip := by
    intro value suffix
    simp [List.append_assoc, left.roundtrip, right.roundtrip]

def Codec.iso {α β : Type} (codec : Codec α) (pack : α → β) (unpack : β → α)
    (inverse : ∀ value, pack (unpack value) = value) : Codec β where
  encode value := codec.encode (unpack value)
  decode bytes := do
    let (value, rest) ← codec.decode bytes
    some (pack value, rest)
  roundtrip := by intro value suffix; simp [codec.roundtrip, inverse]

def Codec.refine {α : Type} (codec : Codec α) (legal : α → Prop)
    [DecidablePred legal] : Codec { value : α // legal value } where
  encode value := codec.encode value.val
  decode bytes := do
    let (value, rest) ← codec.decode bytes
    if h : legal value then some (⟨value, h⟩, rest) else none
  roundtrip := by intro value suffix; simp [codec.roundtrip, value.property]

def unitCodec : Codec Unit where
  encode _ := []
  decode bytes := some ((), bytes)
  roundtrip := by intro value suffix; cases value; rfl

def byteCodec : Codec UInt8 where
  encode value := [value]
  decode
    | [] => none
    | head :: rest => some (head, rest)
  roundtrip := by intro value suffix; rfl

def decodeListInto {α : Type} (codec : Codec α) :
    Nat → List UInt8 → List α → Option (List α × List UInt8)
  | 0, bytes, reversed => some (reversed.reverse, bytes)
  | count + 1, bytes, reversed => do
    let (value, rest) ← codec.decode bytes
    decodeListInto codec count rest (value :: reversed)

def decodeList {α : Type} (codec : Codec α) (count : Nat) (bytes : List UInt8) :
    Option (List α × List UInt8) := decodeListInto codec count bytes []

theorem list_into_roundtrip {α : Type} (codec : Codec α) (values : List α)
    (suffix : List UInt8) (reversed : List α) :
    decodeListInto codec values.length (values.flatMap codec.encode ++ suffix) reversed =
      some (reversed.reverse ++ values, suffix) := by
  induction values generalizing reversed with
  | nil => simp [decodeListInto]
  | cons value values ih =>
    simp [decodeListInto, List.append_assoc, codec.roundtrip, ih]

theorem list_roundtrip {α : Type} (codec : Codec α) (values : List α) (suffix : List UInt8) :
    decodeList codec values.length (values.flatMap codec.encode ++ suffix) = some (values, suffix) := by
  simpa [decodeList] using list_into_roundtrip codec values suffix []

theorem decodeListInto_length {α : Type} (codec : Codec α) (count : Nat)
    (bytes : List UInt8) (reversed values : List α) (rest : List UInt8)
    (decoded : decodeListInto codec count bytes reversed = some (values, rest)) :
    values.length = reversed.length + count := by
  induction count generalizing bytes reversed with
  | zero =>
    simp only [decodeListInto, Option.some.injEq, Prod.mk.injEq] at decoded
    rw [← decoded.1]
    simp
  | succ count ih =>
    simp only [decodeListInto] at decoded
    cases firstEq : codec.decode bytes with
    | none => simp [firstEq] at decoded
    | some first =>
      simp only [firstEq, bind, Option.bind] at decoded
      have length := ih first.2 (first.1 :: reversed) decoded
      simp only [List.length_cons] at length
      omega

theorem decodeList_length {α : Type} (codec : Codec α) (count : Nat) (bytes : List UInt8)
    (values : List α) (rest : List UInt8)
    (decoded : decodeList codec count bytes = some (values, rest)) : values.length = count := by
  simpa using decodeListInto_length codec count bytes [] values rest decoded

def vectorCodec {α : Type} (codec : Codec α) (count : Nat) : Codec (Vector α count) where
  encode values := values.toList.flatMap codec.encode
  decode bytes :=
    match h : decodeList codec count bytes with
    | none => none
    | some (values, rest) => some (⟨values.toArray, by simpa using decodeList_length codec count bytes values rest h⟩, rest)
  roundtrip := by
    intro values suffix
    have h := list_roundtrip codec values.toList suffix
    simp only [Vector.length_toList] at h
    split <;> rename_i result
    · rw [h] at result; contradiction
    · rw [h] at result
      cases result
      cases values
      simp [Vector.toList]

def encodeNat : Nat → Nat → List UInt8
  | 0, _ => []
  | width + 1, value => UInt8.ofNat value :: encodeNat width (value / 256)

def decodeNat : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bytes => some (0, bytes)
  | width + 1, bytes => do
    let (digit, rest) ← byteCodec.decode bytes
    let (high, rest) ← decodeNat width rest
    some (digit.toNat + 256 * high, rest)

theorem nat_roundtrip (width value : Nat) (bound : value < 256 ^ width) (suffix : List UInt8) :
    decodeNat width (encodeNat width value ++ suffix) = some (value, suffix) := by
  induction width generalizing value with
  | zero =>
    have : value = 0 := by simpa using bound
    subst value
    rfl
  | succ width ih =>
    have high : value / 256 < 256 ^ width := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ, Nat.mul_comm] using bound
    simp only [encodeNat, List.cons_append, decodeNat, byteCodec, bind, Option.bind]
    rw [ih _ high]
    change some (value % 256 + 256 * (value / 256), suffix) = some (value, suffix)
    rw [Nat.mod_add_div]

theorem decodeNat_bound (width : Nat) (bytes : List UInt8) (value : Nat) (rest : List UInt8)
    (decoded : decodeNat width bytes = some (value, rest)) : value < 256 ^ width := by
  induction width generalizing bytes value rest with
  | zero => simp only [decodeNat, Option.some.injEq, Prod.mk.injEq] at decoded; simp [← decoded.1]
  | succ width ih =>
    cases bytes with
    | nil => simp [decodeNat, byteCodec] at decoded
    | cons digit bytes =>
      simp only [decodeNat, byteCodec, bind, Option.bind] at decoded
      cases highEq : decodeNat width bytes with
      | none => simp [highEq] at decoded
      | some high =>
        simp only [highEq, Option.some.injEq, Prod.mk.injEq] at decoded
        have h := ih bytes high.1 high.2 highEq
        have d := digit.toNat_lt
        rw [Nat.pow_succ]
        omega

theorem decodeNat_written (width : Nat) (bytes : List UInt8) (value : Nat)
    (rest : List UInt8) (decoded : decodeNat width bytes = some (value, rest)) :
    bytes = encodeNat width value ++ rest := by
  induction width generalizing bytes value rest with
  | zero =>
    simp only [decodeNat, Option.some.injEq, Prod.mk.injEq] at decoded
    simp [encodeNat, decoded.2]
  | succ width ih =>
    cases bytes with
    | nil => simp [decodeNat, byteCodec] at decoded
    | cons digit bytes =>
      simp only [decodeNat, byteCodec, bind, Option.bind] at decoded
      cases highEq : decodeNat width bytes with
      | none => simp [highEq] at decoded
      | some high =>
        simp only [highEq, Option.some.injEq, Prod.mk.injEq] at decoded
        have tail := ih bytes high.1 high.2 highEq
        have small := digit.toNat_lt
        have quotient : value / 256 = high.1 := by omega
        have low : UInt8.ofNat value = digit := by
          apply UInt8.toNat_inj.mp
          show value % 256 = digit.toNat
          omega
        rw [encodeNat, low, quotient, List.cons_append, ← decoded.2, ← tail]

def wordCodec (width : Nat) : Codec (Fin (256 ^ width)) where
  encode value := encodeNat width value.val
  decode bytes := do
    match h : decodeNat width bytes with
    | none => none
    | some (value, rest) => some (⟨value, decodeNat_bound width bytes value rest h⟩, rest)
  roundtrip := by
    intro value suffix
    split <;> rename_i result
    · rw [nat_roundtrip width value.val value.isLt suffix] at result; contradiction
    · rw [nat_roundtrip width value.val value.isLt suffix] at result
      cases result
      rfl

def u16Codec : Codec UInt16 :=
  (wordCodec 2).iso (fun value => UInt16.ofNat value.val)
    (fun value => ⟨value.toNat, value.toNat_lt⟩) (by intro value; simp)

def u32Codec : Codec UInt32 :=
  (wordCodec 4).iso (fun value => UInt32.ofNat value.val)
    (fun value => ⟨value.toNat, value.toNat_lt⟩) (by intro value; simp)

def u64Codec : Codec UInt64 :=
  (wordCodec 8).iso (fun value => UInt64.ofNat value.val)
    (fun value => ⟨value.toNat, value.toNat_lt⟩) (by intro value; simp)

def binary32Codec : Codec Binary32 :=
  u32Codec.iso Binary32.mk Binary32.bits (by intro value; rfl)

def binary64Codec : Codec Binary64 :=
  u64Codec.iso Binary64.mk Binary64.bits (by intro value; rfl)

def Codec.Canonical {α : Type} (codec : Codec α) : Prop :=
  ∀ bytes value rest, codec.decode bytes = some (value, rest) → bytes = codec.encode value ++ rest

theorem Codec.pair_canonical {α β : Type} {left : Codec α} {right : Codec β}
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    (left.pair right).Canonical := by
  intro bytes value rest decoded
  cases first : left.decode bytes with
  | none => simp [Codec.pair, first] at decoded
  | some found =>
    obtain ⟨head, middle⟩ := found
    cases second : right.decode middle with
    | none => simp [Codec.pair, first, second] at decoded
    | some found =>
      obtain ⟨tail, last⟩ := found
      simp only [Codec.pair, first, second, bind, Option.bind, Option.some.injEq,
        Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl⟩ := decoded
      rw [leftCanonical _ _ _ first, rightCanonical _ _ _ second]
      simp [Codec.pair]

theorem Codec.iso_canonical {α β : Type} {codec : Codec α} {pack : α → β} {unpack : β → α}
    {inverse : ∀ value, pack (unpack value) = value} (canonical : codec.Canonical)
    (packed : ∀ value, unpack (pack value) = value) :
    (codec.iso pack unpack inverse).Canonical := by
  intro bytes value rest decoded
  cases inner : codec.decode bytes with
  | none => simp [Codec.iso, inner] at decoded
  | some found =>
    obtain ⟨read, tail⟩ := found
    simp only [Codec.iso, inner, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    rw [canonical _ _ _ inner]
    simp [Codec.iso, packed]

theorem unitCodec_canonical : unitCodec.Canonical := by
  intro bytes value rest decoded
  simp only [unitCodec, Option.some.injEq, Prod.mk.injEq] at decoded
  rw [← decoded.2]
  rfl

theorem byteCodec_canonical : byteCodec.Canonical := by
  intro bytes value rest decoded
  cases bytes with
  | nil => simp [byteCodec] at decoded
  | cons head tail =>
    simp only [byteCodec, Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    rfl

theorem wordCodec_canonical (width : Nat) : (wordCodec width).Canonical := by
  intro bytes value rest decoded
  simp only [wordCodec] at decoded
  split at decoded
  · contradiction
  · rename_i read tail readDecoded
    simp only [Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    exact decodeNat_written width bytes read tail readDecoded

theorem u16Codec_canonical : u16Codec.Canonical :=
  Codec.iso_canonical (wordCodec_canonical 2) fun value =>
    Fin.ext (UInt16.toNat_ofNat_of_lt (by simp))

theorem u32Codec_canonical : u32Codec.Canonical :=
  Codec.iso_canonical (wordCodec_canonical 4) fun value =>
    Fin.ext (UInt32.toNat_ofNat_of_lt (by simp))

theorem u64Codec_canonical : u64Codec.Canonical :=
  Codec.iso_canonical (wordCodec_canonical 8) fun value =>
    Fin.ext (UInt64.toNat_ofNat_of_lt (by simp))

theorem binary32Codec_canonical : binary32Codec.Canonical :=
  Codec.iso_canonical u32Codec_canonical fun _ => rfl

theorem binary64Codec_canonical : binary64Codec.Canonical :=
  Codec.iso_canonical u64Codec_canonical fun _ => rfl

theorem decodeListInto_written {α : Type} {codec : Codec α} (canonical : codec.Canonical) :
    ∀ (count : Nat) (bytes : List UInt8) (reversed values : List α) (rest : List UInt8),
      decodeListInto codec count bytes reversed = some (values, rest) →
        ∃ read : List α, values = reversed.reverse ++ read ∧
          bytes = read.flatMap codec.encode ++ rest
  | 0, bytes, reversed, values, rest, decoded => by
    simp only [decodeListInto, Option.some.injEq, Prod.mk.injEq] at decoded
    exact ⟨[], by simp [decoded.1], by simp [decoded.2]⟩
  | count + 1, bytes, reversed, values, rest, decoded => by
    cases first : codec.decode bytes with
    | none => simp [decodeListInto, first] at decoded
    | some found =>
      obtain ⟨value, middle⟩ := found
      simp only [decodeListInto, first, bind, Option.bind] at decoded
      obtain ⟨read, valuesRead, middleRead⟩ :=
        decodeListInto_written canonical count middle (value :: reversed) values rest decoded
      refine ⟨value :: read, by simp [valuesRead], ?_⟩
      rw [canonical _ _ _ first, middleRead]
      simp

theorem vectorCodec_canonical {α : Type} {codec : Codec α} (canonical : codec.Canonical)
    (count : Nat) : (vectorCodec codec count).Canonical := by
  intro bytes value rest decoded
  simp only [vectorCodec] at decoded
  split at decoded
  · contradiction
  · rename_i values tail listDecoded
    simp only [Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    obtain ⟨read, valuesRead, bytesRead⟩ :=
      decodeListInto_written canonical count bytes [] values tail listDecoded
    simp only [List.reverse_nil, List.nil_append] at valuesRead
    subst valuesRead
    simpa [vectorCodec] using bytesRead

def listByteHeapBytes (n : Nat) : Nat := 24 * n

structure CodecResourceBounds where
  maxBytes : Nat
  maxEncodeSteps : Nat
  maxDecodeSteps : Nat
  maxHeapBytes : Nat
  bytesLeHeap : maxBytes ≤ maxHeapBytes
  encodeNonTrivial : maxBytes ≤ maxEncodeSteps
  decodeNonTrivial : maxBytes ≤ maxDecodeSteps

namespace CodecResourceBounds

def unit : CodecResourceBounds where
  maxBytes := 0
  maxEncodeSteps := 1
  maxDecodeSteps := 1
  maxHeapBytes := 0
  bytesLeHeap := Nat.le_refl 0
  encodeNonTrivial := Nat.zero_le 1
  decodeNonTrivial := Nat.zero_le 1

def fixedBytes (width : Nat) : CodecResourceBounds where
  maxBytes := width
  maxEncodeSteps := width + 1
  maxDecodeSteps := width + 1
  maxHeapBytes := listByteHeapBytes width + 32
  bytesLeHeap := by unfold listByteHeapBytes; omega
  encodeNonTrivial := by omega
  decodeNonTrivial := by omega

def pair (left right : CodecResourceBounds) : CodecResourceBounds where
  maxBytes := left.maxBytes + right.maxBytes
  maxEncodeSteps := left.maxEncodeSteps + right.maxEncodeSteps + left.maxBytes + 1
  maxDecodeSteps := left.maxDecodeSteps + right.maxDecodeSteps + 1
  maxHeapBytes := left.maxHeapBytes + right.maxHeapBytes + listByteHeapBytes left.maxBytes + 48
  bytesLeHeap := by
    have h1 := left.bytesLeHeap
    have h2 := right.bytesLeHeap
    unfold listByteHeapBytes
    omega
  encodeNonTrivial := by
    have h1 := left.encodeNonTrivial
    have h2 := right.encodeNonTrivial
    omega
  decodeNonTrivial := by
    have h1 := left.decodeNonTrivial
    have h2 := right.decodeNonTrivial
    omega

def wrap (inner : CodecResourceBounds)
    (extraEncodeSteps extraDecodeSteps extraHeapBytes : Nat) : CodecResourceBounds where
  maxBytes := inner.maxBytes
  maxEncodeSteps := inner.maxEncodeSteps + extraEncodeSteps
  maxDecodeSteps := inner.maxDecodeSteps + extraDecodeSteps
  maxHeapBytes := inner.maxHeapBytes + extraHeapBytes
  bytesLeHeap := Nat.le_trans inner.bytesLeHeap (Nat.le_add_right _ _)
  encodeNonTrivial := Nat.le_trans inner.encodeNonTrivial (Nat.le_add_right _ _)
  decodeNonTrivial := Nat.le_trans inner.decodeNonTrivial (Nat.le_add_right _ _)

def taggedOption (inner : CodecResourceBounds) : CodecResourceBounds where
  maxBytes := 1 + inner.maxBytes
  maxEncodeSteps := 1 + inner.maxEncodeSteps
  maxDecodeSteps := 1 + inner.maxDecodeSteps
  maxHeapBytes := 48 + inner.maxHeapBytes
  bytesLeHeap := by
    have h := inner.bytesLeHeap
    omega
  encodeNonTrivial := by
    have h := inner.encodeNonTrivial
    omega
  decodeNonTrivial := by
    have h := inner.decodeNonTrivial
    omega

def taggedSum (left right : CodecResourceBounds) : CodecResourceBounds where
  maxBytes := 1 + max left.maxBytes right.maxBytes
  maxEncodeSteps := 1 + max left.maxEncodeSteps right.maxEncodeSteps
  maxDecodeSteps := 1 + max left.maxDecodeSteps right.maxDecodeSteps
  maxHeapBytes := 48 + max left.maxHeapBytes right.maxHeapBytes
  bytesLeHeap := by
    have h1 := left.bytesLeHeap
    have h2 := right.bytesLeHeap
    omega
  encodeNonTrivial := by
    have h1 := left.encodeNonTrivial
    have h2 := right.encodeNonTrivial
    omega
  decodeNonTrivial := by
    have h1 := left.decodeNonTrivial
    have h2 := right.decodeNonTrivial
    omega

def tagged3 (a b c : CodecResourceBounds) : CodecResourceBounds where
  maxBytes := 1 + max (max a.maxBytes b.maxBytes) c.maxBytes
  maxEncodeSteps := 1 + max (max a.maxEncodeSteps b.maxEncodeSteps) c.maxEncodeSteps
  maxDecodeSteps := 1 + max (max a.maxDecodeSteps b.maxDecodeSteps) c.maxDecodeSteps
  maxHeapBytes := 48 + max (max a.maxHeapBytes b.maxHeapBytes) c.maxHeapBytes
  bytesLeHeap := by
    have ha := a.bytesLeHeap
    have hb := b.bytesLeHeap
    have hc := c.bytesLeHeap
    omega
  encodeNonTrivial := by
    have ha := a.encodeNonTrivial
    have hb := b.encodeNonTrivial
    have hc := c.encodeNonTrivial
    omega
  decodeNonTrivial := by
    have ha := a.decodeNonTrivial
    have hb := b.decodeNonTrivial
    have hc := c.decodeNonTrivial
    omega

def repeatCount (count : Nat) (elem : CodecResourceBounds) : CodecResourceBounds where
  maxBytes := count * elem.maxBytes
  maxEncodeSteps := count * elem.maxEncodeSteps + count * elem.maxBytes + count + 1
  maxDecodeSteps := count * elem.maxDecodeSteps + 2 * count + 1
  maxHeapBytes := count * elem.maxHeapBytes + listByteHeapBytes (count * elem.maxBytes) +
    48 * count + 32
  bytesLeHeap := by
    have h := Nat.mul_le_mul_left count elem.bytesLeHeap
    unfold listByteHeapBytes
    omega
  encodeNonTrivial := by
    have h := Nat.mul_le_mul_left count elem.encodeNonTrivial
    omega
  decodeNonTrivial := by
    have h := Nat.mul_le_mul_left count elem.decodeNonTrivial
    omega

def lengthPrefixed (headerWidth count : Nat) (elem : CodecResourceBounds) : CodecResourceBounds :=
  pair (fixedBytes headerWidth) (repeatCount count elem)

def boundedVariable (cap : Nat) : CodecResourceBounds where
  maxBytes := cap
  maxEncodeSteps := 2 * cap + 1
  maxDecodeSteps := 2 * cap + 1
  maxHeapBytes := listByteHeapBytes cap + 24 * cap + 32
  bytesLeHeap := by unfold listByteHeapBytes; omega
  encodeNonTrivial := by omega
  decodeNonTrivial := by omega

def framed (headerWidth : Nat) (inner : CodecResourceBounds) : CodecResourceBounds :=
  pair (fixedBytes headerWidth) (wrap inner 2 4 (listByteHeapBytes inner.maxBytes + 64))

end CodecResourceBounds

theorem Codec.encodeNat_length (width value : Nat) : (encodeNat width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [encodeNat, ih]

theorem Codec.unitCodec_length (value : Unit) : (unitCodec.encode value).length = 0 := rfl

theorem Codec.byteCodec_length (value : UInt8) : (byteCodec.encode value).length = 1 := rfl

theorem Codec.wordCodec_length (width : Nat) (value : Fin (256 ^ width)) :
    ((wordCodec width).encode value).length = width :=
  Codec.encodeNat_length width value.val

theorem Codec.u16Codec_length (value : UInt16) : (u16Codec.encode value).length = 2 :=
  Codec.encodeNat_length 2 value.toNat

theorem Codec.u32Codec_length (value : UInt32) : (u32Codec.encode value).length = 4 :=
  Codec.encodeNat_length 4 value.toNat

theorem Codec.u64Codec_length (value : UInt64) : (u64Codec.encode value).length = 8 :=
  Codec.encodeNat_length 8 value.toNat

theorem Codec.binary32Codec_length (value : Binary32) : (binary32Codec.encode value).length = 4 :=
  Codec.u32Codec_length value.bits

theorem Codec.binary64Codec_length (value : Binary64) : (binary64Codec.encode value).length = 8 :=
  Codec.u64Codec_length value.bits

theorem Codec.list_flatMap_length_le {α β : Type} (f : α → List β) (k : Nat)
    (each : ∀ x, (f x).length ≤ k) :
    ∀ items : List α, (items.flatMap f).length ≤ items.length * k
  | [] => by simp
  | head :: tail => by
    have hHead := each head
    have hTail := Codec.list_flatMap_length_le f k each tail
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem Codec.Canonical.consumed_length {α : Type} {codec : Codec α}
    (canonical : codec.Canonical) {bytes rest : List UInt8} {value : α}
    (decoded : codec.decode bytes = some (value, rest)) :
    bytes.length = (codec.encode value).length + rest.length := by
  have hWritten := canonical bytes value rest decoded
  rw [hWritten, List.length_append]

inductive WireLayout where
  | unit
  | byte
  | word (width : Nat)
  | u16
  | u32
  | u64
  | binary32
  | binary64
  | bool
  | enum (count : Nat)
  | fin (width : Nat)
  | option (elem : WireLayout)
  | sum (left right : WireLayout)
  | pair (left right : WireLayout)
  | vector (elem : WireLayout)
  | boundedList (elem : WireLayout)
  | naturalBounded (extraDigits : Nat)
  | boundedBytes (lenWidth : Nat)
  | tagged3 (a b c : WireLayout)
  | refine (tag : UInt64) (inner : WireLayout)
  | iso (tag : UInt64) (inner : WireLayout)
  | field (tag : UInt64) (inner : WireLayout)
  | range32 (loBits hiBits : UInt32) (inner : WireLayout)
  | framed (headerBytes : Nat) (familyId : UInt64) (version : UInt32) (inner : WireLayout)
  deriving DecidableEq, Repr

def WireLayout.exact (target : WireLayout) : WireLayout → Prop :=
  fun l => l = target

theorem WireLayout.exact_injective {a b : WireLayout}
    (h : WireLayout.exact a = WireLayout.exact b) : a = b := by
  have hb : WireLayout.exact a b := h ▸ rfl
  exact hb.symm

def WireLayout.map1 (f : WireLayout → WireLayout) (p : WireLayout → Prop) :
    WireLayout → Prop :=
  fun l => ∃ inner, p inner ∧ l = f inner

def WireLayout.map2 (f : WireLayout → WireLayout → WireLayout)
    (p q : WireLayout → Prop) : WireLayout → Prop :=
  fun l => ∃ a b, p a ∧ q b ∧ l = f a b

def WireLayout.map3 (f : WireLayout → WireLayout → WireLayout → WireLayout)
    (p q r : WireLayout → Prop) : WireLayout → Prop :=
  fun l => ∃ a b c, p a ∧ q b ∧ r c ∧ l = f a b c

theorem WireLayout.map1_exact (f : WireLayout → WireLayout) (a : WireLayout) :
    WireLayout.map1 f (WireLayout.exact a) = WireLayout.exact (f a) := by
  funext l
  exact propext ⟨fun ⟨inner, hInner, hEq⟩ => hInner ▸ hEq, fun hEq => ⟨a, rfl, hEq⟩⟩

theorem WireLayout.map2_exact (f : WireLayout → WireLayout → WireLayout) (a b : WireLayout) :
    WireLayout.map2 f (WireLayout.exact a) (WireLayout.exact b) = WireLayout.exact (f a b) := by
  funext l
  exact propext ⟨fun ⟨x, y, hx, hy, hEq⟩ => hx ▸ hy ▸ hEq, fun hEq => ⟨a, b, rfl, rfl, hEq⟩⟩

theorem WireLayout.map3_exact (f : WireLayout → WireLayout → WireLayout → WireLayout)
    (a b c : WireLayout) :
    WireLayout.map3 f (WireLayout.exact a) (WireLayout.exact b) (WireLayout.exact c) =
      WireLayout.exact (f a b c) := by
  funext l
  exact propext
    ⟨fun ⟨x, y, z, hx, hy, hz, hEq⟩ => hx ▸ hy ▸ hz ▸ hEq,
     fun hEq => ⟨a, b, c, rfl, rfl, rfl, hEq⟩⟩

structure Codec.BoundedCanonical {α : Type} (codec : Codec α) where
  canonical : codec.Canonical
  bounds : CodecResourceBounds
  layout : WireLayout → Prop
  encodedBounded : ∀ value, (codec.encode value).length ≤ bounds.maxBytes

namespace Codec.BoundedCanonical

theorem decoded_consumed_le {α : Type} {codec : Codec α} (bc : codec.BoundedCanonical)
    {bytes rest : List UInt8} {value : α} (decoded : codec.decode bytes = some (value, rest)) :
    bytes.length - rest.length ≤ bc.bounds.maxBytes := by
  have hLen := bc.canonical.consumed_length decoded
  have hEnc := bc.encodedBounded value
  omega

theorem encoded_le_heap {α : Type} {codec : Codec α} (bc : codec.BoundedCanonical) (value : α) :
    (codec.encode value).length ≤ bc.bounds.maxHeapBytes :=
  Nat.le_trans (bc.encodedBounded value) bc.bounds.bytesLeHeap

theorem encoded_le_encodeSteps {α : Type} {codec : Codec α} (bc : codec.BoundedCanonical)
    (value : α) : (codec.encode value).length ≤ bc.bounds.maxEncodeSteps :=
  Nat.le_trans (bc.encodedBounded value) bc.bounds.encodeNonTrivial

theorem decoded_consumed_le_decodeSteps {α : Type} {codec : Codec α}
    (bc : codec.BoundedCanonical) {bytes rest : List UInt8} {value : α}
    (decoded : codec.decode bytes = some (value, rest)) :
    bytes.length - rest.length ≤ bc.bounds.maxDecodeSteps :=
  Nat.le_trans (bc.decoded_consumed_le decoded) bc.bounds.decodeNonTrivial

end Codec.BoundedCanonical

def unitCodec_boundedCanonical : unitCodec.BoundedCanonical where
  canonical := unitCodec_canonical
  bounds := CodecResourceBounds.unit
  layout := WireLayout.exact .unit
  encodedBounded _ := Nat.le_refl 0

def byteCodec_boundedCanonical : byteCodec.BoundedCanonical where
  canonical := byteCodec_canonical
  bounds := CodecResourceBounds.fixedBytes 1
  layout := WireLayout.exact .byte
  encodedBounded _ := Nat.le_refl 1

def wordCodec_boundedCanonical (width : Nat) : (wordCodec width).BoundedCanonical where
  canonical := wordCodec_canonical width
  bounds := CodecResourceBounds.fixedBytes width
  layout := WireLayout.exact (.word width)
  encodedBounded value := Nat.le_of_eq (Codec.wordCodec_length width value)

def u16Codec_boundedCanonical : u16Codec.BoundedCanonical where
  canonical := u16Codec_canonical
  bounds := CodecResourceBounds.fixedBytes 2
  layout := WireLayout.exact .u16
  encodedBounded value := Nat.le_of_eq (Codec.u16Codec_length value)

def u32Codec_boundedCanonical : u32Codec.BoundedCanonical where
  canonical := u32Codec_canonical
  bounds := CodecResourceBounds.fixedBytes 4
  layout := WireLayout.exact .u32
  encodedBounded value := Nat.le_of_eq (Codec.u32Codec_length value)

def u64Codec_boundedCanonical : u64Codec.BoundedCanonical where
  canonical := u64Codec_canonical
  bounds := CodecResourceBounds.fixedBytes 8
  layout := WireLayout.exact .u64
  encodedBounded value := Nat.le_of_eq (Codec.u64Codec_length value)

def binary32Codec_boundedCanonical : binary32Codec.BoundedCanonical where
  canonical := binary32Codec_canonical
  bounds := CodecResourceBounds.fixedBytes 4
  layout := WireLayout.exact .binary32
  encodedBounded value := Nat.le_of_eq (Codec.binary32Codec_length value)

def binary64Codec_boundedCanonical : binary64Codec.BoundedCanonical where
  canonical := binary64Codec_canonical
  bounds := CodecResourceBounds.fixedBytes 8
  layout := WireLayout.exact .binary64
  encodedBounded value := Nat.le_of_eq (Codec.binary64Codec_length value)

def Codec.pair_boundedCanonical {α β : Type} {left : Codec α} {right : Codec β}
    (first : left.BoundedCanonical) (second : right.BoundedCanonical) :
    (left.pair right).BoundedCanonical where
  canonical := Codec.pair_canonical first.canonical second.canonical
  bounds := CodecResourceBounds.pair first.bounds second.bounds
  layout := WireLayout.map2 .pair first.layout second.layout
  encodedBounded value := by
    simp only [Codec.pair, List.length_append, CodecResourceBounds.pair]
    exact Nat.add_le_add (first.encodedBounded value.1) (second.encodedBounded value.2)

def Codec.iso_boundedCanonical {α β : Type} {codec : Codec α} {pack : α → β} {unpack : β → α}
    {inverse : ∀ value, pack (unpack value) = value} (bc : codec.BoundedCanonical)
    (packed : ∀ value, unpack (pack value) = value) (tag : UInt64 := 0) :
    (codec.iso pack unpack inverse).BoundedCanonical where
  canonical := Codec.iso_canonical bc.canonical packed
  bounds := CodecResourceBounds.wrap bc.bounds 1 1 16
  layout := WireLayout.map1 (.iso tag) bc.layout
  encodedBounded value := bc.encodedBounded (unpack value)

def vectorCodec_boundedCanonical {α : Type} {codec : Codec α}
    (bc : codec.BoundedCanonical) (count : Nat) :
    (vectorCodec codec count).BoundedCanonical where
  canonical := vectorCodec_canonical bc.canonical count
  bounds := CodecResourceBounds.repeatCount count bc.bounds
  layout := WireLayout.map1 .vector bc.layout
  encodedBounded values := by
    have h := Codec.list_flatMap_length_le codec.encode bc.bounds.maxBytes bc.encodedBounded
      values.toList
    simpa [vectorCodec, CodecResourceBounds.repeatCount] using h

end Acorn.Checkpoint
