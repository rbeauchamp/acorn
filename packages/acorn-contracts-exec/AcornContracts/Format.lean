module

public import AcornContracts.Codec

@[expose] public section

namespace Acorn.Checkpoint

structure Format (α : Type) where
  encode : α → List UInt8
  decode : List UInt8 → Option (α × List UInt8)

namespace Format

variable {α β : Type}

abbrev Lawful (format : Format α) : Prop :=
  ∀ value suffix, format.decode (format.encode value ++ suffix) = some (value, suffix)

abbrev Canonical (format : Format α) : Prop :=
  ∀ bytes value rest, format.decode bytes = some (value, rest) →
    bytes = format.encode value ++ rest

abbrev LawfulAt (format : Format α) (value : α) : Prop :=
  ∀ suffix, format.decode (format.encode value ++ suffix) = some (value, suffix)

structure Exact (format : Format α) : Prop where
  lawful : format.Lawful
  canonical : format.Canonical

end Format

def Codec.format {α : Type} (codec : Codec α) : Format α := ⟨codec.encode, codec.decode⟩

theorem Codec.format_exact {α : Type} {codec : Codec α} (canonical : codec.Canonical) :
    codec.format.Exact := ⟨codec.roundtrip, canonical⟩

namespace Format

variable {α β : Type}

def pair (left : Format α) (right : Format β) : Format (α × β) where
  encode value := left.encode value.1 ++ right.encode value.2
  decode bytes := do
    let (first, rest) ← left.decode bytes
    let (second, rest) ← right.decode rest
    some ((first, second), rest)

theorem pair_canonical {left : Format α} {right : Format β} (first : left.Canonical)
    (second : right.Canonical) : (left.pair right).Canonical := by
  intro bytes value rest decoded
  cases head : left.decode bytes with
  | none => simp [pair, head] at decoded
  | some found =>
    obtain ⟨read, middle⟩ := found
    cases tail : right.decode middle with
    | none => simp [pair, head, tail] at decoded
    | some found =>
      obtain ⟨later, last⟩ := found
      simp only [pair, head, tail, bind, Option.bind, Option.some.injEq,
        Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl⟩ := decoded
      rw [first _ _ _ head, second _ _ _ tail]
      simp [pair]

theorem pair_exact {left : Format α} {right : Format β} (first : left.Exact)
    (second : right.Exact) : (left.pair right).Exact :=
  ⟨fun value suffix => by simp [pair, List.append_assoc, first.lawful, second.lawful],
    pair_canonical first.canonical second.canonical⟩

theorem pair_lawfulAt {left : Format α} {right : Format β} {first : α} {second : β}
    (head : left.LawfulAt first) (tail : right.LawfulAt second) :
    (left.pair right).LawfulAt (first, second) := by
  intro suffix
  simp [pair, List.append_assoc, head, tail]

def filterMap (format : Format α) (pack : α → Option β) (unpack : β → α) : Format β where
  encode value := format.encode (unpack value)
  decode bytes := do
    let (raw, rest) ← format.decode bytes
    let value ← pack raw
    some (value, rest)

theorem filterMap_exact_of {format : Format α} {pack : α → Option β} {unpack : β → α}
    (lawful : ∀ value suffix,
      format.decode (format.encode (unpack value) ++ suffix) = some (unpack value, suffix))
    (canonical : format.Canonical) (inverse : ∀ value, pack (unpack value) = some value)
    (packed : ∀ raw value, pack raw = some value → unpack value = raw) :
    (format.filterMap pack unpack).Exact := by
  constructor
  · intro value suffix
    simp [filterMap, lawful, inverse]
  · intro bytes value rest decoded
    cases inner : format.decode bytes with
    | none => simp [filterMap, inner] at decoded
    | some found =>
      obtain ⟨raw, tail⟩ := found
      cases built : pack raw with
      | none => simp [filterMap, inner, built] at decoded
      | some made =>
        simp only [filterMap, inner, built, bind, Option.bind, Option.some.injEq,
          Prod.mk.injEq] at decoded
        obtain ⟨rfl, rfl⟩ := decoded
        rw [canonical _ _ _ inner]
        simp [filterMap, packed raw made built]

theorem filterMap_exact {format : Format α} {pack : α → Option β} {unpack : β → α}
    (exact : format.Exact) (inverse : ∀ value, pack (unpack value) = some value)
    (packed : ∀ raw value, pack raw = some value → unpack value = raw) :
    (format.filterMap pack unpack).Exact :=
  filterMap_exact_of (fun value suffix => exact.lawful (unpack value) suffix) exact.canonical
    inverse packed

def map (format : Format α) (pack : α → β) (unpack : β → α) : Format β :=
  format.filterMap (fun raw => some (pack raw)) unpack

theorem map_exact {format : Format α} {pack : α → β} {unpack : β → α}
    (exact : format.Exact) (inverse : ∀ value, pack (unpack value) = value)
    (packed : ∀ raw, unpack (pack raw) = raw) : (format.map pack unpack).Exact :=
  filterMap_exact exact (fun value => by simp [inverse]) (fun raw value built => by
    obtain rfl := Option.some.inj built
    exact packed raw)

def unit : Format Unit := unitCodec.format

theorem unit_exact : unit.Exact := Codec.format_exact unitCodec_canonical

def byte : Format UInt8 := byteCodec.format

theorem byte_exact : byte.Exact := Codec.format_exact byteCodec_canonical

def bool : Format Bool :=
  byte.filterMap (fun stored => if stored = 0 then some false else if stored = 1 then some true
    else none) (fun flag => if flag then 1 else 0)

theorem bool_exact : bool.Exact :=
  filterMap_exact byte_exact (fun flag => by cases flag <;> rfl) (fun stored flag built => by
    by_cases zero : stored = 0
    · subst zero
      simp only [↓reduceIte, Option.some.injEq] at built
      subst built
      rfl
    · by_cases one : stored = 1
      · subst one
        simp only [show (1 : UInt8) ≠ 0 by decide, ↓reduceIte, Option.some.injEq] at built
        subst built
        rfl
      · simp [zero, one] at built)

def enum (values : List α) (position : α → Nat) : Format α :=
  byte.filterMap (fun stored => values[stored.toNat]?) (fun value => UInt8.ofNat (position value))

theorem enum_exact (values : List α) (position : α → Nat)
    (listed : ∀ value, values[position value]? = some value)
    (positions : ∀ (index : Nat) (inside : index < values.length), position values[index] = index)
    (fits : values.length ≤ 256) : (enum values position).Exact :=
  filterMap_exact byte_exact
    (fun value => by
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp (listed value)
      have small : (UInt8.ofNat (position value)).toNat = position value := by
        simp only [UInt8.toNat_ofNat']
        omega
      simp only [small, listed])
    (fun stored value found => by
      obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
      have placed := positions stored.toNat inside
      rw [same] at placed
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat', placed]
      exact Nat.mod_eq_of_lt stored.toNat_lt)

def fin (width count : Nat) : Format (Fin count) :=
  (wordCodec width).format.filterMap
    (fun word => if h : word.val < count then some ⟨word.val, h⟩ else none)
    (fun index => ⟨index.val % 256 ^ width, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)

theorem fin_exact (width count : Nat) (fits : count ≤ 256 ^ width) : (fin width count).Exact :=
  filterMap_exact (Codec.format_exact (wordCodec_canonical width))
    (fun index => by
      have small : index.val % 256 ^ width = index.val :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le index.isLt fits)
      simp [small])
    (fun word index built => by
      split at built
      · obtain rfl := Option.some.inj built
        exact Fin.ext (Nat.mod_eq_of_lt word.isLt)
      · contradiction)

def option (format : Format α) : Format (Option α) where
  encode
    | none => [0]
    | some value => 1 :: format.encode value
  decode
    | [] => none
    | tag :: rest =>
      if tag = 0 then some (none, rest)
      else if tag = 1 then (format.decode rest).map fun (value, rest) => (some value, rest)
      else none

theorem option_exact {format : Format α} (exact : format.Exact) : format.option.Exact := by
  constructor
  · intro value suffix
    cases value with
    | none => rfl
    | some value =>
      simp [option, exact.lawful]
  · intro bytes value rest decoded
    cases bytes with
    | nil => simp [option] at decoded
    | cons tag tail =>
      by_cases zero : tag = 0
      · subst zero
        simp only [option, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at decoded
        obtain ⟨rfl, rfl⟩ := decoded
        rfl
      · by_cases one : tag = 1
        · subst one
          cases inner : format.decode tail with
          | none => simp [option, inner] at decoded
          | some found =>
            obtain ⟨read, last⟩ := found
            simp only [option, show (1 : UInt8) ≠ 0 by decide, ↓reduceIte, inner,
              Option.map_some, Option.some.injEq, Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl⟩ := decoded
            rw [exact.canonical _ _ _ inner]
            rfl
        · simp [option, zero, one] at decoded

def sum (left : Format α) (right : Format β) : Format (α ⊕ β) where
  encode
    | .inl value => 0 :: left.encode value
    | .inr value => 1 :: right.encode value
  decode
    | [] => none
    | tag :: rest =>
      if tag = 0 then (left.decode rest).map fun (value, rest) => (.inl value, rest)
      else if tag = 1 then (right.decode rest).map fun (value, rest) => (.inr value, rest)
      else none

theorem sum_exact {left : Format α} {right : Format β} (first : left.Exact)
    (second : right.Exact) : (left.sum right).Exact := by
  constructor
  · intro value suffix
    cases value with
    | inl value => simp [sum, first.lawful]
    | inr value => simp [sum, second.lawful]
  · intro bytes value rest decoded
    cases bytes with
    | nil => simp [sum] at decoded
    | cons tag tail =>
      by_cases zero : tag = 0
      · subst zero
        cases inner : left.decode tail with
        | none => simp [sum, inner] at decoded
        | some found =>
          obtain ⟨read, last⟩ := found
          simp only [sum, ↓reduceIte, inner, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          rw [first.canonical _ _ _ inner]
          rfl
      · by_cases one : tag = 1
        · subst one
          cases inner : right.decode tail with
          | none => simp [sum, inner] at decoded
          | some found =>
            obtain ⟨read, last⟩ := found
            simp only [sum, show (1 : UInt8) ≠ 0 by decide, ↓reduceIte, inner,
              Option.map_some, Option.some.injEq, Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl⟩ := decoded
            rw [second.canonical _ _ _ inner]
            rfl
        · simp [sum, zero, one] at decoded

def decodeInto (format : Format α) : Nat → List UInt8 → List α → Option (List α × List UInt8)
  | 0, bytes, reversed => some (reversed.reverse, bytes)
  | count + 1, bytes, reversed => do
    let (value, rest) ← format.decode bytes
    decodeInto format count rest (value :: reversed)

theorem decodeInto_length (format : Format α) (count : Nat) (bytes : List UInt8)
    (reversed values : List α) (rest : List UInt8)
    (decoded : decodeInto format count bytes reversed = some (values, rest)) :
    values.length = reversed.length + count := by
  induction count generalizing bytes reversed with
  | zero =>
    simp only [decodeInto, Option.some.injEq, Prod.mk.injEq] at decoded
    rw [← decoded.1]
    simp
  | succ count ih =>
    simp only [decodeInto] at decoded
    cases first : format.decode bytes with
    | none => simp [first] at decoded
    | some found =>
      simp only [first, bind, Option.bind] at decoded
      have length := ih found.2 (found.1 :: reversed) decoded
      simp only [List.length_cons] at length
      omega

theorem decodeInto_lawful {format : Format α} (lawful : format.Lawful) (values : List α)
    (suffix : List UInt8) (reversed : List α) :
    decodeInto format values.length (values.flatMap format.encode ++ suffix) reversed =
      some (reversed.reverse ++ values, suffix) := by
  induction values generalizing reversed with
  | nil => simp [decodeInto]
  | cons value values ih =>
    simp [decodeInto, List.append_assoc, lawful, ih]

theorem decodeInto_written {format : Format α} (canonical : format.Canonical) :
    ∀ (count : Nat) (bytes : List UInt8) (reversed values : List α) (rest : List UInt8),
      decodeInto format count bytes reversed = some (values, rest) →
        ∃ read : List α, values = reversed.reverse ++ read ∧
          bytes = read.flatMap format.encode ++ rest
  | 0, bytes, reversed, values, rest, decoded => by
    simp only [decodeInto, Option.some.injEq, Prod.mk.injEq] at decoded
    exact ⟨[], by simp [decoded.1], by simp [decoded.2]⟩
  | count + 1, bytes, reversed, values, rest, decoded => by
    cases first : format.decode bytes with
    | none => simp [decodeInto, first] at decoded
    | some found =>
      obtain ⟨value, middle⟩ := found
      simp only [decodeInto, first, bind, Option.bind] at decoded
      obtain ⟨read, valuesRead, middleRead⟩ :=
        decodeInto_written canonical count middle (value :: reversed) values rest decoded
      refine ⟨value :: read, by simp [valuesRead], ?_⟩
      rw [canonical _ _ _ first, middleRead]
      simp

def vector (format : Format α) (count : Nat) : Format (Vector α count) where
  encode values := values.toList.flatMap format.encode
  decode bytes :=
    match h : decodeInto format count bytes [] with
    | none => none
    | some (values, rest) =>
      some (⟨values.toArray, by simpa using decodeInto_length format count bytes [] values rest h⟩,
        rest)

theorem vector_exact {format : Format α} (exact : format.Exact) (count : Nat) :
    (format.vector count).Exact := by
  constructor
  · intro values suffix
    have h := decodeInto_lawful exact.lawful values.toList suffix []
    simp only [Vector.length_toList, List.reverse_nil, List.nil_append] at h
    simp only [vector]
    split <;> rename_i result
    · rw [h] at result; contradiction
    · rw [h] at result
      cases result
      cases values
      simp [Vector.toList]
  · intro bytes value rest decoded
    simp only [vector] at decoded
    split at decoded
    · contradiction
    · rename_i values tail listDecoded
      simp only [Option.some.injEq, Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl⟩ := decoded
      obtain ⟨read, valuesRead, bytesRead⟩ :=
        decodeInto_written exact.canonical count bytes [] values tail listDecoded
      simp only [List.reverse_nil, List.nil_append] at valuesRead
      subst valuesRead
      simpa [vector] using bytesRead

def list (format : Format α) (bound : Nat) : Format (List α) where
  encode values := u64Codec.encode values.length.toUInt64 ++ values.flatMap format.encode
  decode bytes := do
    let (count, rest) ← u64Codec.decode bytes
    if count.toNat ≤ bound then decodeInto format count.toNat rest [] else none

theorem list_lawful {format : Format α} (lawful : format.Lawful) (bound : Nat)
    (fits : bound < 2 ^ 64) (values : List α) (short : values.length ≤ bound)
    (suffix : List UInt8) :
    (format.list bound).decode ((format.list bound).encode values ++ suffix) =
      some (values, suffix) := by
  have exactCount : values.length.toUInt64.toNat = values.length :=
    Nat.mod_eq_of_lt (by omega)
  have h := decodeInto_lawful lawful values suffix []
  simp only [List.reverse_nil, List.nil_append] at h
  simp only [list, List.append_assoc, u64Codec.roundtrip, bind, Option.bind]
  simp only [exactCount, short, ↓reduceIte, h]

theorem list_canonical {format : Format α} (canonical : format.Canonical) (bound : Nat) :
    (format.list bound).Canonical := by
  intro bytes value rest decoded
  cases counted : u64Codec.decode bytes with
  | none => simp [list, counted] at decoded
  | some found =>
    obtain ⟨count, tail⟩ := found
    simp only [list, counted, bind, Option.bind] at decoded
    split at decoded
    · have length := decodeInto_length format count.toNat tail [] value rest decoded
      obtain ⟨read, valuesRead, tailRead⟩ :=
        decodeInto_written canonical count.toNat tail [] value rest decoded
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
        at valuesRead length
      have countWord : value.length.toUInt64 = count := by
        rw [length]
        exact UInt64.toNat_inj.mp (Nat.mod_eq_of_lt count.toNat_lt)
      rw [u64Codec_canonical _ _ _ counted]
      simp only [list, countWord, List.append_assoc]
      rw [tailRead, ← valuesRead]
    · contradiction

def encodeNaturalInto (value : Nat) (written : List UInt8) : List UInt8 :=
  if value < 128 then (UInt8.ofNat value :: written).reverse
  else encodeNaturalInto (value / 128) (UInt8.ofNat (value % 128 + 128) :: written)
termination_by value
decreasing_by omega

def encodeNatural (value : Nat) : List UInt8 := encodeNaturalInto value []

def decodeNaturalInto : List UInt8 → List Nat → Option (Nat × List UInt8)
  | [], _ => none
  | digit :: rest, lower =>
    if digit.toNat < 128 then
      match lower with
      | [] => some (digit.toNat, rest)
      | lower =>
        if digit.toNat = 0 then none
        else some (lower.foldl (fun value next => value * 128 + next) digit.toNat, rest)
    else decodeNaturalInto rest ((digit.toNat - 128) :: lower)

def decodeNatural (bytes : List UInt8) : Option (Nat × List UInt8) := decodeNaturalInto bytes []

def natural : Format Nat := ⟨encodeNatural, decodeNatural⟩

theorem encodeNaturalInto_written (value : Nat) (written : List UInt8) :
    encodeNaturalInto value written = written.reverse ++ encodeNaturalInto value [] := by
  rw [encodeNaturalInto.eq_1 value written, encodeNaturalInto.eq_1 value []]
  by_cases small : value < 128
  · simp [small]
  · simp only [small, ↓reduceIte]
    rw [encodeNaturalInto_written (value / 128),
      encodeNaturalInto_written (value / 128) [UInt8.ofNat (value % 128 + 128)]]
    simp
termination_by value
decreasing_by all_goals omega

theorem encodeNatural_eq (value : Nat) : encodeNatural value =
    if value < 128 then [UInt8.ofNat value]
    else UInt8.ofNat (value % 128 + 128) :: encodeNatural (value / 128) := by
  unfold encodeNatural
  rw [encodeNaturalInto.eq_1 value []]
  by_cases small : value < 128
  · simp [small]
  · simp only [small, ↓reduceIte]
    rw [encodeNaturalInto_written]
    simp

theorem decodeNaturalInto_lower : ∀ (bytes : List UInt8) (lower : Nat) (digits : List Nat),
    decodeNaturalInto bytes (lower :: digits) =
      (decodeNaturalInto bytes []).bind fun (high, tail) =>
        if high = 0 then none
        else some ((lower :: digits).foldl (fun value next => value * 128 + next) high, tail)
  | [], _, _ => rfl
  | digit :: rest, lower, digits => by
    by_cases small : digit.toNat < 128
    · simp [decodeNaturalInto, small]
    · simp only [decodeNaturalInto, small, ↓reduceIte]
      rw [decodeNaturalInto_lower rest (digit.toNat - 128) (lower :: digits),
        decodeNaturalInto_lower rest (digit.toNat - 128) []]
      cases decodeNaturalInto rest [] with
      | none => simp only [Option.bind_none]
      | some found =>
        obtain ⟨high, tail⟩ := found
        by_cases zero : high = 0
        · simp only [Option.bind_some, zero, ↓reduceIte, Option.bind_none]
        · have positive : high * 128 + (digit.toNat - 128) ≠ 0 := by omega
          have single : List.foldl (fun value next => value * 128 + next) high
              [digit.toNat - 128] = high * 128 + (digit.toNat - 128) := rfl
          rw [Option.bind_some, Option.bind_some]
          simp only [zero, ↓reduceIte]
          rw [Option.bind_some]
          dsimp only
          rw [single, ite_eq_right positive, List.foldl_cons]

theorem decodeNatural_cons (digit : UInt8) (rest : List UInt8) :
    decodeNatural (digit :: rest) =
      if digit.toNat < 128 then some (digit.toNat, rest)
      else match decodeNatural rest with
        | none => none
        | some (high, tail) =>
          if high = 0 then none else some (digit.toNat - 128 + 128 * high, tail) := by
  unfold decodeNatural
  by_cases small : digit.toNat < 128
  · simp [decodeNaturalInto, small]
  · simp only [decodeNaturalInto, small, ↓reduceIte]
    rw [decodeNaturalInto_lower]
    cases decodeNaturalInto rest [] with
    | none => simp only [Option.bind_none]
    | some found =>
      obtain ⟨high, tail⟩ := found
      by_cases zero : high = 0
      · simp only [Option.bind_some, zero, ↓reduceIte]
      · have single : List.foldl (fun value next => value * 128 + next) high
            [digit.toNat - 128] = digit.toNat - 128 + 128 * high := by
          change high * 128 + (digit.toNat - 128) = _
          omega
        simp only [Option.bind_some, zero, ↓reduceIte]
        rw [single]

theorem natural_lawful (value : Nat) (suffix : List UInt8) :
    decodeNatural (encodeNatural value ++ suffix) = some (value, suffix) := by
  by_cases small : value < 128
  · rw [encodeNatural_eq]
    simp only [small, ↓reduceIte, List.cons_append, List.nil_append, decodeNatural_cons]
    have exact : (UInt8.ofNat value).toNat = value := by
      simp only [UInt8.toNat_ofNat']
      omega
    simp [exact, small]
  · have tail := natural_lawful (value / 128) suffix
    rw [encodeNatural_eq]
    simp only [small, ↓reduceIte, List.cons_append, decodeNatural_cons]
    have digit : (UInt8.ofNat (value % 128 + 128)).toNat = value % 128 + 128 := by
      simp only [UInt8.toNat_ofNat']
      omega
    have positive : value / 128 ≠ 0 := by omega
    rw [tail, digit]
    simp only [show ¬value % 128 + 128 < 128 by omega, ↓reduceIte, positive,
      Option.some.injEq, Prod.mk.injEq, and_true]
    omega
termination_by value
decreasing_by omega

theorem natural_canonical : ∀ (bytes : List UInt8) (value : Nat) (rest : List UInt8),
    decodeNatural bytes = some (value, rest) → bytes = encodeNatural value ++ rest
  | [], _, _, decoded => by simp [decodeNatural, decodeNaturalInto] at decoded
  | digit :: tail, value, rest, decoded => by
    rw [decodeNatural_cons] at decoded
    by_cases small : digit.toNat < 128
    · simp only [small, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl⟩ := decoded
      rw [encodeNatural_eq]
      simp only [small, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq,
        and_true]
      exact UInt8.toNat_inj.mp (by simp only [UInt8.toNat_ofNat']; omega)
    · simp only [small, ↓reduceIte] at decoded
      cases inner : decodeNatural tail with
      | none => simp [inner] at decoded
      | some found =>
        obtain ⟨high, last⟩ := found
        simp only [inner] at decoded
        by_cases zero : high = 0
        · simp [zero] at decoded
        · simp only [zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          have written := natural_canonical tail high last inner
          have bound := digit.toNat_lt
          rw [encodeNatural_eq]
          have large : ¬digit.toNat - 128 + 128 * high < 128 := by omega
          simp only [large, ↓reduceIte, List.cons_append, List.cons.injEq]
          refine ⟨UInt8.toNat_inj.mp ?_, ?_⟩
          · simp only [UInt8.toNat_ofNat']
            omega
          · have quotient : (digit.toNat - 128 + 128 * high) / 128 = high := by omega
            rw [quotient, written]

theorem natural_exact : natural.Exact := ⟨natural_lawful, natural_canonical⟩

structure BoundedExact (format : Format α) where
  exact : format.Exact
  bounds : CodecResourceBounds
  encodedBounded : ∀ value, (format.encode value).length ≤ bounds.maxBytes

namespace BoundedExact

theorem decoded_consumed_eq {format : Format α} (be : format.BoundedExact)
    {bytes rest : List UInt8} {value : α} (decoded : format.decode bytes = some (value, rest)) :
    bytes.length = (format.encode value).length + rest.length := by
  rw [be.exact.canonical bytes value rest decoded, List.length_append]

theorem decoded_consumed_le {format : Format α} (be : format.BoundedExact)
    {bytes rest : List UInt8} {value : α} (decoded : format.decode bytes = some (value, rest)) :
    bytes.length - rest.length ≤ be.bounds.maxBytes := by
  have hEq := be.decoded_consumed_eq decoded
  have hEnc := be.encodedBounded value
  omega

theorem encoded_le_heap {format : Format α} (be : format.BoundedExact) (value : α) :
    (format.encode value).length ≤ be.bounds.maxHeapBytes :=
  Nat.le_trans (be.encodedBounded value) be.bounds.bytesLeHeap

theorem encoded_le_encodeSteps {format : Format α} (be : format.BoundedExact) (value : α) :
    (format.encode value).length ≤ be.bounds.maxEncodeSteps :=
  Nat.le_trans (be.encodedBounded value) be.bounds.encodeNonTrivial

theorem decoded_consumed_le_decodeSteps {format : Format α} (be : format.BoundedExact)
    {bytes rest : List UInt8} {value : α} (decoded : format.decode bytes = some (value, rest)) :
    bytes.length - rest.length ≤ be.bounds.maxDecodeSteps :=
  Nat.le_trans (be.decoded_consumed_le decoded) be.bounds.decodeNonTrivial

end BoundedExact

def ofCodecBounded {codec : Codec α} (bc : codec.BoundedCanonical) : codec.format.BoundedExact where
  exact := Codec.format_exact bc.canonical
  bounds := bc.bounds
  encodedBounded := bc.encodedBounded

def pair_boundedExact {left : Format α} {right : Format β}
    (first : left.BoundedExact) (second : right.BoundedExact) :
    (left.pair right).BoundedExact where
  exact := pair_exact first.exact second.exact
  bounds := CodecResourceBounds.pair first.bounds second.bounds
  encodedBounded value := by
    simp only [pair, List.length_append, CodecResourceBounds.pair]
    exact Nat.add_le_add (first.encodedBounded value.1) (second.encodedBounded value.2)

def filterMap_boundedExact_of {format : Format α} {pack : α → Option β} {unpack : β → α}
    (lawful : ∀ value suffix,
      format.decode (format.encode (unpack value) ++ suffix) = some (unpack value, suffix))
    (canonical : format.Canonical) (inverse : ∀ value, pack (unpack value) = some value)
    (packed : ∀ raw value, pack raw = some value → unpack value = raw)
    (bounds : CodecResourceBounds)
    (encodedBounded : ∀ value, (format.encode (unpack value)).length ≤ bounds.maxBytes) :
    (format.filterMap pack unpack).BoundedExact where
  exact := filterMap_exact_of lawful canonical inverse packed
  bounds := CodecResourceBounds.wrap bounds 1 1 16
  encodedBounded := encodedBounded

def filterMap_boundedExact {format : Format α} {pack : α → Option β} {unpack : β → α}
    (be : format.BoundedExact) (inverse : ∀ value, pack (unpack value) = some value)
    (packed : ∀ raw value, pack raw = some value → unpack value = raw) :
    (format.filterMap pack unpack).BoundedExact where
  exact := filterMap_exact be.exact inverse packed
  bounds := CodecResourceBounds.wrap be.bounds 1 1 16
  encodedBounded value := be.encodedBounded (unpack value)

def map_boundedExact {format : Format α} {pack : α → β} {unpack : β → α}
    (be : format.BoundedExact) (inverse : ∀ value, pack (unpack value) = value)
    (packed : ∀ raw, unpack (pack raw) = raw) :
    (format.map pack unpack).BoundedExact where
  exact := map_exact be.exact inverse packed
  bounds := CodecResourceBounds.wrap be.bounds 1 1 16
  encodedBounded value := be.encodedBounded (unpack value)

def unit_boundedExact : unit.BoundedExact :=
  ofCodecBounded unitCodec_boundedCanonical

def byte_boundedExact : byte.BoundedExact :=
  ofCodecBounded byteCodec_boundedCanonical

def bool_boundedExact : bool.BoundedExact where
  exact := bool_exact
  bounds := CodecResourceBounds.wrap (CodecResourceBounds.fixedBytes 1) 1 1 16
  encodedBounded flag := by cases flag <;> decide

def enum_boundedExact (values : List α) (position : α → Nat)
    (listed : ∀ value, values[position value]? = some value)
    (positions : ∀ (index : Nat) (inside : index < values.length), position values[index] = index)
    (fits : values.length ≤ 256) : (enum values position).BoundedExact where
  exact := enum_exact values position listed positions fits
  bounds := CodecResourceBounds.wrap (CodecResourceBounds.fixedBytes 1) 1 1 16
  encodedBounded _ := Nat.le_refl 1

def fin_boundedExact (width count : Nat) (fits : count ≤ 256 ^ width) :
    (fin width count).BoundedExact where
  exact := fin_exact width count fits
  bounds := CodecResourceBounds.wrap (CodecResourceBounds.fixedBytes width) 1 1 16
  encodedBounded _ := Nat.le_of_eq (Codec.wordCodec_length width _)

def option_boundedExact {format : Format α} (be : format.BoundedExact) :
    format.option.BoundedExact where
  exact := option_exact be.exact
  bounds := CodecResourceBounds.taggedOption be.bounds
  encodedBounded value := by
    cases value with
    | none =>
      simp only [option, List.length_singleton, CodecResourceBounds.taggedOption]
      omega
    | some v =>
      have h := be.encodedBounded v
      simp only [option, List.length_cons, CodecResourceBounds.taggedOption]
      omega

def sum_boundedExact {left : Format α} {right : Format β}
    (first : left.BoundedExact) (second : right.BoundedExact) :
    (left.sum right).BoundedExact where
  exact := sum_exact first.exact second.exact
  bounds := CodecResourceBounds.taggedSum first.bounds second.bounds
  encodedBounded value := by
    cases value with
    | inl v =>
      have h := first.encodedBounded v
      simp only [sum, List.length_cons, CodecResourceBounds.taggedSum]
      omega
    | inr v =>
      have h := second.encodedBounded v
      simp only [sum, List.length_cons, CodecResourceBounds.taggedSum]
      omega

def vector_boundedExact {format : Format α} (be : format.BoundedExact) (count : Nat) :
    (format.vector count).BoundedExact where
  exact := vector_exact be.exact count
  bounds := CodecResourceBounds.repeatCount count be.bounds
  encodedBounded values := by
    have h := Codec.list_flatMap_length_le format.encode be.bounds.maxBytes be.encodedBounded
      values.toList
    simpa [vector, CodecResourceBounds.repeatCount] using h

def boundedList (format : Format α) (bound : Nat) : Format { xs : List α // xs.length ≤ bound } :=
  (format.list bound).filterMap
    (fun xs => if h : xs.length ≤ bound then some ⟨xs, h⟩ else none)
    Subtype.val

def boundedList_boundedExact {format : Format α} (be : format.BoundedExact)
    (bound : Nat) (fits : bound < 2 ^ 64) :
    (format.boundedList bound).BoundedExact where
  exact := filterMap_exact_of
    (fun value suffix => list_lawful be.exact.lawful bound fits value.val value.property suffix)
    (list_canonical be.exact.canonical bound)
    (fun value => by simp [value.property])
    (fun raw value built => by
      split at built
      · cases built
        rfl
      · contradiction)
  bounds := CodecResourceBounds.wrap
    (CodecResourceBounds.lengthPrefixed 8 bound be.bounds) 1 1 16
  encodedBounded value := by
    have hFlat := Codec.list_flatMap_length_le format.encode be.bounds.maxBytes be.encodedBounded
      value.val
    have hMul : value.val.length * be.bounds.maxBytes ≤ bound * be.bounds.maxBytes :=
      Nat.mul_le_mul_right be.bounds.maxBytes value.property
    simp only [boundedList, filterMap, list, List.length_append, Codec.u64Codec_length,
      CodecResourceBounds.wrap, CodecResourceBounds.lengthPrefixed, CodecResourceBounds.pair,
      CodecResourceBounds.fixedBytes, CodecResourceBounds.repeatCount]
    omega

def decodeNaturalBoundedInto : Nat → List UInt8 → List Nat → Option (Nat × List UInt8)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, digit :: rest, lower =>
    if digit.toNat < 128 then
      match lower with
      | [] => some (digit.toNat, rest)
      | lower =>
        if digit.toNat = 0 then none
        else some (lower.foldl (fun value next => value * 128 + next) digit.toNat, rest)
    else decodeNaturalBoundedInto fuel rest ((digit.toNat - 128) :: lower)

def decodeNaturalBounded (maxDigits : Nat) (bytes : List UInt8) : Option (Nat × List UInt8) :=
  decodeNaturalBoundedInto maxDigits bytes []

theorem encodeNatural_length_le :
    ∀ (extraDigits value : Nat), value < 128 ^ (extraDigits + 1) →
      (encodeNatural value).length ≤ extraDigits + 1
  | 0, value, hVal => by
    have hSmall : value < 128 := by simpa using hVal
    rw [encodeNatural_eq]
    simp [hSmall]
  | extraDigits + 1, value, hVal => by
    rw [encodeNatural_eq]
    by_cases hSmall : value < 128
    · simp only [hSmall, ↓reduceIte, List.length_singleton]
      omega
    · simp only [hSmall, ↓reduceIte, List.length_cons]
      have hDiv : value / 128 < 128 ^ (extraDigits + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [Nat.pow_succ] using hVal
      have ih := encodeNatural_length_le extraDigits (value / 128) hDiv
      omega

private theorem foldl_base128_lt :
    ∀ (digits : List Nat) (k acc : Nat), acc < 128 ^ k →
      (∀ d ∈ digits, d < 128) →
      digits.foldl (fun value next => value * 128 + next) acc < 128 ^ (k + digits.length)
  | [], k, acc, hAcc, _ => by simpa using hAcc
  | d :: ds, k, acc, hAcc, hDigits => by
    have hd : d < 128 := hDigits d (List.mem_cons_self ..)
    have hStep : acc * 128 + d < 128 ^ (k + 1) := by
      have hMul : (acc + 1) * 128 ≤ 128 ^ k * 128 := Nat.mul_le_mul_right 128 hAcc
      rw [Nat.pow_succ]
      omega
    have ih := foldl_base128_lt ds (k + 1) (acc * 128 + d) hStep
      (fun x hx => hDigits x (List.mem_cons_of_mem _ hx))
    simpa [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem decodeNaturalBoundedInto_bound :
    ∀ (fuel : Nat) (bytes : List UInt8) (lower : List Nat) (value : Nat) (rest : List UInt8),
      (∀ d ∈ lower, d < 128) →
      decodeNaturalBoundedInto fuel bytes lower = some (value, rest) →
      value < 128 ^ (fuel + lower.length) ∧ decodeNaturalInto bytes lower = some (value, rest)
  | 0, _, _, _, _, _, hDec => by simp [decodeNaturalBoundedInto] at hDec
  | _ + 1, [], _, _, _, _, hDec => by simp [decodeNaturalBoundedInto] at hDec
  | fuel + 1, digit :: tail, lower, value, rest, hLower, hDec => by
    by_cases hSmall : digit.toNat < 128
    · simp only [decodeNaturalBoundedInto, hSmall, ↓reduceIte] at hDec
      have hUnbounded : decodeNaturalInto (digit :: tail) lower = some (value, rest) := by
        simpa [decodeNaturalInto, hSmall] using hDec
      refine ⟨?_, hUnbounded⟩
      cases lower with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hDec
        obtain ⟨rfl, rfl⟩ := hDec
        have hPow : 128 ≤ 128 ^ (fuel + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 128) (show 1 ≤ fuel + 1 by omega)
        simp only [List.length_nil, Nat.add_zero]
        omega
      | cons d ds =>
        dsimp only at hDec
        by_cases hZero : digit.toNat = 0
        · simp [hZero] at hDec
        · simp only [hZero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hDec
          obtain ⟨rfl, rfl⟩ := hDec
          have hFold := foldl_base128_lt (d :: ds) 1 digit.toNat (by simpa using hSmall) hLower
          have hPow : 128 ^ (1 + (d :: ds).length) ≤ 128 ^ (fuel + 1 + (d :: ds).length) :=
            Nat.pow_le_pow_right (by decide : 0 < 128) (by omega)
          exact Nat.lt_of_lt_of_le hFold hPow
    · simp only [decodeNaturalBoundedInto, hSmall, ↓reduceIte] at hDec
      have hDigitLt : digit.toNat - 128 < 128 := by
        have h := digit.toNat_lt
        omega
      have hLower' : ∀ d ∈ (digit.toNat - 128) :: lower, d < 128 := by
        intro d hd
        match List.mem_cons.mp hd with
        | Or.inl hEq => exact hEq ▸ hDigitLt
        | Or.inr hMem => exact hLower d hMem
      obtain ⟨hLt, hUnb⟩ := decodeNaturalBoundedInto_bound fuel tail ((digit.toNat - 128) :: lower)
        value rest hLower' hDec
      refine ⟨?_, by simpa [decodeNaturalInto, hSmall] using hUnb⟩
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hLt

private theorem decodeNaturalInto_tail_lt :
    ∀ (bytes : List UInt8) (lower : List Nat) (value : Nat) (rest : List UInt8),
      decodeNaturalInto bytes lower = some (value, rest) → rest.length < bytes.length
  | [], _, _, _, hDec => by simp [decodeNaturalInto] at hDec
  | digit :: tail, lower, value, rest, hDec => by
    by_cases hSmall : digit.toNat < 128
    · simp only [decodeNaturalInto, hSmall, ↓reduceIte] at hDec
      cases lower with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hDec
        obtain ⟨_, rfl⟩ := hDec
        simp
      | cons _ _ =>
        dsimp only at hDec
        by_cases hZero : digit.toNat = 0
        · simp [hZero] at hDec
        · simp only [hZero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hDec
          obtain ⟨_, rfl⟩ := hDec
          simp
    · simp only [decodeNaturalInto, hSmall, ↓reduceIte] at hDec
      have ih := decodeNaturalInto_tail_lt tail ((digit.toNat - 128) :: lower) value rest hDec
      simp only [List.length_cons]
      omega

theorem decodeNaturalBoundedInto_of_decodeNaturalInto :
    ∀ (fuel : Nat) (bytes : List UInt8) (lower : List Nat) (value : Nat) (rest : List UInt8),
      decodeNaturalInto bytes lower = some (value, rest) →
      bytes.length - rest.length ≤ fuel →
      decodeNaturalBoundedInto fuel bytes lower = some (value, rest)
  | 0, bytes, lower, value, rest, hDec, hFuel => by
    have hLt := decodeNaturalInto_tail_lt bytes lower value rest hDec
    omega
  | fuel + 1, [], _, _, _, hDec, _ => by simp [decodeNaturalInto] at hDec
  | fuel + 1, digit :: tail, lower, value, rest, hDec, hFuel => by
    by_cases hSmall : digit.toNat < 128
    · simpa [decodeNaturalBoundedInto, decodeNaturalInto, hSmall] using hDec
    · simp only [decodeNaturalInto, hSmall, ↓reduceIte] at hDec
      have hTailLt := decodeNaturalInto_tail_lt tail ((digit.toNat - 128) :: lower) value rest hDec
      simp only [List.length_cons] at hFuel
      simp only [decodeNaturalBoundedInto, hSmall, ↓reduceIte]
      exact decodeNaturalBoundedInto_of_decodeNaturalInto fuel tail
        ((digit.toNat - 128) :: lower) value rest hDec (by omega)

def naturalBounded (extraDigits : Nat) : Format (Fin (128 ^ (extraDigits + 1))) where
  encode value := encodeNatural value.val
  decode bytes :=
    match h : decodeNaturalBounded (extraDigits + 1) bytes with
    | none => none
    | some (value, rest) =>
      some (⟨value, (decodeNaturalBoundedInto_bound (extraDigits + 1) bytes [] value rest
        (by intro _ hm; cases hm) h).1⟩, rest)

theorem naturalBounded_exact (extraDigits : Nat) : (naturalBounded extraDigits).Exact := by
  constructor
  · intro value suffix
    have hUnb := natural_lawful value.val suffix
    have hLen := encodeNatural_length_le extraDigits value.val value.isLt
    have hFits : (encodeNatural value.val ++ suffix).length - suffix.length ≤ extraDigits + 1 := by
      simp only [List.length_append]
      omega
    have hBnd : decodeNaturalBounded (extraDigits + 1) (encodeNatural value.val ++ suffix) =
        some (value.val, suffix) :=
      decodeNaturalBoundedInto_of_decodeNaturalInto (extraDigits + 1)
        (encodeNatural value.val ++ suffix) [] value.val suffix hUnb hFits
    simp only [naturalBounded]
    split <;> rename_i res
    · rw [hBnd] at res
      contradiction
    · rw [hBnd] at res
      cases res
      rfl
  · intro bytes value rest hDec
    simp only [naturalBounded] at hDec
    split at hDec
    · contradiction
    · rename_i raw tail hBnd
      simp only [Option.some.injEq, Prod.mk.injEq] at hDec
      obtain ⟨rfl, rfl⟩ := hDec
      have hUnb := (decodeNaturalBoundedInto_bound (extraDigits + 1) bytes [] raw tail
        (by intro _ hm; cases hm) hBnd).2
      exact natural_canonical bytes raw tail hUnb

def naturalBounded_boundedExact (extraDigits : Nat) :
    (naturalBounded extraDigits).BoundedExact where
  exact := naturalBounded_exact extraDigits
  bounds := CodecResourceBounds.boundedVariable (extraDigits + 1)
  encodedBounded value := encodeNatural_length_le extraDigits value.val value.isLt

end Format

end Acorn.Checkpoint
