module

public import AcornContracts.Admission
public import AcornContracts.Format
public import AcornContracts.Interface
public import AcornContracts.InterfaceTypes
public import AcornContracts.Word

@[expose] public section

namespace Acorn.Poly

def unitSigned : Interval32 where
  lower := ⟨0xbf800000⟩
  upper := ⟨0x3f800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

def unitInterval : Interval32 where
  lower := .zero
  upper := ⟨0x3f800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

abbrev UnitScalar := Bounded32 unitSigned

instance instDecidableEqBounded32 {range : Interval32} : DecidableEq (Bounded32 range) :=
  fun left right =>
    match decEq left.value right.value with
    | isTrue h => isTrue (by cases left; cases right; cases h; rfl)
    | isFalse h => isFalse (fun same => h (congrArg Bounded32.value same))

instance instDecidableEqWordCount : DecidableEq Word.Count :=
  fun left right =>
    match decEq left.word right.word with
    | isTrue h => isTrue (by cases left; cases right; cases h; rfl)
    | isFalse h => isFalse (fun same => h (congrArg Word.Count.word same))

structure StructuredObs (maxTokens maxScalars : Nat) where
  tokens : List Features.SensorWord
  tokensBounded : tokens.length ≤ maxTokens
  scalars : Vector UnitScalar maxScalars
  scalarMask : Vector Bool maxScalars

instance instDecidableEqStructuredObs {maxTokens maxScalars : Nat} :
    DecidableEq (StructuredObs maxTokens maxScalars) :=
  fun left right =>
    match decEq left.tokens right.tokens, decEq left.scalars right.scalars,
      decEq left.scalarMask right.scalarMask with
    | isTrue ht, isTrue hs, isTrue hm =>
      isTrue (by cases left; cases right; cases ht; cases hs; cases hm; rfl)
    | isFalse ht, _, _ => isFalse (fun same => ht (congrArg StructuredObs.tokens same))
    | _, isFalse hs, _ => isFalse (fun same => hs (congrArg StructuredObs.scalars same))
    | _, _, isFalse hm => isFalse (fun same => hm (congrArg StructuredObs.scalarMask same))

structure ActionMask (maxActions : Word.Count) where
  allowed : Vector Bool maxActions.word.toNat
  nonempty : ∃ a : Fin maxActions.word.toNat, allowed[a] = true

instance instDecidableEqActionMask {maxActions : Word.Count} :
    DecidableEq (ActionMask maxActions) :=
  fun left right =>
    match decEq left.allowed right.allowed with
    | isTrue h => isTrue (by cases left; cases right; cases h; rfl)
    | isFalse h => isFalse (fun same => h (congrArg ActionMask.allowed same))

def ActionMask.all (maxActions : Word.Count) : ActionMask maxActions where
  allowed := Vector.replicate maxActions.word.toNat true
  nonempty := ⟨⟨0, maxActions.positive⟩, by simp⟩

def findLegalFrom {n : Nat} (allowed : Vector Bool n) (idx : Nat) : Option (Fin n) :=
  if h : idx < n then
    if allowed[idx] = true then some ⟨idx, h⟩
    else findLegalFrom allowed (idx + 1)
  else none
termination_by n - idx

def findLegal {n : Nat} (allowed : Vector Bool n) : Option (Fin n) :=
  findLegalFrom allowed 0

theorem findLegalFrom_allowed {n : Nat} (allowed : Vector Bool n) (idx : Nat) (a : Fin n)
    (found : findLegalFrom allowed idx = some a) :
    idx ≤ a.val ∧ allowed[a] = true := by
  unfold findLegalFrom at found
  split at found
  · rename_i hlt
    split at found
    · rename_i htrue
      cases found
      exact ⟨Nat.le_refl _, htrue⟩
    · have ih := findLegalFrom_allowed allowed (idx + 1) a found
      exact ⟨Nat.le_of_succ_le ih.1, ih.2⟩
  · contradiction
termination_by n - idx

theorem findLegalFrom_none {n : Nat} (allowed : Vector Bool n) (idx : Nat)
    (missing : findLegalFrom allowed idx = none) :
    ∀ a : Fin n, idx ≤ a.val → allowed[a] = false := by
  intro a hle
  unfold findLegalFrom at missing
  split at missing
  · rename_i hlt
    split at missing
    · contradiction
    · rename_i hfalse
      by_cases heq : idx = a.val
      · have hfin : (⟨idx, hlt⟩ : Fin n) = a := Fin.ext heq
        rw [← hfin]
        exact Bool.eq_false_iff.mpr hfalse
      · exact findLegalFrom_none allowed (idx + 1) missing a (by omega)
  · omega
termination_by n - idx

theorem findLegal_allowed {n : Nat} {allowed : Vector Bool n} {a : Fin n}
    (found : findLegal allowed = some a) : allowed[a] = true :=
  (findLegalFrom_allowed allowed 0 a found).2

theorem findLegal_none_refutes {n : Nat} {allowed : Vector Bool n}
    (missing : findLegal allowed = none) (nonempty : ∃ a : Fin n, allowed[a] = true) : False := by
  obtain ⟨a, htrue⟩ := nonempty
  have hfalse := findLegalFrom_none allowed 0 missing a (Nat.zero_le a.val)
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

def ActionMask.admit (maxActions : Word.Count)
    (allowed : Vector Bool maxActions.word.toNat) : Option (ActionMask maxActions) :=
  match h : findLegal allowed with
  | some a => some ⟨allowed, ⟨a, findLegal_allowed h⟩⟩
  | none => none

theorem ActionMask.admit_self {maxActions : Word.Count} (mask : ActionMask maxActions) :
    ActionMask.admit maxActions mask.allowed = some mask := by
  unfold ActionMask.admit
  split
  · cases mask
    rfl
  · rename_i h
    exact False.elim (findLegal_none_refutes h mask.nonempty)

theorem ActionMask.admit_exact {maxActions : Word.Count}
    (allowed : Vector Bool maxActions.word.toNat) (mask : ActionMask maxActions)
    (h : ActionMask.admit maxActions allowed = some mask) : mask.allowed = allowed := by
  unfold ActionMask.admit at h
  split at h
  · cases h
    rfl
  · contradiction

theorem ActionMask.admit_none_iff {maxActions : Word.Count}
    (allowed : Vector Bool maxActions.word.toNat) :
    ActionMask.admit maxActions allowed = none ↔
      ¬ ∃ a : Fin maxActions.word.toNat, allowed[a] = true := by
  unfold ActionMask.admit
  split
  · rename_i a hf
    simp only [reduceCtorEq, false_iff, Classical.not_not]
    exact ⟨a, findLegal_allowed hf⟩
  · rename_i hf
    simp only [true_iff]
    exact fun nonempty => findLegal_none_refutes hf nonempty

def ActionMask.firstLegal {maxActions : Word.Count}
    (mask : ActionMask maxActions) : Fin maxActions.word.toNat :=
  match findLegal mask.allowed with
  | some a => a
  | none => ⟨0, maxActions.positive⟩

theorem ActionMask.firstLegal_allowed {maxActions : Word.Count}
    (mask : ActionMask maxActions) : mask.allowed[mask.firstLegal] = true := by
  cases h : findLegal mask.allowed with
  | some a =>
    have hEq : mask.firstLegal = a := by simp [ActionMask.firstLegal, h]
    simp only [hEq]
    exact findLegal_allowed h
  | none => exact False.elim (findLegal_none_refutes h mask.nonempty)

structure PolyInterface where
  maxActions : Word.Count
  maxTokens : Nat
  maxScalars : Nat
  signalCount : Nat
  deriving DecidableEq

structure PolyPercept (iface : PolyInterface) where
  obs : StructuredObs iface.maxTokens iface.maxScalars
  available : ActionMask iface.maxActions
  reward : Binary32
  signals : Vector Binary32 iface.signalCount
  deriving DecidableEq

abbrev PolyAction (iface : PolyInterface) := Fin iface.maxActions.word.toNat

def PolyAction.Legal {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) : Prop :=
  mask.allowed[a] = true

instance instDecidablePolyActionLegal {iface : PolyInterface}
    (mask : ActionMask iface.maxActions) (a : PolyAction iface) :
    Decidable (PolyAction.Legal mask a) :=
  inferInstanceAs (Decidable (mask.allowed[a] = true))

theorem ActionMask.all_legal {iface : PolyInterface} (a : PolyAction iface) :
    PolyAction.Legal (ActionMask.all iface.maxActions) a := by
  simp [PolyAction.Legal, ActionMask.all]

def PolyInterface.ofFixed (iface : Features.Interface) : PolyInterface where
  maxActions := iface.actions
  maxTokens := iface.words + iface.symbols.inputs
  maxScalars := 0
  signalCount := iface.signals.length

def cumulantsToList {discounts : List Discount} :
    Features.Cumulants discounts → List Binary32
  | .nil => []
  | .cons _ value tail => value :: cumulantsToList tail

theorem cumulantsToList_length {discounts : List Discount}
    (values : Features.Cumulants discounts) :
    (cumulantsToList values).length = discounts.length := by
  induction values with
  | nil => rfl
  | cons _ _ _ ih => simp [cumulantsToList, ih]

def cumulantsToVector {discounts : List Discount}
    (values : Features.Cumulants discounts) : Vector Binary32 discounts.length :=
  ⟨(cumulantsToList values).toArray, by simp [cumulantsToList_length]⟩

def patchToWords {shape : Features.PatchShape} (patch : Features.Patch shape) :
    List Features.SensorWord :=
  (List.finRange shape.inputs).map fun idx =>
    ⟨idx.val.toUInt64, patch[idx]⟩

theorem patchToWords_length {shape : Features.PatchShape} (patch : Features.Patch shape) :
    (patchToWords patch).length = shape.inputs := by
  simp [patchToWords]

def PolyPercept.ofFixed {iface : Features.Interface}
    (percept : Features.Percept iface) : PolyPercept (PolyInterface.ofFixed iface) where
  obs :=
    { tokens := percept.frame.words ++ patchToWords percept.frame.symbols
      tokensBounded := by
        simp only [PolyInterface.ofFixed, List.length_append, patchToWords_length]
        exact Nat.add_le_add_right percept.frame.bounded iface.symbols.inputs
      scalars := #v[]
      scalarMask := #v[] }
  available := ActionMask.all iface.actions
  reward := percept.reward
  signals := cumulantsToVector percept.frame.signals

def sensorWordFormat : Checkpoint.Format Features.SensorWord :=
  (Checkpoint.u64Codec.format.pair Checkpoint.u64Codec.format).map
    (fun pair => ⟨pair.1, pair.2⟩)
    (fun word => (word.channel, word.value))

theorem sensorWordFormat_exact : sensorWordFormat.Exact :=
  Checkpoint.Format.map_exact
    (Checkpoint.Format.pair_exact
      (Checkpoint.Codec.format_exact Checkpoint.u64Codec_canonical)
      (Checkpoint.Codec.format_exact Checkpoint.u64Codec_canonical))
    (fun word => by cases word; rfl)
    (fun pair => by cases pair; rfl)

theorem encodeNat_length (width value : Nat) :
    (Checkpoint.encodeNat width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [Checkpoint.encodeNat, ih]

theorem sensorWordFormat_length (word : Features.SensorWord) :
    (sensorWordFormat.encode word).length = 16 := by
  simp [sensorWordFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
    Checkpoint.Format.pair, Checkpoint.Codec.format, Checkpoint.u64Codec,
    Checkpoint.Codec.iso, Checkpoint.wordCodec, encodeNat_length]

def unitScalarFormat : Checkpoint.Format UnitScalar :=
  Checkpoint.binary32Codec.format.filterMap
    (Bounded32.admit unitSigned)
    Bounded32.value

theorem unitScalarFormat_exact : unitScalarFormat.Exact :=
  Checkpoint.Format.filterMap_exact
    (Checkpoint.Codec.format_exact Checkpoint.binary32Codec_canonical)
    (fun scalar => Bounded32.admit_self scalar)
    (fun raw scalar admitted => (Bounded32.admit_exact unitSigned raw scalar admitted).1)

theorem unitScalarFormat_length (scalar : UnitScalar) :
    (unitScalarFormat.encode scalar).length = 4 := by
  simp [unitScalarFormat, Checkpoint.Format.filterMap, Checkpoint.Codec.format,
    Checkpoint.binary32Codec, Checkpoint.u32Codec, Checkpoint.Codec.iso,
    Checkpoint.wordCodec, encodeNat_length]

def structuredObsFormat (maxTokens maxScalars : Nat) :
    Checkpoint.Format (StructuredObs maxTokens maxScalars) :=
  ((sensorWordFormat.list maxTokens).pair
    ((unitScalarFormat.vector maxScalars).pair
      (Checkpoint.Format.bool.vector maxScalars))).filterMap
    (fun raw =>
      if h : raw.1.length ≤ maxTokens then
        some ⟨raw.1, h, raw.2.1, raw.2.2⟩
      else none)
    (fun obs => (obs.tokens, (obs.scalars, obs.scalarMask)))

theorem structuredObsFormat_exact (maxTokens maxScalars : Nat) (fits : maxTokens < 2 ^ 64) :
    (structuredObsFormat maxTokens maxScalars).Exact := by
  refine Checkpoint.Format.filterMap_exact_of ?_ ?_ ?_ ?_
  · intro obs suffix
    have hTokens := Checkpoint.Format.list_lawful sensorWordFormat_exact.lawful maxTokens fits
      obs.tokens obs.tokensBounded
    have hScalars := (Checkpoint.Format.vector_exact unitScalarFormat_exact maxScalars).lawful
      obs.scalars
    have hMask := (Checkpoint.Format.vector_exact Checkpoint.Format.bool_exact maxScalars).lawful
      obs.scalarMask
    have hTail := Checkpoint.Format.pair_lawfulAt hScalars hMask
    exact Checkpoint.Format.pair_lawfulAt hTokens hTail suffix
  · exact Checkpoint.Format.pair_canonical
      (Checkpoint.Format.list_canonical sensorWordFormat_exact.canonical maxTokens)
      (Checkpoint.Format.pair_canonical
        (Checkpoint.Format.vector_exact unitScalarFormat_exact maxScalars).canonical
        (Checkpoint.Format.vector_exact Checkpoint.Format.bool_exact maxScalars).canonical)
  · intro obs
    simp [obs.tokensBounded]
  · intro raw obs built
    split at built
    · cases built
      rfl
    · contradiction

def structuredObsMaxBytes (maxTokens maxScalars : Nat) : Nat :=
  8 + 16 * maxTokens + 5 * maxScalars

theorem list_flatMap_length_const {α β : Type} (f : α → List β) (k : Nat)
    (each : ∀ x, (f x).length = k) :
    ∀ items : List α, (items.flatMap f).length = items.length * k
  | [] => by simp
  | head :: tail => by
    simp only [List.flatMap_cons, List.length_append, each head, list_flatMap_length_const f k each tail,
      List.length_cons, Nat.succ_mul]
    omega

theorem structuredObsFormat_length_le {maxTokens maxScalars : Nat}
    (obs : StructuredObs maxTokens maxScalars) :
    ((structuredObsFormat maxTokens maxScalars).encode obs).length ≤
      structuredObsMaxBytes maxTokens maxScalars := by
  have hTokens : (obs.tokens.flatMap sensorWordFormat.encode).length = obs.tokens.length * 16 :=
    list_flatMap_length_const sensorWordFormat.encode 16 sensorWordFormat_length obs.tokens
  have hScalars : (obs.scalars.toList.flatMap unitScalarFormat.encode).length = maxScalars * 4 := by
    rw [list_flatMap_length_const unitScalarFormat.encode 4 unitScalarFormat_length obs.scalars.toList,
      Vector.length_toList]
  have hBoolLen : ∀ b : Bool, (Checkpoint.Format.bool.encode b).length = 1 := by
    intro b
    cases b <;> rfl
  have hMask : (obs.scalarMask.toList.flatMap Checkpoint.Format.bool.encode).length =
      maxScalars * 1 := by
    rw [list_flatMap_length_const Checkpoint.Format.bool.encode 1 hBoolLen obs.scalarMask.toList,
      Vector.length_toList]
  have hLen8 : (Checkpoint.u64Codec.encode obs.tokens.length.toUInt64).length = 8 := by
    simp [Checkpoint.u64Codec, Checkpoint.Codec.iso, Checkpoint.wordCodec, encodeNat_length]
  have hBound := obs.tokensBounded
  simp only [structuredObsFormat, Checkpoint.Format.filterMap, Checkpoint.Format.pair,
    Checkpoint.Format.list, Checkpoint.Format.vector, List.length_append, hLen8, hTokens,
    hScalars, hMask, structuredObsMaxBytes]
  omega

def actionMaskFormat (maxActions : Word.Count) :
    Checkpoint.Format (ActionMask maxActions) :=
  (Checkpoint.Format.bool.vector maxActions.word.toNat).filterMap
    (ActionMask.admit maxActions)
    ActionMask.allowed

theorem actionMaskFormat_exact (maxActions : Word.Count) :
    (actionMaskFormat maxActions).Exact :=
  Checkpoint.Format.filterMap_exact
    (Checkpoint.Format.vector_exact Checkpoint.Format.bool_exact maxActions.word.toNat)
    ActionMask.admit_self
    (fun raw mask admitted => ActionMask.admit_exact raw mask admitted)

theorem actionMaskFormat_length {maxActions : Word.Count} (mask : ActionMask maxActions) :
    ((actionMaskFormat maxActions).encode mask).length = maxActions.word.toNat := by
  have hBoolLen : ∀ b : Bool, (Checkpoint.Format.bool.encode b).length = 1 := by
    intro b
    cases b <;> rfl
  simp only [actionMaskFormat, Checkpoint.Format.filterMap, Checkpoint.Format.vector]
  rw [list_flatMap_length_const Checkpoint.Format.bool.encode 1 hBoolLen mask.allowed.toList,
    Vector.length_toList, Nat.mul_one]

def polyPerceptFormat (iface : PolyInterface) :
    Checkpoint.Format (PolyPercept iface) :=
  ((structuredObsFormat iface.maxTokens iface.maxScalars).pair
    ((actionMaskFormat iface.maxActions).pair
      (Checkpoint.binary32Codec.format.pair
        (Checkpoint.binary32Codec.format.vector iface.signalCount)))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun percept => (percept.obs, (percept.available, (percept.reward, percept.signals))))

theorem polyPerceptFormat_exact (iface : PolyInterface) (fits : iface.maxTokens < 2 ^ 64) :
    (polyPerceptFormat iface).Exact :=
  Checkpoint.Format.map_exact
    (Checkpoint.Format.pair_exact
      (structuredObsFormat_exact iface.maxTokens iface.maxScalars fits)
      (Checkpoint.Format.pair_exact
        (actionMaskFormat_exact iface.maxActions)
        (Checkpoint.Format.pair_exact
          (Checkpoint.Codec.format_exact Checkpoint.binary32Codec_canonical)
          (Checkpoint.Format.vector_exact
            (Checkpoint.Codec.format_exact Checkpoint.binary32Codec_canonical)
            iface.signalCount))))
    (fun percept => by cases percept; rfl)
    (fun raw => by
      rcases raw with ⟨obs, avail, rew, sigs⟩
      rfl)

def polyPerceptMaxBytes (iface : PolyInterface) : Nat :=
  structuredObsMaxBytes iface.maxTokens iface.maxScalars +
    iface.maxActions.word.toNat + 4 + 4 * iface.signalCount

theorem polyPerceptFormat_length_le {iface : PolyInterface} (percept : PolyPercept iface) :
    ((polyPerceptFormat iface).encode percept).length ≤ polyPerceptMaxBytes iface := by
  have hObs := structuredObsFormat_length_le percept.obs
  have hMask := actionMaskFormat_length percept.available
  have hBinLen : ∀ x : Binary32, (Checkpoint.binary32Codec.format.encode x).length = 4 := by
    intro x
    simp [Checkpoint.Codec.format, Checkpoint.binary32Codec, Checkpoint.u32Codec,
      Checkpoint.Codec.iso, Checkpoint.wordCodec, encodeNat_length]
  have hSigs : (percept.signals.toList.flatMap Checkpoint.binary32Codec.format.encode).length =
      iface.signalCount * 4 := by
    rw [list_flatMap_length_const Checkpoint.binary32Codec.format.encode 4 hBinLen
      percept.signals.toList, Vector.length_toList]
  simp only [polyPerceptFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
    Checkpoint.Format.pair, Checkpoint.Format.vector, List.length_append, hMask,
    hBinLen percept.reward, hSigs, polyPerceptMaxBytes]
  omega

end Acorn.Poly
