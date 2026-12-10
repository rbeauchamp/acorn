module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import Acorn.Host.Checkpoint.Snapshot
public import Acorn.Host.Checkpoint.Size

@[expose] public section

namespace Acorn.Decisions
open Features Handcrafted
open Handcrafted.FeatureProfile (Resumable)
private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

private theorem dite_isSome.{u} {α : Type u} {condition : Prop} [Decidable condition]
    (accept : condition → α) :
    (if holds : condition then some (accept holds) else none).isSome = true ↔ condition := by
  split <;> simp_all

private theorem reads.{u, v, w} {α : Sort u} {payload : α → Type v} {β : α → Sort w}
    {write : ∀ x, β x → Prop} {f : ∀ x, Option (payload x)}
    (complete : ∀ x (value : β x), write x value → (f x).isSome = true)
    (refused : ∃ x, (f x).isSome = false) :
    Regula.DecidesCompletely (· = true) (fun x => ∃ value : β x, write x value)
      (Regula.Dependent.isSome f) :=
  { complete := fun x ⟨value, written⟩ => complete x value written
    refused := refused.elim fun x none => ⟨x, fun some => by
      have some : (f x).isSome = true := some
      rw [none] at some
      exact Bool.false_ne_true some⟩ }

private theorem written.{u, v} {σ : Sort u} {β : Type v} {write : β → σ} {parse : σ → Option β}
    (roundtrip : ∀ x, parse (write x) = some x)
    (canonical : ∀ s x, parse s = some x → s = write x) (s : σ) :
    (parse s).isSome = true ↔ ∃ x, s = write x :=
  ⟨fun accepted =>
      (Option.isSome_iff_exists.mp accepted).elim fun x admitted => ⟨x, canonical s x admitted⟩,
    fun ⟨x, same⟩ => by rw [same, roundtrip]; rfl⟩

private def narrow : Dimension := ⟨1, by decide, ⟨0, rfl⟩, by decide⟩

private def bank : Features.Config :=
  ⟨0, 1, by decide, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide, 0, .zero, .zero⟩⟩

def ranked : AgentConstruction :=
  AgentConstruction.standard 0 ⟨.ranked, .discounted⟩ .expectation .learnThenAct

private def resumable : FeatureProfile := ⟨.final, .perStep, .declared, .learned⟩

private def primitive : FeatureProfile := ⟨.primitiveOnly, .perStep, .declared, .learned⟩

private def construction (profile : FeatureProfile) : AgentConstruction :=
  ⟨profile, .discounted, .none, .learnThenAct, bank, narrow⟩

private theorem resumable_iff (profile : FeatureProfile) :
    profile.checkpointSupported = true ↔ Resumable profile :=
  FeatureProfile.checkpoint_iff profile

theorem goal_admit : Regula.ExecutableContract Checkpoint.admitGoal
    (Regula.Decides (·.isSome = true) (fun words : Checkpoint.GoalWords =>
      words.2.1.toNat ≤ words.1.toNat ∧ (words.1 = 0 → words.2.2 = 0))) :=
  ⟨decides (fun _ => dite_isSome _) ⟨(0, 0, 0), by decide⟩ ⟨(0, 1, 0), by decide⟩⟩

theorem Checkpoint_admitGoal_registered : Regula.RegisteredDecision @Checkpoint.admitGoal := ⟨⟩

def HeaderMatches (input : AgentConstruction × Checkpoint.Header) : Prop :=
  ∃ gain : RewardRate, Checkpoint.HeaderAdmitted input.1 input.2 gain

private theorem admitHeader_isOk (construction : AgentConstruction) (header : Checkpoint.Header) :
    (Checkpoint.admitHeader construction header).isOk = true ↔
      HeaderMatches (construction, header) := by
  unfold HeaderMatches
  constructor
  · intro accepted
    cases admitted : Checkpoint.admitHeader construction header with
    | error refusal =>
      rw [admitted] at accepted
      exact absurd accepted Bool.false_ne_true
    | ok gain => exact ⟨gain, (Checkpoint.admitHeader_iff construction header gain).mp admitted⟩
  · rintro ⟨gain, specified⟩
    rw [(Checkpoint.admitHeader_iff construction header gain).mpr specified]
    rfl

theorem header_admit : Regula.ExecutableContract Checkpoint.admitHeader (fun admit =>
    Regula.Decides (·.isOk = true) HeaderMatches (Function.uncurry admit)) :=
  ⟨decides (fun input => admitHeader_isOk input.1 input.2)
    ⟨(AgentConstruction.standard 0 ⟨.ranked, .discounted⟩ .expectation .learnThenAct,
        ⟨Checkpoint.formatVersion, Acorn.FeatureConstants.defaultWeightSpace.toUInt32,
          Checkpoint.primaryCount.toUInt32, 0, 0, 0, .zero,
          Acorn.FeatureConstants.defaultTilings.toUInt64,
          Acorn.FeatureConstants.defaultImprintUnits.toUInt32, 1, 0⟩),
      (admitHeader_isOk _ _).mp (by decide)⟩
    ⟨(AgentConstruction.standard 0 ⟨.ranked, .discounted⟩ .expectation .learnThenAct,
        ⟨19, Acorn.FeatureConstants.defaultWeightSpace.toUInt32,
          Checkpoint.primaryCount.toUInt32, 0, 0, 0, .zero,
          Acorn.FeatureConstants.defaultTilings.toUInt64,
          Acorn.FeatureConstants.defaultImprintUnits.toUInt32, 1, 0⟩),
      fun ⟨_, specified⟩ => absurd specified.version (by decide)⟩⟩

theorem Checkpoint_admitHeader_registered : Regula.RegisteredDecision @Checkpoint.admitHeader := ⟨⟩

theorem nat_decode : Regula.ExecutableContract Checkpoint.decodeNat (fun decode =>
    Regula.Decides (·.isSome = true)
      (fun input : Nat × List UInt8 => ∃ value suffix, value < 256 ^ input.1 ∧
        input.2 = Checkpoint.encodeNat input.1 value ++ suffix)
      (Function.uncurry decode)) :=
  ⟨{ sound := fun input accepted => by
       obtain ⟨⟨value, rest⟩, decoded⟩ := Option.isSome_iff_exists.mp accepted
       exact ⟨value, rest, Checkpoint.decodeNat_bound _ _ _ _ decoded,
         Checkpoint.decodeNat_written _ _ _ _ decoded⟩
     accepted := ⟨(0, []), rfl⟩
     complete := fun input ⟨value, suffix, bound, written⟩ => by
       show (Checkpoint.decodeNat input.1 input.2).isSome = true
       rw [written, Checkpoint.nat_roundtrip _ _ bound]
       rfl
     refused := ⟨(1, []), by decide⟩ }⟩

theorem Checkpoint_decodeNat_registered : Regula.RegisteredDecision @Checkpoint.decodeNat := ⟨⟩

theorem checkpoint_status_parse : Regula.ExecutableContract Host.CheckpointStatus.parse
    (Regula.Decides (·.isSome = true)
      (fun line => ∃ status : Host.CheckpointStatus, line = status.line)) :=
  ⟨.of_roundtrip Host.CheckpointStatus.roundtrip
    (fun line status parsed => by
      unfold Host.CheckpointStatus.parse at parsed
      split at parsed <;> cases parsed <;> rfl)
    .saved (unwritten := "") rfl⟩

theorem Host_CheckpointStatus_parse_registered :
    Regula.RegisteredDecision @Host.CheckpointStatus.parse := ⟨⟩

theorem Checkpoint_instDecidableValid_registered :
    Regula.RegisteredDecision @Checkpoint.instDecidableValid := ⟨⟩

theorem Checkpoint_instDecidableOptionsValid_registered :
    Regula.RegisteredDecision @Checkpoint.instDecidableOptionsValid := ⟨⟩

theorem Checkpoint_instDecidableInterestAligned_registered :
    Regula.RegisteredDecision @Checkpoint.instDecidableInterestAligned := ⟨⟩

theorem Checkpoint_instDecidableEnsembleAligned_registered :
    Regula.RegisteredDecision @Checkpoint.instDecidableEnsembleAligned := ⟨⟩

theorem Checkpoint_instDecidableEnsembleDistinct_registered :
    Regula.RegisteredDecision @Checkpoint.instDecidableEnsembleDistinct := ⟨⟩

theorem Checkpoint_instDecidableExecutingUnlinked_registered :
    Regula.RegisteredDecision @Checkpoint.instDecidableExecutingUnlinked := ⟨⟩

theorem Checkpoint_instDecidableEpisodes_registered :
    Regula.RegisteredDecision @Checkpoint.instDecidableEpisodes := ⟨⟩

theorem checkpoint_decode : Regula.ExecutableContract Checkpoint.decode
    (Regula.Decides (·.isSome = true)
      (fun bytes : List UInt8 => ∃ payload : Checkpoint.Payload, bytes = Checkpoint.encode payload)) :=
  ⟨decides (fun bytes => written Checkpoint.roundtrip Checkpoint.decode_written bytes)
    ⟨Checkpoint.encode (Checkpoint.snapshot ranked ranked.initial), _, rfl⟩
    ⟨[], fun ⟨payload, same⟩ => by
      simp [Checkpoint.encode, Checkpoint.magic, Acorn.FeatureConstants.checkpointMagic] at same⟩⟩

theorem Checkpoint_decode_registered : Regula.RegisteredDecision @Checkpoint.decode := ⟨⟩

theorem checkpoint_decode_value : Regula.ExecutableContract Checkpoint.decode (fun decode =>
    ∀ payload : Checkpoint.Payload, decode (Checkpoint.encode payload) = some payload) :=
  ⟨Checkpoint.roundtrip⟩

structure SaveBytes where
  construction : AgentConstruction
  state : construction.State

theorem checkpoint_save : Regula.ExecutableContract Checkpoint.saveBytes (fun save =>
    Regula.Decides (·.isOk = true)
      (fun input : SaveBytes => Resumable input.construction.profile)
      (fun input : SaveBytes => save input.construction input.state)) :=
  ⟨decides
    (fun input => by
      change (Checkpoint.saveBytes input.construction input.state).isOk = true ↔ _
      rw [← resumable_iff]
      cases supported : input.construction.profile.checkpointSupported with
      | true => simp [Checkpoint.save_supported input.construction input.state supported,
          Except.isOk, Except.toBool]
      | false => simp [Checkpoint.save_refuses input.construction input.state supported,
          Except.isOk, Except.toBool])
    ⟨⟨construction resumable, AgentConstruction.initial _⟩, rfl, rfl, rfl, rfl⟩
    ⟨⟨construction primitive, AgentConstruction.initial _⟩,
      fun supported => nomatch supported.1⟩⟩

theorem Checkpoint_saveBytes_registered : Regula.RegisteredDecision @Checkpoint.saveBytes := ⟨⟩

structure ListDecode where
  element : Type
  codec : Checkpoint.Codec element
  count : Nat
  bytes : List UInt8

theorem list_decode : Regula.ExecutableContract @Checkpoint.decodeList (fun decode =>
    Regula.DecidesCompletely (· = true)
      (fun input : ListDecode => ∃ written : List input.element × List UInt8,
        input.count = written.1.length ∧
          input.bytes = written.1.flatMap input.codec.encode ++ written.2)
      (Regula.Dependent.isSome fun input : ListDecode =>
        @decode input.element input.codec input.count input.bytes)) :=
  ⟨reads
    (fun input written same => by
      rw [same.1, same.2, Checkpoint.list_roundtrip]
      rfl)
    ⟨⟨UInt8, Checkpoint.byteCodec, 1, []⟩, by decide⟩⟩

theorem Checkpoint_decodeList_registered : Regula.RegisteredDecision @Checkpoint.decodeList := ⟨⟩

theorem list_decode_value : Regula.ExecutableContract @Checkpoint.decodeList (fun decode =>
    ∀ (α : Type) (codec : Checkpoint.Codec α) (values : List α) (suffix : List UInt8),
      @decode α codec values.length (values.flatMap codec.encode ++ suffix) =
        some (values, suffix)) :=
  ⟨fun _ => Checkpoint.list_roundtrip⟩

structure ListDecodeInto where
  element : Type
  codec : Checkpoint.Codec element
  count : Nat
  bytes : List UInt8
  reversed : List element

theorem list_decode_into : Regula.ExecutableContract @Checkpoint.decodeListInto (fun decode =>
    Regula.DecidesCompletely (· = true)
      (fun input : ListDecodeInto => ∃ written : List input.element × List UInt8,
        input.count = written.1.length ∧
          input.bytes = written.1.flatMap input.codec.encode ++ written.2)
      (Regula.Dependent.isSome fun input : ListDecodeInto =>
        @decode input.element input.codec input.count input.bytes input.reversed)) :=
  ⟨reads
    (fun input written same => by
      rw [same.1, same.2, Checkpoint.list_into_roundtrip]
      rfl)
    ⟨⟨UInt8, Checkpoint.byteCodec, 1, [], []⟩, by decide⟩⟩

theorem Checkpoint_decodeListInto_registered :
    Regula.RegisteredDecision @Checkpoint.decodeListInto := ⟨⟩

theorem list_decode_into_value :
    Regula.ExecutableContract @Checkpoint.decodeListInto (fun decode =>
      ∀ (α : Type) (codec : Checkpoint.Codec α) (values : List α) (suffix : List UInt8)
        (reversed : List α),
        @decode α codec values.length (values.flatMap codec.encode ++ suffix) reversed =
          some (reversed.reverse ++ values, suffix)) :=
  ⟨fun _ => Checkpoint.list_into_roundtrip⟩

structure FormatDecodeInto where
  element : Type
  format : Checkpoint.Format element
  count : Nat
  bytes : List UInt8
  reversed : List element

theorem format_decode_into : Regula.ExecutableContract @Checkpoint.Format.decodeInto
    (fun decode =>
      Regula.DecidesCompletely (· = true)
        (fun input : FormatDecodeInto => input.format.Lawful ∧
          ∃ written : List input.element × List UInt8, input.count = written.1.length ∧
            input.bytes = written.1.flatMap input.format.encode ++ written.2)
        (Regula.Dependent.isSome fun input : FormatDecodeInto =>
          @decode input.element input.format input.count input.bytes input.reversed)) :=
  ⟨{ complete := fun input ⟨lawful, written, same⟩ => by
        change (Checkpoint.Format.decodeInto input.format input.count input.bytes
          input.reversed).isSome = true
        rw [same.1, same.2, Checkpoint.Format.decodeInto_lawful lawful]
        rfl
     refused := ⟨⟨Nat, Checkpoint.Format.natural, 1, [], []⟩, nofun⟩ }⟩

theorem Checkpoint_Format_decodeInto_registered :
    Regula.RegisteredDecision @Checkpoint.Format.decodeInto := ⟨⟩

theorem format_decode_into_value :
    Regula.ExecutableContract @Checkpoint.Format.decodeInto (fun decode =>
      ∀ (α : Type) (format : Checkpoint.Format α), format.Lawful →
        ∀ (values : List α) (suffix : List UInt8) (reversed : List α),
          @decode α format values.length (values.flatMap format.encode ++ suffix) reversed =
            some (reversed.reverse ++ values, suffix)) :=
  ⟨fun _ _ lawful => Checkpoint.Format.decodeInto_lawful lawful⟩

private theorem zero_read : Checkpoint.Format.decodeNatural [0] = some (0, []) := rfl

theorem natural_decode : Regula.ExecutableContract Checkpoint.Format.decodeNatural
    (fun decode =>
      Regula.Decides (·.isSome = true)
        (fun bytes : List UInt8 =>
          ∃ value rest, bytes = Checkpoint.Format.encodeNatural value ++ rest)
        decode) :=
  ⟨decides
    (fun bytes => by
      constructor
      · intro accepted
        obtain ⟨⟨value, rest⟩, read⟩ := Option.isSome_iff_exists.mp accepted
        exact ⟨value, rest, Checkpoint.Format.natural_canonical bytes value rest read⟩
      · rintro ⟨value, rest, rfl⟩
        rw [Checkpoint.Format.natural_lawful]
        rfl)
    ⟨[0], 0, [], Checkpoint.Format.natural_canonical _ _ _ zero_read⟩
    ⟨[], fun ⟨value, rest, same⟩ => by
      have read := Checkpoint.Format.natural_lawful value rest
      rw [← same] at read
      exact absurd read nofun⟩⟩

theorem Checkpoint_Format_decodeNatural_registered :
    Regula.RegisteredDecision @Checkpoint.Format.decodeNatural := ⟨⟩

theorem natural_decode_value : Regula.ExecutableContract Checkpoint.Format.decodeNatural
    (fun decode => ∀ (value : Nat) (suffix : List UInt8),
      decode (Checkpoint.Format.encodeNatural value ++ suffix) = some (value, suffix)) :=
  ⟨Checkpoint.Format.natural_lawful⟩

theorem natural_decode_into : Regula.ExecutableContract Checkpoint.Format.decodeNaturalInto
    (fun decode =>
      Regula.Decides (·.isSome = true)
        (fun input : List UInt8 × List Nat => ∃ value rest,
          input.1 = Checkpoint.Format.encodeNatural value ++ rest ∧ (input.2 = [] ∨ value ≠ 0))
        (Function.uncurry decode)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨bytes, lower⟩
      change (Checkpoint.Format.decodeNaturalInto bytes lower).isSome = true ↔ _
      have exact : ∀ value rest, Checkpoint.Format.decodeNatural bytes = some (value, rest) ↔
          bytes = Checkpoint.Format.encodeNatural value ++ rest := fun value rest =>
        ⟨Checkpoint.Format.natural_canonical bytes value rest,
          fun same => same ▸ Checkpoint.Format.natural_lawful value rest⟩
      cases lower with
      | nil =>
        change (Checkpoint.Format.decodeNatural bytes).isSome = true ↔ _
        simp only [true_or, and_true]
        constructor
        · intro accepted
          obtain ⟨⟨value, rest⟩, read⟩ := Option.isSome_iff_exists.mp accepted
          exact ⟨value, rest, (exact value rest).mp read⟩
        · rintro ⟨value, rest, same⟩
          rw [(exact value rest).mpr same]
          rfl
      | cons digit digits =>
        rw [Checkpoint.Format.decodeNaturalInto_lower,
          show Checkpoint.Format.decodeNaturalInto bytes [] =
            Checkpoint.Format.decodeNatural bytes from rfl]
        simp only [reduceCtorEq, false_or]
        cases read : Checkpoint.Format.decodeNatural bytes with
        | none =>
          simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨value, rest, same, -⟩
          rw [(exact value rest).mpr same] at read
          exact absurd read nofun
        | some pair =>
          rcases pair with ⟨high, tail⟩
          simp only [Option.bind_some]
          constructor
          · intro accepted
            by_cases zero : high = 0
            · simp [zero] at accepted
            · exact ⟨high, tail, (exact high tail).mp read, zero⟩
          · rintro ⟨value, rest, same, nonzero⟩
            have both := ((exact value rest).mpr same).symm.trans read
            simp only [Option.some.injEq, Prod.mk.injEq] at both
            rw [← both.1]
            simp [nonzero])
    ⟨([0], []), 0, [], Checkpoint.Format.natural_canonical _ _ _ zero_read, .inl rfl⟩
    ⟨([0], [1]), fun ⟨value, rest, same, nonzero⟩ => by
      have read := Checkpoint.Format.natural_lawful value rest
      rw [← same] at read
      have both := zero_read.symm.trans read
      simp only [Option.some.injEq, Prod.mk.injEq] at both
      rcases nonzero with empty | positive
      · exact absurd empty nofun
      · exact positive both.1.symm⟩⟩

theorem Checkpoint_Format_decodeNaturalInto_registered :
    Regula.RegisteredDecision @Checkpoint.Format.decodeNaturalInto := ⟨⟩

theorem natural_decode_into_value :
    Regula.ExecutableContract Checkpoint.Format.decodeNaturalInto (fun decode =>
      ∀ (bytes : List UInt8) (lower : Nat) (digits : List Nat),
        decode bytes (lower :: digits) =
          (decode bytes []).bind fun (high, tail) =>
            if high = 0 then none
            else some ((lower :: digits).foldl (fun value next => value * 128 + next) high,
              tail)) :=
  ⟨Checkpoint.Format.decodeNaturalInto_lower⟩

def littleEndian (width value : Nat) : List UInt8 :=
  (List.range width).map fun place => UInt8.ofNat (value / 256 ^ place)

private theorem encodeNat_littleEndian (width value : Nat) :
    Checkpoint.encodeNat width value = littleEndian width value := by
  induction width generalizing value with
  | zero => rfl
  | succ width hold =>
    rw [Checkpoint.encodeNat, hold, littleEndian, littleEndian, List.range_succ_eq_map,
      List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
    congr 1
    apply List.map_congr_left
    intro place _
    simp only [Function.comp_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem u64_codec : Regula.ExecutableContract Checkpoint.u64Codec (fun codec =>
    (∀ word : UInt64, codec.encode word = littleEndian 8 word.toNat) ∧ codec.Canonical ∧
      codec.encode 0x0102 = [2, 1, 0, 0, 0, 0, 0, 0]) :=
  ⟨⟨fun word => encodeNat_littleEndian 8 word.toNat, Checkpoint.u64Codec_canonical, rfl⟩⟩

theorem header_codec : Regula.ExecutableContract Checkpoint.headerCodec (fun codec =>
    (∀ header : Checkpoint.Header, codec.encode header =
      littleEndian 4 header.version.toNat ++ littleEndian 4 header.capacity.toNat ++
        littleEndian 4 header.learners.toNat ++ littleEndian 8 header.seed.toNat ++
        littleEndian 8 header.clock.toNat ++ littleEndian 4 header.criterion.toNat ++
        littleEndian 4 header.gain.bits.toNat ++ littleEndian 8 header.tilings.toNat ++
        littleEndian 4 header.units.toNat ++ littleEndian 4 header.supported.toNat ++
        littleEndian 4 header.order.toNat) ∧ codec.Canonical) :=
  ⟨⟨fun header => by
      simp only [Checkpoint.headerCodec, Checkpoint.Codec.iso, Checkpoint.Codec.pair,
        Checkpoint.u32Codec, Checkpoint.u64Codec, Checkpoint.binary32Codec, Checkpoint.wordCodec,
        encodeNat_littleEndian, List.append_assoc],
    Checkpoint.headerCodec_canonical⟩⟩

private theorem load_resumable (construction : AgentConstruction) (receiver : construction.State)
    (bytes : List UInt8) (accepted : (Checkpoint.load construction receiver bytes).isOk = true) :
    Resumable construction.profile := by
  cases supported : construction.profile.checkpointSupported with
  | true => exact (FeatureProfile.checkpoint_iff _).mp supported
  | false =>
    have refused : (Checkpoint.load construction receiver bytes).isOk = false := by
      unfold Checkpoint.load
      split
      · rfl
      · rename_i image admitted
        rw [AgentConstruction.State.restore_refuses receiver image ⟨_, admitted⟩ supported]
        rfl
    rw [refused] at accepted
    exact absurd accepted Bool.false_ne_true

structure Load where
  construction : AgentConstruction
  receiver : construction.State
  bytes : List UInt8

private theorem load_isOk_iff (construction : AgentConstruction) (receiver : construction.State)
    (bytes : List UInt8) :
    (Checkpoint.load construction receiver bytes).isOk = true ↔
      Resumable construction.profile ∧
        (Checkpoint.loadCandidate construction bytes).isOk = true := by
  constructor
  · intro accepted
    refine ⟨load_resumable construction receiver bytes accepted, ?_⟩
    unfold Checkpoint.load at accepted
    split at accepted
    · exact absurd accepted (by simp [Except.isOk, Except.toBool])
    · rename_i image admitted
      rw [admitted]
      rfl
  · rintro ⟨resumable, candOk⟩
    have supported : construction.profile.checkpointSupported = true :=
      (FeatureProfile.checkpoint_iff _).mpr resumable
    cases h : Checkpoint.loadCandidate construction bytes with
    | error e =>
      rw [h] at candOk
      exact absurd candOk (by simp [Except.isOk, Except.toBool])
    | ok image =>
      obtain ⟨restored, hrest, _⟩ :=
        AgentConstruction.State.restore_exact receiver image ⟨bytes, h⟩ supported
      unfold Checkpoint.load
      split
      · rename_i e he
        rw [h] at he
        cases he
      · rename_i img himg
        have hsame : image = img := Except.ok.inj (h.symm.trans himg)
        subst hsame
        rw [hrest]
        rfl

private theorem filterMap_lawfulAt {α β : Type} {format : Checkpoint.Format α}
    {pack : α → Option β} {unpack : β → α} {value : β}
    (inner : format.LawfulAt (unpack value)) (inv : pack (unpack value) = some value) :
    (format.filterMap pack unpack).LawfulAt value := by
  intro suffix
  simp [Checkpoint.Format.filterMap, inner, inv]

private theorem map_lawfulAt {α β : Type} {format : Checkpoint.Format α}
    {pack : α → β} {unpack : β → α} {value : β}
    (inner : format.LawfulAt (unpack value)) (inv : pack (unpack value) = value) :
    (format.map pack unpack).LawfulAt value :=
  filterMap_lawfulAt inner (congrArg some inv)

private theorem option_lawfulAt_none {α : Type} {format : Checkpoint.Format α} :
    format.option.LawfulAt none :=
  fun _ => rfl

private theorem option_lawfulAt_some {α : Type} {format : Checkpoint.Format α} {value : α}
    (inner : format.LawfulAt value) : format.option.LawfulAt (some value) := by
  intro suffix
  simp [Checkpoint.Format.option, inner]

private theorem sum_lawfulAt_inl {α β : Type} {left : Checkpoint.Format α}
    {right : Checkpoint.Format β} {value : α} (inner : left.LawfulAt value) :
    (left.sum right).LawfulAt (.inl value) := by
  intro suffix
  simp [Checkpoint.Format.sum, inner]

private theorem decodeInto_lawfulAt {α : Type} {format : Checkpoint.Format α} :
    ∀ (values : List α), (∀ v ∈ values, format.LawfulAt v) →
      ∀ (suffix : List UInt8) (reversed : List α),
        Checkpoint.Format.decodeInto format values.length
          (values.flatMap format.encode ++ suffix) reversed =
          some (reversed.reverse ++ values, suffix)
  | [], _, _, _ => by simp [Checkpoint.Format.decodeInto]
  | value :: values, lawful, suffix, reversed => by
    have head := lawful value List.mem_cons_self
    have tail := decodeInto_lawfulAt values
      (fun v hv => lawful v (List.mem_cons_of_mem _ hv)) suffix (value :: reversed)
    simp [Checkpoint.Format.decodeInto, List.append_assoc, head, tail]

private theorem vector_lawfulAt {α : Type} {format : Checkpoint.Format α} {count : Nat}
    {values : Vector α count} (lawful : ∀ v ∈ values.toList, format.LawfulAt v) :
    (format.vector count).LawfulAt values := by
  intro suffix
  have h := decodeInto_lawfulAt values.toList lawful suffix []
  simp only [Vector.length_toList, List.reverse_nil, List.nil_append] at h
  simp only [Checkpoint.Format.vector]
  split <;> rename_i result
  · rw [h] at result
    contradiction
  · rw [h] at result
    cases result
    cases values
    simp [Vector.toList]

private theorem vector_replicate_lawfulAt {α : Type} {format : Checkpoint.Format α}
    {count : Nat} {value : α} (lawful : format.LawfulAt value) :
    (format.vector count).LawfulAt (Vector.replicate count value) :=
  vector_lawfulAt fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hget : (Vector.replicate count value).toList[i]'hi = value := by simp
    rw [hget]
    exact lawful

private theorem list_lawfulAt_nil {α : Type} {format : Checkpoint.Format α} (bound : Nat) :
    (format.list bound).LawfulAt [] := by
  intro suffix
  simp [Checkpoint.Format.list, Checkpoint.u64Codec.roundtrip, Checkpoint.Format.decodeInto]

private theorem boundedFormat_lawfulAt {range : Interval32} (value : Bounded32 range) :
    (Checkpoint.boundedFormat range).LawfulAt value :=
  filterMap_lawfulAt (Checkpoint.binary32Codec.roundtrip value.value) (Bounded32.admit_self value)

private theorem weightFormat_lawfulAt {rule : ValueRule} (value : Weight rule) :
    (Checkpoint.weightFormat rule).LawfulAt value :=
  map_lawfulAt (boundedFormat_lawfulAt value.bounded) rfl

private theorem indexFormat_lawfulAt (dimension : Dimension) (index : FeatIdx dimension) :
    (Checkpoint.indexFormat dimension).LawfulAt index :=
  (Checkpoint.Format.fin_exact 4 dimension.capacity
    (Nat.le_of_lt dimension.wordBound)).lawful index

private theorem activeSetFormat_empty_lawfulAt (dimension : Dimension) :
    (Checkpoint.activeSetFormat dimension).LawfulAt (SwiftTd.ActiveSet.empty dimension) := by
  refine filterMap_lawfulAt (list_lawfulAt_nil dimension.capacity) ?_
  have huniq : unique (dimension := dimension) [] = SwiftTd.ActiveSet.empty dimension := by
    rw [unique_order]
    rfl
  simp [huniq, SwiftTd.ActiveSet.empty]

private theorem transientEntries_zero (dimension : Dimension) :
    Checkpoint.transientEntries (TransientState.zero dimension) = [] := by
  simp [Checkpoint.transientEntries, TransientState.zero_def]

private theorem transientOf_nil_zero (dimension : Dimension) :
    Checkpoint.transientOf [] (TransientState.zero dimension).vDelta
      (TransientState.zero dimension).vOld = TransientState.zero dimension := by
  simp [Checkpoint.transientOf, TransientState.zero_def]

private theorem initial_resumable (config : Acorn.Config) (dimension : Dimension) :
    (NumericState.initial config dimension).resumable true = true := by
  have hclear : ∀ index : FeatIdx dimension,
      (NumericState.initial config dimension).clearAt index = true := by
    intro index
    simp [NumericState.clearAt, NumericState.initial, TransientState.zero_def, Vector.get]
  have href : referenceRange.Contains .zero := by decide
  have hlast : ∀ index : FeatIdx dimension,
      ((NumericState.initial config dimension).transient.lastAlpha.get index).value = .zero := by
    intro index
    simp [NumericState.initial, TransientState.zero_def, Vector.get]
  unfold NumericState.resumable
  have helig : (NumericState.initial config dimension).transient.eligible.toList = [] := by
    simp [NumericState.initial, TransientState.zero_def]
  simp only [helig, List.foldl_nil, UniqueBuilder.empty_def, List.length_nil, beq_self_eq_true,
    Bool.true_and, List.all_nil, Bool.or_true, Bool.and_true, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  intro index _
  exact ⟨Or.inr (hclear index), hlast index ▸ href⟩

private def witnessManaged (config : Acorn.Config) (dimension : Dimension) :
    Managed config dimension :=
  ⟨NumericState.initial config dimension, true, .durable (initial_resumable config dimension)⟩

private theorem numericState_ext {config : Acorn.Config} {dimension : Dimension}
    {a b : NumericState config dimension}
    (hr : a.rails = b.rails) (hw : a.weights = b.weights)
    (hb : hr ▸ a.beta = b.beta) (ha : a.alpha = b.alpha) (ht : a.transient = b.transient) :
    a = b := by
  cases a
  cases b
  cases hr
  cases hw
  cases hb
  cases ha
  cases ht
  rfl

private theorem managedState_witness (config : Acorn.Config) (dimension : Dimension) :
    Checkpoint.managedState (Checkpoint.managedWords (witnessManaged config dimension)) =
      NumericState.initial config dimension := by
  have hbeta : Checkpoint.retypeBeta (NumericState.initial config dimension).beta =
      (NumericState.initial config dimension).beta := by
    apply Vector.ext
    intro i hi
    simp [Checkpoint.retypeBeta, NumericState.initial]
  have halpha : (Checkpoint.retypeBeta (NumericState.initial config dimension).beta).map
      (fun stored => stored.alpha) = (NumericState.initial config dimension).alpha := by
    rw [hbeta]
    apply Vector.ext
    intro i hi
    simp [NumericState.initial]
  have htrans : Checkpoint.transientOf
      (Checkpoint.transientEntries (NumericState.initial config dimension).transient)
      (NumericState.initial config dimension).transient.vDelta
      (NumericState.initial config dimension).transient.vOld =
      (NumericState.initial config dimension).transient := by
    change Checkpoint.transientOf (Checkpoint.transientEntries (TransientState.zero dimension))
      (TransientState.zero dimension).vDelta (TransientState.zero dimension).vOld =
      TransientState.zero dimension
    rw [transientEntries_zero, transientOf_nil_zero]
  exact numericState_ext rfl rfl hbeta halpha htrans

private theorem managed_ext {config : Acorn.Config} {dimension : Dimension}
    {a b : Managed config dimension} (hs : a.state = b.state) (hp : a.phase = b.phase) :
    a = b := by
  cases a
  cases b
  cases hs
  cases hp
  rfl

private theorem managedPack_witness (config : Acorn.Config) (dimension : Dimension) :
    Checkpoint.managedPack (Checkpoint.managedWords (witnessManaged config dimension)) =
      some (witnessManaged config dimension) := by
  unfold Checkpoint.managedPack
  have hst := managedState_witness config dimension
  have hres : (Checkpoint.managedState (Checkpoint.managedWords (witnessManaged config dimension))).resumable
      (Checkpoint.managedWords (witnessManaged config dimension)).2.2.2.2.2 = true := by
    rw [hst]
    exact initial_resumable config dimension
  rw [dite_eq_left hres]
  exact congrArg some (managed_ext hst rfl)

private theorem managedFormat_witness_lawfulAt (config : Acorn.Config) (dimension : Dimension) :
    (Checkpoint.managedFormat config dimension).LawfulAt (witnessManaged config dimension) := by
  refine filterMap_lawfulAt ?_ (managedPack_witness config dimension)
  refine Checkpoint.Format.pair_lawfulAt
    (vector_lawfulAt fun _ _ => weightFormat_lawfulAt _)
    (Checkpoint.Format.pair_lawfulAt
      (vector_lawfulAt fun _ _ => boundedFormat_lawfulAt _)
      (Checkpoint.Format.pair_lawfulAt ?_
        (Checkpoint.Format.pair_lawfulAt
          (Checkpoint.binary32Codec.roundtrip _)
          (Checkpoint.Format.pair_lawfulAt
            (Checkpoint.binary32Codec.roundtrip _)
            (Checkpoint.Format.bool_exact.lawful _)))))
  change (((Checkpoint.indexFormat dimension).pair (Checkpoint.binary32Format.vector 9)).list
    dimension.capacity).LawfulAt (Checkpoint.transientEntries (TransientState.zero dimension))
  rw [transientEntries_zero]
  exact list_lawfulAt_nil dimension.capacity

private def witnessController (config : Acorn.Config) (dimension : Dimension) (actions : Nat) :
    Controller config dimension actions :=
  ⟨Vector.replicate actions (witnessManaged config dimension), .zero, .zero, false⟩

private theorem controllerFormat_witness_lawfulAt (config : Acorn.Config) (dimension : Dimension)
    (actions : Nat) :
    (Checkpoint.controllerFormat config dimension actions).LawfulAt
      (witnessController config dimension actions) :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (vector_replicate_lawfulAt (managedFormat_witness_lawfulAt config dimension))
      (Checkpoint.Format.pair_lawfulAt
        (Checkpoint.binary32Codec.roundtrip _)
        (Checkpoint.Format.pair_lawfulAt
          (Checkpoint.binary32Codec.roundtrip _)
          (Checkpoint.Format.bool_exact.lawful _))))
    rfl

private theorem filterMap_replicate_none (n : Nat) {α : Type} :
    (List.replicate n (none : Option α)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private def witnessRanked (dimension : Dimension) : RankedFeatures dimension :=
  RankedFeatures.ofSlots (Vector.replicate _ none) (by simp)
    (Checkpoint.slots_distinct _ (by
      rw [Vector.toList_replicate, filterMap_replicate_none]
      exact List.nodup_nil))

private theorem rankedFormat_witness_lawfulAt (dimension : Dimension) :
    (Checkpoint.rankedFormat dimension).LawfulAt (witnessRanked dimension) := by
  refine filterMap_lawfulAt
    (vector_lawfulAt fun v _ => by
      cases v with
      | none => exact option_lawfulAt_none
      | some i => exact option_lawfulAt_some (indexFormat_lawfulAt dimension i)) ?_
  unfold Checkpoint.rankedPack witnessRanked
  have hslots : (RankedFeatures.ofSlots (Vector.replicate (rankDimension dimension).capacity none)
      (by simp) (Checkpoint.slots_distinct _ (by
        rw [Vector.toList_replicate, filterMap_replicate_none]
        exact List.nodup_nil))).slots = Vector.replicate _ none := by
    rw [RankedFeatures.ofSlots_def]
  have hfilt : (Vector.replicate (rankDimension dimension).capacity
      (none : Option (FeatIdx dimension))).toList.filterMap id = [] := by
    rw [Vector.toList_replicate, filterMap_replicate_none]
  have huniq : (unique (dimension := dimension) []).indices = [] := by
    rw [unique_order]
    rfl
  rw [hslots]
  simp only [Vector.getElem_replicate, ↓reduceDIte, hfilt, huniq]

private def witnessTransition (dimension : Dimension) : Transition dimension .discounted :=
  ⟨witnessRanked dimension, Vector.replicate _ (witnessManaged _ _),
    Vector.replicate _ (witnessManaged _ _)⟩

private theorem transitionFormat_witness_lawfulAt (dimension : Dimension) :
    (Checkpoint.transitionFormat dimension .discounted).LawfulAt
      (witnessTransition dimension) :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (rankedFormat_witness_lawfulAt dimension)
      (Checkpoint.Format.pair_lawfulAt
        (vector_replicate_lawfulAt (managedFormat_witness_lawfulAt _ _))
        (vector_replicate_lawfulAt (managedFormat_witness_lawfulAt _ _))))
    rfl

private def witnessModel (dimension : Dimension) : Model dimension .discounted :=
  .discounted (witnessManaged _ _) (witnessManaged _ _) (witnessTransition dimension)

private theorem modelFormat_witness_lawfulAt (dimension : Dimension) :
    (Checkpoint.modelFormat dimension .discounted).LawfulAt (witnessModel dimension) :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (managedFormat_witness_lawfulAt _ dimension)
      (Checkpoint.Format.pair_lawfulAt
        (managedFormat_witness_lawfulAt _ dimension)
        (transitionFormat_witness_lawfulAt dimension)))
    rfl

private def witnessDemonBank (dimension : Dimension) :
    (discounts : List Discount) → DemonBank dimension discounts
  | [] => .nil
  | _ :: rest => .cons (witnessManaged _ _) (witnessDemonBank dimension rest)

private theorem demonBankFormat_witness_lawfulAt (dimension : Dimension) :
    ∀ discounts : List Discount,
      (Checkpoint.demonBankFormat dimension discounts).LawfulAt
        (witnessDemonBank dimension discounts)
  | [] => map_lawfulAt (Checkpoint.Format.unit_exact.lawful ()) rfl
  | _ :: rest =>
    map_lawfulAt
      (Checkpoint.Format.pair_lawfulAt
        (managedFormat_witness_lawfulAt _ dimension)
        (demonBankFormat_witness_lawfulAt dimension rest))
      rfl

private def witnessSkill (actions : Word.Count) (config : Features.Config) (dimension : Dimension)
    (discounts : List Discount) : Skill actions config .discounted dimension discounts :=
  ⟨.learned .neutral, witnessController _ _ _, witnessModel _, none⟩

private theorem skillFormat_witness_lawfulAt (actions : Word.Count) (config : Features.Config)
    (dimension : Dimension) (discounts : List Discount) :
    (Checkpoint.skillFormat actions config .discounted dimension discounts).LawfulAt
      (witnessSkill actions config dimension discounts) :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (map_lawfulAt
        (sum_lawfulAt_inl
          (filterMap_lawfulAt (Checkpoint.assignmentCodec.roundtrip _)
            (Assignment.words_roundtrip dimension .neutral)))
        rfl)
      (Checkpoint.Format.pair_lawfulAt
        (controllerFormat_witness_lawfulAt _ dimension actions.word.toNat)
        (Checkpoint.Format.pair_lawfulAt
          (modelFormat_witness_lawfulAt dimension)
          option_lawfulAt_none)))
    rfl

private def witnessEnsemble (actions : Word.Count) (config : Features.Config)
    (dimension : Dimension) (discounts : List Discount) :
    Ensemble actions config .discounted dimension discounts :=
  ⟨witnessController _ _ _, witnessController _ _ _,
    Vector.replicate _ (witnessSkill actions config dimension discounts),
    witnessDemonBank dimension discounts⟩

private theorem ensembleFormat_witness_lawfulAt (actions : Word.Count) (config : Features.Config)
    (dimension : Dimension) (discounts : List Discount) :
    (Checkpoint.ensembleFormat actions config .discounted dimension discounts).LawfulAt
      (witnessEnsemble actions config dimension discounts) :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (controllerFormat_witness_lawfulAt _ dimension actions.word.toNat)
      (Checkpoint.Format.pair_lawfulAt
        (controllerFormat_witness_lawfulAt _ dimension Acorn.FeatureConstants.metaActionCount)
        (Checkpoint.Format.pair_lawfulAt
          (vector_replicate_lawfulAt (skillFormat_witness_lawfulAt actions config dimension discounts))
          (demonBankFormat_witness_lawfulAt dimension discounts))))
    rfl

private theorem representationFormat_lawfulAt (shape : PatchShape) (config : Features.Config)
    (representation : Representation shape config) :
    (Checkpoint.representationFormat shape config).LawfulAt representation :=
  map_lawfulAt
    (filterMap_lawfulAt
      (Checkpoint.Format.pair_lawfulAt (Checkpoint.u64Codec.roundtrip _)
        (Checkpoint.testerCodec.roundtrip _))
      (Progress.words_roundtrip representation.progress))
    (by
      cases representation
      rename_i progress bank identity
      subst identity
      rw [Representation.restore_def])

private theorem predictionCacheFormat_lawfulAt :
    ∀ {discounts : List Discount} (cache : PredictionCache discounts),
      (Checkpoint.predictionCacheFormat discounts).LawfulAt cache
  | [], .nil => map_lawfulAt (Checkpoint.Format.unit_exact.lawful ()) rfl
  | _ :: _, .cons value tail =>
    map_lawfulAt
      (Checkpoint.Format.pair_lawfulAt
        (boundedFormat_lawfulAt value)
        (predictionCacheFormat_lawfulAt tail))
      rfl

private theorem modelCacheFormat_lawfulAt (cache : ModelCache) :
    Checkpoint.modelCacheFormat.LawfulAt cache :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (Checkpoint.binary32Codec.roundtrip _)
      (Checkpoint.Format.pair_lawfulAt
        (Checkpoint.binary32Codec.roundtrip _)
        (Checkpoint.binary32Codec.roundtrip _)))
    rfl

private theorem rngFormat_lawfulAt (rng : Rng.Xoshiro256) :
    Checkpoint.rngFormat.LawfulAt rng :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (Checkpoint.u64Codec.roundtrip _)
      (Checkpoint.Format.pair_lawfulAt
        (Checkpoint.u64Codec.roundtrip _)
        (Checkpoint.Format.pair_lawfulAt
          (Checkpoint.u64Codec.roundtrip _)
          (Checkpoint.u64Codec.roundtrip _))))
    rfl

private theorem optionMaxDuration_fits :
    Acorn.FeatureConstants.optionMaxDuration ≤ 256 ^ 4 :=
  Nat.le_trans (by decide : Acorn.FeatureConstants.optionMaxDuration ≤ 256)
    (by
      calc 256 = 256 ^ 1 := (Nat.pow_one 256).symm
        _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) (by decide))

private theorem countLimit_succ_fits : Agreement.countLimit + 1 ≤ 256 ^ 8 := by
  have hpow : (2 : Nat) ^ 64 = 256 ^ 8 := by
    change 2 ^ (8 * 8) = (2 ^ 8) ^ 8
    exact Nat.pow_mul 2 8 8
  have hpos : 0 < (2 : Nat) ^ 64 := Nat.pow_pos (by decide)
  change 2 ^ 64 - 1 + 1 ≤ 256 ^ 8
  omega

private def witnessRecent (dimension : Dimension) : RecentFeatures dimension :=
  ⟨Vector.replicate _ (SwiftTd.ActiveSet.empty dimension), ⟨0, by decide⟩, ⟨0, by decide⟩⟩

private theorem smallFormat_lawfulAt (count : Nat) (fits : count ≤ 256 ^ 4) (value : Fin count) :
    (Checkpoint.smallFormat count).LawfulAt value :=
  (Checkpoint.Format.fin_exact 4 count fits).lawful value

private theorem recentFormat_lawfulAt (dimension : Dimension) (recent : RecentFeatures dimension)
    (hframes : ∀ v ∈ recent.frames.toList, (Checkpoint.activeSetFormat dimension).LawfulAt v) :
    (Checkpoint.recentFormat dimension).LawfulAt recent :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (vector_lawfulAt hframes)
      (Checkpoint.Format.pair_lawfulAt
        (smallFormat_lawfulAt Acorn.FeatureConstants.optionMaxDuration optionMaxDuration_fits
          recent.next)
        (smallFormat_lawfulAt Acorn.FeatureConstants.optionMaxDuration optionMaxDuration_fits
          recent.cursor)))
    rfl

private def witnessReferences (discounts : List Discount) :
    TemporalReferences narrow discounts (OptionActivation (resumable.mode != .frozen))
      (CommittedRun Grid.interface.actions (resumable.mode != .frozen))
      (Option (TemporalDecision Grid.interface.actions)) :=
  ⟨PredictionCache.initial discounts, Vector.replicate _ .zero,
    Vector.replicate _ ModelCache.initial, .idle, 0, Vector.replicate _ .zero, 0, .zero,
    ⟨0, 0, 0, 0⟩, false, none, witnessRecent narrow⟩

private theorem legalSum_zero (quantity : Lifetime.Quantity) :
    Lifetime.LegalSum quantity 0 ⟨0⟩ := by
  cases quantity with
  | reward => decide
  | squaredError discount => cases discount <;> decide

private def witnessSum (quantity : Lifetime.Quantity) : Lifetime.SumCount quantity :=
  ⟨0, ⟨0⟩, .durable 0 ⟨0⟩ (legalSum_zero quantity)⟩

private theorem sumFormat_witness_lawfulAt (quantity : Lifetime.Quantity) :
    (Checkpoint.sumFormat quantity).LawfulAt (witnessSum quantity) := by
  refine filterMap_lawfulAt (Checkpoint.sumCodec.roundtrip _) ?_
  unfold Checkpoint.admitSum Checkpoint.sumWords witnessSum
  rw [Lifetime.SumCount.admit_def, dite_eq_left (legalSum_zero quantity)]

private theorem goalFormat_lawfulAt (record : Lifetime.GoalTotals) :
    Checkpoint.goalFormat.LawfulAt record := by
  refine filterMap_lawfulAt (Checkpoint.goalCodec.roundtrip _) ?_
  unfold Checkpoint.admitGoal Checkpoint.goalWords
  rw [dite_eq_left ⟨record.successesBound, record.emptySteps⟩]

private def witnessDemonStats (discount : Discount) : Lifetime.DemonStats discount :=
  ⟨⟨witnessSum (.squaredError discount), Prediction.project discount .zero,
      Bounded32.projectSymmetric (Lifetime.errorRange discount) .zero⟩,
    Vector.replicate _ none, Agreement.Channel.empty discount,
    ⟨Lifetime.settlementHorizon discount, rfl⟩⟩

private def witnessDemonRecords : (discounts : List Discount) → Lifetime.DemonRecords discounts
  | [] => .nil
  | discount :: rest => .cons (witnessDemonStats discount) (witnessDemonRecords rest)

private theorem demonRecordsFormat_witness_lawfulAt :
    ∀ discounts : List Discount,
      (Checkpoint.demonRecordsFormat discounts).LawfulAt (witnessDemonRecords discounts)
  | [] => map_lawfulAt (Checkpoint.Format.unit_exact.lawful ()) rfl
  | discount :: rest =>
    map_lawfulAt
      (Checkpoint.Format.pair_lawfulAt
        (map_lawfulAt
          (Checkpoint.Format.pair_lawfulAt
            (map_lawfulAt
              (Checkpoint.Format.pair_lawfulAt
                (sumFormat_witness_lawfulAt (.squaredError discount))
                (Checkpoint.Format.pair_lawfulAt
                  (boundedFormat_lawfulAt _)
                  (boundedFormat_lawfulAt _)))
              rfl)
            (Checkpoint.Format.pair_lawfulAt
              (vector_replicate_lawfulAt option_lawfulAt_none)
              (map_lawfulAt
                (Checkpoint.Format.pair_lawfulAt
                  (filterMap_lawfulAt
                    (Checkpoint.Format.pair_lawfulAt
                      ((Checkpoint.Format.fin_exact 8 (Agreement.countLimit + 1)
                        countLimit_succ_fits).lawful _)
                      (Checkpoint.Format.natural_exact.lawful _))
                    (by dsimp only; rw [dite_eq_left (witnessDemonStats discount).agreement.total.bounded]))
                  (Checkpoint.Format.pair_lawfulAt
                    option_lawfulAt_none
                    (Checkpoint.Format.pair_lawfulAt
                      option_lawfulAt_none
                      (Checkpoint.Format.pair_lawfulAt
                        option_lawfulAt_none
                        (Checkpoint.Format.pair_lawfulAt
                          ((Checkpoint.Format.fin_exact 8 (Agreement.countLimit + 1)
                            countLimit_succ_fits).lawful _)
                          option_lawfulAt_none)))))
                rfl)))
          rfl)
        (demonRecordsFormat_witness_lawfulAt rest))
      rfl

private def witnessStats (discounts : List Discount) : Lifetime.Stats discounts :=
  ⟨witnessSum .reward, Vector.replicate _ (witnessSum .reward),
    Vector.replicate _ (witnessSum .reward), witnessDemonRecords discounts,
    Vector.replicate _ (witnessSum (.squaredError .g99)),
    Vector.replicate _ Lifetime.OptionEpisodes.initial,
    Vector.replicate _ Lifetime.GoalTotals.initial,
    Vector.replicate _ (Vector.replicate _ Lifetime.GoalTotals.initial),
    none, Vector.replicate _ none, none, false⟩

private theorem statsFormat_witness_lawfulAt (discounts : List Discount) :
    (Checkpoint.statsFormat discounts).LawfulAt (witnessStats discounts) :=
  map_lawfulAt
    (Checkpoint.Format.pair_lawfulAt
      (sumFormat_witness_lawfulAt .reward)
      (Checkpoint.Format.pair_lawfulAt
        (vector_replicate_lawfulAt (sumFormat_witness_lawfulAt .reward))
        (Checkpoint.Format.pair_lawfulAt
          (vector_replicate_lawfulAt (sumFormat_witness_lawfulAt .reward))
          (Checkpoint.Format.pair_lawfulAt
            (demonRecordsFormat_witness_lawfulAt discounts)
            (Checkpoint.Format.pair_lawfulAt
              (vector_replicate_lawfulAt (sumFormat_witness_lawfulAt (.squaredError .g99)))
              (Checkpoint.Format.pair_lawfulAt
                (vector_replicate_lawfulAt (Checkpoint.episodesCodec.roundtrip _))
                (Checkpoint.Format.pair_lawfulAt
                  (vector_replicate_lawfulAt (goalFormat_lawfulAt _))
                  (Checkpoint.Format.pair_lawfulAt
                    (vector_replicate_lawfulAt (vector_replicate_lawfulAt (goalFormat_lawfulAt _)))
                    (Checkpoint.Format.pair_lawfulAt
                      option_lawfulAt_none
                      (Checkpoint.Format.pair_lawfulAt
                        (vector_replicate_lawfulAt option_lawfulAt_none)
                        (Checkpoint.Format.pair_lawfulAt
                          option_lawfulAt_none
                          (Checkpoint.Format.bool_exact.lawful _))))))))))))
    rfl

private def witnessControl : TemporalControl Grid.interface resumable bank .discounted narrow :=
  ⟨⟨⟨Representation.initial _ _, witnessEnsemble _ _ _ _⟩, witnessReferences _⟩,
    .perStep, rfl, AverageRewardTracker.initial, .declared, witnessStats _⟩

private theorem witnessControl_aligned : witnessControl.Aligned := by
  constructor
  · intro slot
    simp [witnessControl, witnessEnsemble, witnessSkill, Interest.Aligned]
  · intro left right unit named _
    simp [witnessControl, witnessEnsemble, witnessSkill, Interest.held_learned,
      Assignment.identity_neutral] at named

private theorem witnessControl_episodes : witnessControl.Episodes := by
  refine ⟨?_, fun _ => rfl, ?_, fun h => by cases h⟩
  · intro slot
    simpa [witnessControl, TemporalControl.activeSlot, witnessReferences, Occupancy.executing,
      witnessStats] using Lifetime.OptionEpisodes.initial_valid
  · intro slot active
    simp [witnessControl, TemporalControl.activeSlot, witnessReferences, Occupancy.executing]
      at active

private def witnessImage : (construction resumable).Image :=
  ⟨⟨witnessControl, witnessControl_aligned, witnessControl_episodes⟩⟩

private theorem imageFormat_witness_lawfulAt :
    (Checkpoint.imageFormat (construction resumable)).LawfulAt witnessImage := by
  refine map_lawfulAt ?_ rfl
  refine filterMap_lawfulAt ?_ (by
    unfold Checkpoint.imagePack witnessImage
    exact (dite_eq_left witnessControl_aligned).trans (dite_eq_left witnessControl_episodes))
  refine filterMap_lawfulAt ?_ (by
    unfold Checkpoint.controlPack witnessImage
    exact dite_eq_left witnessControl.creditMatches)
  refine Checkpoint.Format.pair_lawfulAt
    (map_lawfulAt
      (Checkpoint.Format.pair_lawfulAt
        (map_lawfulAt
          (Checkpoint.Format.pair_lawfulAt
            (representationFormat_lawfulAt _ _ _)
            (ensembleFormat_witness_lawfulAt _ _ _ _))
          rfl)
        (map_lawfulAt
          (Checkpoint.Format.pair_lawfulAt
            (predictionCacheFormat_lawfulAt _)
            (Checkpoint.Format.pair_lawfulAt
              (vector_replicate_lawfulAt (Checkpoint.binary32Codec.roundtrip _))
              (Checkpoint.Format.pair_lawfulAt
                (vector_replicate_lawfulAt (modelCacheFormat_lawfulAt _))
                (Checkpoint.Format.pair_lawfulAt
                  (map_lawfulAt (sum_lawfulAt_inl (Checkpoint.Format.unit_exact.lawful ())) rfl)
                  (Checkpoint.Format.pair_lawfulAt
                    (Checkpoint.u64Codec.roundtrip _)
                    (Checkpoint.Format.pair_lawfulAt
                      (vector_replicate_lawfulAt (Checkpoint.binary32Codec.roundtrip _))
                      (Checkpoint.Format.pair_lawfulAt
                        (Checkpoint.Format.byte_exact.lawful _)
                        (Checkpoint.Format.pair_lawfulAt
                          (Checkpoint.binary32Codec.roundtrip _)
                          (Checkpoint.Format.pair_lawfulAt
                            (rngFormat_lawfulAt _)
                            (Checkpoint.Format.pair_lawfulAt
                              (Checkpoint.Format.bool_exact.lawful _)
                              (Checkpoint.Format.pair_lawfulAt
                                option_lawfulAt_none
                                (recentFormat_lawfulAt narrow (witnessRecent narrow) fun v hv => by
                                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
                                  have hget : (witnessRecent narrow).frames.toList[i]'hi =
                                      SwiftTd.ActiveSet.empty narrow := by
                                    simp [witnessRecent]
                                  rw [hget]
                                  exact activeSetFormat_empty_lawfulAt narrow))))))))))))
          rfl))
      rfl)
    (Checkpoint.Format.pair_lawfulAt
      (map_lawfulAt (sum_lawfulAt_inl (Checkpoint.Format.unit_exact.lawful ())) rfl)
      (Checkpoint.Format.pair_lawfulAt
        (map_lawfulAt (boundedFormat_lawfulAt _) rfl)
        (Checkpoint.Format.pair_lawfulAt
          (map_lawfulAt (Checkpoint.Format.unit_exact.lawful ()) rfl)
          (statsFormat_witness_lawfulAt _))))

private theorem loadCandidate_witness_ok :
    Checkpoint.loadCandidate (construction resumable)
        (Checkpoint.encode (Checkpoint.imagePayload (construction resumable) witnessImage)) =
      .ok witnessImage := by
  let payload := Checkpoint.imagePayload (construction resumable) witnessImage
  change Checkpoint.loadCandidate (construction resumable) (Checkpoint.encode payload) =
    .ok witnessImage
  have hgain : RewardRate.admit witnessImage.image.control.average.rate.value =
      some witnessImage.image.control.average.rate :=
    Bounded32.admit_self witnessImage.image.control.average.rate
  have hresumable : (construction resumable).profile.Resumable := ⟨rfl, rfl, rfl, rfl⟩
  have hsupported : (construction resumable).profile.checkpointSupported = true := rfl
  have hunits : (construction resumable).config.units.count.toUInt32.toNat =
      (construction resumable).config.units.count := by decide
  have hheader : Checkpoint.admitHeader (construction resumable) payload.header =
      .ok witnessImage.image.control.average.rate := by
    rw [Checkpoint.admitHeader_checks]
    exact ⟨rfl, rfl, hgain, rfl, rfl, rfl, hsupported,
      by simp [payload, Checkpoint.imagePayload, hresumable],
      rfl, by simpa [payload, Checkpoint.imagePayload] using hunits, rfl⟩
  have hdecode : (Checkpoint.imageFormat (construction resumable)).decode payload.body =
      some (witnessImage, []) := by
    simpa [payload, Checkpoint.imagePayload] using imageFormat_witness_lawfulAt []
  have hpayload : Checkpoint.admitPayload (construction resumable) payload = .ok witnessImage := by
    unfold Checkpoint.admitPayload
    rw [hheader]
    simp only [bind, Except.bind, hdecode]
    simp [payload, Checkpoint.imagePayload, pure, Except.pure]
  have hlen : ¬ (Checkpoint.encode payload).length < 72 := by
    have hsize := Checkpoint.encoded_size payload
    omega
  have hmagic : (Checkpoint.encode payload).take Checkpoint.magic.length = Checkpoint.magic := by
    simp [Checkpoint.encode, List.append_assoc]
  have hhdrDec : Checkpoint.headerCodec.decode ((Checkpoint.encode payload).drop Checkpoint.magic.length) =
      some (payload.header, payload.body ++ Checkpoint.u64Codec.encode (Rng.fnv payload.signed)) := by
    simp only [Checkpoint.encode, Checkpoint.Payload.signed, List.append_assoc, List.drop_left]
    exact Checkpoint.headerCodec.roundtrip payload.header _
  unfold Checkpoint.loadCandidate
  simp only [hlen, decide_false, hmagic, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, hhdrDec]
  rw [hheader]
  simp only [bind, Except.bind, Checkpoint.roundtrip]
  exact hpayload

private theorem loadCandidate_empty_not_ok :
    ¬ (Resumable (construction resumable).profile ∧
      (Checkpoint.loadCandidate (construction resumable) []).isOk = true) := by
  rintro ⟨_, hok⟩
  have hcand : Checkpoint.loadCandidate (construction resumable) [] = .error .notACheckpoint := by
    simp [Checkpoint.loadCandidate, Checkpoint.magic, Acorn.FeatureConstants.checkpointMagic,
      bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  rw [hcand] at hok
  exact Bool.noConfusion hok

private theorem resume_isOk_iff (construction : AgentConstruction) (receiver : construction.State)
    (bytes : List UInt8) :
    (Checkpoint.resume construction receiver bytes).isOk = true ↔
      Resumable construction.profile ∧
        (Checkpoint.loadCandidate construction bytes).isOk = true := by
  have hmap : (Checkpoint.resume construction receiver bytes).isOk =
      (Checkpoint.load construction receiver bytes).isOk := by
    unfold Checkpoint.resume
    cases Checkpoint.load construction receiver bytes <;> rfl
  rw [hmap]
  exact load_isOk_iff construction receiver bytes

theorem checkpoint_load : Regula.ExecutableContract Checkpoint.load (fun load =>
    Regula.Decides (· = true)
      (fun input : Load =>
        Resumable input.construction.profile ∧
          (Checkpoint.loadCandidate input.construction input.bytes).isOk = true)
      (Regula.Dependent.isOk fun input : Load =>
        load input.construction input.receiver input.bytes)) :=
  ⟨decides
    (fun input => load_isOk_iff input.construction input.receiver input.bytes)
    ⟨⟨construction resumable, AgentConstruction.initial _,
        Checkpoint.encode (Checkpoint.imagePayload (construction resumable) witnessImage)⟩,
      ⟨rfl, rfl, rfl, rfl⟩, by rw [loadCandidate_witness_ok]; rfl⟩
    ⟨⟨construction resumable, AgentConstruction.initial _, []⟩, loadCandidate_empty_not_ok⟩⟩

theorem Checkpoint_load_registered : Regula.RegisteredDecision @Checkpoint.load := ⟨⟩

theorem sum_admit : Regula.ExecutableContract Checkpoint.admitSum (fun admit =>
    Regula.Decides (· = true)
      (fun input : Lifetime.Quantity × Checkpoint.SumWords =>
        Lifetime.LegalSum input.1 input.2.1 input.2.2)
      (Regula.Dependent.isSome fun input : Lifetime.Quantity × Checkpoint.SumWords =>
        admit input.1 input.2)) :=
  ⟨decides
    (fun input => by
      change (Checkpoint.admitSum input.1 input.2).isSome = true ↔ _
      unfold Checkpoint.admitSum
      rw [Lifetime.SumCount.admit_def]
      exact dite_isSome _)
    ⟨(.reward, (0, ⟨0⟩)), by decide⟩
    ⟨(.reward, (1, ⟨0x4000000000000000⟩)), by decide⟩⟩

theorem Checkpoint_admitSum_registered : Regula.RegisteredDecision @Checkpoint.admitSum := ⟨⟩

theorem checkpoint_resume : Regula.ExecutableContract Checkpoint.resume (fun resume =>
    Regula.Decides (· = true)
      (fun input : Load =>
        Resumable input.construction.profile ∧
          (Checkpoint.loadCandidate input.construction input.bytes).isOk = true)
      (Regula.Dependent.isOk fun input : Load =>
        resume input.construction input.receiver input.bytes)) :=
  ⟨decides
    (fun input => resume_isOk_iff input.construction input.receiver input.bytes)
    ⟨⟨construction resumable, AgentConstruction.initial _,
        Checkpoint.encode (Checkpoint.imagePayload (construction resumable) witnessImage)⟩,
      ⟨rfl, rfl, rfl, rfl⟩, by rw [loadCandidate_witness_ok]; rfl⟩
    ⟨⟨construction resumable, AgentConstruction.initial _, []⟩, loadCandidate_empty_not_ok⟩⟩

theorem Checkpoint_resume_registered : Regula.RegisteredDecision @Checkpoint.resume := ⟨⟩

end Acorn.Decisions
