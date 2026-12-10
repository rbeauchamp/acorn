module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import Acorn.Host.Checkpoint.Snapshot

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

private theorem load_empty_isOk_false :
    (Checkpoint.load (construction resumable) (AgentConstruction.initial _) []).isOk = false := by
  have hcand : Checkpoint.loadCandidate (construction resumable) [] = .error .notACheckpoint := by
    simp [Checkpoint.loadCandidate, Checkpoint.magic, Acorn.FeatureConstants.checkpointMagic,
      bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  unfold Checkpoint.load
  split
  · rfl
  · rename_i img himg
    rw [hcand] at himg
    cases himg

theorem checkpoint_load : Regula.ExecutableContract Checkpoint.load (fun load =>
    Regula.DecidesSoundly (· = false)
      (fun input : Load =>
        ¬ (Resumable input.construction.profile ∧
          (Checkpoint.loadCandidate input.construction input.bytes).isOk = true))
      (Regula.Dependent.isOk fun input : Load =>
        load input.construction input.receiver input.bytes)) :=
  ⟨⟨fun input refused h => by
      have ok := (load_isOk_iff input.construction input.receiver input.bytes).mpr h
      change (Checkpoint.load input.construction input.receiver input.bytes).isOk = false at refused
      rw [ok] at refused
      exact Bool.noConfusion refused,
    ⟨⟨construction resumable, AgentConstruction.initial _, []⟩, load_empty_isOk_false⟩⟩⟩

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
    Regula.DecidesSoundly (· = false)
      (fun input : Load =>
        ¬ (Resumable input.construction.profile ∧
          (Checkpoint.loadCandidate input.construction input.bytes).isOk = true))
      (Regula.Dependent.isOk fun input : Load =>
        resume input.construction input.receiver input.bytes)) :=
  ⟨⟨fun input refused h => by
      have ok := (load_isOk_iff input.construction input.receiver input.bytes).mpr h
      change ((Checkpoint.load input.construction input.receiver input.bytes).map _).isOk = false
        at refused
      cases hload : Checkpoint.load input.construction input.receiver input.bytes with
      | error e =>
        rw [hload] at ok
        exact absurd ok (by simp [Except.isOk, Except.toBool])
      | ok s =>
        rw [hload] at refused
        exact absurd refused (by simp [Except.map, Except.isOk, Except.toBool]),
    ⟨⟨construction resumable, AgentConstruction.initial _, []⟩, by
      change ((Checkpoint.load (construction resumable) (AgentConstruction.initial _) []).map
        (·.beginSession)).isOk = false
      have h := load_empty_isOk_false
      cases hload : Checkpoint.load (construction resumable) (AgentConstruction.initial _) [] with
      | error e => rfl
      | ok s =>
        rw [hload] at h
        exact absurd h (by simp [Except.isOk, Except.toBool])⟩⟩⟩

theorem Checkpoint_resume_registered : Regula.RegisteredDecision @Checkpoint.resume := ⟨⟩

end Acorn.Decisions
