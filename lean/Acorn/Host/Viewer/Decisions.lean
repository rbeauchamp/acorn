module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import Acorn.Host.Viewer.Admission
public import Acorn.Host.Viewer.BrowserStore
public import Acorn.Host.Viewer.ControlRequest
public import Acorn.Host.Viewer.GoalProtocol
public import Acorn.Host.Viewer.Line
public import Acorn.Host.Viewer.Options
public import Acorn.Host.Viewer.WireNumber
public import Acorn.Host.Viewer.WorldMemory

@[expose] public section

namespace Acorn.Decisions
open Features Handcrafted
open Host.Viewer
private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

private theorem dite_isSome.{u} {α : Type u} {condition : Prop} [Decidable condition]
    (accept : condition → α) :
    (if holds : condition then some (accept holds) else none).isSome = true ↔ condition := by
  split <;> simp_all

private theorem present.{u, v} {α : Sort u} {payload : α → Type v} {spec : α → Prop}
    {f : ∀ x, Option (payload x)} (iff : ∀ x, (f x).isSome = true ↔ spec x)
    (holds : ∃ x, spec x) (fails : ∃ x, ¬spec x) :
    Regula.Decides (· = true) spec (Regula.Dependent.isSome f) :=
  decides iff holds fails

theorem goal_kind_decode : Regula.ExecutableContract decodeGoalKind
    (Regula.Decides (·.isSome = true) (fun code => ∃ kind : GoalKind, code = kind.code)) :=
  ⟨.of_roundtrip goalKind_roundtrip
    (fun _ _ decoded => by simpa using List.find?_some decoded)
    none (unwritten := 5) rfl⟩

theorem decodeGoalKind_registered : Regula.RegisteredDecision @decodeGoalKind := ⟨⟩

theorem goal_item_decode : Regula.ExecutableContract decodeGoalItem
    (Regula.Decides (·.isSome = true) (fun code => ∃ item : GoalItem, code = item.code)) :=
  ⟨.of_roundtrip goalItem_roundtrip
    (fun _ _ decoded => by simpa using List.find?_some decoded)
    none (unwritten := 1000) rfl⟩

theorem decodeGoalItem_registered : Regula.RegisteredDecision @decodeGoalItem := ⟨⟩

theorem line_append : Regula.ExecutableContract LineBytes.append (fun append =>
    Regula.Decides (·.isSome = true)
      (fun input : LineBytes × UInt8 => input.1.bytes.size < lineCapacity)
      (Function.uncurry append)) :=
  ⟨decides (fun _ => dite_isSome _) ⟨(.empty, 0), by decide⟩
    ⟨(⟨⟨Array.replicate lineCapacity 0⟩, by simp [ByteArray.size]⟩, 0),
      by simp [ByteArray.size]⟩⟩

theorem LineBytes_append_registered : Regula.RegisteredDecision @LineBytes.append := ⟨⟩

theorem line_step : Regula.ExecutableContract LineDecoder.step (fun step =>
    Regula.Decides (fun result : LineDecoder × Option LineResult => result.2.isSome = true)
      (fun input : LineDecoder × UInt8 => input.2 = 10)
      (Function.uncurry step)) :=
  ⟨decides
    (fun ⟨decoder, byte⟩ => by
      change (decoder.step byte).2.isSome = true ↔ byte = 10
      by_cases delimiter : byte = 10
      · subst delimiter
        exact iff_of_true (by cases decoder <;> rfl) rfl
      · cases decoder with
        | discarding => simp [LineDecoder.step, delimiter]
        | reading line =>
          simp only [LineDecoder.step, beq_iff_eq, delimiter, ite_false]
          cases line.append byte <;> simp)
    ⟨(.reading .empty, 10), rfl⟩ ⟨(.reading .empty, 32), by decide⟩⟩

theorem LineDecoder_step_registered : Regula.RegisteredDecision @LineDecoder.step := ⟨⟩

theorem line_step_value : Regula.ExecutableContract LineDecoder.step (fun step =>
    (∀ decoder, (step decoder 10).1 = .reading .empty) ∧
      (∀ line, (step (.reading line) 10).2 = some (.line line)) ∧
      (step .discarding 10).2 = some .oversized ∧
      ∀ byte, byte ≠ 10 → step .discarding byte = (.discarding, none)) :=
  ⟨⟨LineDecoder.delimiter_resets, fun _ => rfl, rfl, LineDecoder.discard_suffix⟩⟩

theorem phase_accepts : Regula.ExecutableContract Phase.accepts (fun test =>
    Regula.Decides (· = true)
      (fun input : Phase × UInt64 => input.1 = .running input.2 ∨ input.1 = .stopping input.2)
      (Function.uncurry test)) :=
  ⟨decides
    (fun ⟨phase, generation⟩ => by
      show phase.accepts generation = true ↔ phase = .running generation ∨
        phase = .stopping generation
      cases phase <;> simp [Phase.accepts])
    ⟨(.running 0, 0), .inl rfl⟩ ⟨(.idle, 0), by decide⟩⟩

theorem Phase_accepts_registered : Regula.RegisteredDecision @Phase.accepts := ⟨⟩

theorem map_cell_admit : Regula.ExecutableContract MapCell.admit
    (Regula.Decides (·.isSome = true) (fun byte : UInt8 => byte = 255 ∨ byte.toNat < 8)) :=
  ⟨decides
    (fun byte => by
      show (MapCell.admit byte).isSome = true ↔ _
      unfold MapCell.admit
      by_cases unseen : byte = 255
      · simp [unseen]
      · by_cases terrain : byte.toNat < 8 <;> simp [unseen, terrain])
    ⟨255, by decide⟩ ⟨8, by decide⟩⟩

theorem MapCell_admit_registered : Regula.RegisteredDecision @MapCell.admit := ⟨⟩

theorem capture_matches : Regula.ExecutableContract Capture.matches (fun test =>
    Regula.Decides (· = true)
      (fun input : Capture × Identity =>
        input.1.run = input.2.run ∧ input.1.epoch = input.2.agentEpoch)
      (Function.uncurry test)) :=
  ⟨decides (fun input => by simp [Function.uncurry, Capture.matches])
    ⟨(⟨0, 0, 0, 0, 0, false⟩, ⟨0, 0, 0⟩), by decide⟩
    ⟨(⟨1, 0, 0, 0, 0, false⟩, ⟨0, 0, 0⟩), by decide⟩⟩

theorem Capture_matches_registered : Regula.RegisteredDecision @Capture.matches := ⟨⟩

theorem control_body : Regula.ExecutableContract controlBody
    (Regula.Decides (·.isSome = true)
      (fun bytes : ByteArray => bytes.size ≤ controlBodyCapacity)) :=
  ⟨decides (fun _ => dite_isSome _) ⟨ByteArray.empty, Nat.zero_le _⟩
    ⟨⟨Array.replicate 1025 0⟩, by simp [ByteArray.size, controlBodyCapacity]⟩⟩

theorem controlBody_registered : Regula.RegisteredDecision @controlBody := ⟨⟩

private theorem commandParse_isSome (text : String) :
    (Command.parse text).isSome = true ↔ ∃ command, Command.Spelled text command := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun command => Command.parse_spelled text command

theorem command_parse : Regula.ExecutableContract Command.parse
    (Regula.Decides (·.isSome = true) (fun text => ∃ command, Command.Spelled text command)) :=
  ⟨decides commandParse_isSome ⟨"start", .start, .inl ⟨rfl, rfl⟩⟩
    ⟨"", fun ⟨_, spelled⟩ => by simp [Command.Spelled] at spelled⟩⟩

theorem Command_parse_registered : Regula.RegisteredDecision @Command.parse := ⟨⟩

private theorem fromUTF8?_some {bytes : ByteArray} {text : String}
    (read : String.fromUTF8? bytes = some text) : bytes = text.toUTF8 := by
  unfold String.fromUTF8? at read
  split at read
  · cases read
    rfl
  · cases read

private theorem fromUTF8?_toUTF8 (text : String) : String.fromUTF8? text.toUTF8 = some text := by
  simp [String.fromUTF8?, String.fromUTF8, String.toUTF8_eq_toByteArray, text.isValidUTF8]

private theorem text_object_distinct {cs : List Char} {fields : List (String × Json.Value)}
    (spelled : Json.Grammar.Text cs (.object fields)) : (fields.map Prod.fst).Nodup := by
  obtain ⟨before, body, after, -, value, -, -⟩ := spelled
  cases value with
  | emptyObject => simp
  | object _ _ distinct => exact distinct

private theorem controlCommand_spelled (body : ControlBody) (command : Command)
    (accepted : controlCommand body = .ok command) : ControlSpelled body.val command := by
  unfold controlCommand at accepted
  split at accepted
  · rename_i text decoded
    obtain ⟨value, parsed, decodedValue⟩ := Json.except_bind_ok accepted
    clear accepted
    have spelled := Json.parse_sound text value parsed
    unfold Json.decode at decodedValue
    obtain ⟨fields, fielded, decodedFields⟩ := Json.except_bind_ok decodedValue
    clear decodedValue
    have object : value = .object fields := by
      cases value <;> simp only [Json.Value.fields, reduceCtorEq, Except.ok.injEq] at fielded
      rw [fielded]
    rw [object] at spelled
    obtain ⟨⟨result, rest⟩, ran, finished⟩ := Json.except_bind_ok decodedFields
    cases found : fields.find? (fun p => p.1 == "cmd") with
    | none =>
      simp [Json.text, Json.take, found, StateT.run, bind, StateT.bind, Except.bind, pure,
        Except.pure, get, getThe, MonadStateOf.get, StateT.get, StateT.lift, throw, throwThe,
        MonadExceptOf.throw] at ran
    | some pair =>
      simp [Json.text, Json.take, found, StateT.run, bind, StateT.bind, Except.bind, pure,
        Except.pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
        MonadStateOf.set, StateT.lift, liftM, monadLift, MonadLift.monadLift] at ran
      cases worded : pair.2.text with
      | error e => simp [worded] at ran
      | ok word =>
        cases named : Command.parse word with
        | none =>
          simp [worded, named, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
            Except.map] at ran
        | some parsedCommand =>
          simp [worded, named, StateT.pure, pure, Except.pure] at ran
          obtain ⟨rfl, rfl⟩ := ran
          have empty : (fields.filter fun p => p.1 != "cmd") = [] := by
            by_cases none : (fields.filter fun p => p.1 != "cmd").isEmpty = true
            · simpa using none
            · simp only [none, Bool.false_eq_true, ↓reduceIte] at finished
              cases finished
          simp only [empty, List.isEmpty_nil, ↓reduceIte] at finished
          cases finished
          have member : pair ∈ fields := List.mem_of_find?_eq_some found
          have key : pair.1 = "cmd" := by simpa using List.find?_some found
          have only : ∀ other ∈ fields, other.1 = "cmd" := fun other mem => by
            have := List.filter_eq_nil_iff.mp empty other mem
            simpa using this
          have single : fields = [pair] := by
            have distinct := text_object_distinct spelled
            match fields, member, distinct, only with
            | [first], member, _, _ => simp_all
            | first :: second :: more, _, distinct, only =>
              have same : first.1 = second.1 := by
                rw [only first (by simp), only second (by simp)]
              simp [List.nodup_cons, same] at distinct
          have string : pair.2 = .string word := by
            unfold Json.Value.text at worded
            split at worded
            · rename_i same
              split at worded
              · cases worded
              · cases worded
                exact same
            · cases worded
          refine ⟨text, word, fromUTF8?_some decoded, ?_,
            (Command.parse_spelled word _).mp named⟩
          rw [single] at spelled
          obtain ⟨name, item⟩ := pair
          simp only at key string
          rw [key, string] at spelled
          exact spelled
  · cases accepted

private theorem commandText_parse (word : String) (plain : ∀ c ∈ word.toList, Json.Plain c) :
    Json.parse ("{\"cmd\":\"" ++ word ++ "\"}") = .ok (.object [("cmd", .string word)]) := by
  have text : String.ofList (Json.Request.chars [("cmd", .scalar (.text word))]) =
      "{\"cmd\":\"" ++ word ++ "\"}" := by
    apply String.toList_inj.mp
    simp [Json.Request.chars, Json.member, Json.joined, Json.Part.chars, Json.Scalar.chars]
  rw [← text, Json.parse_request _
    ⟨by simpa [Json.Part.Simple, Json.Scalar.Simple, Json.Plain] using plain, by simp⟩]
  rfl

private theorem controlCommand_written (body : ControlBody) (word : String) (command : Command)
    (spelled : Command.Spelled word command)
    (same : body.val = ("{\"cmd\":\"" ++ word ++ "\"}").toUTF8) :
    controlCommand body = .ok command := by
  unfold controlCommand
  rw [same, fromUTF8?_toUTF8]
  rcases spelled with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [bind, Except.bind]; rw [commandText_parse _ (by decide)]; rfl)

theorem control_command : Regula.ExecutableContract controlCommand
    (Regula.DecidesSoundly (·.isOk = true)
      (fun body : ControlBody => ∃ command, ControlSpelled body.val command)) :=
  ⟨{ sound := fun body accepted => by
       cases decoded : controlCommand body with
       | ok command => exact ⟨command, controlCommand_spelled body command decoded⟩
       | error refusal => rw [decoded] at accepted; exact absurd accepted Bool.false_ne_true
     accepted := ⟨⟨("{\"cmd\":\"" ++ "start" ++ "\"}").toUTF8, by decide⟩, by
       rw [controlCommand_written _ "start" .start (.inl ⟨rfl, rfl⟩) rfl]
       rfl⟩ }⟩

theorem control_command_written : Regula.ExecutableContract controlCommand
    (Regula.DecidesCompletely (·.isOk = true)
      (fun body : ControlBody => ∃ word command, Command.Spelled word command ∧
        body.val = ("{\"cmd\":\"" ++ word ++ "\"}").toUTF8)) :=
  ⟨{ complete := fun body ⟨word, command, spelled, same⟩ => by
       rw [controlCommand_written body word command spelled same]
       rfl
     refused := ⟨⟨ByteArray.empty, by decide⟩, by
       unfold controlCommand
       have hutf : String.fromUTF8? ByteArray.empty = some "" := rfl
       rw [hutf]
       dsimp only
       cases hp : Json.parse "" with
       | error _ => simp [Except.isOk, Except.toBool, bind, Except.bind]
       | ok v =>
         have hne := Json.parse_empty
         rw [hp] at hne
         exact nomatch hne⟩ }⟩

theorem controlCommand_registered : Regula.RegisteredDecision @controlCommand := ⟨⟩

theorem control_command_value : Regula.ExecutableContract controlCommand (fun decode =>
    ∀ body command, decode body = .ok command → ControlSpelled body.val command) :=
  ⟨controlCommand_spelled⟩

def WireLine (text : String) : Prop :=
  text.utf8ByteSize ≤ lineCapacity ∧ text.contains '\n' = false ∧ text.contains '\r' = false

private theorem wireTextLegal_iff (text : String) : wireTextLegal text = true ↔ WireLine text := by
  simp [wireTextLegal, WireLine, and_assoc]

theorem wire_text_legal : Regula.ExecutableContract wireTextLegal
    (Regula.Decides (· = true) WireLine) :=
  ⟨.of_iff wireTextLegal_iff ⟨"", by simp [wireTextLegal, lineCapacity]⟩
    ⟨"\n", by simp [wireTextLegal, lineCapacity]⟩⟩

theorem wireTextLegal_registered : Regula.RegisteredDecision @wireTextLegal := ⟨⟩

theorem wire_text : Regula.ExecutableContract wireText
    (Regula.Decides (·.isSome = true) WireLine) :=
  ⟨.of_iff (fun text => (dite_isSome _).trans (wireTextLegal_iff text))
    ⟨"", (dite_isSome _).mpr (by simp [wireTextLegal, lineCapacity])⟩
    ⟨"\n", fun accepted =>
      absurd ((dite_isSome _).mp accepted) (by simp [wireTextLegal, lineCapacity])⟩⟩

theorem wireText_registered : Regula.RegisteredDecision @wireText := ⟨⟩

theorem binary32_dyadic : Regula.ExecutableContract binary32Dyadic
    (Regula.Decides (·.isSome = true) (fun value : Binary32 => value.Finite)) :=
  ⟨decides
    (fun value => by
      show (binary32Dyadic value).isSome = true ↔ _
      unfold binary32Dyadic
      split <;> simp_all)
    ⟨.zero, by decide⟩ ⟨⟨0x7fc00000⟩, by decide⟩⟩

theorem binary32Dyadic_registered : Regula.RegisteredDecision @binary32Dyadic := ⟨⟩

theorem binary64_dyadic : Regula.ExecutableContract binary64Dyadic
    (Regula.Decides (·.isSome = true) (fun value : Binary64 => value.Finite)) :=
  ⟨decides
    (fun value => by
      show (binary64Dyadic value).isSome = true ↔ _
      unfold binary64Dyadic
      split <;> simp_all)
    ⟨⟨0⟩, by decide⟩ ⟨⟨0x7ff8000000000000⟩, by decide⟩⟩

theorem binary64Dyadic_registered : Regula.RegisteredDecision @binary64Dyadic := ⟨⟩

private theorem difference_self (bytes : List UInt8) (difference : UInt8) :
    (bytes.zip bytes).foldl (fun (difference : UInt8) pair => difference ||| (pair.1 ^^^ pair.2))
      difference = difference := by
  induction bytes generalizing difference with
  | nil => rfl
  | cons byte rest ih => simp [ih]

private theorem tokenMatches_iff (received expected : String) :
    tokenMatches received expected = true ↔ received = expected := by
  constructor
  · intro matched
    unfold tokenMatches at matched
    split at matched
    · exact absurd matched Bool.false_ne_true
    · simp only [Bool.and_eq_true, beq_iff_eq] at matched
      exact matched.2
  · rintro rfl
    simp [tokenMatches, difference_self]

theorem token_matches : Regula.ExecutableContract tokenMatches (fun test =>
    Regula.Decides (· = true) (fun tokens : String × String => tokens.1 = tokens.2)
      (Function.uncurry test)) :=
  ⟨decides (fun tokens => tokenMatches_iff tokens.1 tokens.2) ⟨("", ""), rfl⟩
    ⟨("", "a"), by decide⟩⟩

theorem tokenMatches_registered : Regula.RegisteredDecision @tokenMatches := ⟨⟩

theorem control_authorizes : Regula.ExecutableContract ControlHeaders.authorizes (fun test =>
    Regula.Decides (· = true)
      (fun input : (ControlHeaders × String) × ControlBody =>
        input.1.1.method = "POST" ∧ input.1.1.mediaType = "application/json" ∧
          input.1.2.isEmpty = false ∧ input.1.1.token = input.1.2 ∧
          input.1.1.length = some input.2.val.size)
      (Function.uncurry (Function.uncurry test))) :=
  ⟨decides
    (fun input => by
      simp [Function.uncurry, ControlHeaders.authorizes, tokenMatches_iff, and_assoc])
    ⟨((⟨"POST", "application/json", "a", some 0⟩, "a"), ⟨ByteArray.empty, Nat.zero_le _⟩),
      by decide⟩
    ⟨((⟨"GET", "application/json", "a", some 0⟩, "a"), ⟨ByteArray.empty, Nat.zero_le _⟩),
      fun authorized => absurd authorized.1 (by decide)⟩⟩

theorem ControlHeaders_authorizes_registered :
    Regula.RegisteredDecision @ControlHeaders.authorizes := ⟨⟩

theorem conversion_fits : Regula.ExecutableContract BrowserConversion.fits (fun test =>
    Regula.Decides (· = true)
      (fun input : BrowserConversion × TelemetryShape =>
        input.1 = .keep ∨
          (input.1 = .nonFinite ∧ (input.2 = .binary32 ∨ input.2 = .binary64)) ∨
          ((input.1 = .unmeasured ∨ input.1 = .absentIndex) ∧ input.2 = .optional .natural) ∨
          ∃ count, (input.1 = .float32 ∧ input.2 = .array count .binary32) ∨
            (input.1 = .float64 ∧ input.2 = .array count .binary64) ∨
            (input.1 = .counts ∧ input.2 = .array count .natural) ∨
            (input.1 = .absentIndices ∧ input.2 = .array count (.optional .natural)))
      (Function.uncurry test)) :=
  ⟨decides
    (fun ⟨conversion, shape⟩ => by
      cases conversion <;> cases shape <;>
        first
        | (simp [Function.uncurry, BrowserConversion.fits]; done)
        | (rename_i element
           cases element <;>
             first
             | (simp [Function.uncurry, BrowserConversion.fits]; done)
             | (rename_i inner
                cases inner <;> simp [Function.uncurry, BrowserConversion.fits])))
    ⟨(.keep, .natural), .inl rfl⟩ ⟨(.nonFinite, .natural), by simp⟩⟩

theorem BrowserConversion_fits_registered : Regula.RegisteredDecision @BrowserConversion.fits := ⟨⟩

def FirstIndexBound (key : String) (upper : Nat) : Prop :=
  ∃ before after,
    browserRules = before ++ (key, BrowserRule.each (.nullable (.range upper))) :: after ∧
      ∀ other, (key, BrowserRule.each (.nullable (.range other))) ∉ before

private theorem indexBound_iff (key : String) (upper : Nat) :
    browserIndexBound key = some upper ↔ FirstIndexBound key upper := by
  unfold browserIndexBound FirstIndexBound
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨before, ⟨name, rule⟩, after, parts, found, absent⟩
    dsimp only at found
    split at found
    · rename_i bound
      by_cases same : name = key
      · subst same
        simp only [↓reduceIte, Option.some.injEq] at found
        subst found
        refine ⟨before, after, parts, fun other member => ?_⟩
        have none := absent _ member
        simp at none
      · simp [same] at found
    · simp at found
  · rintro ⟨before, after, parts, absent⟩
    refine ⟨before, _, after, parts, by simp, fun ⟨name, rule⟩ member => ?_⟩
    dsimp only
    split
    · rename_i bound
      by_cases same : name = key
      · subst same
        exact absurd member (absent bound)
      · simp [same]
    · rfl

theorem conversion_indexed : Regula.ExecutableContract BrowserConversion.indexed (fun test =>
    Regula.Decides (· = true)
      (fun input : BrowserConversion × String =>
        input.1 = .absentIndices → ∃ upper, FirstIndexBound input.2 upper ∧ upper ≤ 2 ^ 31)
      (Function.uncurry test)) :=
  ⟨.of_iff
    (fun ⟨conversion, key⟩ => by
      show conversion.indexed key = true ↔
        (conversion = .absentIndices → ∃ upper, FirstIndexBound key upper ∧ upper ≤ 2 ^ 31)
      cases conversion with
      | absentIndices =>
        unfold BrowserConversion.indexed
        cases found : browserIndexBound key with
        | none =>
          constructor
          · intro accepted
            cases accepted
          · intro bounded
            obtain ⟨upper, first, -⟩ := bounded rfl
            rw [(indexBound_iff key upper).mpr first] at found
            cases found
        | some upper =>
          constructor
          · intro within _
            exact ⟨upper, (indexBound_iff key upper).mp found, of_decide_eq_true within⟩
          · intro bounded
            obtain ⟨other, first, within⟩ := bounded rfl
            have same := (indexBound_iff key other).mpr first
            rw [found] at same
            cases same
            exact decide_eq_true within
      | _ => simp [BrowserConversion.indexed])
    ⟨(.keep, ""), by decide⟩ ⟨(.absentIndices, ""), by decide +kernel⟩⟩

theorem BrowserConversion_indexed_registered :
    Regula.RegisteredDecision @BrowserConversion.indexed := ⟨⟩

theorem capture_after : Regula.ExecutableContract Capture.after (fun test =>
    Regula.DecidesSoundly (· = true)
      (fun input : Capture × Capture => input.1 ≠ input.2) (Function.uncurry test)) :=
  ⟨{ sound := fun input accepted same => by
       have later : input.1.after input.2 = true := accepted
       rw [same, Capture.after_irreflexive] at later
       exact Bool.false_ne_true later
     accepted := ⟨(⟨0, 0, 1, 0, 0, false⟩, ⟨0, 0, 0, 0, 0, false⟩), by decide⟩ }⟩

theorem Capture_after_registered : Regula.RegisteredDecision @Capture.after := ⟨⟩

theorem retry_ready : Regula.ExecutableContract Retry.ready (fun test =>
    Regula.DecidesSoundly (· = true)
      (fun input : Retry × UInt64 => input.1.count ≠ failureLimit) (Function.uncurry test)) :=
  ⟨{ sound := fun input accepted spent => by
       have ready : input.1.ready input.2 = true := accepted
       have exhausted : input.1.exhausted = true := (Retry.exhausted_iff input.1).mpr spent
       rw [Retry.exhausted_not_ready input.1 input.2 exhausted] at ready
       exact absurd ready Bool.false_ne_true
     accepted := ⟨(Retry.initial, 0), Retry.initial_ready 0⟩ }⟩

theorem Retry_ready_registered : Regula.RegisteredDecision @Retry.ready := ⟨⟩

theorem retry_exhausted : Regula.ExecutableContract Retry.exhausted
    (Regula.Decides (· = true) (fun retry : Retry => retry.count = failureLimit)) :=
  ⟨decides Retry.exhausted_iff
    ⟨((Retry.initial.failed 0 false).failed 0 false).failed 0 false, Retry.failed_three_count 0⟩
    ⟨Retry.initial, by rw [Retry.initial_count]; decide⟩⟩

theorem Retry_exhausted_registered : Regula.RegisteredDecision @Retry.exhausted := ⟨⟩

theorem clear_disabled : Regula.ExecutableContract LaunchMode.clearDisabled
    (Regula.Decides (·.isSome = true)
      (fun mode : LaunchMode => ∃ command, mode = .fixed command)) :=
  ⟨decides (fun mode => by cases mode <;> simp [LaunchMode.clearDisabled])
    ⟨.fixed "", "", rfl⟩ ⟨.ranked, by simp⟩⟩

theorem LaunchMode_clearDisabled_registered :
    Regula.RegisteredDecision @LaunchMode.clearDisabled := ⟨⟩

theorem capture_follows_complete : Regula.ExecutableContract Capture.follows (fun test =>
    Regula.DecidesCompletely (· = true)
      (fun input : Capture × Capture =>
        input.1.lifetime = input.2.lifetime ∧ input.1.terminal = true ∧
          input.2.terminal = false ∧ input.1.world.toNat = input.2.world.toNat + 1)
      (Function.uncurry test)) :=
  ⟨{ complete := fun input ⟨same, terminal, running, advanced⟩ => by
       show input.1.follows input.2 = true
       rw [Capture.follows_equal_lifetime input.1 input.2 same]
       simp [terminal, running, advanced]
     refused := ⟨(⟨0, 0, 0, 0, 0, false⟩, ⟨0, 0, 0, 0, 0, false⟩), by decide⟩ }⟩

theorem Capture_follows_registered : Regula.RegisteredDecision @Capture.follows := ⟨⟩

theorem capture_follows : Regula.ExecutableContract Capture.follows (fun test =>
    ∀ next previous : Capture, next.lifetime = previous.lifetime →
      test next previous =
        (next.terminal && !previous.terminal &&
          next.world.toNat == previous.world.toNat + 1)) :=
  ⟨Capture.follows_equal_lifetime⟩

def firstCapture : Capture := ⟨0, 0, 0, 0, 0, false⟩

theorem viewer_admission : Regula.ExecutableContract @Admission.receive (fun receive =>
    (∀ {identity} (state : Admission identity) (capture : Capture),
      (capture.matches identity = false → receive state capture = (.skipped, state)) ∧
        ((receive state capture).1 = .stored →
          (receive state capture).2.previous = some capture) ∧
        ((receive state capture).1 ≠ .stored →
          (receive state capture).2.previous = state.previous)) ∧
      (receive (Admission.empty ⟨0, 0, 0⟩) firstCapture).1 = .stored ∧
      (receive (Admission.empty ⟨1, 0, 0⟩) firstCapture).1 = .skipped) :=
  ⟨⟨fun state capture => ⟨Admission.wrong_identity state capture,
      Admission.stored_capture state capture, Admission.rejected_preserves_history state capture⟩,
    rfl, rfl⟩⟩

theorem viewer_health : Regula.ExecutableContract @HealthAdmission.receive (fun receive =>
    (∀ {identity} (state : HealthAdmission identity) (capture : Capture),
      (capture.matches identity = false → (receive state capture).1 = false) ∧
        ((receive state capture).1 = false → (receive state capture).2 = state) ∧
        ((receive state capture).1 = true →
          (receive state capture).2.previous = some capture)) ∧
      (receive (HealthAdmission.empty ⟨0, 0, 0⟩) firstCapture).1 = true ∧
      (receive (HealthAdmission.empty ⟨1, 0, 0⟩) firstCapture).1 = false) :=
  ⟨⟨fun {identity} state capture =>
      ⟨fun wrong => by simp [HealthAdmission.receive, wrong],
        HealthAdmission.rejected_preserves state capture,
        fun accepted => by
          by_cases same : capture.matches identity = true
          · by_cases later : state.previous.all (capture.after ·) = true
            · simp [HealthAdmission.receive, same, later]
            · simp [HealthAdmission.receive, same, later] at accepted
          · simp [HealthAdmission.receive, same] at accepted⟩,
    rfl, rfl⟩⟩

theorem index_bound : Regula.ExecutableContract browserIndexBound
    (Regula.Decides (·.isSome = true)
      (fun key : String =>
        ∃ upper, (key, BrowserRule.each (.nullable (.range upper))) ∈ browserRules)) :=
  ⟨.of_iff
    (fun key => by
      unfold browserIndexBound
      rw [List.findSome?_isSome_iff]
      constructor
      · rintro ⟨⟨name, rule⟩, member, found⟩
        dsimp only at found
        split at found
        · rename_i upper
          by_cases same : name = key
          · exact ⟨upper, same ▸ member⟩
          · simp [same] at found
        · simp at found
      · rintro ⟨upper, member⟩
        exact ⟨_, member, by simp⟩)
    ⟨"agreement_channel_score", by decide +kernel⟩ ⟨"", by decide +kernel⟩⟩

theorem browserIndexBound_registered : Regula.RegisteredDecision @browserIndexBound := ⟨⟩

theorem element_bound : Regula.ExecutableContract browserElementBound
    (Regula.Decides (·.isSome = true)
      (fun key : String => ∃ upper, (key, BrowserRule.each (.range upper)) ∈ browserRules)) :=
  ⟨.of_iff
    (fun key => by
      unfold browserElementBound
      rw [List.findSome?_isSome_iff]
      constructor
      · rintro ⟨⟨name, rule⟩, member, found⟩
        dsimp only at found
        split at found
        · rename_i upper
          by_cases same : name = key
          · exact ⟨upper, same ▸ member⟩
          · simp [same] at found
        · simp at found
      · rintro ⟨upper, member⟩
        exact ⟨_, member, by simp⟩)
    ⟨"tiles", by decide +kernel⟩ ⟨"", by decide +kernel⟩⟩

theorem browserElementBound_registered : Regula.RegisteredDecision @browserElementBound := ⟨⟩

theorem conversion_number : Regula.ExecutableContract BrowserConversion.number (fun test =>
    Regula.Decides (· = true)
      (fun input : BrowserConversion × TelemetryShape =>
        (input.1 = .nonFinite ∧ (input.2 = .binary32 ∨ input.2 = .binary64)) ∨
          ((input.1 = .unmeasured ∨ input.1 = .absentIndex) ∧ input.2 = .optional .natural) ∨
          (input.1 = .keep ∧ (input.2 = .natural ∨ input.2 = .integer ∨ input.2 = .goalKind ∨
            input.2 = .goalItem)))
      (Function.uncurry test)) :=
  ⟨decides
    (fun ⟨conversion, shape⟩ => by
      cases conversion <;> cases shape <;>
        first
        | (simp [Function.uncurry, BrowserConversion.number, BrowserConversion.fits]; done)
        | (rename_i element
           cases element <;>
             simp [Function.uncurry, BrowserConversion.number, BrowserConversion.fits]))
    ⟨(.keep, .natural), .inr (.inr ⟨rfl, .inl rfl⟩)⟩ ⟨(.keep, .text), by simp⟩⟩

theorem BrowserConversion_number_registered :
    Regula.RegisteredDecision @BrowserConversion.number := ⟨⟩

theorem conversion_numbers : Regula.ExecutableContract BrowserConversion.numbers (fun test =>
    Regula.Decides (·.isSome = true)
      (fun input : BrowserConversion × TelemetryShape => ∃ count,
        (input.1 = .float32 ∧ input.2 = .array count .binary32) ∨
          (input.1 = .float64 ∧ input.2 = .array count .binary64) ∨
          (input.1 = .counts ∧ input.2 = .array count .natural) ∨
          (input.1 = .absentIndices ∧ input.2 = .array count (.optional .natural)))
      (Function.uncurry test)) :=
  ⟨decides
    (fun ⟨conversion, shape⟩ => by
      cases conversion <;> cases shape <;>
        first
        | (simp [Function.uncurry, BrowserConversion.numbers, BrowserConversion.fits]; done)
        | (rename_i element
           cases element <;>
             first
             | (simp [Function.uncurry, BrowserConversion.numbers, BrowserConversion.fits]; done)
             | (rename_i inner
                cases inner <;>
                  simp [Function.uncurry, BrowserConversion.numbers, BrowserConversion.fits])))
    ⟨(.float32, .array 1 .binary32), 1, .inl ⟨rfl, rfl⟩⟩
    ⟨(.keep, .natural), by simp⟩⟩

theorem BrowserConversion_numbers_registered :
    Regula.RegisteredDecision @BrowserConversion.numbers := ⟨⟩

theorem owns_identity :
    Regula.ExecutableContract Host.Viewer.Lifecycle.ownsIdentity (fun owns =>
      Regula.Decides (· = true)
        (fun input : Host.Viewer.Lifecycle × UInt64 => input.1.OwnsIdentity input.2)
        (Function.uncurry owns)) :=
  ⟨.of_iff (fun input => Host.Viewer.Lifecycle.ownsIdentity_iff input.1 input.2)
    ⟨(.initial ⟨0, 0, 0⟩ .stopped, 0),
      by simp [Function.uncurry, Host.Viewer.Lifecycle.initial_ownsIdentity]⟩
    ⟨(.initial ⟨0, 0, 0⟩ .stopped, 1),
      by simp [Function.uncurry, Host.Viewer.Lifecycle.initial_ownsIdentity]⟩⟩

theorem Host_Viewer_Lifecycle_ownsIdentity_registered :
    Regula.RegisteredDecision @Host.Viewer.Lifecycle.ownsIdentity := ⟨⟩

private theorem columns_fit : ∀ entry ∈ browserColumns, ∀ field ∈ browserSchema,
    field.1 = entry.1 → BrowserColumn.fits entry.1 entry.2 field.2 = true := by
  intro entry hEntry field hField hKey
  obtain ⟨shape, hShape, hFits⟩ := browserColumns_live entry hEntry
  have hSame : field.2 = shape :=
    eq_of_mem_of_nodup_fst browserSchema_distinct (hKey ▸ hField) hShape
  exact hSame ▸ hFits

theorem column_fits : Regula.ExecutableContract BrowserColumn.fits (fun fits =>
    Regula.DecidesCompletely (· = true)
      (fun input : (String × BrowserColumn) × TelemetryShape =>
        input.1 ∈ browserColumns ∧ (input.1.1, input.2) ∈ browserSchema)
      (Function.uncurry (Function.uncurry fits))) :=
  ⟨{ complete := fun input listed =>
       columns_fit input.1 listed.1 (input.1.1, input.2) listed.2 rfl
     refused := ⟨(("flag", ⟨"flag", .flag⟩), .text), by decide +kernel⟩ }⟩

theorem BrowserColumn_fits_registered : Regula.RegisteredDecision @BrowserColumn.fits := ⟨⟩

private theorem lookup_listed {β : Type} : ∀ (table : List (String × β)) (key : String) (item : β),
    table.lookup key = some item → ∃ name, (name, item) ∈ table
  | [], _, _, found => by simp at found
  | (name, value) :: rest, key, item, found => by
    rw [List.lookup_cons] at found
    split at found
    · cases found
      exact ⟨name, List.mem_cons_self⟩
    · obtain ⟨other, member⟩ := lookup_listed rest key item found
      exact ⟨other, List.mem_cons_of_mem _ member⟩

private theorem conversion_float32 (key : String) (shape : TelemetryShape) :
    browserConversion key shape = .float32 ↔ ∃ count, shape = .array count .binary32 := by
  have default : shape.defaultConversion = .float32 ↔ ∃ count, shape = .array count .binary32 := by
    cases shape with
    | array count element => cases element <;> simp [TelemetryShape.defaultConversion]
    | _ => simp [TelemetryShape.defaultConversion]
  unfold browserConversion
  cases found : browserOverrides.lookup key with
  | none => exact default
  | some conversion =>
    obtain ⟨name, member⟩ := lookup_listed browserOverrides key conversion found
    have listed : conversion = .unmeasured ∨ conversion = .absentIndex ∨
        conversion = .absentIndices := by
      simp only [browserOverrides, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        at member
      rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    show (if conversion.fits shape then conversion else shape.defaultConversion) = .float32 ↔ _
    split
    · rename_i fits
      constructor
      · intro same
        rcases listed with rfl | rfl | rfl <;> cases same
      · rintro ⟨count, rfl⟩
        rcases listed with rfl | rfl | rfl <;> simp [BrowserConversion.fits] at fits
    · exact default

theorem property_fits : Regula.ExecutableContract BrowserProperty.fits (fun fits =>
    Regula.Decides (· = true)
      (fun input : (String × BrowserProperty) × TelemetryShape =>
        input.1.2.reading = .value ∨ ∃ count, input.2 = .array count .binary32)
      (Function.uncurry (Function.uncurry fits))) :=
  ⟨decides
    (fun ⟨⟨key, property⟩, shape⟩ => by
      show BrowserProperty.fits key property shape = true ↔
        (property.reading = .value ∨ ∃ count, shape = .array count .binary32)
      unfold BrowserProperty.fits
      cases property.reading with
      | value => simp
      | twice =>
        simp only [reduceCtorEq, false_or]
        rw [← conversion_float32 key shape]
        cases browserConversion key shape <;> simp)
    ⟨(("", ⟨"", .value⟩), .text), .inl rfl⟩
    ⟨(("", ⟨"", .twice⟩), .text), by simp⟩⟩

theorem BrowserProperty_fits_registered : Regula.RegisteredDecision @BrowserProperty.fits := ⟨⟩

private theorem phase_live (phase : Host.Viewer.Phase) :
    (phase != .idle) = true ↔ phase ≠ .idle := by
  cases phase with
  | idle => exact ⟨fun differs => absurd differs (by decide), fun differs => absurd rfl differs⟩
  | starting generation => exact ⟨fun _ equal => (nomatch equal), fun _ => rfl⟩
  | running generation => exact ⟨fun _ equal => (nomatch equal), fun _ => rfl⟩
  | stopping generation => exact ⟨fun _ equal => (nomatch equal), fun _ => rfl⟩
  | archiving => exact ⟨fun _ equal => (nomatch equal), fun _ => rfl⟩

private theorem status_failed (status : Option Host.CheckpointStatus) :
    (status == some .failed) = true ↔ status = some .failed := by
  cases status with
  | none => exact ⟨fun same => absurd same (by decide), fun same => nomatch same⟩
  | some value =>
    cases value <;>
      first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun same => absurd same (by decide), fun same => nomatch same⟩

theorem control_warning : Regula.ExecutableContract controlWarning (fun warning =>
    Regula.Decides (·.isSome = true)
      (fun input : Host.Viewer.Lifecycle × ControlDetail =>
        input.1.phaseValue = .idle ∧
          (input.2.abnormalExit = true ∨ input.2.log.checkpoint = some .failed))
      (Function.uncurry warning)) :=
  ⟨.of_iff
    (fun ⟨lifecycle, detail⟩ => by
      show (controlWarning lifecycle detail).isSome = true ↔
        (lifecycle.phaseValue = .idle ∧
          (detail.abnormalExit = true ∨ detail.log.checkpoint = some .failed))
      unfold controlWarning
      by_cases idle : lifecycle.phaseValue = .idle
      · have settled : ¬(lifecycle.phaseValue != .idle) = true := fun differs =>
          (phase_live _).mp differs idle
        rw [ite_eq_right settled]
        by_cases abnormal : detail.abnormalExit = true
        · rw [ite_eq_left abnormal]
          exact ⟨fun _ => ⟨idle, .inl abnormal⟩, fun _ => rfl⟩
        · rw [ite_eq_right abnormal]
          by_cases failed : detail.log.checkpoint = some .failed
          · rw [ite_eq_left ((status_failed _).mpr failed)]
            exact ⟨fun _ => ⟨idle, .inr failed⟩, fun _ => rfl⟩
          · have test : ¬(detail.log.checkpoint == some .failed) = true := fun same =>
              failed ((status_failed _).mp same)
            rw [ite_eq_right test]
            exact ⟨fun present => by simp at present,
              fun cause => cause.2.elim (absurd · abnormal) (absurd · failed)⟩
      · rw [ite_eq_left ((phase_live _).mpr idle)]
        exact ⟨fun present => by simp at present, fun cause => absurd cause.1 idle⟩)
    ⟨(.initial ⟨0, 0, 0⟩ .stopped,
        { transition := .initialized, reason := "", clearDisabled := none, log := {},
          abnormalExit := true }),
      by simp [Function.uncurry, controlWarning, Host.Viewer.Lifecycle.initial_phase]; decide⟩
    ⟨(.initial ⟨0, 0, 0⟩ .stopped,
        { transition := .initialized, reason := "", clearDisabled := none, log := {} }),
      by simp [Function.uncurry, controlWarning, Host.Viewer.Lifecycle.initial_phase]⟩⟩

theorem controlWarning_registered : Regula.RegisteredDecision @controlWarning := ⟨⟩

structure MapIndex where
  side : MapSide
  x : Int
  y : Int

theorem map_index : Regula.ExecutableContract mapIndex (fun admit =>
    Regula.Decides (· = true)
      (fun input : MapIndex =>
        0 ≤ input.x ∧ input.x < input.side.val ∧ 0 ≤ input.y ∧ input.y < input.side.val)
      (Regula.Dependent.isSome fun input : MapIndex => admit input.side input.x input.y)) :=
  ⟨present
    (fun input => by
      unfold mapIndex
      split <;> simp_all)
    ⟨⟨⟨1, by decide⟩, 0, 0⟩, by decide⟩ ⟨⟨⟨1, by decide⟩, -1, 0⟩, by decide⟩⟩

theorem mapIndex_registered : Regula.RegisteredDecision @mapIndex := ⟨⟩

theorem sse_line : Regula.ExecutableContract sseLine (fun admit =>
    Regula.Decides (· = true)
      (fun input : Nat × String => input.2.utf8ByteSize ≤ input.1 ∧
        input.2.contains '\n' = false ∧ input.2.contains '\r' = false)
      (Regula.Dependent.isSome fun input : Nat × String => admit input.1 input.2)) :=
  ⟨present (fun _ => dite_isSome _) ⟨(0, ""), by simp⟩ ⟨(0, "\n"), by simp⟩⟩

theorem sseLine_registered : Regula.RegisteredDecision @sseLine := ⟨⟩

structure PredicateEval where
  arity : Nat
  values : Fin arity → Nat
  program : ClockProgram.Predicate arity

def Ordered (input : PredicateEval) : Prop :=
  (∀ values : Fin 6 → Nat, input = ⟨6, values, ClockProgram.agreementFollows⟩ →
      values 0 = values 3 →
        values 5 = 0 ∧ (values 4 < values 1 ∨ (values 1 = values 4 ∧ values 2 = 1))) ∧
    ∀ values : Fin 14 → Nat, input = ⟨14, values, ClockProgram.snapshotFollows⟩ →
      values 0 = values 7 → values 9 = 0 ∧ values 8 ≤ values 1

theorem predicate_eval : Regula.ExecutableContract @ClockProgram.Predicate.eval (fun eval =>
    Regula.DecidesSoundly (· = true) Ordered
      (fun input : PredicateEval => @eval input.arity input.values input.program)) :=
  ⟨{ sound := fun input accepted =>
       ⟨fun values same clocks => by
          subst same
          exact ClockProgram.agreementFollows_same values clocks accepted,
        fun values same clocks => by
          subst same
          exact ClockProgram.snapshotFollows_same values clocks accepted⟩
     accepted := ⟨⟨14, fun index => if index = 4 then 1 else 0, ClockProgram.snapshotFollows⟩,
       ClockProgram.snapshotFollows_goal _ (by decide) (by decide) (by decide) (by decide)
         (by decide)⟩ }⟩

theorem ClockProgram_Predicate_eval_registered :
    Regula.RegisteredDecision @ClockProgram.Predicate.eval := ⟨⟩

theorem predicate_eval_programs :
    Regula.ExecutableContract @ClockProgram.Predicate.eval (fun eval =>
    ∀ values : Fin 14 → Nat, values 0 = values 7 → values 1 = values 8 → values 9 = 0 →
      values 3 = values 10 → values 11 < values 4 →
        eval values ClockProgram.snapshotFollows = true) :=
  ⟨ClockProgram.snapshotFollows_goal⟩

structure GoalHeadline where
  goals : Nat
  attempts : Nat
  state : GoalAchievement.State goals attempts

theorem goal_headline :
    Regula.ExecutableContract @GoalAchievement.State.headline (fun headline =>
      Regula.Decides (· = true)
        (fun input : GoalHeadline => input.state.invalid = false ∧ input.goals ≠ 0)
        (Regula.Dependent.isSome fun input : GoalHeadline =>
          @headline input.goals input.attempts input.state)) :=
  ⟨present
    (fun input => by
      cases invalid : input.state.invalid <;> by_cases empty : input.goals = 0 <;>
        simp [GoalAchievement.State.headline, invalid, empty])
    ⟨⟨1, 0, .empty 1 0⟩, rfl, by decide⟩ ⟨⟨0, 0, .empty 0 0⟩, fun accepted => accepted.2 rfl⟩⟩

theorem GoalAchievement_State_headline_registered :
    Regula.RegisteredDecision @GoalAchievement.State.headline := ⟨⟩

structure BufferOffer where
  element : Type
  capacity : Nat
  buffer : Buffer element capacity
  value : element

theorem buffer_offer : Regula.ExecutableContract @Buffer.offer (fun offer =>
    Regula.Decides (· = true)
      (fun input : BufferOffer => input.buffer.values.length < input.capacity)
      (Regula.Dependent.isSome fun input : BufferOffer =>
        @offer input.element input.capacity input.buffer input.value)) :=
  ⟨present (fun input => Buffer.offer_iff input.buffer input.value)
    ⟨⟨Unit, 1, .empty, ()⟩, by decide⟩ ⟨⟨Unit, 0, .empty, ()⟩, by decide⟩⟩

theorem Buffer_offer_registered : Regula.RegisteredDecision @Buffer.offer := ⟨⟩

structure SchemaCovers where
  element : Type
  fits : String → element → TelemetryShape → Bool
  table : List (String × element)
  schema : List (String × TelemetryShape)

theorem schema_covers : Regula.ExecutableContract @schemaCovers (fun covers =>
    Regula.DecidesSoundly (· = true)
      (fun input : SchemaCovers => ∀ entry ∈ input.table, ∃ shape,
        (entry.1, shape) ∈ input.schema ∧ input.fits entry.1 entry.2 shape = true)
      (fun input : SchemaCovers =>
        @covers input.element input.fits input.table input.schema)) :=
  ⟨{ sound := fun input => schemaCovers_sound input.fits input.table input.schema
     accepted := ⟨⟨Bool, fun _ item _ => item, [("a", true)], [("a", .natural)]⟩, by decide⟩ }⟩

theorem schemaCovers_registered : Regula.RegisteredDecision @schemaCovers := ⟨⟩

theorem schema_covers_empty : Regula.ExecutableContract @schemaCovers (fun covers =>
    ∀ (α : Type) (fits : String → α → TelemetryShape → Bool)
      (schema : List (String × TelemetryShape)), @covers α fits [] schema = true) :=
  ⟨fun _ _ _ => rfl⟩

theorem goal_kind_code : Regula.ExecutableContract Host.Viewer.GoalKind.code (fun code =>
    (code none = 0 ∧ code (some .reach) = 1 ∧ code (some .collect) = 2 ∧
      code (some .craft) = 3 ∧ code (some .survive) = 4) ∧
      (∀ number : Nat, (∃ kind, code kind = number) ↔ number < 5) ∧
      ∀ first second, code first = code second → first = second) :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun number => by
      constructor
      · rintro ⟨kind, rfl⟩
        rcases kind with _ | kind
        · decide
        · cases kind <;> decide
      · intro below
        match number, below with
        | 0, _ => exact ⟨none, rfl⟩
        | 1, _ => exact ⟨some .reach, rfl⟩
        | 2, _ => exact ⟨some .collect, rfl⟩
        | 3, _ => exact ⟨some .craft, rfl⟩
        | 4, _ => exact ⟨some .survive, rfl⟩,
    fun first second same => by
      rcases first with _ | first <;> rcases second with _ | second <;>
        (try cases first) <;> (try cases second) <;> first | rfl | exact absurd same (by decide)⟩⟩

theorem goal_item_code : Regula.ExecutableContract Host.Viewer.GoalItem.code (fun code =>
    (code none = 0 ∧ code (some (.inl .wood)) = 1 ∧ code (some (.inl .stone)) = 2 ∧
      code (some (.inl .food)) = 3 ∧ code (some (.inl .gold)) = 4 ∧
      code (some (.inr .axe)) = 11 ∧ code (some (.inr .boat)) = 12) ∧
      (∀ number : Nat, (∃ item, code item = number) ↔ number ∈ [0, 1, 2, 3, 4, 11, 12]) ∧
      ∀ first second, code first = code second → first = second) :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun number => by
      constructor
      · rintro ⟨item, rfl⟩
        rcases item with _ | item | tool
        · decide
        · cases item <;> decide
        · cases tool <;> decide
      · intro listed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨none, rfl⟩
        · exact ⟨some (.inl .wood), rfl⟩
        · exact ⟨some (.inl .stone), rfl⟩
        · exact ⟨some (.inl .food), rfl⟩
        · exact ⟨some (.inl .gold), rfl⟩
        · exact ⟨some (.inr .axe), rfl⟩
        · exact ⟨some (.inr .boat), rfl⟩,
    fun first second same => by
      rcases first with _ | first | first <;> rcases second with _ | second | second <;>
        (try cases first) <;> (try cases second) <;> first | rfl | exact absurd same (by decide)⟩⟩

end Acorn.Decisions
