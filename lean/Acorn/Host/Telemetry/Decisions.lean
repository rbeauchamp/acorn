module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import Acorn.Host.Telemetry.Buffer
public import Acorn.Host.Telemetry.GoalAchievement
public import Acorn.Host.Telemetry.GoalProtocol
public import Acorn.Host.Telemetry.Line
public import Acorn.Host.Telemetry.WireNumber

@[expose] public section

namespace Acorn.Decisions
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
