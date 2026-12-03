module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import Acorn.Host.AgentArguments
public import Acorn.Host.AgentPrefix
public import Acorn.Host.Ansi
public import Acorn.Host.Baseline
public import AcornWorlds.Campaign
public import Acorn.Host.Cli
public import Acorn.Host.Endurance

@[expose] public section

namespace Acorn.Decisions
open Features Handcrafted
open Handcrafted.FeatureProfile (Resumable)
private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

private theorem accepts_iff_not.{u} {α : Type u} {refusal : Prop} {result : Option α}
    (refuses : result = none ↔ refusal) : result.isSome = true ↔ ¬refusal := by
  rw [Option.isSome_iff_ne_none]
  exact not_congr refuses

def wide : Host.WorldConfig :=
  ⟨⟨0, ⟨2 ^ 63 - 1, by decide⟩, 1, 0, 0, 0, 0, ⟨0x3f800000⟩⟩, by decide, by decide⟩

private theorem present.{u, v} {α : Sort u} {payload : α → Type v} {spec : α → Prop}
    {f : ∀ x, Option (payload x)} (iff : ∀ x, (f x).isSome = true ↔ spec x)
    (holds : ∃ x, spec x) (fails : ∃ x, ¬spec x) :
    Regula.Decides (· = true) spec (Regula.Dependent.isSome f) :=
  decides iff holds fails

private theorem succeeds.{u, v, w} {α : Sort u} {ε : α → Type v} {payload : α → Type w}
    {spec : α → Prop} {f : ∀ x, Except (ε x) (payload x)}
    (iff : ∀ x, (f x).isOk = true ↔ spec x) (holds : ∃ x, spec x) (fails : ∃ x, ¬spec x) :
    Regula.Decides (· = true) spec (Regula.Dependent.isOk f) :=
  decides iff holds fails

private theorem written.{u, v} {σ : Sort u} {β : Type v} {write : β → σ} {parse : σ → Option β}
    (roundtrip : ∀ x, parse (write x) = some x)
    (canonical : ∀ s x, parse s = some x → s = write x) (s : σ) :
    (parse s).isSome = true ↔ ∃ x, s = write x :=
  ⟨fun accepted =>
      (Option.isSome_iff_exists.mp accepted).elim fun x admitted => ⟨x, canonical s x admitted⟩,
    fun ⟨x, same⟩ => by rw [same, roundtrip]; rfl⟩

def plan : Host.CampaignPlan 1 := ⟨1, by decide, 1, by decide, 1, 0, by decide⟩

def writer : Host.WritableCheckpoint :=
  (Host.WritableCheckpoint.admit ⟨""⟩ 2 .missing).get
    ((Host.WritableCheckpoint.admit_isSome ⟨""⟩ 2 .missing).mpr (by decide))

private def ranked : AgentConstruction :=
  AgentConstruction.standard 0 ⟨.ranked, .discounted⟩ .expectation .learnThenAct

def fresh (cap : UInt64) : Host.Attempt wide Unit (.survive 0) cap :=
  ⟨⟨(Host.World.empty wide).setGoal (.survive 0), (), {}, 0⟩, rfl, 0, .zero, .wait⟩

private theorem resumable_iff (profile : FeatureProfile) :
    profile.checkpointSupported = true ↔ Resumable profile :=
  FeatureProfile.checkpoint_iff profile

theorem agent_construction_admit :
    Regula.ExecutableContract AgentConstruction.admit (fun admit =>
      Regula.Decides (·.isSome = true)
        (fun input : ((((((FeatureProfile × Criterion) × PlanningSelection) × StepOrder) ×
            UInt64) × UInt64) × Nat) × Nat =>
          0 < input.1.1.2.toNat ∧ 0 < input.1.2 ∧ input.1.2 ≤ 65535 ∧ input.2 < 32)
        (Function.uncurry (Function.uncurry (Function.uncurry (Function.uncurry
          (Function.uncurry (Function.uncurry (Function.uncurry admit)))))))) :=
  ⟨decides
    (fun input => AgentConstruction.admit_iff input.1.1.1.1.1.1.1 input.1.1.1.1.1.1.2
      input.1.1.1.1.1.2 input.1.1.1.1.2 input.1.1.1.2 input.1.1.2 input.1.2 input.2)
    ⟨(((((((⟨.final, .perStep, .declared, .learned⟩, .discounted), .expectation),
        .learnThenAct), 0), 1), 1), 0),
      by decide⟩
    ⟨(((((((⟨.final, .perStep, .declared, .learned⟩, .discounted), .expectation),
        .learnThenAct), 0), 0), 1), 0),
      by decide⟩⟩

theorem AgentConstruction_admit_registered :
    Regula.RegisteredDecision @AgentConstruction.admit := ⟨⟩

theorem writable_checkpoint_admit :
    Regula.ExecutableContract Host.WritableCheckpoint.admit (fun admit =>
      Regula.Decides (·.isSome = true)
        (fun input : (System.FilePath × UInt32) × Host.CheckpointAdmission =>
          input.2 ≠ .refused ∧ 0 < input.1.2.toNat)
        (Function.uncurry (Function.uncurry admit))) :=
  ⟨decides
    (fun ⟨⟨path, interval⟩, status⟩ => by
      show (Host.WritableCheckpoint.admit path interval status).isSome = true ↔
        status ≠ .refused ∧ 0 < interval.toNat
      exact Host.WritableCheckpoint.admit_isSome path interval status)
    ⟨((⟨""⟩, 1), .loaded), by decide⟩ ⟨((⟨""⟩, 1), .refused), by decide⟩⟩

theorem Host_WritableCheckpoint_admit_registered :
    Regula.RegisteredDecision @Host.WritableCheckpoint.admit := ⟨⟩

theorem profile_resumable : Regula.ExecutableContract Host.ResearchProfile.resumable
    (Regula.Decides (· = true) (fun profile : Host.ResearchProfile => profile = .ranked)) :=
  ⟨decides (fun profile => by cases profile <;> simp [Host.ResearchProfile.resumable])
    ⟨.ranked, rfl⟩ ⟨.primitive, by decide⟩⟩

theorem Host_ResearchProfile_resumable_registered :
    Regula.RegisteredDecision @Host.ResearchProfile.resumable := ⟨⟩

theorem outcome_steps : Regula.ExecutableContract Host.addOutcomeSteps (fun add =>
    Regula.Decides (·.isOk = true)
      (fun input : UInt64 × Host.GoalOutcome => input.1.toNat + input.2.steps.toNat < 2 ^ 64)
      (Function.uncurry add)) :=
  ⟨decides
    (fun input => by
      show (Host.addOutcomeSteps input.1 input.2).isOk = true ↔ _
      have advance :=
        (accepts_iff_not (Word.clock_advance_refuses input.1 input.2.steps)).trans Nat.not_le
      unfold Host.addOutcomeSteps
      cases next : Word.advanceClock input.1 input.2.steps <;>
        simp_all [Except.isOk, Except.toBool])
    ⟨(0, ⟨0, 0, 0, 0, false, .zero, ⟨.zero, .zero, .zero⟩, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩),
      by decide⟩
    ⟨(0xffffffffffffffff,
        ⟨0, 0, 0, 1, false, .zero, ⟨.zero, .zero, .zero⟩, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩),
      by decide⟩⟩

theorem Host_addOutcomeSteps_registered : Regula.RegisteredDecision @Host.addOutcomeSteps := ⟨⟩

private theorem planningValue_isOk (text : String) :
    (Host.Cli.planningValue text).isOk = (PlanningSelection.parse text).isSome := by
  unfold Host.Cli.planningValue
  cases PlanningSelection.parse text <;> rfl

private theorem planningParse_isSome (text : String) :
    (PlanningSelection.parse text).isSome = true ↔
      ∃ selection, text = PlanningSelection.name selection := by
  constructor
  · intro accepted
    cases parsed : PlanningSelection.parse text with
    | none =>
      rw [parsed] at accepted
      exact absurd accepted Bool.false_ne_true
    | some selection =>
      exact ⟨selection, (PlanningSelection.parse_accepted text selection).mp parsed⟩
  · rintro ⟨selection, written⟩
    rw [written, (PlanningSelection.parse_accepted _ selection).mpr rfl]
    rfl

theorem planning_value : Regula.ExecutableContract Host.Cli.planningValue
    (Regula.Decides (·.isOk = true)
      (fun text => ∃ selection, text = PlanningSelection.name selection)) :=
  ⟨decides
    (fun text => by
      show (Host.Cli.planningValue text).isOk = true ↔ _
      rw [planningValue_isOk]
      exact planningParse_isSome text)
    ⟨"expectation", .expectation, rfl⟩
    ⟨"", fun specified => absurd ((planningParse_isSome "").mpr specified) (by decide)⟩⟩

theorem Host_Cli_planningValue_registered : Regula.RegisteredDecision @Host.Cli.planningValue := ⟨⟩

private theorem cliProfile_isOk (text : String) :
    (Host.Cli.profile text).isOk = true ↔ ∃ selected, Host.Cli.ProfileSpelled text selected := by
  cases parsed : Host.Cli.profile text with
  | ok selected =>
    exact ⟨fun _ => ⟨selected, (Host.Cli.profile_spelled text selected).mp parsed⟩, fun _ => rfl⟩
  | error refusal =>
    refine ⟨fun accepted => absurd accepted Bool.false_ne_true, fun ⟨selected, spelled⟩ => ?_⟩
    rw [(Host.Cli.profile_spelled text selected).mpr spelled] at parsed
    cases parsed

theorem cli_profile : Regula.ExecutableContract Host.Cli.profile
    (Regula.Decides (·.isOk = true)
      (fun text => ∃ selected, Host.Cli.ProfileSpelled text selected)) :=
  ⟨decides cliProfile_isOk ⟨"ranked", .ranked, .inl ⟨rfl, rfl⟩⟩
    ⟨"", fun ⟨_, spelled⟩ => by simp [Host.Cli.ProfileSpelled] at spelled⟩⟩

theorem Host_Cli_profile_registered : Regula.RegisteredDecision @Host.Cli.profile := ⟨⟩

private theorem value_accepts (arguments : List String) (wanted : String) :
    (Host.Cli.value arguments wanted).isOk = true ↔ ¬Host.Cli.Ends arguments wanted := by
  cases found : Host.Cli.value arguments wanted with
  | error refusal =>
    have ends := ((Host.Cli.value_missing arguments wanted refusal).mp found).1
    exact ⟨fun accepted => absurd accepted Bool.false_ne_true, fun follows => absurd ends follows⟩
  | ok result =>
    refine ⟨fun _ ends => ?_, fun _ => rfl⟩
    have refused := (Host.Cli.value_missing arguments wanted (.missing wanted)).mpr ⟨ends, rfl⟩
    rw [found] at refused
    cases refused

theorem planning_selection : Regula.ExecutableContract Host.Cli.planningSelection
    (Regula.Decides (·.isOk = true) (fun arguments : List String =>
      "--planning" ∉ arguments ∨
        ∃ selection,
          Host.Cli.Follows arguments "--planning" (PlanningSelection.name selection))) :=
  ⟨.of_iff
    (fun arguments => by
      show (Host.Cli.planningSelection arguments).isOk = true ↔ _
      have present := Host.Cli.value_follows arguments "--planning"
      rw [← Host.Cli.value_absent arguments "--planning"]
      cases found : Host.Cli.value arguments "--planning" with
      | error refusal =>
        have refused : (Host.Cli.planningSelection arguments).isOk = false := by
          simp [Host.Cli.planningSelection, found, Except.isOk, Except.toBool, bind, Except.bind]
        rw [refused]
        constructor
        · intro accepted
          cases accepted
        · rintro (absurd | ⟨selection, first⟩)
          · cases absurd
          · have provided := (present _).mpr first
            rw [found] at provided
            cases provided
      | ok text =>
        cases text with
        | none =>
          simp [Host.Cli.planningSelection_absent arguments found, Except.isOk, Except.toBool]
        | some text =>
          rw [Host.Cli.planningSelection_provided arguments text found, planningValue_isOk]
          constructor
          · intro accepted
            obtain ⟨selection, written⟩ := (planningParse_isSome text).mp accepted
            have first := (present text).mp found
            exact .inr ⟨selection, written ▸ first⟩
          · rintro (absurd | ⟨selection, first⟩)
            · cases absurd
            · have provided := (present _).mpr first
              rw [found] at provided
              have written : text = PlanningSelection.name selection := by simpa using provided
              exact (planningParse_isSome text).mpr ⟨selection, written⟩)
    ⟨[], by decide⟩ ⟨["--planning"], by decide⟩⟩

theorem Host_Cli_planningSelection_registered :
    Regula.RegisteredDecision @Host.Cli.planningSelection := ⟨⟩

private theorem stepOrderParse_isSome (text : String) :
    (StepOrder.parse text).isSome = true ↔ ∃ order, StepOrder.Spelled text order := by
  constructor
  · intro accepted
    cases parsed : StepOrder.parse text with
    | none =>
      rw [parsed] at accepted
      exact absurd accepted Bool.false_ne_true
    | some order => exact ⟨order, (StepOrder.parse_spelled text order).mp parsed⟩
  · rintro ⟨order, spelled⟩
    rw [(StepOrder.parse_spelled text order).mpr spelled]
    rfl

private theorem stepOrderValue_isOk (text : String) :
    (Host.Cli.stepOrderValue text).isOk = (StepOrder.parse text).isSome := by
  unfold Host.Cli.stepOrderValue
  cases StepOrder.parse text <;> rfl

theorem step_order_value : Regula.ExecutableContract Host.Cli.stepOrderValue
    (Regula.Decides (·.isOk = true) (fun text => ∃ order, StepOrder.Spelled text order)) :=
  ⟨decides
    (fun text => by
      show (Host.Cli.stepOrderValue text).isOk = true ↔ _
      rw [stepOrderValue_isOk]
      exact stepOrderParse_isSome text)
    ⟨"act-then-learn", .actThenLearn, .inr (.inr ⟨rfl, rfl⟩)⟩
    ⟨"", fun specified => absurd ((stepOrderParse_isSome "").mpr specified) (by decide)⟩⟩

theorem Host_Cli_stepOrderValue_registered :
    Regula.RegisteredDecision @Host.Cli.stepOrderValue := ⟨⟩

private theorem stepOrder_isOk (arguments : List String) :
    (Host.Cli.stepOrder arguments).isOk = true ↔
      "--step-order" ∉ arguments ∨
        ∃ text order, Host.Cli.Follows arguments "--step-order" text ∧
          StepOrder.Spelled text order := by
  constructor
  · intro accepted
    cases admitted : Host.Cli.stepOrder arguments with
    | error refusal =>
      rw [admitted] at accepted
      exact absurd accepted Bool.false_ne_true
    | ok order =>
      rcases (Host.Cli.stepOrder_iff arguments order).mp admitted with ⟨absent, _⟩ |
        ⟨text, follows, spelled⟩
      · exact .inl absent
      · exact .inr ⟨text, order, follows, spelled⟩
  · rintro (absent | ⟨text, order, follows, spelled⟩)
    · rw [(Host.Cli.stepOrder_iff arguments .learnThenAct).mpr (.inl ⟨absent, rfl⟩)]
      rfl
    · rw [(Host.Cli.stepOrder_iff arguments order).mpr (.inr ⟨text, follows, spelled⟩)]
      rfl

theorem step_order : Regula.ExecutableContract Host.Cli.stepOrder
    (Regula.Decides (·.isOk = true) (fun arguments : List String =>
      "--step-order" ∉ arguments ∨
        ∃ text order, Host.Cli.Follows arguments "--step-order" text ∧
          StepOrder.Spelled text order)) :=
  ⟨decides stepOrder_isOk ⟨[], .inl (by decide)⟩
    ⟨["--step-order"], fun specified =>
      absurd ((stepOrder_isOk ["--step-order"]).mpr specified) (by decide)⟩⟩

theorem Host_Cli_stepOrder_registered : Regula.RegisteredDecision @Host.Cli.stepOrder := ⟨⟩

theorem cli_value : Regula.ExecutableContract Host.Cli.value (fun value =>
    Regula.Decides (·.isOk = true)
      (fun input : List String × String => ¬Host.Cli.Ends input.1 input.2)
      (Function.uncurry value)) :=
  ⟨.of_iff (fun input => value_accepts input.1 input.2) ⟨([], ""), by decide⟩
    ⟨([""], ""), by decide⟩⟩

theorem Host_Cli_value_registered : Regula.RegisteredDecision @Host.Cli.value := ⟨⟩

theorem cli_value_found : Regula.ExecutableContract Host.Cli.value (fun value =>
    ∀ (arguments : List String) (wanted : String),
      (value arguments wanted = .ok none ↔ wanted ∉ arguments) ∧
        ∀ text, value arguments wanted = .ok (some text) ↔
          Host.Cli.Follows arguments wanted text) :=
  ⟨fun arguments wanted =>
    ⟨Host.Cli.value_absent arguments wanted, Host.Cli.value_follows arguments wanted⟩⟩

private theorem positional_cons (c : Char) (digits : List Char) :
    ((c :: digits).reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum =
      (c.toNat - 48) * 10 ^ digits.length +
        (digits.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum := by
  simp [List.zipIdx_append, Nat.add_comm]

private theorem digit_test (c : Char) :
    ('0' ≤ c && c ≤ '9') = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp [Char.le_def, UInt32.le_iff_toNat_le]

private theorem digits_fold (total : Nat) (digits : List Char) (n : Nat) :
    digits.foldlM (fun total c =>
        if '0' ≤ c && c ≤ '9' then some (10 * total + (c.toNat - 48)) else none) total =
        some n ↔
      (∀ c ∈ digits, 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
        n = total * 10 ^ digits.length +
          (digits.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum := by
  induction digits generalizing total with
  | nil =>
    simp only [List.foldlM_nil, List.length_nil, Nat.pow_zero, Nat.mul_one, List.reverse_nil,
      List.zipIdx_nil, List.map_nil, List.sum_nil, Nat.add_zero, List.not_mem_nil,
      false_implies, implies_true, true_and, Option.pure_def, Option.some.injEq]
    exact ⟨Eq.symm, Eq.symm⟩
  | cons c more hold =>
    rw [List.foldlM_cons, positional_cons, List.forall_mem_cons]
    by_cases digit : ('0' ≤ c && c ≤ '9') = true
    · simp only [digit, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rw [hold, ← digit_test]
      have arith : (10 * total + (c.toNat - 48)) * 10 ^ more.length +
          (more.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum =
          total * 10 ^ (more.length + 1) + ((c.toNat - 48) * 10 ^ more.length +
            (more.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum) := by
        rw [Nat.add_mul, Nat.add_assoc, Nat.pow_succ, Nat.mul_comm 10 total, Nat.mul_assoc,
          Nat.mul_comm 10]
      simp [digit, arith, List.length_cons]
    · have refused : ('0' ≤ c && c ≤ '9') = false := by simpa using digit
      rw [← digit_test]
      simp [refused]

private theorem read_iff (text : String) (n : Nat) :
    Digits.read text = some n ↔ Digits.Spelled text n := by
  unfold Digits.read Digits.Spelled
  split
  · rename_i empty
    simp [empty]
  · rename_i head tail split
    rw [digits_fold, split]
    simp

private theorem natural_iff (text : String) (n : Nat) :
    Digits.natural text = some n ↔ Digits.Natural text n := by
  have notDigit : ¬ (48 ≤ ('+' : Char).toNat ∧ ('+' : Char).toNat ≤ 57) := by decide
  unfold Digits.natural
  split
  · rename_i digits plus
    rw [read_iff]
    unfold Digits.Spelled Digits.Natural
    rw [String.toList_ofList, plus]
    constructor
    · rintro ⟨nonempty, each, value⟩
      exact ⟨['+'], digits, .inr rfl, nonempty, each, rfl, value⟩
    · rintro ⟨sign, others, unsigned | signed, nonempty, each, spelled, value⟩
      · subst unsigned
        cases others with
        | nil => exact absurd rfl nonempty
        | cons c more =>
          simp only [List.nil_append, List.cons.injEq] at spelled
          exact absurd (spelled.1 ▸ each c (by simp)) notDigit
      · subst signed
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at spelled
        exact ⟨spelled ▸ nonempty, spelled ▸ each, spelled ▸ value⟩
  · rename_i unsigned
    rw [read_iff]
    unfold Digits.Spelled Digits.Natural
    constructor
    · rintro ⟨nonempty, each, value⟩
      exact ⟨[], text.toList, .inl rfl, nonempty, each, rfl, value⟩
    · rintro ⟨sign, digits, unsigned' | signed, nonempty, each, spelled, value⟩
      · subst unsigned'
        simp only [List.nil_append] at spelled
        exact ⟨spelled ▸ nonempty, spelled ▸ each, spelled ▸ value⟩
      · subst signed
        exact absurd spelled (unsigned digits)

private theorem word_iff (text : String) (w : UInt64) :
    Host.AgentArguments.word text = some w ↔ Digits.Natural text w.toNat := by
  rw [← natural_iff]
  unfold Host.AgentArguments.word
  constructor
  · intro read
    obtain ⟨value, parsed, bounded⟩ := Option.bind_eq_some_iff.mp read
    by_cases below : value < 2 ^ 64
    · rw [ite_eq_left_iff.mpr (fun h => absurd below h), Option.some.injEq] at bounded
      rw [← bounded, parsed]
      simp [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' below]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h below)] at bounded
      cases bounded
  · intro parsed
    simp [parsed, w.toNat_lt]

private theorem word_isSome (text : String) :
    (Host.AgentArguments.word text).isSome = true ↔
      ∃ n, Digits.Natural text n ∧ n < 2 ^ 64 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨w, read⟩
    exact ⟨w.toNat, (word_iff text w).mp read, w.toNat_lt⟩
  · rintro ⟨n, spelled, below⟩
    refine ⟨n.toUInt64, (word_iff text _).mpr ?_⟩
    simpa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' below] using spelled

private theorem words_iff (texts : List String) (words : List UInt64) :
    texts.mapM Host.AgentArguments.word = some words ↔
      words.length = texts.length ∧
        ∀ pair ∈ texts.zip words, Digits.Natural pair.1 pair.2.toNat := by
  induction texts generalizing words with
  | nil =>
    cases words <;> simp
  | cons text more hold =>
    cases words with
    | nil =>
      simp only [List.mapM_cons, List.length_nil, List.length_cons, Nat.right_eq_add,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_and, iff_false]
      intro read
      obtain ⟨w, -, rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨ws, -, done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
    | cons w ws =>
      simp only [List.mapM_cons, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
        List.forall_mem_cons]
      constructor
      · intro read
        obtain ⟨w', first, rest⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨ws', others, done⟩ := Option.bind_eq_some_iff.mp rest
        cases done
        obtain ⟨length, each⟩ := (hold ws).mp others
        exact ⟨length, (word_iff text w).mp first, each⟩
      · rintro ⟨length, first, each⟩
        simp [(word_iff text w).mpr first, (hold ws).mpr ⟨length, each⟩]

private theorem profile_iff (mode credit rate subtasks : String) (profile : FeatureProfile) :
    Host.AgentArguments.profile mode credit rate subtasks = some profile ↔
      Host.AgentArguments.ProfileSpelled mode credit rate subtasks profile := by
  unfold Host.AgentArguments.profile Host.AgentArguments.ProfileSpelled
    Host.AgentArguments.ModeSpelled Host.AgentArguments.CreditSpelled
    Host.AgentArguments.RateSpelled Host.AgentArguments.SubtasksSpelled
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.pure_def]
  obtain ⟨m, c, r, t⟩ := profile
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [eq_comm]

open Host.AgentArguments in
private theorem admit_spelled (arguments : List String) (admitted : DefaultConstruction)
    (words : List UInt64) (accepted : admit arguments = some (admitted, words)) :
    ∃ (seed exponent tilings units mode credit rate subtasks criterion planning : String)
      (texts : List String) (profile : FeatureProfile) (selected : Criterion)
      (selection : PlanningSelection) (s t : UInt64) (u e : Nat),
      arguments = [seed, exponent, tilings, units, mode, credit, rate, subtasks, criterion,
        planning] ++ texts ∧
      ProfileSpelled mode credit rate subtasks profile ∧ CriterionSpelled criterion selected ∧
      planning = PlanningSelection.name selection ∧ Digits.Natural seed s.toNat ∧
      Digits.Natural tilings t.toNat ∧ Digits.Natural units u ∧ Digits.Natural exponent e ∧
      AgentConstruction.admit profile selected selection .learnThenAct s t u e =
        some admitted.construction ∧
      words.length = texts.length ∧
        ∀ pair ∈ texts.zip words, Digits.Natural pair.1 pair.2.toNat := by
  unfold admit at accepted
  split at accepted
  · rename_i seed exponent tilings units mode credit rate subtasks criterion planning texts
    obtain ⟨profile, profiled, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    split at accepted <;>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at accepted
    all_goals
      obtain ⟨selection, planned, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨s, seeded, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨t, tiled, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨u, banked, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨e, sized, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      · cases accepted
      · rename_i construction made
        obtain ⟨ws, read, done⟩ := Option.bind_eq_some_iff.mp accepted
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
        obtain ⟨rfl, rfl⟩ := done
        exact ⟨_, _, _, _, _, _, _, _, _, _, texts, profile, _, selection, s, t, u, e, rfl,
          (profile_iff _ _ _ _ _).mp profiled, by simp [CriterionSpelled],
          (PlanningSelection.parse_accepted _ _).mp planned, (word_iff _ _).mp seeded,
          (word_iff _ _).mp tiled, (natural_iff _ _).mp banked,
          (natural_iff _ _).mp sized, made, (words_iff _ _).mp read⟩
  · cases accepted

private theorem words_isSome (texts : List String) :
    (texts.mapM Host.AgentArguments.word).isSome = true ↔
      ∀ text ∈ texts, ∃ n, Digits.Natural text n ∧ n < 2 ^ 64 := by
  have each : ∀ texts : List String, (texts.mapM Host.AgentArguments.word).isSome = true ↔
      ∀ text ∈ texts, (Host.AgentArguments.word text).isSome = true := fun texts => by
    induction texts with
    | nil => simp
    | cons text more hold =>
      rw [List.forall_mem_cons, ← hold, List.mapM_cons]
      cases Host.AgentArguments.word text <;> cases List.mapM Host.AgentArguments.word more <;>
        simp
  rw [each]
  exact forall₂_congr fun text _ => word_isSome text

open Host.AgentArguments in
private theorem admit_isSome (arguments : List String) :
    (admit arguments).isSome = true ↔ Admitted arguments := by
  constructor
  · intro accepted
    obtain ⟨⟨admitted, words⟩, read⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨seed, exponent, tilings, units, mode, credit, rate, subtasks, criterion, planning,
      texts, profile, selected, selection, s, t, u, e, rfl, profiled, criterioned, planned,
      seeded, tiled, banked, sized, made, length, each⟩ :=
      admit_spelled arguments admitted words read
    obtain ⟨positive, occupied, bounded, small⟩ :=
      (AgentConstruction.admit_iff profile selected selection .learnThenAct s t u e).mp
        (by rw [made]; rfl)
    refine ⟨seed, exponent, tilings, units, mode, credit, rate, subtasks, criterion, planning,
      texts, rfl, ⟨profile, profiled⟩, ⟨selected, criterioned⟩, ⟨selection, planned⟩,
      ⟨_, seeded, s.toNat_lt⟩, ⟨_, tiled, positive, t.toNat_lt⟩, ⟨u, banked, occupied, bounded⟩,
      ⟨e, sized, small⟩, fun text mem => ?_⟩
    obtain ⟨i, within, rfl⟩ := List.getElem_of_mem mem
    have paired := List.getElem_mem (h := (by simp [length, within] : i < (texts.zip words).length))
    exact ⟨_, by simpa using each _ paired, (words[i]'(length ▸ within)).toNat_lt⟩
  · rintro ⟨seed, exponent, tilings, units, mode, credit, rate, subtasks, criterion, planning,
      texts, rfl, ⟨profile, profiled⟩, ⟨selected, criterioned⟩, ⟨selection, planned⟩,
      ⟨s, seeded, sb⟩, ⟨t, tiled, tp, tb⟩, ⟨u, banked, up, ub⟩, ⟨e, sized, eb⟩, each⟩
    have seedRead : word seed = some s.toUInt64 :=
      (word_iff _ _).mpr (by simpa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' sb] using seeded)
    have tilingsRead : word tilings = some t.toUInt64 :=
      (word_iff _ _).mpr (by simpa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' tb] using tiled)
    obtain ⟨construction, made⟩ := Option.isSome_iff_exists.mp
      ((AgentConstruction.admit_iff profile selected selection .learnThenAct s.toUInt64
        t.toUInt64 u e).mpr
        ⟨by simpa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' tb] using tp, up, ub, eb⟩)
    obtain ⟨ws, read⟩ := Option.isSome_iff_exists.mp ((words_isSome texts).mpr each)
    unfold admit
    rcases criterioned with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.cons_append, (profile_iff _ _ _ _ _).mpr profiled,
        (PlanningSelection.parse_accepted _ _).mpr planned, seedRead, tilingsRead,
        (natural_iff _ _).mpr banked, (natural_iff _ _).mpr sized, Option.bind_eq_bind,
        Option.bind_some] <;>
      split <;> simp_all

private theorem natural_digit (text : String) (n : Nat) (c : Char) (spelled : text.toList = [c])
    (code : c.toNat = 48 + n) (small : n < 10) : Digits.Natural text n :=
  ⟨[], [c], .inl rfl, by simp,
    fun d mem => by simp only [List.mem_singleton] at mem; subst mem; omega, by simp [spelled],
    by simp [code]⟩

theorem agent_arguments_admit : Regula.ExecutableContract Host.AgentArguments.admit
    (Regula.Decides (·.isSome = true) Host.AgentArguments.Admitted) :=
  ⟨decides admit_isSome
    ⟨["0", "0", "1", "1", "final", "per-step", "declared", "learned", "discounted",
        "expectation"],
      ⟨"0", "0", "1", "1", "final", "per-step", "declared", "learned", "discounted",
        "expectation", [], rfl, ⟨⟨.final, .perStep, .declared, .learned⟩, .inl ⟨rfl, rfl⟩,
          .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩, ⟨.discounted, .inl ⟨rfl, rfl⟩⟩,
        ⟨.expectation, rfl⟩, ⟨0, natural_digit "0" 0 '0' (by simp) rfl (by decide), by decide⟩,
        ⟨1, natural_digit "1" 1 '1' (by simp) rfl (by decide), by decide, by decide⟩,
        ⟨1, natural_digit "1" 1 '1' (by simp) rfl (by decide), by decide, by decide⟩,
        ⟨0, natural_digit "0" 0 '0' (by simp) rfl (by decide), by decide⟩, by simp⟩⟩
    ⟨[], fun ⟨_, _, _, _, _, _, _, _, _, _, _, spelled, _⟩ => by simp at spelled⟩⟩

theorem Host_AgentArguments_admit_registered :
    Regula.RegisteredDecision @Host.AgentArguments.admit := ⟨⟩

private theorem admit_fields (profile : FeatureProfile) (criterion : Criterion)
    (planning : PlanningSelection) (order : StepOrder) (seed tilings : UInt64)
    (units exponent : Nat) (construction : AgentConstruction) :
    AgentConstruction.admit profile criterion planning order seed tilings units exponent =
        some construction ↔
      construction.profile = profile ∧ construction.criterion = criterion ∧
        construction.planning = planning ∧ construction.order = order ∧
        construction.config.seed = seed ∧ construction.config.tilings = tilings ∧
        construction.config.units.count = units ∧ construction.config.tester = declaredTester ∧
        construction.dimension.capacity = 2 ^ exponent := by
  constructor
  · intro admitted
    unfold AgentConstruction.admit at admitted
    split at admitted
    · split at admitted
      · split at admitted
        · cases admitted
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases admitted
      · cases admitted
    · cases admitted
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, tested, sized⟩
    obtain ⟨profile, criterion, planning, order, ⟨seed, tilings, positive,
      ⟨units, occupied, bounded⟩, tester⟩, ⟨capacity, nonzero, power, below⟩⟩ := construction
    dsimp only at tested sized ⊢
    subst tested sized
    have small : exponent < 32 := (Nat.pow_lt_pow_iff_right (by decide)).mp below
    unfold AgentConstruction.admit
    rw [dite_eq_left positive, dite_eq_left ⟨occupied, bounded⟩, dite_eq_left small]

open Host.AgentArguments in
private theorem admit_constructs (arguments : List String) (admitted : DefaultConstruction)
    (words : List UInt64) (accepted : admit arguments = some (admitted, words)) :
    Constructs arguments admitted.construction words := by
  obtain ⟨seed, exponent, tilings, units, mode, credit, rate, subtasks, criterion, planning,
    texts, profile, selected, selection, s, t, u, e, rfl, profiled, criterioned, planned,
    seeded, tiled, banked, sized, made, length, each⟩ :=
    admit_spelled arguments admitted words accepted
  obtain ⟨rfl, rfl, rfl, ordered, rfl, rfl, rfl, tested, capacity⟩ :=
    (admit_fields profile selected selection .learnThenAct s t u e admitted.construction).mp made
  exact ⟨seed, exponent, tilings, units, mode, credit, rate, subtasks, criterion, planning,
    texts, e, rfl, profiled, criterioned, planned, ordered, seeded, tiled, banked, sized,
    capacity, tested, length, each⟩

open Host.AgentArguments in
private theorem constructs_admit (arguments : List String) (construction : AgentConstruction)
    (default : construction.order = .learnThenAct) (words : List UInt64)
    (spelled : Constructs arguments construction words) :
    admit arguments = some (⟨construction, default⟩, words) := by
  obtain ⟨seed, exponent, tilings, units, mode, credit, rate, subtasks, criterion, planning,
    texts, e, rfl, profiled, criterioned, planned, -, seeded, tiled, banked, sized, capacity,
    tested, length, each⟩ := spelled
  have made := (admit_fields construction.profile construction.criterion construction.planning
    .learnThenAct construction.config.seed construction.config.tilings
    construction.config.units.count e construction).mpr
      ⟨rfl, rfl, rfl, default, rfl, rfl, rfl, tested, capacity⟩
  have read := (words_iff texts words).mpr ⟨length, each⟩
  unfold admit
  rcases criterioned with ⟨rfl, chosen⟩ | ⟨rfl, chosen⟩ <;> rw [chosen] at made <;>
    simp only [List.cons_append, (profile_iff _ _ _ _ _).mpr profiled,
      (PlanningSelection.parse_accepted _ _).mpr planned, (word_iff _ _).mpr seeded,
      (word_iff _ _).mpr tiled, (natural_iff _ _).mpr banked, (natural_iff _ _).mpr sized,
      Option.bind_eq_bind, Option.bind_some] <;>
    split <;> simp_all

theorem agent_arguments_admit_value : Regula.ExecutableContract Host.AgentArguments.admit
    (fun admit => ∀ arguments admitted words, admit arguments = some (admitted, words) ↔
      Host.AgentArguments.Constructs arguments admitted.construction words) :=
  ⟨fun arguments admitted words => ⟨admit_constructs arguments admitted words,
    constructs_admit arguments admitted.construction admitted.default words⟩⟩

theorem agent_arguments_constructs_unique (arguments : List String)
    (first second : DefaultConstruction) (words others : List UInt64)
    (spelled : Host.AgentArguments.Constructs arguments first.construction words)
    (respelled : Host.AgentArguments.Constructs arguments second.construction others) :
    first = second ∧ words = others := by
  have one := constructs_admit arguments first.construction first.default words spelled
  have two := constructs_admit arguments second.construction second.default others respelled
  rw [one, Option.some.injEq, Prod.mk.injEq] at two
  exact two

theorem checkpoint_due : Regula.ExecutableContract Host.WritableCheckpoint.due (fun due =>
    Regula.Decides (· = true)
      (fun input : Host.WritableCheckpoint × Bool =>
        input.2 = true ∨ input.1.phase.val = 0)
      (Function.uncurry due)) :=
  ⟨decides (fun input => by simp [Function.uncurry, Host.WritableCheckpoint.due])
    ⟨((Host.WritableCheckpoint.admit "checkpoint" 2 .loaded).get
        ((Host.WritableCheckpoint.admit_isSome "checkpoint" 2 .loaded).mpr (by decide)), false),
      .inr (Host.WritableCheckpoint.admit_phase "checkpoint" 2 .loaded _)⟩
    ⟨(((Host.WritableCheckpoint.admit "checkpoint" 2 .loaded).get
        ((Host.WritableCheckpoint.admit_isSome "checkpoint" 2 .loaded).mpr (by decide))).advance, false),
      by
        rintro (h | h)
        · exact nomatch h
        · rw [Host.WritableCheckpoint.advance_phase, Host.WritableCheckpoint.admit_phase,
            Host.WritableCheckpoint.admit_interval] at h
          exact absurd h (by decide)⟩⟩

theorem Host_WritableCheckpoint_due_registered :
    Regula.RegisteredDecision @Host.WritableCheckpoint.due := ⟨⟩

theorem campaign_admit : Regula.ExecutableContract Host.CampaignPlan.admit (fun admit =>
    Regula.Decides (· = true)
      (fun input : Nat × Host.CampaignSpec => 0 < input.2.steps.toNat ∧
        (input.2.cycles.toNat ≠ 0 ∨ 0 < min input.2.goals.toNat input.1))
      (Regula.Dependent.isOk fun input : Nat × Host.CampaignSpec => admit input.1 input.2)) :=
  ⟨succeeds
    (fun input => by
      unfold Host.CampaignPlan.admit
      by_cases steps : 0 < input.2.steps.toNat
      · by_cases productive : input.2.cycles.toNat ≠ 0 ∨ 0 < min input.2.goals.toNat input.1
        · simp [steps, productive, Except.isOk, Except.toBool]
        · simp [steps, productive, Except.isOk, Except.toBool]
      · simp [steps, Except.isOk, Except.toBool])
    ⟨(0, ⟨1, 0, 0, 1⟩), by decide⟩ ⟨(0, ⟨0, 0, 0, 0⟩), by decide⟩⟩

theorem Host_CampaignPlan_admit_registered :
    Regula.RegisteredDecision @Host.CampaignPlan.admit := ⟨⟩

def Stopped {config : Host.WorldConfig} {α : Type} {goal : Host.Goal} {cap : UInt64}
    (attempt : Host.Attempt config α goal cap) : Prop :=
  attempt.steps.val = cap.toNat ∨
    (attempt.steps.val ≠ 0 ∧ attempt.run.carried.events.done = true)

structure AttemptFinished where
  config : Host.WorldConfig
  agent : Type
  goal : Host.Goal
  cap : UInt64
  attempt : Host.Attempt config agent goal cap

theorem attempt_finished : Regula.ExecutableContract @Host.Attempt.finished (fun finished =>
    Regula.Decides (· = true)
      (fun input : AttemptFinished => Stopped input.attempt)
      (fun input : AttemptFinished =>
        @finished input.config input.agent input.goal input.cap input.attempt)) :=
  ⟨decides
    (fun input => by
      show input.attempt.finished = true ↔ _
      simp [Host.Attempt.finished, Stopped])
    ⟨⟨_, _, _, 0, fresh 0⟩, Or.inl rfl⟩
    ⟨⟨_, _, _, 1, fresh 1⟩, fun stopped => Or.elim stopped (by decide) (fun later => later.1 rfl)⟩⟩

theorem Host_Attempt_finished_registered : Regula.RegisteredDecision @Host.Attempt.finished := ⟨⟩

structure BoundaryClosing where
  size : Nat
  plan : Host.CampaignPlan size
  decision : Host.BoundaryDecision plan

theorem boundary_closing :
    Regula.ExecutableContract @Host.BoundaryDecision.closing (fun closing =>
      Regula.Decides (· = true)
        (fun input : BoundaryClosing => input.decision = .complete ∨ input.decision = .stopped)
        (fun input : BoundaryClosing => @closing input.size input.plan input.decision)) :=
  ⟨decides
    (fun input => by
      show input.decision.closing = true ↔ _
      cases input.decision <;> simp [Host.BoundaryDecision.closing])
    ⟨⟨1, plan, .complete⟩, .inl rfl⟩
    ⟨⟨1, plan, .continue ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩,
      fun closing => closing.elim (nomatch ·) (nomatch ·)⟩⟩

theorem Host_BoundaryDecision_closing_registered :
    Regula.RegisteredDecision @Host.BoundaryDecision.closing := ⟨⟩

structure CheckpointDue where
  size : Nat
  plan : Host.CampaignPlan size
  capability : Host.WritableCheckpoint
  decision : Host.BoundaryDecision plan

theorem checkpoint_due_at :
    Regula.ExecutableContract @Host.WritableCheckpoint.dueAt (fun dueAt =>
      Regula.Decides (· = true)
        (fun input : CheckpointDue => input.decision = .complete ∨
          input.decision = .stopped ∨ input.capability.phase.val = 0)
        (fun input : CheckpointDue =>
          @dueAt input.size input.plan input.capability input.decision)) :=
  ⟨decides
    (fun input => by
      show input.capability.dueAt input.decision = true ↔ _
      cases input.decision <;>
        simp [Host.WritableCheckpoint.dueAt, Host.WritableCheckpoint.due,
          Host.BoundaryDecision.closing])
    ⟨⟨1, plan, writer, .complete⟩, .inl rfl⟩
    ⟨⟨1, plan, writer.advance, .continue ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩,
      fun due => due.elim (nomatch ·) (·.elim (nomatch ·) fun zero => by
        simp only [writer, Host.WritableCheckpoint.advance_phase,
          Host.WritableCheckpoint.admit_phase, Host.WritableCheckpoint.admit_interval] at zero
        exact absurd zero (by decide))⟩⟩

theorem Host_WritableCheckpoint_dueAt_registered :
    Regula.RegisteredDecision @Host.WritableCheckpoint.dueAt := ⟨⟩

theorem state_restore : Regula.ExecutableContract @AgentConstruction.State.restore
    (fun restore =>
      ∀ {construction : AgentConstruction} (state : construction.State)
        (image : construction.Image)
        (admitted : ∃ bytes, Checkpoint.loadCandidate construction bytes = .ok image),
        (restore state image admitted).isSome = true ↔ Resumable construction.profile) :=
  ⟨fun {construction} state image admitted => by
    have same := congrArg Option.isSome (state.restore_agent image admitted)
    rw [Option.isSome_map] at same
    rw [same]
    rw [← resumable_iff]
    cases supported : construction.profile.checkpointSupported <;>
      simp [Agent.restore, supported]⟩

private theorem runPrefix_stops {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (state : Agent Grid.interface profile config criterion dimension planning)
    (events : List (AgentInput config criterion dimension)) :
    (state.runPrefix events).2 = true ↔ AgentInput.stop ∈ events := by
  induction events generalizing state with
  | nil => simp [Agent.runPrefix]
  | cons event rest folded =>
    cases event <;> simp [Agent.runPrefix, Agent.input, folded]

theorem agent_run_prefix : Regula.ExecutableContract @Agent.runPrefix (fun runPrefix =>
    ∀ {profile config criterion dimension planning}
      (state : Agent Grid.interface profile config criterion dimension planning)
      (events : List (AgentInput config criterion dimension)),
      AgentPath state events (runPrefix state events).1 (runPrefix state events).2 ∧
        ((runPrefix state events).2 = true ↔ AgentInput.stop ∈ events) ∧
        runPrefix state (.stop :: events) = (state, true) ∧
        runPrefix state (.clear :: events) =
          runPrefix (Agent.initial Grid.interface profile config criterion dimension planning)
            events) :=
  ⟨fun state events => ⟨Agent.prefix_path state events, runPrefix_stops state events,
    Agent.stop_suffix state events, Agent.clear_suffix state events⟩⟩

theorem released_environment : Regula.ExecutableContract @Host.Released.environment
    (fun environment =>
      ∀ {config α goal cap} (released : Host.Released config α goal cap),
        (∀ transition, environment released = .ok transition ↔
          released = .accepted transition) ∧
          ∀ error, environment released = .error error ↔
            ∃ selected, released = .refused error selected) :=
  ⟨fun released => by
    cases released with
    | accepted transition =>
      exact ⟨fun other => by simp [Host.Released.environment],
        fun error => by simp [Host.Released.environment]⟩
    | refused error selected =>
      exact ⟨fun other => by simp [Host.Released.environment],
        fun other => by simp [Host.Released.environment]⟩⟩

theorem owned_environment : Regula.ExecutableContract @Host.OwnedStep.environment
    (fun environment =>
      ∀ {config α goal cap} (selected : Host.OwnedStep config α goal cap),
        (environment selected).map (fun transition => (transition.world, transition.result)) =
            selected.before.run.world.step selected.action ∧
          ∀ transition, environment selected = .ok transition →
            transition.selected = selected) :=
  ⟨fun selected => by
    unfold Host.OwnedStep.environment
    split
    · rename_i error stepped
      exact ⟨by rw [stepped]; rfl, fun _ refused => nomatch refused⟩
    · rename_i world result stepped
      exact ⟨stepped.symm, fun _ accepted => by cases accepted; rfl⟩⟩

theorem prepared_environment : Regula.ExecutableContract @Host.PreparedStep.environment
    (fun environment =>
      ∀ {config α β goal cap} (prepared : Host.PreparedStep config α β goal cap),
        (environment prepared).map (fun transition => (transition.world, transition.result)) =
            prepared.before.run.world.step prepared.action ∧
          ∀ transition, environment prepared = .ok transition →
            transition.prepared = prepared) :=
  ⟨fun prepared => by
    unfold Host.PreparedStep.environment
    split
    · rename_i error stepped
      exact ⟨by rw [stepped]; rfl, fun _ refused => nomatch refused⟩
    · rename_i world result stepped
      exact ⟨stepped.symm, fun _ accepted => by cases accepted; rfl⟩⟩

private theorem sense_exact {config : Host.WorldConfig} {α : Type} {goal : Host.Goal}
    {cap : UInt64} (attempt : Host.Attempt config α goal cap) :
    (attempt.sense = .ok none ↔ Stopped attempt) ∧
      (∀ error, attempt.sense = .error error ↔
        ¬Stopped attempt ∧ attempt.run.world.observe = .error error) ∧
      ∀ input, attempt.sense = .ok (some input) → input.before = attempt := by
  have finished : attempt.finished = true ↔ Stopped attempt := by
    simp [Host.Attempt.finished, Stopped]
  have bound := attempt.steps.isLt
  unfold Host.Attempt.sense
  by_cases stopped : Stopped attempt
  · have done := finished.mpr stopped
    simp [done, stopped, pure, Except.pure]
  · have running : attempt.finished = false := by
      cases h : attempt.finished
      · rfl
      · exact absurd (finished.mp h) stopped
    have below : attempt.steps.val < cap.toNat := by
      have : attempt.steps.val ≠ cap.toNat := fun same => stopped (.inl same)
      omega
    simp only [running, Bool.false_eq_true, ite_false, below, dite_true, stopped,
      not_false_eq_true, true_and]
    split
    · rename_i failure observed
      refine ⟨⟨fun same => (nomatch same), False.elim⟩, fun other => ?_,
        fun _ refused => (nomatch refused)⟩
      rw [observed]
      constructor
      · intro same
        cases same
        rfl
      · intro same
        cases same
        rfl
    · rename_i observation observed
      refine ⟨⟨fun same => (nomatch same), False.elim⟩, fun other => ?_,
        fun input accepted => ?_⟩
      · constructor
        · intro same
          exact (nomatch same)
        · intro same
          rw [observed] at same
          exact (nomatch same)
      · cases accepted
        rfl

theorem attempt_sense : Regula.ExecutableContract @Host.Attempt.sense (fun sense =>
    ∀ {config α goal cap} (attempt : Host.Attempt config α goal cap),
      (sense attempt = .ok none ↔ Stopped attempt) ∧
        (∀ error, sense attempt = .error error ↔
          ¬Stopped attempt ∧ attempt.run.world.observe = .error error) ∧
        ∀ input, sense attempt = .ok (some input) → input.before = attempt) :=
  ⟨fun attempt => sense_exact attempt⟩

theorem attempt_tick : Regula.ExecutableContract @Host.Attempt.tick (fun tick =>
    ∀ {order config α β goal cap} (callbacks : Host.AgentCallbacks order α β)
      (context : Host.GoalContext) (attempt : Host.Attempt config α goal cap),
      Stopped attempt → tick callbacks context attempt = .ok (attempt, none)) :=
  ⟨fun callbacks context attempt stopped =>
    Host.Attempt.tick_finished callbacks context attempt
      (by simpa [Host.Attempt.finished, Stopped] using stopped)⟩

theorem attempt_finish : Regula.ExecutableContract @Host.Attempt.finish (fun finish =>
    ∀ {order config α β goal cap} (callbacks : Host.AgentCallbacks order α β)
      (context : Host.GoalContext) (attempt : Host.Attempt config α goal cap)
      (run : Host.RunState config α) (outcome : Host.GoalOutcome) (frame : Host.StepFrame β),
      finish callbacks context attempt = .ok (run, outcome, frame) →
        run = { attempt.run with agent := (callbacks.recordAttempt attempt.run.agent goal.family
            context.cycle attempt.steps.val.toUInt64 attempt.run.carried.events.done) } ∧
          outcome.position = run.world.body.position.position ∧
          frame.position = outcome.position) :=
  ⟨fun callbacks context attempt run outcome frame finished =>
    Host.Attempt.finish_position callbacks context attempt run outcome frame finished⟩

theorem attempt_close : Regula.ExecutableContract @Host.Attempt.close (fun close =>
    ∀ {order config α β goal cap} (callbacks : Host.AgentCallbacks order α β)
      (context : Host.GoalContext) (attempt : Host.Attempt config α goal cap),
      (∀ result, close callbacks context attempt = .ok result ↔
        attempt.finish callbacks context = .ok result) ∧
        ∀ refusal, close callbacks context attempt = .error refusal ↔
          refusal.learned = none ∧ attempt.finish callbacks context = .error refusal.error) :=
  ⟨fun callbacks context attempt => by
    unfold Host.Attempt.close
    cases attempt.finish callbacks context with
    | error error =>
      dsimp only
      constructor
      · intro result
        exact ⟨fun same => (nomatch same), fun same => (nomatch same)⟩
      · intro refusal
        constructor
        · intro same
          cases same
          exact ⟨rfl, rfl⟩
        · intro ⟨kept, same⟩
          cases refusal
          cases kept
          cases same
          rfl
    | ok result =>
      dsimp only
      constructor
      · intro other
        simp only [Except.ok.injEq]
      · intro refusal
        exact ⟨fun same => (nomatch same), fun ⟨_, same⟩ => (nomatch same)⟩⟩

theorem attempt_complete : Regula.ExecutableContract @Host.Attempt.complete (fun complete =>
    ∀ {order config α β goal cap} (callbacks : Host.AgentCallbacks order α β)
      (context : Host.GoalContext) (fuel : Nat) (attempt : Host.Attempt config α goal cap)
      (error : Host.WorldError) (learned : Host.OwnedStep config α goal cap),
      complete callbacks context fuel attempt = .error ⟨error, some learned⟩ →
        ∃ (passes : Nat) (reached : Host.Attempt config α goal cap)
          (input : Host.DecisionInput config α goal cap),
          passes < fuel ∧ Host.Attempt.Reaches callbacks passes attempt reached ∧
            reached.finished = false ∧ reached.sense = .ok (some input) ∧
            learned = input.selectOwned callbacks ∧
            (input.selectOwned callbacks).environment = .error error) :=
  ⟨fun callbacks context fuel attempt error learned refused =>
    Host.Attempt.complete_learned callbacks context fuel attempt error learned refused⟩

def waiting : Host.AgentCallbacks .learnThenAct Unit Unit :=
  ⟨Unit, fun _ _ _ => (.wait, ()), fun _ => (), fun _ _ _ => (), fun _ _ _ _ _ => (), fun _ => (),
    fun _ => ⟨.zero, .zero, .zero⟩⟩

private theorem ok_of_isOk {ε α : Type} {result : Except ε α} (accepted : result.isOk = true) :
    ∃ value, result = .ok value := by
  cases result with
  | error error => exact absurd accepted (by simp [Except.isOk, Except.toBool])
  | ok value => exact ⟨value, rfl⟩

private theorem fresh_waits : ((fresh 1).run.world.step .wait).isOk = true := by
  let w0 := (Host.World.empty wide).setGoal (.survive 0)
  have hpay : ∃ act, Host.payAndAct w0 .wait = .ok act := by
    unfold Host.payAndAct
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨act, hpay⟩ := hpay
  let w1 := { w0.applyActive act with time := (w0.applyActive act).time + 1 }
  have hwander : Host.wanderPopulation w1 = .ok (Host.Population.empty _, w1.rng) := by
    unfold Host.wanderPopulation
    let op : Host.Position → StateT Rng.Xoshiro256 (Except Host.WorldError) Host.Position :=
      fun position rng => Host.wanderDeer w1 position rng
    have hmap : (Vector.mk (#[] : Array Host.Position) Array.size_empty).mapM op =
        pure #v[] := Vector.mapM_mk_empty
    change ((((Vector.mk (#[] : Array Host.Position) Array.size_empty).mapM op).run w1.rng).bind _) = _
    rw [hmap]
    rfl
  have hspawn : Host.spawnFood w1 w1.rng = .ok (w1.food, w1.rng) := by
    unfold Host.spawnFood
    have hcap : decide (w1.food.entries.size < wide.raw.foodCap.toNat) = false :=
      decide_eq_false (Nat.not_lt_zero _)
    simp only [hcap, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hpass : Host.passiveChange w1 = .ok ⟨Host.Population.empty _, w1.food, w1.rng⟩ := by
    unfold Host.passiveChange
    dsimp only
    rw [hwander]
    dsimp only [bind, Except.bind]
    rw [hspawn]
    rfl
  change (Host.World.step w0 .wait).isOk = true
  unfold Host.World.step
  dsimp only
  rw [hpay]
  dsimp only [bind, Except.bind]
  change (Host.passiveChange w1 >>= _).isOk = true
  rw [hpass]
  rfl

theorem ansi_tick : Regula.ExecutableContract @Host.AnsiState.tick (fun tick =>
    ∀ {config α β} (state next : Host.AnsiState config α)
      (callbacks : Host.AgentCallbacks .learnThenAct α β) (index : Nat)
      (frame : Host.AnsiFrame config),
      tick state callbacks index = .ok (next, frame) → next.observation = state.observation) :=
  ⟨fun state next callbacks index frame ticked =>
    Host.AnsiState.tick_observation state next callbacks index frame ticked⟩

theorem ansi_tick_accepts : Regula.ExecutableContract @Host.AnsiState.tick (fun tick =>
    ∀ (observation : Host.Observation) (index : Nat),
      (tick (⟨(fresh 1).run.world, (), {}, observation, 0⟩ : Host.AnsiState wide Unit) waiting
        index).isOk = true) :=
  ⟨fun observation index => by
    obtain ⟨⟨world, result⟩, stepped⟩ := ok_of_isOk fresh_waits
    unfold Host.AnsiState.tick
    simp only [Host.AgentCallbacks.act, waiting, stepped, Except.mapError, bind, Except.bind]
    rfl⟩

theorem prepared_commit : Regula.ExecutableContract @Host.PreparedStep.commit (fun commit =>
    ∀ {order config α β goal cap} (prepared : Host.PreparedStep config α β goal cap)
      (callbacks : Host.AgentCallbacks order α β),
      (∀ error, commit prepared callbacks = .error error ↔
        prepared.before.run.world.step prepared.action = .error error) ∧
        ∀ next, commit prepared callbacks = .ok next →
          ∃ result,
            prepared.before.run.world.step prepared.action = .ok (next.run.world, result) ∧
            next.run.carried = result.raw ∧ next.steps.val = prepared.before.steps.val + 1) :=
  ⟨fun prepared callbacks => by
    unfold Host.PreparedStep.commit Host.PreparedStep.environment
    split
    · rename_i error stepped
      refine ⟨fun other => ?_, fun _ accepted => (nomatch accepted)⟩
      rw [stepped]
      constructor
      · intro same
        cases same
        rfl
      · intro same
        cases same
        rfl
    · rename_i world result stepped
      refine ⟨fun other => ?_, fun next accepted => ?_⟩
      · constructor
        · intro same
          exact (nomatch same)
        · intro same
          rw [stepped] at same
          exact (nomatch same)
      · cases accepted
        exact ⟨result, stepped, rfl, rfl⟩⟩

private theorem baselineTick_exact {config : Host.WorldConfig} {cap : UInt64}
    (state : Host.BaselineAttempt config cap) :
    (state.result.done = true ∨ cap.toNat ≤ state.steps.val → state.tick = .ok state) ∧
      (state.result.done = false → state.steps.val < cap.toNat →
        (∀ error, state.tick = .error error ↔
          state.world.step (Host.baselineAction state.rng).1 = .error error) ∧
          ∀ next, state.tick = .ok next →
            state.world.step (Host.baselineAction state.rng).1 = .ok (next.world, next.result) ∧
              next.rng = (Host.baselineAction state.rng).2 ∧
              next.steps.val = state.steps.val + 1) := by
  constructor
  · intro stopped
    unfold Host.BaselineAttempt.tick
    by_cases done : state.result.done = true
    · simp [done]
    · have capped : cap.toNat ≤ state.steps.val := by
        rcases stopped with same | capped
        · exact absurd same done
        · exact capped
      have notBelow : ¬state.steps.val < cap.toNat := Nat.not_lt.mpr capped
      simp [done, notBelow]
  · intro running below
    unfold Host.BaselineAttempt.tick
    simp only [running, Bool.false_eq_true, ite_false, below, dite_true]
    split
    · rename_i error stepped
      refine ⟨fun other => ?_, fun _ accepted => (nomatch accepted)⟩
      rw [stepped]
      constructor
      · intro same
        cases same
        rfl
      · intro same
        cases same
        rfl
    · rename_i world result stepped
      refine ⟨fun other => ?_, fun next accepted => ?_⟩
      · constructor
        · intro same
          exact (nomatch same)
        · intro same
          rw [stepped] at same
          exact (nomatch same)
      · cases accepted
        exact ⟨stepped, rfl, rfl⟩

theorem baseline_tick : Regula.ExecutableContract @Host.BaselineAttempt.tick (fun tick =>
    ∀ {config cap} (state : Host.BaselineAttempt config cap),
      (state.result.done = true ∨ cap.toNat ≤ state.steps.val → tick state = .ok state) ∧
        (state.result.done = false → state.steps.val < cap.toNat →
          (∀ error, tick state = .error error ↔
            state.world.step (Host.baselineAction state.rng).1 = .error error) ∧
            ∀ next, tick state = .ok next →
              state.world.step (Host.baselineAction state.rng).1 = .ok (next.world, next.result) ∧
                next.rng = (Host.baselineAction state.rng).2 ∧
                next.steps.val = state.steps.val + 1)) :=
  ⟨fun state => baselineTick_exact state⟩

theorem Host_Endurance_rankIndex_registered :
    Regula.RegisteredDecision @Host.Endurance.rankIndex := ⟨⟩

theorem Host_Released_environment_registered :
    Regula.RegisteredDecision @Host.Released.environment := ⟨⟩

end Acorn.Decisions
