module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import Acorn.Handcrafted.Microduck
public import Acorn.Host.Microduck.Bridge
public import Acorn.Host.Microduck.Session
public import Acorn.Host.Microduck.Wire

@[expose] public section

namespace Acorn.Decisions
open Features Handcrafted
private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

private theorem written.{u, v} {σ : Sort u} {β : Type v} {write : β → σ} {parse : σ → Option β}
    (roundtrip : ∀ x, parse (write x) = some x)
    (canonical : ∀ s x, parse s = some x → s = write x) (s : σ) :
    (parse s).isSome = true ↔ ∃ x, s = write x :=
  ⟨fun accepted =>
      (Option.isSome_iff_exists.mp accepted).elim fun x admitted => ⟨x, canonical s x admitted⟩,
    fun ⟨x, same⟩ => by rw [same, roundtrip]; rfl⟩

theorem microduck_outcome :
    Regula.ExecutableContract Host.Microduck.Action.outcome (fun outcome =>
      Regula.Decides
        (fun result : Host.Microduck.Outcome => result ≠ .refused ∧ result ≠ .unanswered)
        (fun input : ((Host.Microduck.Action × Bool) × Host.Microduck.Reply) × Bool =>
          input.1.2 = .accepted)
        (Function.uncurry (Function.uncurry (Function.uncurry outcome)))) :=
  ⟨decides
    (fun input =>
      Host.Microduck.Action.outcome_accepted input.1.1.1 input.1.1.2 input.1.2 input.2)
    ⟨(((.still, false), .accepted), true), by decide⟩
    ⟨(((.still, false), .pending), true), by decide⟩⟩

theorem Host_Microduck_Action_outcome_registered :
    Regula.RegisteredDecision @Host.Microduck.Action.outcome := ⟨⟩

theorem microduck_outcome_judged :
    Regula.ExecutableContract Host.Microduck.Action.outcome (fun outcome =>
      ∀ (action : Host.Microduck.Action) (sitting : Bool) (reply : Host.Microduck.Reply)
        (shown : Bool) (result : Host.Microduck.Outcome),
        outcome action sitting reply shown = result ↔
          action.Judged sitting reply shown result) :=
  ⟨Host.Microduck.Action.outcome_judged⟩

theorem microduck_upright :
    Regula.ExecutableContract Handcrafted.Microduck.upright (fun upright =>
      Regula.Decides (· = true)
        (fun state : Host.Microduck.State => (state.gravity.get 2).val < -967)
        upright) :=
  ⟨decides Handcrafted.Microduck.upright_iff
    ⟨⟨⟨0⟩, Vector.replicate 15 ⟨0, by decide⟩, none,
        #v[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨-1000, by decide⟩],
        Vector.replicate 3 ⟨0, by decide⟩, ⟨0, by decide⟩, .stand, false, false, none,
        ⟨false, false, false, false⟩⟩, by decide⟩
    ⟨⟨⟨0⟩, Vector.replicate 15 ⟨0, by decide⟩, none, Vector.replicate 3 ⟨0, by decide⟩,
        Vector.replicate 3 ⟨0, by decide⟩, ⟨0, by decide⟩, .stand, false, false, none,
        ⟨false, false, false, false⟩⟩, by decide⟩⟩

theorem Handcrafted_Microduck_upright_registered :
    Regula.RegisteredDecision @Handcrafted.Microduck.upright := ⟨⟩

def standing : Host.Microduck.State :=
  ⟨⟨0⟩, Vector.replicate 15 ⟨0, by decide⟩, none,
    #v[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨-1000, by decide⟩],
    Vector.replicate 3 ⟨0, by decide⟩, ⟨0, by decide⟩, .stand, false, false, none,
    ⟨false, false, false, false⟩⟩

def obstructed : Host.Microduck.Reading :=
  ⟨standing, some ⟨⟨0⟩, Vector.replicate 64 ⟨⟨100, by decide⟩, 5⟩⟩⟩

def unobstructed : Host.Microduck.Reading :=
  ⟨standing, some ⟨⟨0⟩, Vector.replicate 64 ⟨⟨0, by decide⟩, 255⟩⟩⟩

def unsighted : Host.Microduck.Reading := ⟨standing, none⟩

private theorem age_stamps (reading : Host.Microduck.Reading) (holds : Nat → Prop) :
    (∃ age, reading.age = some age ∧ holds age) ↔
      ∃ depth, reading.depth = some depth ∧
        holds (reading.state.taken.nanoseconds - depth.taken.nanoseconds) := by
  unfold Host.Microduck.Reading.age
  cases reading.depth with
  | none =>
    exact ⟨fun ⟨_, absent, _⟩ => (nomatch absent), fun ⟨_, absent, _⟩ => (nomatch absent)⟩
  | some depth => simp

theorem microduck_fresh :
    Regula.ExecutableContract Handcrafted.Microduck.fresh (fun fresh =>
      Regula.Decides (· = true)
        (fun reading : Host.Microduck.Reading =>
          ∃ depth, reading.depth = some depth ∧
            min ((reading.state.taken.nanoseconds - depth.taken.nanoseconds) /
                  Handcrafted.Microduck.Declared.stale)
                Handcrafted.Microduck.Declared.oldest <
              Handcrafted.Microduck.Declared.oldest)
        fresh) :=
  ⟨decides (fun reading => (Handcrafted.Microduck.fresh_level reading).trans
      (age_stamps reading fun age =>
        min (age / Handcrafted.Microduck.Declared.stale) Handcrafted.Microduck.Declared.oldest <
          Handcrafted.Microduck.Declared.oldest))
    ⟨unobstructed, _, rfl, by decide⟩
    ⟨unsighted, fun ⟨_, absent, _⟩ => nomatch absent⟩⟩

theorem Handcrafted_Microduck_fresh_registered :
    Regula.RegisteredDecision @Handcrafted.Microduck.fresh := ⟨⟩

def MicroduckNear (reading : Host.Microduck.Reading) : Prop :=
  (reading.state.gravity.get 2).val < -967 ∧
    (∃ depth, reading.depth = some depth ∧
      reading.state.taken.nanoseconds - depth.taken.nanoseconds <
        Handcrafted.Microduck.Declared.fresh) ∧
      ∃ position : Fin Handcrafted.Microduck.shape.inputs, position.val < 16 ∧
        ((Handcrafted.Microduck.symbols reading.depth).get position).toNat ≤ 3

def MicroduckClear (reading : Host.Microduck.Reading) : Prop :=
  (reading.state.gravity.get 2).val < -967 ∧
    (∃ depth, reading.depth = some depth ∧
      reading.state.taken.nanoseconds - depth.taken.nanoseconds <
        Handcrafted.Microduck.Declared.fresh) ∧
      ∀ position : Fin Handcrafted.Microduck.shape.inputs, position.val < 16 →
        (5 ≤ ((Handcrafted.Microduck.symbols reading.depth).get position).toNat ∧
            ((Handcrafted.Microduck.symbols reading.depth).get position).toNat < 0x1000) ∨
          ((Handcrafted.Microduck.symbols reading.depth).get position).toNat = 0x10FF

private theorem near_spec (reading : Host.Microduck.Reading) :
    Handcrafted.Microduck.near reading = true ↔ MicroduckNear reading :=
  (Handcrafted.Microduck.near_symbols reading).trans
    (and_congr Iff.rfl (and_congr (age_stamps reading (· < Handcrafted.Microduck.Declared.fresh))
      Iff.rfl))

private theorem clear_spec (reading : Host.Microduck.Reading) :
    Handcrafted.Microduck.clear reading = true ↔ MicroduckClear reading :=
  (Handcrafted.Microduck.clear_symbols reading).trans
    (and_congr Iff.rfl (and_congr (age_stamps reading (· < Handcrafted.Microduck.Declared.fresh))
      Iff.rfl))

private theorem obstructed_near : MicroduckNear obstructed :=
  (near_spec _).mp (by decide)

private theorem unobstructed_clear : MicroduckClear unobstructed :=
  (clear_spec _).mp (by decide)

theorem microduck_near :
    Regula.ExecutableContract Handcrafted.Microduck.near (fun near =>
      Regula.Decides (· = true) MicroduckNear near) :=
  ⟨decides near_spec
    ⟨obstructed, obstructed_near⟩
    ⟨unsighted, fun ⟨_, ⟨_, absent, _⟩, _⟩ => nomatch absent⟩⟩

theorem Handcrafted_Microduck_near_registered :
    Regula.RegisteredDecision @Handcrafted.Microduck.near := ⟨⟩

theorem microduck_clear :
    Regula.ExecutableContract Handcrafted.Microduck.clear (fun clear =>
      Regula.Decides (· = true) MicroduckClear clear) :=
  ⟨decides clear_spec
    ⟨unobstructed, unobstructed_clear⟩
    ⟨unsighted, fun ⟨_, ⟨_, absent, _⟩, _⟩ => nomatch absent⟩⟩

theorem Handcrafted_Microduck_clear_registered :
    Regula.RegisteredDecision @Handcrafted.Microduck.clear := ⟨⟩

private theorem unobstructed_far : ¬MicroduckNear unobstructed := fun close => by
  have wide := (clear_spec _).mpr unobstructed_clear
  rw [Handcrafted.Microduck.near_clear _ ((near_spec _).mpr close)]
    at wide
  exact Bool.false_ne_true wide

theorem microduck_achieved :
    Regula.ExecutableContract Handcrafted.Microduck.achieved (fun achieved =>
      Regula.Decides (· = true)
        (fun input : Bool × Host.Microduck.Reading => input.1 = true ∧ MicroduckNear input.2)
        (Function.uncurry achieved)) :=
  ⟨decides
    (fun input => (Handcrafted.Microduck.achieved_iff input.1 input.2).trans
      (and_congr Iff.rfl (near_spec input.2)))
    ⟨(true, obstructed), rfl, obstructed_near⟩
    ⟨(false, obstructed), fun ⟨armed, _⟩ => nomatch armed⟩⟩

theorem Handcrafted_Microduck_achieved_registered :
    Regula.RegisteredDecision @Handcrafted.Microduck.achieved := ⟨⟩

theorem microduck_arm :
    Regula.ExecutableContract Handcrafted.Microduck.arm (fun arm =>
      Regula.Decides (· = true)
        (fun input : Bool × Host.Microduck.Reading =>
          ¬MicroduckNear input.2 ∧ (input.1 = true ∨ MicroduckClear input.2))
        (Function.uncurry arm)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨armed, reading⟩
      change Handcrafted.Microduck.arm armed reading = true ↔
        ¬MicroduckNear reading ∧ (armed = true ∨ MicroduckClear reading)
      rw [show MicroduckNear reading ↔ Handcrafted.Microduck.near reading = true from
          (near_spec reading).symm,
        show MicroduckClear reading ↔ Handcrafted.Microduck.clear reading = true from
          (clear_spec reading).symm]
      unfold Handcrafted.Microduck.arm
      cases Handcrafted.Microduck.near reading <;>
        cases Handcrafted.Microduck.clear reading <;> cases armed <;> simp)
    ⟨(false, unobstructed), unobstructed_far, .inr unobstructed_clear⟩
    ⟨(true, obstructed), fun ⟨far, _⟩ => far obstructed_near⟩⟩

theorem Handcrafted_Microduck_arm_registered :
    Regula.RegisteredDecision @Handcrafted.Microduck.arm := ⟨⟩

theorem microduck_fitting :
    Regula.ExecutableContract Host.Microduck.fitting (fun fitting =>
      Regula.Decides (·.isSome = true)
        (fun input : Host.Microduck.State × Option Host.Microduck.Depth => ∃ frame,
          input.2 = some frame ∧ frame.taken.nanoseconds ≤ input.1.taken.nanoseconds)
        (Function.uncurry fitting)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨state, candidate⟩
      change (Host.Microduck.fitting state candidate).isSome = true ↔ _
      unfold Host.Microduck.fitting
      cases candidate with
      | none => simp
      | some frame =>
        by_cases early : frame.taken.nanoseconds ≤ state.taken.nanoseconds <;>
          simp [Option.filter, early])
    ⟨(standing, obstructed.depth), _, rfl, Nat.le_refl 0⟩
    ⟨(standing, none), fun ⟨_, absent, _⟩ => nomatch absent⟩⟩

theorem Host_Microduck_fitting_registered : Regula.RegisteredDecision @Host.Microduck.fitting := ⟨⟩

theorem microduck_state_frame :
    Regula.ExecutableContract Host.Microduck.Line.stateFrame (fun stateFrame =>
      Regula.Decides (·.isSome = true)
        (fun line : Host.Microduck.Line => ∃ frame, line = .state frame) stateFrame) :=
  ⟨decides (fun line => by cases line <;> simp [Host.Microduck.Line.stateFrame])
    ⟨.state standing, _, rfl⟩ ⟨.notice, fun ⟨_, same⟩ => nomatch same⟩⟩

theorem Host_Microduck_Line_stateFrame_registered :
    Regula.RegisteredDecision @Host.Microduck.Line.stateFrame := ⟨⟩

theorem microduck_depth_frame :
    Regula.ExecutableContract Host.Microduck.Line.depthFrame (fun depthFrame =>
      Regula.Decides (·.isSome = true)
        (fun line : Host.Microduck.Line => ∃ frame, line = .depth frame) depthFrame) :=
  ⟨decides (fun line => by cases line <;> simp [Host.Microduck.Line.depthFrame])
    ⟨.depth ⟨⟨0⟩, Vector.replicate 64 ⟨⟨100, by decide⟩, 5⟩⟩, _, rfl⟩
    ⟨.notice, fun ⟨_, same⟩ => nomatch same⟩⟩

theorem Host_Microduck_Line_depthFrame_registered :
    Regula.RegisteredDecision @Host.Microduck.Line.depthFrame := ⟨⟩

theorem microduck_decimal :
    Regula.ExecutableContract Host.Microduck.Decimal.read
      (Regula.Decides (fun found => found.isSome = true) Json.Value.Numeric) :=
  ⟨decides
    (fun value => by
      constructor
      · intro found
        obtain ⟨decimal, same⟩ := Option.isSome_iff_exists.mp found
        obtain ⟨parts, formed, spelling, _⟩ :=
          (Host.Microduck.Decimal.read_iff value decimal).mp same
        exact ⟨parts, formed, spelling⟩
      · rintro ⟨parts, formed, spelling⟩
        rw [(Host.Microduck.Decimal.read_iff value _).mpr ⟨parts, formed, spelling, rfl⟩]
        rfl)
    ⟨.number (String.ofList ['0']), ⟨false, ['0'], none, none⟩,
      ⟨Or.inl rfl, fun _ wrong => (nomatch wrong), fun _ wrong => (nomatch wrong)⟩, rfl⟩
    ⟨.null, fun ⟨_, _, wrong⟩ => nomatch wrong⟩⟩

theorem Host_Microduck_Decimal_read_registered :
    Regula.RegisteredDecision @Host.Microduck.Decimal.read := ⟨⟩

theorem microduck_state :
    Regula.ExecutableContract Host.Microduck.State.read
      (Regula.Decides (fun found => found.isSome = true)
        (fun json : Json.Value => ∃ state, Host.Microduck.State.Written json state)) :=
  ⟨decides
    (fun json => by
      constructor
      · intro found
        obtain ⟨state, same⟩ := Option.isSome_iff_exists.mp found
        exact ⟨state, (Host.Microduck.State.read_iff json state).mp same⟩
      · rintro ⟨state, written⟩
        rw [(Host.Microduck.State.read_iff json state).mpr written]
        rfl)
    ⟨.object [("t_ns", .number "0"), ("joints", .array (List.replicate 15 (.number "0"))),
        ("safety", .object [("gravity", .array (List.replicate 3 (.number "0"))),
          ("fallen", .bool false), ("limp", .bool false)]),
        ("imu", .object [("gyro", .array (List.replicate 3 (.number "0")))]),
        ("odom", .object [("position", .array (List.replicate 3 (.number "0")))]),
        ("policy", .string "stand"), ("move", .object [])], by
      have written : ∀ json : Json.Value, (Host.Microduck.State.read json).isSome = true →
          ∃ state, Host.Microduck.State.Written json state := fun json found =>
        (Option.isSome_iff_exists.mp found).imp fun state same =>
          (Host.Microduck.State.read_iff json state).mp same
      exact written _ Host.Microduck.State.read_sample⟩
    ⟨.null, fun ⟨_, written⟩ => by
      obtain ⟨_, ⟨_, _, wrong, _⟩, _⟩ := written.taken
      exact nomatch wrong⟩⟩

theorem Host_Microduck_State_read_registered :
    Regula.RegisteredDecision @Host.Microduck.State.read := ⟨⟩

theorem microduck_depth :
    Regula.ExecutableContract Host.Microduck.Depth.read
      (Regula.Decides (fun found => found.isSome = true)
        (fun json : Json.Value => ∃ depth, Host.Microduck.Depth.Written json depth)) :=
  ⟨decides
    (fun json => by
      constructor
      · intro found
        obtain ⟨depth, same⟩ := Option.isSome_iff_exists.mp found
        exact ⟨depth, (Host.Microduck.Depth.read_iff json depth).mp same⟩
      · rintro ⟨depth, written⟩
        rw [(Host.Microduck.Depth.read_iff json depth).mpr written]
        rfl)
    ⟨.object [("rows", .number "8"), ("cols", .number "8"), ("t_ns", .number "0"),
        ("distance_mm", .array (List.replicate 64 (.number "0"))),
        ("status", .array (List.replicate 64 (.number "255")))], by
      have written : ∀ json : Json.Value, (Host.Microduck.Depth.read json).isSome = true →
          ∃ depth, Host.Microduck.Depth.Written json depth := fun json found =>
        (Option.isSome_iff_exists.mp found).imp fun depth same =>
          (Host.Microduck.Depth.read_iff json depth).mp same
      exact written _ Host.Microduck.Depth.read_sample⟩
    ⟨.null, fun ⟨_, written⟩ => by
      obtain ⟨_, ⟨_, _, wrong, _⟩, _⟩ := written.taken
      exact nomatch wrong⟩⟩

theorem Host_Microduck_Depth_read_registered :
    Regula.RegisteredDecision @Host.Microduck.Depth.read := ⟨⟩

theorem microduck_line :
    Regula.ExecutableContract Host.Microduck.Line.read
      (Regula.Decides (fun line => line ≠ Host.Microduck.Line.invalid)
        (fun json : Json.Value =>
          (∃ method, Host.Microduck.Notified json method) ∨
            (∃ id accepted, Host.Microduck.Resulted json id accepted) ∨
            ∃ id, Host.Microduck.Faulted json id)) :=
  ⟨decides
    (fun json => by
      constructor
      · intro valid
        cases line : Host.Microduck.Line.read json with
        | state frame =>
          exact .inl ⟨_, ((Host.Microduck.Line.read_state json frame).mp line).1⟩
        | depth frame =>
          exact .inl ⟨_, ((Host.Microduck.Line.read_depth json frame).mp line).1⟩
        | unread stream =>
          exact .inl ⟨_, ((Host.Microduck.Line.read_unread json stream).mp line).1⟩
        | notice =>
          obtain ⟨method, noted, _⟩ := (Host.Microduck.Line.read_notice json).mp line
          exact .inl ⟨method, noted⟩
        | result id accepted =>
          exact .inr (.inl ⟨id, accepted,
            (Host.Microduck.Line.read_result json id accepted).mp line⟩)
        | fault id => exact .inr (.inr ⟨id, (Host.Microduck.Line.read_fault json id).mp line⟩)
        | invalid => exact absurd line valid
      · intro valid invalid
        obtain ⟨unnoted, unresulted, unfaulted⟩ :=
          (Host.Microduck.Line.read_invalid json).mp invalid
        rcases valid with ⟨method, noted⟩ | ⟨id, accepted, resulted⟩ | ⟨id, faulted⟩
        · exact unnoted method noted
        · exact unresulted id accepted resulted
        · exact unfaulted id faulted)
    ⟨.object [("jsonrpc", .string "2.0"), ("id", .number "0"),
        ("result", .object [("accepted", .bool true)])],
      .inr (.inl ⟨0, some true,
        (Host.Microduck.Line.read_result _ 0 (some true)).mp Host.Microduck.Line.read_result_sample⟩)⟩
    ⟨.null, by
      rintro (⟨_, ⟨_, ⟨_, _, wrong, _⟩, _⟩, _⟩ | ⟨_, _, ⟨_, ⟨_, _, wrong, _⟩, _⟩, _⟩ |
        ⟨_, ⟨_, ⟨_, _, wrong, _⟩, _⟩, _⟩) <;> exact nomatch wrong⟩⟩

theorem Host_Microduck_Line_read_registered :
    Regula.RegisteredDecision @Host.Microduck.Line.read := ⟨⟩

theorem microduck_line_read :
    Regula.ExecutableContract Host.Microduck.Line.read (fun read =>
      ∀ json : Json.Value,
        (∀ frame, read json = .state frame ↔
            Host.Microduck.Notified json "robot.state" ∧
              Host.Microduck.Within "params" Host.Microduck.State.Written json frame) ∧
          (∀ frame, read json = .depth frame ↔
            Host.Microduck.Notified json "tof.frame" ∧
              Host.Microduck.Within "params" Host.Microduck.Depth.Written json frame) ∧
          (∀ stream, read json = .unread stream ↔
            Host.Microduck.Notified json stream.method ∧ stream.Unwritten json) ∧
          (read json = .notice ↔
            ∃ method, Host.Microduck.Notified json method ∧ method ≠ "robot.state" ∧
              method ≠ "tof.frame") ∧
          (∀ id accepted, read json = .result id accepted ↔
            Host.Microduck.Resulted json id accepted) ∧
          (∀ id, read json = .fault id ↔ Host.Microduck.Faulted json id) ∧
          (read json = .invalid ↔
            (∀ method, ¬Host.Microduck.Notified json method) ∧
              (∀ id accepted, ¬Host.Microduck.Resulted json id accepted) ∧
                ∀ id, ¬Host.Microduck.Faulted json id)) :=
  ⟨fun json => ⟨Host.Microduck.Line.read_state json, Host.Microduck.Line.read_depth json,
    Host.Microduck.Line.read_unread json, Host.Microduck.Line.read_notice json,
    Host.Microduck.Line.read_result json, Host.Microduck.Line.read_fault json,
    Host.Microduck.Line.read_invalid json⟩⟩

theorem microduck_shows :
    Regula.ExecutableContract Host.Microduck.Action.shows (fun shows =>
      Regula.Decides (· = true)
        (fun input : Host.Microduck.Action × Host.Microduck.Policy => input.1.Shown input.2)
        (Function.uncurry shows)) :=
  ⟨decides (fun input => Host.Microduck.Action.shows_iff input.1 input.2)
    ⟨(.still, .stand), .still⟩
    ⟨(.still, .walk), fun shown => nomatch shown⟩⟩

theorem Host_Microduck_Action_shows_registered :
    Regula.RegisteredDecision @Host.Microduck.Action.shows := ⟨⟩

theorem microduck_sense :
    Regula.ExecutableContract Host.Microduck.Idle.sense (fun sense =>
      ∀ (now : Instant) (idle : Host.Microduck.Idle),
        (sense now idle).isSome = true ↔
          (∃ frame, idle.calm.state = some frame) ∧
            idle.calm.cycle ≤ idle.calm.pace.index idle.calm.origin now) :=
  ⟨Host.Microduck.Idle.sense_admitted⟩

theorem microduck_release :
    Regula.ExecutableContract Host.Microduck.Awaiting.release (fun release =>
      ∀ (index : Nat) (now : Instant) (action : Host.Microduck.Action)
        (awaiting : Host.Microduck.Awaiting),
        (release index now action awaiting).isSome = true ↔
          index = awaiting.poised.index ∧
            (awaiting.poised.pace.boundary awaiting.poised.origin index).nanoseconds ≤
              now.nanoseconds) :=
  ⟨Host.Microduck.Awaiting.release_admitted⟩

structure BridgeTick where
  pace : Pace
  keep : Host.Microduck.Keep
  origin : Instant
  bridge : Host.Microduck.Bridge
  now : Instant

theorem bridge_tick : Regula.ExecutableContract Host.Microduck.Bridge.tick (fun tick =>
    Regula.DecidesSoundly
      (fun result : Host.Microduck.Bridge × Option Host.Microduck.Command =>
        result.2.isSome = true)
      (fun input : BridgeTick => input.bridge.action = .forward ∨
        input.bridge.action = .turnLeft ∨ input.bridge.action = .turnRight)
      (fun input : BridgeTick => tick input.pace input.keep input.origin input.bridge input.now)) :=
  ⟨{ sound := fun input sent => by
       obtain ⟨command, same⟩ := Option.isSome_iff_exists.mp sent
       have moving := (Host.Microduck.Bridge.tick_command _ _ _ _ _ command same).2.1
       revert moving
       cases input.bridge.action <;>
         simp [Host.Microduck.Action.velocity, Host.Microduck.Action.intent]
     accepted := ⟨⟨Host.Microduck.Declared.pace, Host.Microduck.Declared.keep, ⟨0⟩,
       ⟨.forward, false, 0, ⟨0⟩, ⟨0⟩⟩, ⟨100000000⟩⟩, by decide⟩ }⟩

theorem Host_Microduck_Bridge_tick_registered :
    Regula.RegisteredDecision @Host.Microduck.Bridge.tick := ⟨⟩

theorem bridge_tick_value : Regula.ExecutableContract Host.Microduck.Bridge.tick (fun tick =>
    (∀ (pace : Pace) (keep : Host.Microduck.Keep) (origin : Instant)
        (bridge : Host.Microduck.Bridge) (now : Instant),
      (∀ command, (tick pace keep origin bridge now).2 = some command →
        command = .move bridge.action.velocity ∧ bridge.action.velocity ≠ .zero ∧
          now.nanoseconds < (bridge.ends pace keep origin).nanoseconds ∧
          bridge.sent.nanoseconds + keep.resend ≤ now.nanoseconds) ∧
        ((bridge.ends pace keep origin).nanoseconds ≤ now.nanoseconds →
          tick pace keep origin bridge now = (bridge, none)) ∧
        (bridge.action.velocity ≠ .zero →
          now.nanoseconds < (bridge.ends pace keep origin).nanoseconds →
          bridge.sent.nanoseconds + keep.resend ≤ now.nanoseconds →
          tick pace keep origin bridge now =
            ({ bridge with sent := now }, some (.move bridge.action.velocity))) ∧
        (bridge.action.velocity ≠ .zero →
          now.nanoseconds < (bridge.ends pace keep origin).nanoseconds →
          (tick pace keep origin bridge now).1.Fresh keep now) ∧
        (tick pace keep origin bridge now).1.action = bridge.action ∧
        (tick pace keep origin bridge now).1.sitting = bridge.sitting ∧
        (tick pace keep origin bridge now).1.next pace keep origin =
          bridge.next pace keep origin ∧
        (tick pace keep origin bridge now).1.ends pace keep origin =
          bridge.ends pace keep origin) ∧
      (tick Host.Microduck.Declared.pace Host.Microduck.Declared.keep ⟨0⟩
        ⟨.forward, false, 0, ⟨0⟩, ⟨0⟩⟩ ⟨100000000⟩).2.isSome = true) :=
  ⟨⟨fun pace keep origin bridge now =>
      ⟨fun command sent =>
          have stated := Host.Microduck.Bridge.tick_command pace keep origin bridge now command sent
          ⟨stated.1, stated.2.1, stated.2.2, by
            unfold Host.Microduck.Bridge.tick at sent
            split at sent
            · rename_i due
              exact due.2.2
            · cases sent⟩,
        Host.Microduck.Bridge.tick_ended pace keep origin bridge now,
        fun moving inside due => ite_eq_left ⟨moving, inside, due⟩,
        Host.Microduck.Bridge.tick_fresh pace keep origin bridge now,
        Host.Microduck.Bridge.tick_keeps pace keep origin bridge now⟩,
    by decide⟩⟩

end Acorn.Decisions
