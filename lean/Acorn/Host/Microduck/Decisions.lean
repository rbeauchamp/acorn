module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import Acorn.Host.Microduck.Session

@[expose] public section

namespace Acorn.Decisions

private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

private def sessionStanding : Host.Microduck.State :=
  ⟨⟨0⟩, Vector.replicate 15 ⟨0, by decide⟩, none,
    #v[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨-1000, by decide⟩],
    Vector.replicate 3 ⟨0, by decide⟩, ⟨0, by decide⟩, .stand, false, false, none,
    ⟨false, false, false, false⟩⟩

private def sessionDepth : Host.Microduck.Depth :=
  ⟨⟨0⟩, Vector.replicate 64 ⟨⟨100, by decide⟩, 5⟩⟩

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
    ⟨(sessionStanding, some sessionDepth), _, rfl, Nat.le_refl 0⟩
    ⟨(sessionStanding, none), fun ⟨_, absent, _⟩ => nomatch absent⟩⟩

theorem Host_Microduck_fitting_registered : Regula.RegisteredDecision @Host.Microduck.fitting := ⟨⟩

theorem microduck_state_frame :
    Regula.ExecutableContract Host.Microduck.Line.stateFrame (fun stateFrame =>
      Regula.Decides (·.isSome = true)
        (fun line : Host.Microduck.Line => ∃ frame, line = .state frame) stateFrame) :=
  ⟨decides (fun line => by cases line <;> simp [Host.Microduck.Line.stateFrame])
    ⟨.state sessionStanding, _, rfl⟩ ⟨.notice, fun ⟨_, same⟩ => nomatch same⟩⟩

theorem Host_Microduck_Line_stateFrame_registered :
    Regula.RegisteredDecision @Host.Microduck.Line.stateFrame := ⟨⟩

theorem microduck_depth_frame :
    Regula.ExecutableContract Host.Microduck.Line.depthFrame (fun depthFrame =>
      Regula.Decides (·.isSome = true)
        (fun line : Host.Microduck.Line => ∃ frame, line = .depth frame) depthFrame) :=
  ⟨decides (fun line => by cases line <;> simp [Host.Microduck.Line.depthFrame])
    ⟨.depth sessionDepth, _, rfl⟩
    ⟨.notice, fun ⟨_, same⟩ => nomatch same⟩⟩

theorem Host_Microduck_Line_depthFrame_registered :
    Regula.RegisteredDecision @Host.Microduck.Line.depthFrame := ⟨⟩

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

end Acorn.Decisions
