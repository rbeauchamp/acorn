module

public import AcornVerif.CurrentAccounting
public import AcornVerif.CuedDoorsPupil
public import AcornContractsVerif.KernelPersistence

@[expose] public section

namespace AcornVerif.Kernel
open Acorn.Features

variable {interface : Interface}

def pupilLaw (sees : Percept interface → Bool) (named : Bool × Bool) (_ : Bool × Bool)
    (percept : Percept interface) : Bool × Bool :=
  match named with
  | (false, _) => (true, sees percept)
  | (true, seen) => (false, seen)

def pupil_keepsOnly (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) :
    KeepsOnly (pupil four signal sees) (Bool × Bool) (Bool × Bool) (pupilLaw sees) where
  learned := fun (memory : Bool × Bool × Bool × Bool) => (memory.2.2.1, memory.2.2.2)
  named := fun (memory : Bool × Bool × Bool × Bool) => (memory.1, memory.2.1)
  isSealed := by
    rintro ⟨phase, seen, first, second⟩ ⟨phase', seen', first', second'⟩ same
    have parts := Prod.mk.inj same
    have doors := Prod.mk.inj parts.1
    have clocks := Prod.mk.inj parts.2
    rw [show phase = phase' from clocks.1, show seen = seen' from clocks.2,
      show first = first' from doors.1, show second = second' from doors.2]
  lawful := by
    rintro ⟨phase, seen, first, second⟩ percept
    cases phase <;> rfl

theorem pupil_not_keepsOnly (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool)
    (law : Bool → Bool × Bool → Percept interface → Bool) :
    IsEmpty (KeepsOnly (pupil four signal sees) (Bool × Bool) Bool law) := by
  have more : Fintype.card (Bool × Bool) * Fintype.card Bool <
      Fintype.card (Bool × Bool × Bool × Bool) := by decide
  exact @not_keepsOnly_of_card interface (pupil four signal sees) (Bool × Bool) Bool
    (inferInstanceAs (Fintype (Bool × Bool × Bool × Bool))) _ _ more law

theorem pupil_not_freezesAt_zero (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) (world : World interface) (start : world.State)
    {first second : Percept interface} (differ : sees first ≠ sees second) :
    ¬ FreezesAt (pupil four signal sees) world start 0 := by
  intro freezes
  have same := freezes.memory_eq_of_zero first second
  have seen : sees first = sees second := congrArg (fun memory => memory.2.1) same
  exact differ seen

def smuggler (four : 4 ≤ interface.actions.word.toNat) (signal sees : Percept interface → Bool) :
    Agent interface where
  Memory := Bool × (Bool × Bool × Bool × Bool)
  initial := (false, (false, false, false, false))
  act := fun memory percept =>
    (((pupil four signal sees).act memory.2 percept).1,
      (memory.1, ((pupil four signal sees).act memory.2 percept).2))

def smuggler_keepsOnly (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) :
    KeepsOnly (smuggler four signal sees) Bool (Bool × Bool × Bool × Bool)
      (fun named _ percept => ((pupil four signal sees).act named percept).2) where
  learned := Prod.fst
  named := Prod.snd
  isSealed := fun _ _ same =>
    Prod.ext (congrArg Prod.fst same) (congrArg Prod.snd same)
  lawful := fun _ _ => rfl

theorem smuggler_stops (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) (world : World interface) (start : world.State)
    (time : ℕ) :
    StopsLearningAt (smuggler_keepsOnly four signal sees) world start time := by
  have fixed : ∀ count, (memoryAt world (smuggler four signal sees) start count).1 = false := by
    intro count
    induction count with
    | zero => rfl
    | succ count ih => exact ih
  intro later _
  exact (fixed later).trans (fixed time).symm

theorem smuggler_not_freezesAt_zero (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) (world : World interface) (start : world.State)
    {first second : Percept interface} (differ : sees first ≠ sees second) :
    ¬ FreezesAt (smuggler four signal sees) world start 0 := by
  intro freezes
  have same := freezes.memory_eq_of_zero first second
  have seen : sees first = sees second := congrArg (fun memory => memory.2.2.1) same
  exact differ seen

end AcornVerif.Kernel

namespace AcornVerif.Persistence
open Acorn Acorn.Features Acorn.Handcrafted

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

theorem control_sealed : Function.Injective
    (fun agent : Agent interface profile config criterion dimension planning => agent.control) := by
  rintro ⟨control, aligned, episodes⟩ ⟨other, aligned', episodes'⟩ same
  have equal : control = other := same
  subst equal
  rfl

structure Recorder (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
    (criterion : Criterion) (dimension : Dimension) (planning : PlanningSelection) where
  learner : Agent interface profile config criterion dimension planning
  route : List ℕ

theorem recorder_unsealed
    (agent : Agent interface profile config criterion dimension planning) :
    ¬ Function.Injective
      (fun recorder : Recorder interface profile config criterion dimension planning =>
        recorder.learner.control) := by
  intro injective
  have same := injective (a₁ := ⟨agent, []⟩) (a₂ := ⟨agent, [0]⟩) rfl
  have routes := congrArg Recorder.route same
  cases routes

end AcornVerif.Persistence
