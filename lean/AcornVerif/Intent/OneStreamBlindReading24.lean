module

public import AcornVerif.Intent.OneStream

@[expose] public section

namespace AcornVerif.Intent.OneStream.BlindReading24

open LeanIntent WorldInterface OneStream

def blindLearnCount : List Update → Nat
  | [] => 0
  | Update.learn _ :: us => blindLearnCount us + 1
  | _ :: us => blindLearnCount us

def blindStepLearns (us : List Update) : Prop :=
  ∃ d : Datum, Update.learn d ∈ us

def blindStepPlans (us : List Update) : Prop :=
  Update.plan ∈ us

def blindConsumesArrivingExperience : Clause Learner := {
  name := "consumes_arriving_experience",
  holds := fun w =>
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      w.given s m (ins t) = (w.observe s, w.reward s)
}

def blindLearnsOnlyFromArrivingStream : Clause Learner := {
  name := "learns_only_from_arriving_stream",
  holds := fun w =>
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      ∀ (d : Datum), Update.learn d ∈ w.stepUpdates s m (ins t) → d = Datum.stream 0
}

def blindLearnsAtMostOncePerStep : Clause Learner := {
  name := "learns_at_most_once_per_step",
  holds := fun w =>
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      blindLearnCount (w.stepUpdates s m (ins t)) ≤ 1
}

def blindBoundedStepWork : Clause Learner := {
  name := "bounded_step_work",
  holds := fun w =>
    ∃ B : Nat,
      ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
        w.Takes ins t s m →
        w.stepWork s m (ins t) ≤ B
}

def blindBoundedMemory : Clause Learner := {
  name := "bounded_memory",
  holds := fun w =>
    ∃ ms : List w.Memory,
      ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
        w.Reaches ins t s m →
        m ∈ ms
}

def blindUniformLearning : Clause Learner := {
  name := "uniform_learning",
  holds := fun w =>
    (∃ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m ∧ blindStepLearns (w.stepUpdates s m (ins t))) →
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      blindStepLearns (w.stepUpdates s m (ins t))
}

def blindUniformPlanning : Clause Learner := {
  name := "uniform_planning",
  holds := fun w =>
    (∃ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m ∧ blindStepPlans (w.stepUpdates s m (ins t))) →
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      blindStepPlans (w.stepUpdates s m (ins t))
}

def blindNoExternalMemoryReset : Clause Learner := {
  name := "no_external_memory_reset",
  holds := fun w =>
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      w.kept s m (ins t) (w.answer s m (ins t)).2 = (w.answer s m (ins t)).2
}

def blindNoInternalReset : Clause Learner := {
  name := "no_internal_reset",
  holds := fun w =>
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      Update.reset ∉ w.stepUpdates s m (ins t)
}

def blindResumePreservesMemory : Clause Learner := {
  name := "resume_preserves_memory",
  holds := fun w =>
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Stops ins t s m →
      w.resume m = m
}

def oneStream24Blind : IntentRecord Learner := {
  shape := Shape.value Learner,
  dom := [],
  props := [
    blindConsumesArrivingExperience,
    blindLearnsOnlyFromArrivingStream,
    blindLearnsAtMostOncePerStep,
    blindBoundedStepWork,
    blindBoundedMemory,
    blindUniformLearning,
    blindUniformPlanning,
    blindNoExternalMemoryReset,
    blindNoInternalReset,
    blindResumePreservesMemory
  ],
  vocab := []
}

end AcornVerif.Intent.OneStream.BlindReading24
