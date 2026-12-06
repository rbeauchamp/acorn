module

public import AcornVerif.Intent.WorldInterface

@[expose] public section

namespace AcornVerif.Intent.WorldInterface.BlindReading24

open LeanIntent WorldInterface

structure RunStep where
  sys : System
  ins : Nat → sys.Input
  time : Nat
  state : sys.State
  mem : sys.Memory

structure StateAction where
  sys : System
  state : sys.State
  action : sys.Act

def hasContinuingInput : Clause System where
  name := "hasContinuingInput"
  holds (w : System) := ∃ e : w.Input, e ≠ w.stopRequest

def viewerCanStop : Clause System where
  name := "viewerCanStop"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Reaches ins t s m →
      w.goesOn s m w.stopRequest = false

def continuesWithoutStop : Clause System where
  name := "continuesWithoutStop"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory) (e : w.Input),
      w.Reaches ins t s m →
      e ≠ w.stopRequest →
      w.goesOn s m e = true

def observationFromWorld : Clause System where
  name := "observationFromWorld"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      (w.given s m (ins t)).1 = w.observe s

def rewardFromWorld : Clause System where
  name := "rewardFromWorld"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      (w.given s m (ins t)).2 = w.reward s

def agentAnswersAvailable : Clause System where
  name := "agentAnswersAvailable"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory),
      w.Takes ins t s m →
      w.available s (w.answer s m (ins t)).1

def actionNotOverridden : Clause System where
  name := "actionNotOverridden"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory) (a : w.Act),
      w.Takes ins t s m →
      w.applied s m (ins t) a = a

def worldMovesByStep : Clause System where
  name := "worldMovesByStep"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory) (a : w.Act),
      w.Takes ins t s m →
      w.moved s m (ins t) a = w.step s a

def memoryNotOverwritten : Clause System where
  name := "memoryNotOverwritten"
  holds (w : System) :=
    ∀ (ins : Nat → w.Input) (t : Nat) (s : w.State) (m : w.Memory) (m' : w.Memory),
      w.Takes ins t s m →
      w.kept s m (ins t) m' = m'

def reachesPred : Pred.{1} where
  name := "Reaches"
  Arg := BlindReading24.RunStep
  holds (r : BlindReading24.RunStep) := r.sys.Reaches r.ins r.time r.state r.mem

def takesPred : Pred.{1} where
  name := "Takes"
  Arg := BlindReading24.RunStep
  holds (r : BlindReading24.RunStep) := r.sys.Takes r.ins r.time r.state r.mem

def availablePred : Pred.{1} where
  name := "available"
  Arg := BlindReading24.StateAction
  holds (x : BlindReading24.StateAction) := x.sys.available x.state x.action

def worldInterface24Blind : IntentRecord System where
  shape := Shape.value System
  dom := [
    BlindReading24.hasContinuingInput
  ]
  props := [
    BlindReading24.viewerCanStop,
    BlindReading24.continuesWithoutStop,
    BlindReading24.observationFromWorld,
    BlindReading24.rewardFromWorld,
    BlindReading24.agentAnswersAvailable,
    BlindReading24.actionNotOverridden,
    BlindReading24.worldMovesByStep,
    BlindReading24.memoryNotOverwritten
  ]
  vocab := [
    BlindReading24.reachesPred,
    BlindReading24.takesPred,
    BlindReading24.availablePred
  ]

end AcornVerif.Intent.WorldInterface.BlindReading24
