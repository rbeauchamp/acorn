module

public import Acorn.Host.Forever

public section

namespace Entry.Forever

def loopIO {β : Type} (f : Unit → β → IO (ForInStep β)) (b : β) : IO β := do
  match ← f () b with
  | .done b => pure b
  | .yield b => loopIO f b
partial_fixpoint

def unbounded : Acorn.Host.Forever :=
  ⟨loopIO⟩

end Entry.Forever
