module

@[expose] public section

namespace Acorn.Host

inductive Direction where
  | north
  | south
  | east
  | west
  deriving DecidableEq

def Direction.delta : Direction → Int × Int
  | .north => (0, -1) | .south => (0, 1) | .east => (1, 0) | .west => (-1, 0)

def Direction.fromIndex (index : Fin 4) : Direction :=
  match index.val with | 0 => .north | 1 => .south | 2 => .east | _ => .west

inductive Action where
  | north
  | south
  | east
  | west
  | wait
  | harvest
  | craftAxe
  | craftBoat
  | eat
  deriving DecidableEq

def Action.index : Action → Fin 9
  | .north => 0 | .south => 1 | .east => 2 | .west => 3 | .wait => 4
  | .harvest => 5 | .craftAxe => 6 | .craftBoat => 7 | .eat => 8

def Action.fromIndex (index : Nat) : Action :=
  match index with
  | 0 => .north | 1 => .south | 2 => .east | 3 => .west | 4 => .wait
  | 5 => .harvest | 6 => .craftAxe | 7 => .craftBoat | _ => .eat

theorem Action.index_roundtrip (action : Action) : fromIndex action.index.val = action := by
  cases action <;> rfl

def Action.direction : Action → Option Direction
  | .north => some .north | .south => some .south
  | .east => some .east | .west => some .west
  | .wait | .harvest | .craftAxe | .craftBoat | .eat => none

end Acorn.Host
