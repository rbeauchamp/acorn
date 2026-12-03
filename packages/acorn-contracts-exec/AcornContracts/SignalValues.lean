module

public import AcornContracts.Discount
public import AcornContracts.Encoding
public import AcornContracts.Provenance

@[expose] public section

namespace Acorn.Features

class Signal (S Obs Res : Type) extends Provenance S where
  discount : S → Discount
  eval : S → Obs → Res → Binary32

inductive Cumulants : List Discount → Type where
  | nil : Cumulants []
  | cons {discount : Discount} {rest : List Discount} (origin : Option Departure)
      (value : Binary32) (tail : Cumulants rest) : Cumulants (discount :: rest)

end Acorn.Features
