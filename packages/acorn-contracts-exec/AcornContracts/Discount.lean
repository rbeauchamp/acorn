module

@[expose] public section

namespace Acorn

inductive Discount where
  | g90
  | g95
  | g99
  deriving DecidableEq

end Acorn
