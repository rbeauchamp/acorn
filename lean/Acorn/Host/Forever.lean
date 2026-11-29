module

@[expose] public section

namespace Acorn.Host

structure Forever where
  runIO : ∀ {β : Type}, (Unit → β → IO (ForInStep β)) → β → IO β

instance : ForIn IO Forever Unit where
  forIn loop b f := loop.runIO f b

end Acorn.Host
