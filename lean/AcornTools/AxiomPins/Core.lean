module

public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

public meta section

namespace AcornTools.AxiomPins

def verifyPins (pins : Array (Lean.Name × Array Lean.Name)) :
    Lean.Elab.Command.CommandElabM Unit := do
  if pins.isEmpty then
    throwError "axiom pin table is empty"
  let env ← Lean.getEnv
  let checkedEnv := env.checked.get
  let mut seenDecls : Lean.NameSet := {}
  for (decl, expected) in pins do
    if seenDecls.contains decl then
      throwError "duplicate axiom pin for declaration '{decl}'"
    seenDecls := seenDecls.insert decl
    unless env.contains decl && (checkedEnv.find? decl).isSome do
      throwError "pinned declaration '{decl}' is missing from the environment"
    let mut seenExpected : Lean.NameSet := {}
    for ax in expected do
      if seenExpected.contains ax then
        throwError "duplicate expected axiom '{ax}' in pin for '{decl}'"
      seenExpected := seenExpected.insert ax
    let actual ← Lean.collectAxioms decl
    let expectedSorted := expected.qsort Lean.Name.lt
    if actual != expectedSorted then
      let extra := actual.filter fun ax => !seenExpected.contains ax
      let missing := expectedSorted.filter fun ax => !actual.contains ax
      throwError
        (m!"axiom pin mismatch for '{decl}': expected {expectedSorted.toList}, " ++
          m!"got {actual.toList} (extra: {extra.toList}, missing: {missing.toList})")

end AcornTools.AxiomPins
