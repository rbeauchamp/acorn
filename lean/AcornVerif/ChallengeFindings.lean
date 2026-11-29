module

@[expose] public section

namespace AcornVerif.ChallengeFindings

inductive FindingKind
  | discovery
  | completed
  | refutation
  | partialOrNegative
  deriving DecidableEq, Repr

def FindingKind.isCounted : FindingKind → Bool
  | .discovery | .completed | .refutation => true
  | .partialOrNegative => false

def FindingKind.countsAsDiscovery : FindingKind → Bool
  | .discovery => true
  | _ => false

def FindingKind.countsAsCompleted : FindingKind → Bool
  | .completed | .refutation => true
  | _ => false

structure Finding where
  challenge : Nat
  pullRequest : Nat
  kind : FindingKind
  summary : String
  step : Option String := none
  deriving DecidableEq, Repr

def findings : List Finding := []

end AcornVerif.ChallengeFindings
