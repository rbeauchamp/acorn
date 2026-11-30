module

@[expose] public section

namespace AcornVerif.ChallengeFindings

inductive FindingKind
  | candidateDiscovery
  | completed
  | refutation
  | interimTheory
  | partialOrNegative
  deriving DecidableEq, Repr

def FindingKind.countsAsCandidateDiscovery : FindingKind → Bool
  | .candidateDiscovery => true
  | _ => false

def FindingKind.countsAsCompleted : FindingKind → Bool
  | .completed | .refutation => true
  | _ => false

def FindingKind.isCounted (k : FindingKind) : Bool :=
  k.countsAsCandidateDiscovery || k.countsAsCompleted

def FindingKind.isInterimTheory : FindingKind → Bool
  | .interimTheory => true
  | _ => false

def FindingKind.isPartialOrNegative : FindingKind → Bool
  | .partialOrNegative => true
  | _ => false

theorem FindingKind.partition (k : FindingKind) :
    (k.countsAsCandidateDiscovery && k.countsAsCompleted) = false ∧
      (k.isCounted && k.isInterimTheory) = false ∧
      (k.isCounted && k.isPartialOrNegative) = false ∧
      (k.isInterimTheory && k.isPartialOrNegative) = false ∧
      (k.countsAsCandidateDiscovery || k.countsAsCompleted ||
        k.isInterimTheory || k.isPartialOrNegative) = true := by
  cases k <;> decide

structure Finding where
  challenge : Nat
  pullRequest : Nat
  kind : FindingKind
  summary : String
  step : Option String := none
  deriving DecidableEq, Repr

def findings : List Finding := []

end AcornVerif.ChallengeFindings
