module

public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.DayCycleWorld

@[expose] public section

namespace AcornVerif.Intent.Implementations

open LeanIntent AcornVerif.Intent.DayCycle AcornVerif.Intent.Decisions

def dayImplementation : Implementation dayDeliverable where
  subject := acornStandardDay
  meets := acornStandardDay_meets

end AcornVerif.Intent.Implementations
