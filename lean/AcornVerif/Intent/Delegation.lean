module

public import AcornContractsVerif.LeanIntentBridge

@[expose] public section

namespace AcornVerif.Intent

open LeanIntent

def reasons : String := "docs/spec-first-pilot.md, The decisions made on the owner's behalf"

def agentsAnswer : Answerer := .onBehalf (.of "agents") (.of "agents-below-intent") reasons

def r2a2CapReasons : String :=
  "lean/AcornVerif/Intent/R2A2Cap.md, Internal architecture forks decided on the owner's behalf"

def r2a2CapAgentsAnswer : Answerer :=
  .onBehalf (.of "agents") (.of "agents-below-r2a2cap") r2a2CapReasons

end AcornVerif.Intent
