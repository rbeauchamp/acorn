module

public import AcornVerif.Intent.Decisions

@[expose] public section

namespace AcornVerif.Intent.Executions

open LeanIntent AcornVerif.Intent.Decisions

def acornCoreRunsDay : Runs dayDeliverable where
  executable := `«acorn-core»

def acornCoreRunsHash : Runs hashDeliverable where
  executable := `«acorn-core»

def wireAgentRunsWorldInterface : Runs worldInterfaceDeliverable where
  executable := `«wire-agent»

def wireAgentRunsOneStream : Runs oneStreamDeliverable where
  executable := `«wire-agent»

def acornCoreRunsBigClass10 : Runs bigClass10Deliverable where
  executable := `«acorn-core»

def wireAgentRunsStreamPostcondition : Runs streamPostconditionDeliverable where
  executable := `«wire-agent»

def wireAgentRunsFrame2 : Runs frame2Deliverable where
  executable := `«wire-agent»

def wireAgentRunsR2A2Cap : Runs r2a2CapDeliverable where
  executable := `«wire-agent»

def wireAgentRunsCslu : Runs csluDeliverable where
  executable := `«wire-agent»

def worldNativeRunsDay : Runs dayDeliverable where
  executable := `«world-native»

def worldNativeRunsHash : Runs hashDeliverable where
  executable := `«world-native»

end AcornVerif.Intent.Executions
