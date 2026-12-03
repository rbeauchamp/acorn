module

public import AcornVerif.Intent.Decisions

@[expose] public section

namespace AcornVerif.Intent.Executions

open LeanIntent AcornVerif.Intent.Decisions

def acornCoreRunsDay : Runs dayDeliverable where
  executable := `«acorn-core»

def acornCoreRunsHash : Runs hashDeliverable where
  executable := `«acorn-core»

def acornCoreRunsWorldInterface : Runs worldInterfaceDeliverable where
  executable := `«acorn-core»

def acornCoreRunsOneStream : Runs oneStreamDeliverable where
  executable := `«acorn-core»

def acornCoreRunsFrame2 : Runs frame2Deliverable where
  executable := `«acorn-core»

def worldNativeRunsDay : Runs dayDeliverable where
  executable := `«world-native»

def worldNativeRunsHash : Runs hashDeliverable where
  executable := `«world-native»

end AcornVerif.Intent.Executions
