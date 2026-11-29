module

public import Acorn.Host.CheckpointDriver

public section

def main (arguments : List String) : IO UInt32 :=
  Acorn.Host.CheckpointDriver.main arguments
