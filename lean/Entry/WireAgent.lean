module

public import Entry.Forever
public import Acorn.Host.Wire.Transport
public import AcornAgentV2.Step

public section

def main (arguments : List String) : IO UInt32 :=
  if arguments == ["--agent", "v2"] then
    Acorn.Host.Wire.Transport.runFactory Entry.Forever.unbounded Acorn.V2.Agent.v2WireFactory
  else
    Acorn.Host.Wire.Transport.main Entry.Forever.unbounded arguments
