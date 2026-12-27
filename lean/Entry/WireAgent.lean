module

public import Entry.Forever
public import Acorn.Host.Wire.Transport
public import AcornAgentV2.Step
public import AcornPrimitives.R2A2Cap
public import AcornPrimitives.CsluStep
public import AcornPrimitives.CsluOr2Or3Step

public section

def main (arguments : List String) : IO UInt32 :=
  if arguments == ["--agent", "v2"] then
    Acorn.Host.Wire.Transport.runFactory Entry.Forever.unbounded Acorn.V2.Agent.v2WireFactory
  else if arguments == ["--agent", "r2a2cap"] then
    Acorn.Host.Wire.Transport.runFactory Entry.Forever.unbounded Acorn.R2A2Cap.r2a2CapKernel.factory
  else if arguments == ["--agent", "cslu"] then
    Acorn.Host.Wire.Transport.runFactory Entry.Forever.unbounded Acorn.Cslu.csluKernel.factory
  else if arguments == ["--agent", "cslu-or2-or3"] then
    Acorn.Host.Wire.Transport.runFactory Entry.Forever.unbounded
      Acorn.Or3.csluOr2Or3Kernel.factory
  else
    Acorn.Host.Wire.Transport.main Entry.Forever.unbounded arguments
