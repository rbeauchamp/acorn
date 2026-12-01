module

public import Entry.Forever
public import Acorn.Host.Wire.Transport

public section

def main (arguments : List String) : IO UInt32 :=
  Acorn.Host.Wire.Transport.main Entry.Forever.unbounded arguments
