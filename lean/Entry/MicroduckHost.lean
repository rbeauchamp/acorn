module

public import Entry.Forever
public import Acorn.Host.Microduck.Driver

public section

def main (arguments : List String) : IO UInt32 :=
  Acorn.Host.Microduck.Driver.main Entry.Forever.unbounded arguments
