module

public import Entry.Forever
public import NativeApp.Main

public section

def main (arguments : List String) : IO UInt32 :=
  NativeApp.Main.main Entry.Forever.unbounded arguments
