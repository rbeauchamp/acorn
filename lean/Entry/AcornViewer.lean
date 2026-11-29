module

public import Entry.Forever
public import NativeApp.Viewer

public section

def main (arguments : List String) : IO UInt32 :=
  NativeApp.Viewer.main Entry.Forever.unbounded arguments
