module

public import NativeApp.Core

public section

def _root_.NativeApp.Main.main (loop : Acorn.Host.Forever) (arguments : List String) :
    IO UInt32 := do
  try NativeApp.runCore loop arguments
  catch error =>
    try IO.eprintln s!"acorn-core: {error}" catch _ => pure ()
    return 1
