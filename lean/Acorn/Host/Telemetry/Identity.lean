module

public import Init

@[expose] public section

namespace Acorn.Host.Viewer

structure Identity where
  run : UInt64
  seed : UInt64
  agentEpoch : UInt64
  deriving DecidableEq, BEq

inductive NewAgentOrigin where
  | fresh
  | cleared
  deriving DecidableEq, BEq

def NewAgentOrigin.tag : NewAgentOrigin → String
  | .fresh => "fresh"
  | .cleared => "cleared"

def runHex (word : UInt64) : String :=
  String.ofList ((List.range 16).reverse.map fun index =>
    let digit := word.toNat / 16 ^ index % 16
    Char.ofNat (if digit < 10 then 48 + digit else 87 + digit))

end Acorn.Host.Viewer
