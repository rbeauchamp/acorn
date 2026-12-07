module

public import Init
public import AcornTools.ModuleInventory
import AcornTools.Ownership.Core
import AcornTools.Ownership.Handcrafted
import AcornTools.Ownership.Host
import AcornTools.Ownership.Microduck
import AcornTools.Ownership.Viewer
import AcornTools.Ownership.Verif
import AcornTools.Ownership.DecisionsAcorn
import AcornTools.Ownership.DecisionsVerif
import AcornTools.Ownership.EntryUses

public section

namespace AcornOwnership
open Lean

@[expose] def executables : Array (String × Name) := #[
  ("swifttd-native", `Entry.SwiftTdNative),
  ("feature-native", `Entry.FeatureNative),
  ("control-native", `Entry.ControlNative),
  ("temporal-native", `Entry.TemporalNative),
  ("agent-native", `Entry.AgentNative),
  ("acorn-core", `Entry.AcornCore),
  ("acorn-viewer", `Entry.AcornViewer),
  ("checkpoint-native", `Entry.CheckpointNative),
  ("world-native", `Entry.WorldNative),
  ("world-certificates", `Entry.WorldCertificates),
  ("wire-agent", `Entry.WireAgent),
  ("microduck-host", `Entry.MicroduckHost),
  ("theorem-count", `AcornTools.TheoremCount),
  ("lean-boundary-audit", `AcornTools.Boundary.Main),
  ("native-audit", `AcornTools.Native.Audit),
  ("ownership-audit", `AcornTools.OwnershipAudit),
  ("corpus-audit", `AcornTools.Corpus.Main),
  ("acorn-gates", `AcornTools.Gate),
  ("intent-check", `AcornTools.Intent),
  ("frame-check", `AcornTools.Frame),
  ("viewer-audit", `AcornTools.ViewerAudit),
  ("regula-host-apps", `AcornTools.RegulaHostApps)
]

@[expose] def isCoreExecutable (entry : String × Name) : Bool :=
  !AcornModuleInventory.isDeferredHostAppModule entry.2

@[expose] def registeredShards : List Name :=
  [`AcornTools.Ownership.Core,
   `AcornTools.Ownership.Handcrafted,
   `AcornTools.Ownership.Host,
   `AcornTools.Ownership.Microduck,
   `AcornTools.Ownership.Viewer,
   `AcornTools.Ownership.Verif,
   `AcornTools.Ownership.DecisionsAcorn,
   `AcornTools.Ownership.DecisionsVerif,
   `AcornTools.Ownership.EntryUses]

def anchors : Array (Name × Name × Name) := #[
  Core.anchors,
  Handcrafted.anchors,
  Host.anchors,
  Microduck.anchors,
  Viewer.anchors,
  Verif.anchors,
  DecisionsAcorn.anchors,
  DecisionsVerif.anchors
].flatten

def entryUses : Array (Name × Array Name) := EntryUses.entryUses

def envelopeSpecs : Array (Name × Name × Name) := Core.envelopeSpecs

end AcornOwnership
