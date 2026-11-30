module

public import Init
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

def siteModules : Array Name := #[
  `AcornDocs, `AcornDocs.Verification, `AcornSite, `AcornSite.Markdown, `AcornSite.Owners,
  `AcornSite.Reference, `Main
]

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
  ("microduck-host", `Entry.MicroduckHost),
  ("theorem-count", `AcornTools.TheoremCount),
  ("lean-boundary-audit", `AcornTools.Boundary.Main),
  ("native-audit", `AcornTools.Native.Audit),
  ("ownership-audit", `AcornTools.OwnershipAudit),
  ("corpus-audit", `AcornTools.Corpus.Main),
  ("acorn-gates", `AcornTools.Gate),
  ("intent-check", `AcornTools.Intent),
  ("frame-check", `AcornTools.Frame)
]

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

end AcornOwnership
