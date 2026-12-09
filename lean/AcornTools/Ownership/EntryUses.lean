module

public import Init

public section

namespace AcornOwnership.EntryUses
open Lean

def entryUses : Array (Name × Array Name) := #[
  (`Entry.AcornCore, #[`NativeApp.Main.main, `NativeApp.streamingOptions,
    `Acorn.Host.Viewer.runNativeCampaign,
    `Acorn.Host.StopFlag.withCommands._redArg,
    `Acorn.Handcrafted.Agent.callbacks, `Acorn.Handcrafted.AgentConstruction.callbacks,
    `Acorn.Handcrafted.AgentConstruction.runCampaign._redArg,
    `Acorn.Checkpoint.Store.hooks,
    `Acorn.Host.runAnsi._redArg, `Acorn.Host.agentChecksum._redArg, `NativeApp.runMutationAudit,
    `NativeApp.AuditArm.construction]),
  (`Entry.AcornViewer, #[`NativeApp.Viewer.main, `NativeApp.runViewer,
    `Acorn.Host.Viewer.ViewerOptions.decode,
    `Acorn.Host.Viewer.Supervisor.new, `Acorn.Host.Viewer.Supervisor.step,
    `Acorn.Host.Viewer.renderViewerPage, `Acorn.Host.Viewer.authorizeFormCommand]),
  (`Entry.SwiftTdNative, #[`Acorn.SwiftTdDriver.main, `Acorn.SwiftTdDriver.execute]),
  (`Entry.FeatureNative, #[`Acorn.FeatureDriver.main, `Acorn.FeatureDriver.execute]),
  (`Entry.ControlNative, #[`Acorn.ControlDriver.main, `Acorn.ControlDriver.execute]),
  (`Entry.TemporalNative, #[`Acorn.TemporalDriver.main, `Acorn.TemporalDriver.execute]),
  (`Entry.AgentNative, #[`Acorn.AgentDriver.main, `Acorn.AgentDriver.execute]),
  (`Entry.WorldNative, #[`Acorn.WorldDriver.main, `Acorn.WorldDriver.execute]),
  (`Entry.CheckpointNative, #[`Acorn.Host.CheckpointDriver.main,
    `Acorn.Host.CheckpointDriver.dispatch]),
  (`Entry.MicroduckHost, #[`Acorn.Host.Microduck.Driver.main,
    `Acorn.Host.Microduck.Options.run]),
  (`Entry.WorldCertificates, #[`Acorn.Host.CertificateDriver.main,
    `Acorn.Host.CertificateDriver.execute,
    `Acorn.Host.replayCertified, `Acorn.Host.regionBlocked, `Acorn.Host.stanceCertified]),
  (`Entry.WireAgent, #[`Acorn.Host.Wire.Transport.main,
    `Acorn.Host.Wire.Transport.run,
    `Acorn.Host.Wire.Transport.runFactory._redArg,
    `Acorn.Host.Wire.Transport.runWithStreams._redArg,
    `Acorn.Host.Wire.Transport.baselineInit,
    `Acorn.Host.Wire.Transport.baselineStep,
    `Acorn.V2.Agent.v2WireFactory,
    `Acorn.V2.Agent.v2WireInit,
    `Acorn.V2.Agent.v2WireStep,
    `Acorn.R2A2Cap.r2a2CapKernel,
    `Acorn.R2A2Cap.defaultR2A2CapOps,
    `Acorn.R2A2Cap.mkR2A2CapFactory,
    `Acorn.R2A2Cap.r2a2CapWireFactory,
    `Acorn.R2A2Cap.r2a2CapWireInitWith,
    `Acorn.R2A2Cap.r2a2CapStepWith,
    `Acorn.Wire.Session.openPayload._redArg,
    `Acorn.Wire.Session.handlePayload._redArg,
    `Acorn.Wire.Session.step._redArg,
    `Acorn.Handcrafted.TemporalControl.initial,
    `Acorn.Handcrafted.Agent.act]),
  (`AcornTools.Boundary.Main, #[`AcornBoundaryAudit.command]),
  (`AcornTools.TheoremCount, #[`AcornTheoremCount.inventory]),
  (`AcornTools.Native.Audit, #[`AcornNativeAudit.audit]),
  (`AcornTools.OwnershipAudit, #[`AcornOwnershipAudit.compiled]),
  (`AcornTools.Corpus.Main, #[`AcornCorpus.check]),
  (`AcornTools.Gate, #[`AcornGate.verify, `AcornCollisionAudit.run, `AcornUnusedImports.run,
    `AcornArtifactCache.run, `AcornReplayPreflight.run]),
  (`AcornTools.Intent, #[`AcornIntentCheck.run]),
  (`AcornTools.Frame, #[`AcornFrameCheck.run]),
  (`AcornTools.ViewerAudit, #[`AcornViewerAudit.run]),
  (`AcornTools.RegulaHostApps, #[`AcornRegulaHostApps.run])
]

end AcornOwnership.EntryUses
