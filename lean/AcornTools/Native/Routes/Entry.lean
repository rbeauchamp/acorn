module

public import AcornTools.Native.IRCheck

public section

namespace AcornNativeRoutes.Entry
open AcornNativeIRCheck

def routes : Array RouteSpec := #[
  { owner := `Acorn.SwiftTdDriver,
    subject := .logical `Acorn.SwiftTdDriver.run,
    calls := #[
      .decl `Acorn.FeatIdx.fromHash,
      .decl `Acorn.SwiftTd.Entry.applyCosted] },
  { owner := `Acorn.SwiftTdDriver,
    subject := .logical `Acorn.SwiftTdDriver.execute,
    calls := #[
      .decl `Acorn.NumericState.initial,
      .decl `Acorn.SwiftTdDriver.run] },
  { owner := `Acorn.FeatureDriver,
    subject := .logical `Acorn.FeatureDriver.execute,
    calls := #[
      .decl `Acorn.Features.Representation.initial,
      .decl `Acorn.Features.Ensemble.initial,
      .decl `Acorn.Handcrafted.FeatureProfile.encode,
      .decl `Acorn.Handcrafted.observationPatch,
      .decl `Acorn.Features.Bank.activationsCosted,
      .decl `Acorn.Features.FeatureRuntime.retire,
      .decl `Acorn.Features.FeatureRuntime.refreshAtFree,
      .decl `Acorn.Features.Bank.checksum] },
  { owner := `Acorn.ControlDriver,
    subject := .logical `Acorn.ControlDriver.execute,
    calls := #[
      .decl `Acorn.Handcrafted.PredictionControl.initial,
      .decl `Acorn.Handcrafted.PredictionControl.encode,
      .decl `Acorn.Features.Controller.snapshotCosted,
      .decl `Acorn.Features.PolicySnapshot.drawCosted,
      .decl `Acorn.Handcrafted.PredictionControl.advance] },
  { owner := `Acorn.TemporalDriver,
    subject := .logical `Acorn.TemporalDriver.execute,
    calls := #[
      .decl `Acorn.Features.Skill.beginTemporalCosted,
      .decl `Acorn.Features.Skill.stepTemporalCosted,
      .decl `Acorn.Features.Skill.decideOptionCosted,
      .decl `Acorn.Features.Skill.endTemporalCosted,
      .decl `Acorn.Features.PolicySnapshot.drawPersistentCosted,
      .decl `Acorn.Features.planningBoundary] },
  { owner := `Acorn.AgentDriver,
    subject := .logical `Acorn.AgentDriver.execute,
    calls := #[
      .decl `Acorn.Handcrafted.AgentConstruction.execute,
      .decl `Acorn.Handcrafted.Agent.observe] },
  { owner := `Acorn.WorldDriver,
    subject := .logical `Acorn.WorldDriver.execute,
    calls := #[
      .decl `Acorn.Host.WorldConfig.standard,
      .decl `Acorn.Host.World.initial,
      .decl `Acorn.Host.World.advanceActions,
      .decl `Acorn.Host.World.observe] },
  { owner := `AcornWorlds.CertificateDriver,
    subject := .logical `Acorn.Host.CertificateDriver.execute,
    calls := #[
      .decl `Acorn.Host.WorldConfig.standard,
      .decl `Acorn.Host.World.initial,
      .decl `Acorn.Host.standardCurriculum,
      .decl `Acorn.Host.CertificateDriver.certifyReach,
      .decl `Acorn.Host.CertificateDriver.certifyItem] },
  { owner := `AcornWorlds.CertificateDriver,
    subject := .logical `Acorn.Host.CertificateDriver.certifyReach,
    calls := #[
      .decl `Acorn.Host.ReplayCertificate.check,
      .decl `Acorn.Host.BlockedCertificate.check,
      .decl `Acorn.Host.BlockedCertificate.check] },
  { owner := `AcornWorlds.CertificateDriver,
    subject := .logical `Acorn.Host.CertificateDriver.certifyItem,
    calls := #[
      .decl `Acorn.Host.StanceCertificate.check,
      .decl `Acorn.Host.ReplayCertificate.check] },
  { owner := `Entry.Forever,
    subject := .logical `Entry.Forever.loopIO,
    calls := #[.apply 3] },
  { owner := `Entry.Forever,
    subject := .exact `Entry.Forever.loopIO,
    calls := #[.exactDecl `Entry.Forever.loopIO._redArg] }
]

def closures : Array ClosureSpec := #[]

def selfTailJumps : Array SelfTailJumpSpec := #[
  { owner := `Entry.Forever,
    subject := .logical `Entry.Forever.loopIO }
]

end AcornNativeRoutes.Entry
