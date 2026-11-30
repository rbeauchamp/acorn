module

public import AcornTools.Native.IRCheck

public section

namespace AcornNativeRoutes.Features
open AcornNativeIRCheck

def routes : Array RouteSpec := #[
  { owner := `Acorn.Features,
    subject := .logical `Acorn.Features.encode,
    calls := #[
      .decl `Acorn.Features.Bank.activationsCosted,
      .decl `Acorn.Features.encodeWithCosted] },
  { owner := `Acorn.Features,
    subject := .logical `Acorn.Features.encodeWithCosted,
    calls := #[
      .decl `Acorn.Features.rawEncodeWithCosted,
      .decl `Acorn.Features.uniqueCosted] },
  { owner := `Acorn.Features,
    subject := .logical `Acorn.Features.encodeWith,
    calls := #[.decl `Acorn.Features.encodeWithCosted] },
  { owner := `Acorn.FeatureLifecycle,
    subject := .logical `Acorn.Features.Lifecycle.test,
    calls := #[
      .decl `Acorn.Features.Lifecycle.score,
      .decl `Acorn.Features.Lifecycle.accrued,
      .decl `Acorn.Features.Tester.due,
      .decl `Acorn.Features.Tester.remainder,
      .decl `Acorn.Features.Lifecycle.withCredit,
      .decl `Acorn.Features.Lifecycle.replaceDue] },
  { owner := `Acorn.FeatureLifecycle,
    subject := .logical `Acorn.Features.Lifecycle.replaceDue,
    calls := #[
      .decl `Acorn.Features.Lifecycle.candidate,
      .decl `Acorn.Features.Lifecycle.replace,
      .decl `Acorn.Features.Lifecycle.replaceDue] },
  { owner := `Acorn.FeatureLifecycle,
    subject := .logical `Acorn.Features.Lifecycle.replace,
    calls := #[
      .decl `Acorn.Features.Representation.replace,
      .decl `Acorn.Features.unitFeature,
      .decl `Acorn.Features.Ensemble.retire] },
  { owner := `Acorn.FeatureConsumers,
    subject := .logical `Acorn.Features.Skill.retire,
    calls := #[
      .decl `Acorn.Features.Controller.retireCosted,
      .decl `Acorn.Features.Model.retire] },
  { owner := `Acorn.FeatureHistory,
    subject := .logical `Acorn.Features.Representation.replace,
    calls := #[
      .decl `Acorn.Features.Progress.replace,
      .decl `Acorn.Features.Bank.replace] },
  { owner := `Acorn.FeatureConsumers,
    subject := .logical `Acorn.Features.Managed.retire,
    calls := #[.decl `Acorn.Features.Managed.retireCosted] },
  { owner := `Acorn.FeatureConsumers,
    subject := .logical `Acorn.Features.Managed.retireCosted,
    calls := #[.decl `Acorn.Features.Managed.applyCosted] },
  { owner := `Acorn.FeatureRefresh,
    subject := .logical `Acorn.Features.FreeDispatch.refreshRanked,
    calls := #[
      .decl `Acorn.Features.DemonBank.rankingWeights,
      .decl `Acorn.Features.rankAssignments] },
  { owner := `Acorn.Handcrafted.Signals,
    subject := .logical `Acorn.Handcrafted.predictionBucket,
    calls := #[
      .decl `Acorn.Binary32.div,
      .decl `Acorn.Binary32.saturate,
      .decl `Acorn.Binary32.mul,
      .cPrimitive "lean_float32_of_bits",
      .cPrimitive "floorf",
      .cPrimitive "lean_float32_to_uint8"] },
  { owner := `Acorn.FeatureConsumers,
    subject := .logical `Acorn.Features.Managed.apply,
    calls := #[.decl `Acorn.Features.Managed.applyCosted] },
  { owner := `Acorn.FeatureConsumers,
    subject := .logical `Acorn.Features.detachedUpdate,
    calls := #[
      .decl `Acorn.Features.takeOut,
      .apply 1] },
  { owner := `Acorn.FeatureConsumers,
    subject := .logical `Acorn.Features.detachedUpdateCosted,
    calls := #[
      .decl `Acorn.Features.takeOut,
      .apply 1] },
  { owner := `Acorn.Handcrafted.Signals,
    subject := .logical `Acorn.Handcrafted.signalValues,
    calls := #[.decl `Acorn.Handcrafted.rewardSignal] },
  { owner := `Acorn.Handcrafted.Signals,
    subject := .logical `Acorn.Handcrafted.feedbackWordsCosted,
    calls := #[
      .decl `Acorn.Discount.horizon,
      .decl `Acorn.Handcrafted.predictionBucket,
      .decl `Acorn.Handcrafted.feedbackWordsCosted] },
  { owner := `Acorn.Handcrafted.Signals,
    subject := .logical `Acorn.Handcrafted.feedbackWords,
    calls := #[.decl `Acorn.Handcrafted.feedbackWordsCosted] },
  { owner := `Acorn.Handcrafted.GridWorld,
    subject := .logical `Acorn.Handcrafted.Grid.signals,
    calls := #[.decl `Acorn.Handcrafted.evaluateCumulants] },
  { owner := `Acorn.Handcrafted.GridWorld,
    subject := .logical `Acorn.Handcrafted.Grid.frame,
    calls := #[
      .decl `Acorn.Handcrafted.spatialPotentials,
      .decl `Acorn.Handcrafted.sensorWords,
      .decl `Acorn.Handcrafted.observationPatch,
      .decl `Acorn.Handcrafted.Grid.signals] },
  { owner := `Acorn.Handcrafted.GridWorld,
    subject := .logical `Acorn.Handcrafted.Grid.percept,
    calls := #[.decl `Acorn.Handcrafted.Grid.frame] },
  { owner := `Acorn.Handcrafted.Agent,
    subject := .logical `Acorn.Handcrafted.Agent.wordsCosted,
    calls := #[
      .decl `Acorn.Features.PredictionCache.wordsCosted,
      .decl `Acorn.Handcrafted.feedbackWordsCosted] },
  { owner := `Acorn.Handcrafted.Agent,
    subject := .logical `Acorn.Handcrafted.Agent.words,
    calls := #[.decl `Acorn.Handcrafted.Agent.wordsCosted] },
  { owner := `Acorn.Handcrafted.Agent,
    subject := .logical `Acorn.Handcrafted.Agent.frameCosted,
    calls := #[
      .decl `Acorn.Handcrafted.Agent.wordsCosted,
      .decl `Acorn.Features.FeatureRuntime.encodeCurrentCosted] },
  { owner := `Acorn.Handcrafted.Agent,
    subject := .logical `Acorn.Handcrafted.Agent.frame,
    calls := #[.decl `Acorn.Handcrafted.Agent.frameCosted] },
  { owner := `Acorn.Handcrafted.PredictionControl,
    subject := .logical `Acorn.Handcrafted.PredictionControl.advance,
    calls := #[
      .decl `Acorn.Handcrafted.signalValues,
      .decl `Acorn.Handcrafted.PredictionControl.advanceWith] },
  { owner := `Acorn.FeatureConsumers,
    subject := .logical `Acorn.Features.Controller.retire,
    calls := #[.decl `Acorn.Features.Controller.retireCosted] },
  { owner := `Acorn.Handcrafted.Agent,
    subject := .logical `Acorn.Handcrafted.Agent.act,
    calls := #[
      .decl `Acorn.Handcrafted.Agent.advanceClock,
      .decl `Acorn.Handcrafted.Agent.frameCosted,
      .decl `Acorn.Handcrafted.TemporalControl.alignedStep,
      .decl `Acorn.Handcrafted.Agent.retire] }
]

def closures : Array ClosureSpec := #[]

def selfTailJumps : Array SelfTailJumpSpec := #[]

end AcornNativeRoutes.Features
