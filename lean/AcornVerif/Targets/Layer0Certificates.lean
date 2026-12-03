module

public import AcornVerif.Targets.ExecutedKeepsOnly
public import AcornVerif.Targets.RLComparators
public import AcornVerif.Targets.TrackBPacTargets
public import AcornVerif.Targets.TrackBTargets

@[expose] public section

namespace AcornVerif.Targets.Layer0Certificates
open Acorn Acorn.Features Acorn.Handcrafted Acorn.Checkpoint
open AcornVerif.Kernel AcornVerif.Comparators AcornVerif.Targets.TrackBRung

def Layer0Mission325Certified : Prop :=
  (TrackBTargets.trackB_polyBandit_witness ∧
    TrackBTargets.trackBPolyBanditSpec.maxBytes ≤
      TrackBTargets.trackBPolyBanditSpec.maxEncodeWork ∧
    TrackBTargets.trackBPolyBanditSpec.maxBytes ≤
      TrackBTargets.trackBPolyBanditSpec.maxDecodeWork ∧
    16 ≤ TrackBTargets.trackBPolyBanditSpec.maxWorkPerStep) ∧
  (TrackBTargets.trackB_compositional_perceiving_witness ∧
    TrackBTargets.trackBCompositionalPerceivingSpec.maxBytes ≤
      TrackBTargets.trackBCompositionalPerceivingSpec.maxEncodeWork ∧
    TrackBTargets.trackBCompositionalPerceivingSpec.maxBytes ≤
      TrackBTargets.trackBCompositionalPerceivingSpec.maxDecodeWork ∧
    16 ≤ TrackBTargets.trackBCompositionalPerceivingSpec.maxWorkPerStep) ∧
  (TrackBTargets.trackB_expectedLoss_witness ∧
    1 ≤ perceivingPolyInterface.maxTokens ∧
    TrackBTargets.trackBExpectedLossSpec.maxBytes ≤
      TrackBTargets.trackBExpectedLossSpec.maxEncodeWork ∧
    TrackBTargets.trackBExpectedLossSpec.maxBytes ≤
      TrackBTargets.trackBExpectedLossSpec.maxDecodeWork ∧
    16 ≤ TrackBTargets.trackBExpectedLossSpec.maxWorkPerStep) ∧
  (TrackBTargets.trackB_highProb_witness ∧
    1 ≤ perceivingPolyInterface.maxTokens ∧
    TrackBTargets.trackBHighProbSpec.maxBytes ≤
      TrackBTargets.trackBHighProbSpec.maxEncodeWork ∧
    TrackBTargets.trackBHighProbSpec.maxBytes ≤
      TrackBTargets.trackBHighProbSpec.maxDecodeWork ∧
    16 ≤ TrackBTargets.trackBHighProbSpec.maxWorkPerStep) ∧
  TrackBPacTargets.trackB_pacHighProb_certified ∧
  RLComparators.rl_gridReach_openLoop_bound ∧
  RLComparators.polyCuedDoors_perceiving_separation ∧
  RLComparators.polyTwoPhase_neverFinished ∧
  ExecutedKeepsOnly.executed_keepsOnly_sealed

theorem layer0_mission325_certified : Layer0Mission325Certified :=
  ⟨⟨TrackBTargets.trackB_polyBandit_witness_inhabited,
      by decide, by decide, le_rfl⟩,
    ⟨TrackBTargets.trackB_compositional_perceiving_witness_inhabited,
      TrackBTargets.cueMatchBounds.encodeNonTrivial,
      TrackBTargets.cueMatchBounds.decodeNonTrivial, le_rfl⟩,
    ⟨TrackBTargets.trackB_expectedLoss_witness_inhabited,
      by decide,
      TrackBTargets.cueMatchBounds.encodeNonTrivial,
      TrackBTargets.cueMatchBounds.decodeNonTrivial, le_rfl⟩,
    ⟨TrackBTargets.trackB_highProb_witness_inhabited,
      by decide,
      TrackBTargets.cueMatchBounds.encodeNonTrivial,
      TrackBTargets.cueMatchBounds.decodeNonTrivial, le_rfl⟩,
    TrackBPacTargets.trackB_pacHighProb_certified_holds,
    RLComparators.rl_gridReach_openLoop_bound_holds,
    RLComparators.polyCuedDoors_perceiving_separation_holds,
    RLComparators.polyTwoPhase_neverFinished_holds,
    ExecutedKeepsOnly.executed_keepsOnly_sealed_holds⟩

theorem executedAgent_act_preserves_keepsOnly
    {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion}
    {dimension : Dimension} {planning : PlanningSelection}
    (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (Agent.actOrdered state order percept).1.control.lifetime =
      ExecutedKeepsOnly.orderedLifetimeLaw order planning state.control.lifetime
        (ExecutedKeepsOnly.executedLearnedOf state) percept :=
  (ExecutedKeepsOnly.orderedAgent_keepsOnly order state).lawful state percept

theorem executedPrimitiveClock_weight_certified
    (profile : FeatureProfile) (config : Features.Config)
    (dimension : Dimension) (planning : PlanningSelection)
    (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (mature : 2 ≤ config.tester.maturity)
    (smallDim : dimension.capacity ≤ 1900) :
    let init := Agent.initial Grid.interface profile config .discounted dimension planning
    ¬ CounterfactuallyFrozen
        (ExecutedKeepsOnly.executedPrimitiveClock_keepsOnly init primitive) init :=
  ExecutedKeepsOnly.executedGrid_primitive_not_counterfactuallyFrozen
    profile config dimension planning primitive perStep mature smallDim

theorem polyGridComparator_budget_certified (stream : Rng.Xoshiro256) :
    CodecResourceBounds.maxBytes RLComparators.xoshiro256Bounds = 32 ∧
    CodecResourceBounds.maxBytes RLComparators.xoshiro256Bounds ≤
      CodecResourceBounds.maxEncodeSteps RLComparators.xoshiro256Bounds ∧
    CodecResourceBounds.maxBytes RLComparators.xoshiro256Bounds ≤
      CodecResourceBounds.maxDecodeSteps RLComparators.xoshiro256Bounds ∧
    PolyCodecWithin (RLComparators.polyGridComparator stream)
      RLComparators.xoshiro256Bounds.maxBytes
      RLComparators.xoshiro256Bounds.maxEncodeSteps
      RLComparators.xoshiro256Bounds.maxDecodeSteps
      RLComparators.xoshiro256Bounds.maxHeapBytes :=
  ⟨RLComparators.xoshiro256Bounds_maxBytes,
    RLComparators.xoshiro256Bounds.encodeNonTrivial,
    RLComparators.xoshiro256Bounds.decodeNonTrivial,
    RLComparators.polyGridComparator_codecWithin stream⟩

end AcornVerif.Targets.Layer0Certificates
