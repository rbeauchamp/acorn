module

public import AcornContracts.Envelope
public import AcornWorlds.GridAdapter
public import AcornVerif.PortableActivationError
public import AcornVerif.Targets.RLComparators
public import AcornVerif.Targets.TrackBPacTargets
public import AcornVerif.Targets.TrackBTargets

@[expose] public section

namespace AcornVerif.Targets.Layer0Certificates
open Acorn Acorn.Checkpoint
open AcornVerif.Targets.TrackBRung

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
  RLComparators.polyTwoPhase_neverFinished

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
    RLComparators.polyTwoPhase_neverFinished_holds⟩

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

def Layer0V2SubstrateCertified : Prop :=
  (∀ v : Binary32, v.Finite → 0 ≤ AcornVerif.CurrentArithmetic.numerical32 v →
    (Portable.sqrt v).Finite ∧
      0 ≤ AcornVerif.CurrentArithmetic.numerical32 (Portable.sqrt v) ∧
      |(AcornVerif.CurrentArithmetic.numerical32 (Portable.sqrt v) : ℝ) -
        Real.sqrt (AcornVerif.CurrentArithmetic.numerical32 v : ℝ)| ≤
        AcornVerif.CurrentRounding.ulp Float.Model.Format.binary32
          (Real.sqrt (AcornVerif.CurrentArithmetic.numerical32 v : ℝ)) / 2) ∧
  (∀ v : Binary32, v.Finite →
    (Portable.sigmoid v).Finite ∧
      0 ≤ AcornVerif.CurrentArithmetic.numerical32 (Portable.sigmoid v) ∧
      AcornVerif.CurrentArithmetic.numerical32 (Portable.sigmoid v) ≤ 1 ∧
      |(AcornVerif.CurrentArithmetic.numerical32 (Portable.sigmoid v) : ℝ) -
        AcornVerif.PortableActivationError.realSigmoid
          (AcornVerif.CurrentArithmetic.numerical32 v : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * AcornVerif.CurrentRounding.ulp
          Float.Model.Format.binary32
          (AcornVerif.CurrentArithmetic.numerical32 (Portable.sigmoid v) : ℝ)) ∧
  (∀ v : Binary32, v.Finite →
    (Portable.tanh v).Finite ∧
      -1 ≤ AcornVerif.CurrentArithmetic.numerical32 (Portable.tanh v) ∧
      AcornVerif.CurrentArithmetic.numerical32 (Portable.tanh v) ≤ 1 ∧
      |(AcornVerif.CurrentArithmetic.numerical32 (Portable.tanh v) : ℝ) -
        AcornVerif.PortableActivationError.realTanh
          (AcornVerif.CurrentArithmetic.numerical32 v : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * AcornVerif.CurrentRounding.ulp
          Float.Model.Format.binary32
          (AcornVerif.CurrentArithmetic.numerical32 (Portable.tanh v) : ℝ)) ∧
  (∀ spec : EnvelopeSpec, (envelopeFormat spec).Exact) ∧
  (∀ o1 o2 : Acorn.Host.Observation,
    Acorn.Host.gridAdapter o1 = Acorn.Host.gridAdapter o2 → o1 = o2)

theorem layer0_v2Substrate_certified : Layer0V2SubstrateCertified :=
  ⟨fun v hf hnn => AcornVerif.PortableActivationError.sqrt_error v hf hnn,
   fun v hf =>
     let h := AcornVerif.PortableActivationError.sigmoid_error v hf
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩,
   fun v hf =>
     let h := AcornVerif.PortableActivationError.tanh_error v hf
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩,
   fun spec => envelopeFormat_exact spec,
   fun o1 o2 h => Acorn.Host.gridAdapter_injective o1 o2 h⟩

theorem envelope_tagged_certified {α : Type} (spec : EnvelopeSpec) {inner : Format α}
    (be : inner.BoundedExact) (fits : be.bounds.maxBytes ≤ spec.maxPayloadBytes) :
    (taggedFormat spec inner).Exact ∧
      (∀ v, decodeEnvelopeExact spec inner (encodeEnvelope spec inner v) = .ok v) ∧
      (∀ bytes v, decodeEnvelopeExact spec inner bytes = .ok v →
        bytes = encodeEnvelope spec inner v) :=
  ⟨taggedFormat_exact spec be fits,
   fun v => decodeEnvelopeExact_roundtrip spec be fits v,
   fun bytes v h => decodeEnvelopeExact_canonical spec be fits bytes v h⟩

end AcornVerif.Targets.Layer0Certificates
