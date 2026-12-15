module

public import AcornVerif.V2.CsluBridgePart1a

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.CurrentDivision AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

set_option maxRecDepth 16384 in
theorem r2a2BiasScalarStep_pos1 :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      Binary32.one .zero .zero).2.1 = r2a2BiasPos1Const := by decide

set_option maxRecDepth 16384 in
theorem r2a2BiasScalarStep_neg1 :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      Binary32.one.negate .zero .zero).2.1 = r2a2BiasNeg1Const := by decide

set_option maxRecDepth 16384 in
theorem unitAct32_gate_negZero :
    Acorn.Cslu.unitAct32 .gate ⟨0x80000000⟩ = ⟨0x3f000000⟩ := by decide

theorem encodeObsCosted_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    {maxT maxS : Nat} (obs : StructuredObs maxT maxS) :
    encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg obs =
      encodeObsCosted defaultR2A2CapOps bcfg obs := rfl

theorem r2a2BiasScalarStep_probe2_hit (hit : Bool) (q1 q2 : Binary32)
    (hq1 : IsZero32 q1) (hq2 : IsZero32 q2) :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      (if hit then Binary32.one else Binary32.one.negate) q1 q2).2.1 =
      if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const := by
  have hStepZ : ∀ (q1 q2 : Binary32), (q1 = .zero ∨ q1 = ⟨0x80000000⟩) →
      (q2 = .zero ∨ q2 = ⟨0x80000000⟩) →
      (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
        (if hit then Binary32.one else Binary32.one.negate) q1 q2).2.1 =
      (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
        (if hit then Binary32.one else Binary32.one.negate) .zero .zero).2.1 := by
    intro q1 q2 hq1 hq2
    have hSub : (defaultGamma.mul q1).sub q2 = .zero ∨
        (defaultGamma.mul q1).sub q2 = ⟨0x80000000⟩ := by
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> decide
    have hRn : ∀ (r : Binary32), (r = Binary32.one ∨ r = Binary32.one.negate) →
        ∀ z, (z = .zero ∨ z = ⟨0x80000000⟩) →
        (maxEmaNorm defaultR2A2CapOps defaultNormMin (admit32 r)
          (maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero
            (abs32 (admit32 r)))).add z =
        (maxEmaNorm defaultR2A2CapOps defaultNormMin (admit32 r)
          (maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero
            (abs32 (admit32 r)))).add ((defaultGamma.mul .zero).sub .zero) := by
      intro r hr z hz; rcases hr with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
    unfold r2a2BiasScalarStep
    cases hit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [show (abs32 (admit32 Binary32.one.negate) == .zero) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hRn Binary32.one.negate (Or.inr rfl) _ hSub]
    · rw [show (abs32 (admit32 Binary32.one) == .zero) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hRn Binary32.one (Or.inl rfl) _ hSub]
  rw [hStepZ q1 q2 (isZero32_cases hq1) (isZero32_cases hq2)]
  cases hit
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact r2a2BiasScalarStep_neg1
  · simp only [↓reduceIte]; exact r2a2BiasScalarStep_pos1

theorem probe2_bias_fin_bound (hit : Bool) :
    (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const).Finite ∧
    |numerical32 (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const)| ≤ 1 := by
  cases hit
  · refine ⟨by decide, ?_⟩
    have hN : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
    simp only [Bool.false_eq_true, ↓reduceIte, hN]; norm_num
  · refine ⟨by decide, ?_⟩
    have hN : numerical32 r2a2BiasPos1Const = 1 / 16 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
    simp only [↓reduceIte, hN]; norm_num

end AcornVerif.V2.CsluBridge
