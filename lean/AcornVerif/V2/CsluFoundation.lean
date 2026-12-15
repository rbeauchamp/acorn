module

public import AcornVerif.V2.CsluBridgePart3b
public import AcornVerif.V2.CsluRegimeShiftPart2
public import AcornVerif.V2.CsluRegimeShiftPart5b
public import AcornVerif.V2.CsluRegimeShiftPart6b

@[expose] public section

namespace AcornVerif.V2.CsluFoundation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.CurrentArithmetic AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs AcornVerif.V2.CsluRegimeShift

theorem csluWireFactory_regimeShift_trajectory (seed : UInt64) (hit1 same : Bool)
    (hNo2 : seedExploresAt 2 csluSeedToRng seed = false) :
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
    let a0 : Fin 2 := r1.1
    let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
    let p1 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
    let r2 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r1.2 p1
    let r3 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r2.2 pAll0
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
    let p3 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) rew3
    let p5 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r3.2 p3
    let r5 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r4.2 p3
    let r6 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r5.2 p5
    let r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r6.2 p5
    let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
    r2.1 = otherFin2 a0 ∧
    r3.1 = a2 ∧
    r4.1 = a2 ∧
    r5.1 = a2 ∧
    r6.1 = a2 ∧
    (seedExploresAt 6 csluSeedToRng seed = false →
      (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r6.2 pAll0).1 = target) ∧
    (seedExploresAt 7 csluSeedToRng seed = false →
      r7.1 = a2 ∧
      (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r7.2 pAll0).1 = target) := by
  dsimp only
  obtain ⟨hA1, hA2, pr3, hSt3⟩ := cslu_rs_step_0_to_3 seed hNo2 hit1
  obtain ⟨hA4, hA5, hA6, pr6, hSt6⟩ := cslu_rs_step_3_to_6 hSt3 same
  exact ⟨hA1, hA2, hA4, hA5, hA6,
    fun hNo6 => cslu_rs_step6_all_select hSt6 hNo6,
    fun hNo7 => cslu_rs_step6_pad_and_step7_select hSt6 hNo7⟩

def CsluFoundationCertified : Prop :=
  (csluDefaultProbeSeedDist.failProb
    (fun s => seedExploresAt2Or7 csluSeedToRng s = true) ≤ 1 / 4) ∧
  (∀ (w : WireInterface) (seed : UInt64) (p0 p1 : PolyPercept w.iface) (hit : Bool),
    p0.obs.tokens = [] →
    (∀ i : Fin w.iface.maxScalars, p0.obs.scalarMask.get i = false) →
    p1.obs.tokens = [] →
    (∀ i : Fin w.iface.maxScalars, p1.obs.scalarMask.get i = false) →
    p1.reward = (if hit then Binary32.one else Binary32.one.negate) →
    let r0 := Acorn.Cslu.csluWireFactory.init w seed
    let step0 := Acorn.Cslu.csluWireFactory.step w r0 p0
    let step1 := Acorn.Cslu.csluWireFactory.step w step0.2 p1
    getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const)) ∧
  (∀ (seed : UInt64) (hit1 same : Bool),
    seedExploresAt 2 csluSeedToRng seed = false →
    seedExploresAt 7 csluSeedToRng seed = false →
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
    let a0 : Fin 2 := r1.1
    let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
    let p1 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
    let r2 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r1.2 p1
    let r3 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r2.2 pAll0
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
    let p3 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) rew3
    let p5 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r3.2 p3
    let r5 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r4.2 p3
    let r6 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r5.2 p5
    let r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r6.2 p5
    let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
    (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r7.2 pAll0).1 = target)

theorem csluWireFactory_zeroObs_and_regimeShift_certified : CsluFoundationCertified :=
  ⟨defaultProbeSeedDist_v2_failProb27_le,
   fun w seed p0 p1 hit hT0 hM0 hT1 hM1 hR1 =>
     (cslu_probe2_sep w seed p0 p1 hit hT0 hM0 hT1 hM1 hR1).2.2.2.1,
   fun seed hit1 same hNo2 hNo7 =>
     ((csluWireFactory_regimeShift_trajectory seed hit1 same hNo2).2.2.2.2.2.2 hNo7).2⟩

end AcornVerif.V2.CsluFoundation
