module

public import AcornVerif.V2.CsluRegimeShiftPart2
public import AcornVerif.V2.CsluRegimeShiftPart5b
public import AcornVerif.V2.CsluStreamRegimeShiftPart2b
public import AcornVerif.V2.CsluStreamRegimeShiftPart2
public import AcornVerif.V2.CsluStreamRegimeShiftPart3a
public import AcornVerif.V2.CsluStreamRegimeShiftPart3

@[expose] public section

namespace AcornVerif.V2.CsluStreamRegimeShift

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format)
open AcornVerif.Intent.R2A2CapImplementation
  (admit32_of_finite admit32_finite updateBeta32_and_stepSize32_bounds)
open AcornVerif.Intent.R2A2CapImplementation.Internal
  (saturate32_exact ulp32_le_m23 forWire_betaMin forWire_betaMaxBias
    forWire_betaMaxOf_bias forWire_etaOf_bias defaultBetaMin_val etaBias_ln_spec)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.CsluRegimeShift
open AcornVerif.V2.CsluStream

theorem csluWireFactory_rsStream_inr_steps (t1 t2 : Fin 2) :
    let maskAll := ActionMask.all binaryProbeInterface.maxActions
    let pAll0 := rsPercept maskAll Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init rsW 0
    let r1 := Acorn.Cslu.csluWireFactory.step rsW s0 pAll0
    let a0 := r1.1
    let hit1 : Bool := a0 == t1
    let rew1 := if hit1 then Binary32.one else Binary32.one.negate
    let p1 := rsPercept (singletonMask2 (otherFin2 a0)) rew1
    let r2 := Acorn.Cslu.csluWireFactory.step rsW r1.2 p1
    let r3 := Acorn.Cslu.csluWireFactory.step rsW r2.2 pAll0
    let same : Bool := t1 == t2
    let rew3 := if same then Binary32.one else Binary32.one.negate
    let p3 := rsPercept (singletonMask2 t1) rew3
    let p5 := rsPercept (singletonMask2 t1) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step rsW r3.2 p3
    let r5 := Acorn.Cslu.csluWireFactory.step rsW r4.2 p3
    let r6 := Acorn.Cslu.csluWireFactory.step rsW r5.2 p5
    let r7 := Acorn.Cslu.csluWireFactory.step rsW r6.2 pAll0
    let p7 := rsPercept (singletonMask2 t2) Binary32.one
    let r8 := Acorn.Cslu.csluWireFactory.step rsW r7.2 p7
    let p8 := rsPercept (singletonMask2 t2) Binary32.zero
    let r9 := Acorn.Cslu.csluWireFactory.step rsW r8.2 p8
    r3.1 = t1 ∧ r7.1 = t2 ∧ (Acorn.Cslu.csluWireFactory.step rsW r9.2 pAll0).1 = t2 := by
  dsimp only
  let maskAll := ActionMask.all binaryProbeInterface.maxActions
  let pAll0 := rsPercept maskAll Binary32.zero
  obtain ⟨s0, hS0⟩ : ∃ r : Acorn.Cslu.CsluState rsW,
      Acorn.Cslu.csluWireFactory.init rsW 0 = r := ⟨_, rfl⟩
  obtain ⟨a0, s1, hOut0⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s0 pAll0 = (a, r) := ⟨_, _, rfl⟩
  let hit1 : Bool := a0 == t1
  let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
  let p1 : PolyPercept rsW.iface := rsPercept (singletonMask2 (otherFin2 a0)) rew1
  obtain ⟨a1, s2, hOut1⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s1 p1 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a2Out, s3, hOut2⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s2 pAll0 = (a, r) := ⟨_, _, rfl⟩
  have h03 := cslu_rs_step_0_to_3 0 csluSeed0_noExplore2_rs hit1
  dsimp only at h03
  change (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).2
      (rsPercept (singletonMask2 (otherFin2 (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).1)) rew1)).1 = _ ∧
    (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.step rsW (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).2
        (rsPercept (singletonMask2 (otherFin2 (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).1)) rew1)).2 pAll0).1 =
      (if hit1 then (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).1
        else otherFin2 (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).1) ∧
    ∃ pr3, RsCsluState3 0 (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).1 hit1
      (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.step rsW (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).2
          (rsPercept (singletonMask2 (otherFin2 (Acorn.Cslu.csluWireFactory.step rsW
            (Acorn.Cslu.csluWireFactory.init rsW 0) pAll0).1)) rew1)).2 pAll0).2 pr3 at h03
  rw [hS0, hOut0] at h03; dsimp only at h03
  rw [hOut1] at h03; dsimp only at h03
  rw [hOut2] at h03; dsimp only at h03
  obtain ⟨_, hA2Eq, pr3, hSt3⟩ := h03
  have hT1Eq : (if hit1 then a0 else otherFin2 a0) = t1 := by
    dsimp only [hit1]
    rcases cslu_fin2_cases a0 with rfl | rfl <;> rcases cslu_fin2_cases t1 with rfl | rfl <;> rfl
  have hA2T1 : a2Out = t1 := hA2Eq.trans hT1Eq
  let same : Bool := t1 == t2
  let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
  let p3 : PolyPercept rsW.iface := rsPercept (singletonMask2 t1) rew3
  let p5 : PolyPercept rsW.iface := rsPercept (singletonMask2 t1) Binary32.zero
  obtain ⟨a3, s4, hOut3⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s3 p3 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a4, s5, hOut4⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s4 p3 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a5, s6, hOut5⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s5 p5 = (a, r) := ⟨_, _, rfl⟩
  have h36 := cslu_rs_step_3_to_6 hSt3 same
  dsimp only at h36
  rw [hT1Eq] at h36
  change (Acorn.Cslu.csluWireFactory.step rsW s3 p3).1 = t1 ∧
    (Acorn.Cslu.csluWireFactory.step rsW (Acorn.Cslu.csluWireFactory.step rsW s3 p3).2 p3).1 = t1 ∧
    (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW (Acorn.Cslu.csluWireFactory.step rsW s3 p3).2 p3).2
      p5).1 = t1 ∧
    ∃ pr6, RsCsluState6 0 a0 hit1 same
      (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.step rsW (Acorn.Cslu.csluWireFactory.step rsW s3 p3).2 p3).2
        p5).2 pr6 at h36
  rw [hOut3] at h36; dsimp only at h36
  rw [hOut4] at h36; dsimp only at h36
  rw [hOut5] at h36; dsimp only at h36
  obtain ⟨_, _, _, pr6, hSt6⟩ := h36
  have hT2Eq : (if same then (if hit1 then a0 else otherFin2 a0) else
      otherFin2 (if hit1 then a0 else otherFin2 a0)) = t2 := by
    rw [hT1Eq]; dsimp only [same]
    rcases cslu_fin2_cases t1 with rfl | rfl <;> rcases cslu_fin2_cases t2 with rfl | rfl <;> rfl
  obtain ⟨a6Out, s7, hOut6⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s6 pAll0 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨hA6Eq, pr7, hSt7⟩ := rs_stream_step6 hSt6
  change (Acorn.Cslu.csluWireFactory.step rsW s6 pAll0).1 = _ at hA6Eq
  change RsStreamSt7 a0 hit1 same (Acorn.Cslu.csluWireFactory.step rsW s6 pAll0).2 pr7 at hSt7
  rw [hOut6, hT2Eq] at hA6Eq; rw [hOut6] at hSt7; dsimp only at hA6Eq hSt7
  let p7 : PolyPercept rsW.iface := rsPercept (singletonMask2 t2) Binary32.one
  obtain ⟨a7, s8, hOut7⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s7 p7 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨_, pr8, hSt8⟩ := rs_stream_step7 hSt7
  change RsStreamSt8 a0 hit1 same
    (Acorn.Cslu.csluWireFactory.step rsW s7
      (rsPercept (singletonMask2 (if same then (if hit1 then a0 else otherFin2 a0) else
        otherFin2 (if hit1 then a0 else otherFin2 a0))) Binary32.one)).2 pr8 at hSt8
  rw [hT2Eq] at hSt8; change RsStreamSt8 a0 hit1 same
    (Acorn.Cslu.csluWireFactory.step rsW s7 p7).2 pr8 at hSt8
  rw [hOut7] at hSt8; dsimp only at hSt8
  let p8 : PolyPercept rsW.iface := rsPercept (singletonMask2 t2) Binary32.zero
  obtain ⟨a8, s9, hOut8⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s8 p8 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨_, hSt9⟩ := rs_stream_step8 hSt8
  change RsStreamSt9 a0 hit1 same
    (Acorn.Cslu.csluWireFactory.step rsW s8
      (rsPercept (singletonMask2 (if same then (if hit1 then a0 else otherFin2 a0) else
        otherFin2 (if hit1 then a0 else otherFin2 a0))) Binary32.zero)).2 at hSt9
  rw [hT2Eq] at hSt9; change RsStreamSt9 a0 hit1 same
    (Acorn.Cslu.csluWireFactory.step rsW s8 p8).2 at hSt9
  rw [hOut8] at hSt9; dsimp only at hSt9
  have hAct9 : (Acorn.Cslu.csluWireFactory.step rsW s9 pAll0).1 = t2 := by
    have h1 := rs_stream_step9_select hSt9
    change (Acorn.Cslu.csluWireFactory.step rsW s9 pAll0).1 = _ at h1
    rw [hT2Eq] at h1; exact h1
  rw [hS0, hOut0]; dsimp only
  change (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW s1 p1).2 pAll0).1 = t1 ∧
    (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.step rsW
            (Acorn.Cslu.csluWireFactory.step rsW
              (Acorn.Cslu.csluWireFactory.step rsW s1 p1).2 pAll0).2
            p3).2 p3).2 p5).2 pAll0).1 = t2 ∧
    (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.step rsW
            (Acorn.Cslu.csluWireFactory.step rsW
              (Acorn.Cslu.csluWireFactory.step rsW
                (Acorn.Cslu.csluWireFactory.step rsW
                  (Acorn.Cslu.csluWireFactory.step rsW
                    (Acorn.Cslu.csluWireFactory.step rsW s1 p1).2 pAll0).2
                  p3).2 p3).2 p5).2 pAll0).2 p7).2 p8).2 pAll0).1 = t2
  rw [hOut1, hOut2, hOut3, hOut4, hOut5, hOut6, hOut7, hOut8]
  exact ⟨hA2T1, hA6Eq, hAct9⟩

end AcornVerif.V2.CsluStreamRegimeShift
