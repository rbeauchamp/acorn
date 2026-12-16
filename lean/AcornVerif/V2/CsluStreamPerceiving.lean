module

public import AcornVerif.V2.CsluStreamPerceivingPart2

@[expose] public section

namespace AcornVerif.V2.CsluStreamPerceiving

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.PortableErrorBase
open AcornVerif.Intent.CsluImplementation (unitAct32_props csluStep32_props
  capScale32_props)
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite admit32_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluStream

theorem csluWireFactory_percStream_inr_steps (t2 : Fin 2) :
    let maskAll := ActionMask.all perceivingProbeInterface.maxActions
    let pE := percPercept perceivingEmptyObs maskAll Binary32.zero
    let r0 := Acorn.Cslu.csluWireFactory.init percW 0
    let s0 := Acorn.Cslu.csluWireFactory.step percW r0 pE
    let s1 := Acorn.Cslu.csluWireFactory.step percW s0.2 pE
    let s2 := Acorn.Cslu.csluWireFactory.step percW s1.2 pE
    let a2 := s2.1
    let rew3 := if a2 == t2 then Binary32.one else Binary32.one.negate
    let p3 := percPercept perceivingEmptyObs (singletonMask2 a2) rew3
    let s3 := Acorn.Cslu.csluWireFactory.step percW s2.2 p3
    let s4 := Acorn.Cslu.csluWireFactory.step percW s3.2 pE
    let p5 := percPercept perceivingEmptyObs (singletonMask2 t2) Binary32.one
    let s5 := Acorn.Cslu.csluWireFactory.step percW s4.2 p5
    s4.1 = t2 ∧ (Acorn.Cslu.csluWireFactory.step percW s5.2 pE).1 = t2 := by
  dsimp only
  let maskAll := ActionMask.all perceivingProbeInterface.maxActions
  let pE := percPercept perceivingEmptyObs maskAll Binary32.zero
  obtain ⟨r0, hR0⟩ : ∃ r : Acorn.Cslu.CsluState percW,
      Acorn.Cslu.csluWireFactory.init percW 0 = r := ⟨_, rfl⟩
  have hF0 := csluInit_fields percW 0; rw [hR0] at hF0
  have hEx0 := csluInit_mem_extra percW 0; rw [hR0] at hEx0
  have hWMem0Init := csluInit_wMem_act2 percW rfl 0; rw [hR0] at hWMem0Init
  let wMem0 := r0.memHead.wMem
  have hWMem0B : ∀ idx, |numerical32 (getB32 wMem0 idx)| ≤ 885 / 10000 := fun idx => by
    have hSz : wMem0.size = 32 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.wMem_size
    by_cases hLt : idx < 32
    · have hA : idx / 16 = 0 ∨ idx / 16 = 1 := by omega
      have hMod : idx % 16 < 16 := Nat.mod_lt _ (by decide)
      have hId : (idx / 16) * 16 + idx % 16 = idx := by omega
      by_cases hEv : (idx % 16) % 2 = 0
      · have hP := hWMem0Init (idx % 16) hMod hEv
        rcases hA with h0 | h1
        · rw [h0] at hId; rw [← hId]; simpa using hP.2.2.1
        · rw [h1] at hId; rw [← hId]; simpa using hP.2.2.2.1
      · have hOdd : (idx % 16) % 2 = 1 := by omega
        have hZ := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.wMem_odd_zero (idx / 16) (idx % 16)
          hMod hOdd
        rw [← hId, hZ.2, abs_zero]; norm_num
    · unfold getB32; rw [dite_eq_right (by omega), zero32_val, abs_zero]; norm_num
  have hZ0 : PercZeroState wMem0 (-48 / 10) r0 :=
    { inv := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      sig := hF0.2.2.2.1
      wBias := fun a => hF0.2.2.2.2.2.2.2.1 a.val
      bBias := fun a => hF0.2.2.2.2.2.2.2.2.2.2.1 a.val a.isLt
      hBias := fun a => hF0.2.2.2.2.2.2.2.2.1 a.val
      vBias := fun a => hF0.2.2.2.2.2.2.2.2.2.1 a.val
      bv := fun i _ => hF0.2.2.2.2.2.2.2.2.2.2.2.1 i
      bg := fun i hi => hF0.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
      hCur := fun i _ => by rw [hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i]; exact isZero32_zero
      wMem := fun _ => rfl
      bMem := fun a i hi => by
        have hAct2 : percW.iface.maxActions.word.toNat = 2 := rfl
        rw [hEx0.2.2 (a.val * 16 + i) (by have := a.isLt; omega)]
        exact ⟨csluBetaMemInitConst_spec.1, by linarith [csluBetaMemInitConst_spec.2.1],
          csluBetaMemInitConst_spec.2.2⟩
      prevZ := fun _ h => by rw [hF0.2.2.2.2.1] at h; cases h }
  obtain ⟨a0, r1, hOut0⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r0 pE = (a, r) := ⟨_, _, rfl⟩
  have hS0 := perc_zero_step wMem0 (-48 / 10) (by norm_num)
    (fun idx => (hWMem0B idx).trans (by norm_num)) r0 hZ0 (by rw [hF0.2.1]; decide) maskAll
  dsimp only at hS0; rw [hOut0] at hS0; dsimp only at hS0
  have hCnt1 : r1.stepCount = 1 := by rw [hS0.2.1, hF0.2.1]
  have hRng1 : r1.actRng = Rng.advance 2 (csluSeedToRng 0) := by
    rw [hS0.2.2.1, hF0.2.2.1]; rfl
  obtain ⟨a1, r2, hOut1⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r1 pE = (a, r) := ⟨_, _, rfl⟩
  have hS1 := perc_zero_step wMem0 (-48 / 10 + 11 / 100) (by norm_num)
    (fun idx => (hWMem0B idx).trans (by norm_num)) r1 hS0.1 (by rw [hCnt1]; decide) maskAll
  dsimp only at hS1; rw [hOut1] at hS1; dsimp only at hS1
  have hCnt2 : r2.stepCount = 2 := by rw [hS1.2.1, hCnt1]
  have hRng2 : r2.actRng = Rng.advance 4 (csluSeedToRng 0) := by
    rw [hS1.2.2.1, hRng1, ← Rng.advance_add]
  obtain ⟨a2, r3, hOut2⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r2 pE = (a, r) := ⟨_, _, rfl⟩
  have hS2 := perc_zero_step wMem0 (-48 / 10 + 11 / 100 + 11 / 100) (by norm_num)
    (fun idx => (hWMem0B idx).trans (by norm_num)) r2 hS1.1 (by rw [hCnt2]; decide) maskAll
  dsimp only at hS2; rw [hOut2] at hS2; dsimp only at hS2
  have hCnt3 : r3.stepCount = 3 := by rw [hS2.2.1, hCnt2]
  have hRng3 : r3.actRng = Rng.advance 6 (csluSeedToRng 0) := by
    rw [hS2.2.2.1, hRng2, ← Rng.advance_add]
  obtain ⟨pr3, hPr3, hPr3A, hPr3Q0, hPr3H0⟩ := hS2.2.2.2
  let rew3 : Binary32 := if (a2 == t2) then Binary32.one else Binary32.one.negate
  let p3 : PolyPercept percW.iface := percPercept perceivingEmptyObs (singletonMask2 a2) rew3
  obtain ⟨a3, r4, hOut3⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r3 p3 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨pr4, hSt4⟩ := perc_inr_step3 wMem0 a2 (a2 == t2) r3 pr3 hWMem0B hS2.1 hCnt3 hRng3
    hPr3 hPr3A hPr3Q0 hPr3H0
  rw [hOut3] at hSt4; dsimp only at hSt4
  obtain ⟨a4, r5, hOut4⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r4 pE = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨hA4Eq, pr5, hSt5⟩ := perc_inr_step4 wMem0 a2 t2 (a2 == t2) rfl r4 pr4 hWMem0B hSt4
  rw [hOut4] at hA4Eq hSt5; dsimp only at hA4Eq hSt5
  let p5 : PolyPercept percW.iface :=
    percPercept perceivingEmptyObs (singletonMask2 t2) Binary32.one
  obtain ⟨a5, r6, hOut5⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r5 p5 = (a, r) := ⟨_, _, rfl⟩
  have hAct6 := perc_inr_step5_6 wMem0 a2 t2 (a2 == t2) rfl r5 pr5 hWMem0B hSt5
  dsimp only at hAct6; rw [hOut5] at hAct6; dsimp only at hAct6
  change (Acorn.Cslu.csluWireFactory.step percW
    (Acorn.Cslu.csluWireFactory.step percW
      (Acorn.Cslu.csluWireFactory.step percW
        (Acorn.Cslu.csluWireFactory.step percW
          (Acorn.Cslu.csluWireFactory.step percW
            (Acorn.Cslu.csluWireFactory.init percW 0) pE).2 pE).2 pE).2
        (percPercept perceivingEmptyObs
          (singletonMask2 (Acorn.Cslu.csluWireFactory.step percW
            (Acorn.Cslu.csluWireFactory.step percW
              (Acorn.Cslu.csluWireFactory.step percW
                (Acorn.Cslu.csluWireFactory.init percW 0) pE).2 pE).2 pE).1)
          (if (Acorn.Cslu.csluWireFactory.step percW
              (Acorn.Cslu.csluWireFactory.step percW
                (Acorn.Cslu.csluWireFactory.step percW
                  (Acorn.Cslu.csluWireFactory.init percW 0) pE).2 pE).2 pE).1 == t2
            then Binary32.one else Binary32.one.negate))).2 pE).1 = t2 ∧ _
  rw [hR0, hOut0, hOut1, hOut2]
  dsimp only
  change (Acorn.Cslu.csluWireFactory.step percW
    (Acorn.Cslu.csluWireFactory.step percW r3 p3).2 pE).1 = t2 ∧
    (Acorn.Cslu.csluWireFactory.step percW
      (Acorn.Cslu.csluWireFactory.step percW
        (Acorn.Cslu.csluWireFactory.step percW
          (Acorn.Cslu.csluWireFactory.step percW r3 p3).2 pE).2 p5).2 pE).1 = t2
  rw [hOut3, hOut4, hOut5]
  exact ⟨hA4Eq, hAct6⟩

end AcornVerif.V2.CsluStreamPerceiving
