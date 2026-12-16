module

public import AcornVerif.V2.CsluPerceivingStep5
public import AcornVerif.V2.CsluPerceivingStepsPart3
public import AcornVerif.V2.CsluPerceivingStepsPart6
public import AcornVerif.V2.CsluPerceivingSteps
public import AcornVerif.V2.CsluPerceivingStep4

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open AcornVerif.PolyKernel AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceivingSteps
open AcornVerif.V2.CsluPerceivingStep4
open AcornVerif.V2.CsluPerceivingStep5

theorem csluWireFactory_perceiving_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt 5 csluSeedToRng seed = false)
    (idx : Fin 2 × Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface) :
    (π.invFun (PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx)))
      (wireFactoryPolyAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface seed)
      perceivingProbeStart 5)).val = (perceivingGoalAction idx).val := by
  rcases idx with ⟨t1, hasCue⟩
  let W' : PolyWorld perceivingProbeWireInterface.iface :=
    permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
  change (π.invFun (PolyKernel.actionAt W'
    (wireFactoryPolyAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface seed)
    perceivingProbeStart 5)).val = (perceivingGoalAction (t1, hasCue)).val
  let ag := wireFactoryPolyAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface seed
  have hActEq : ∀ m p, ag.act m p =
      Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface m p :=
    wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory perceivingProbeWireInterface seed
      (Acorn.Cslu.csluWireFactory_legal perceivingProbeWireInterface)
  let p0 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingPlusObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hPer0 : W'.percept perceivingProbeStart = p0 := by
    change permutePolyPercept π (relabelPolyPercept σ p0) = p0
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingPlus,
      permutePolyPercept_perceiving, permuteActionMask_all_eq]
  let r0 : ag.Memory := Acorn.Cslu.csluWireFactory.init perceivingProbeWireInterface seed
  obtain ⟨a0, r1, hOut0⟩ :
      ∃ (a0 : Fin 2) (r1 : Acorn.Cslu.CsluState perceivingProbeWireInterface),
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r0 p0 = (a0, r1) :=
    ⟨_, _, rfl⟩
  have hInv1 : PercInv1 seed a0 r1 := by
    have h := perc_step0 seed
    dsimp (config := { zetaHave := true }) only at h
    change PercInv1 seed
      (Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r0 p0).1
      (Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r0 p0).2 at h
    rw [hOut0] at h; exact h
  let a0Inv : Fin 2 := π.invFun a0
  have hL1 : PolyKernel.loop W' ag perceivingProbeStart 1 = ((1, a0Inv), r1) := by
    change (W'.step perceivingProbeStart (ag.act r0 (W'.percept perceivingProbeStart)).1,
      (ag.act r0 (W'.percept perceivingProbeStart)).2) = _
    rw [hPer0, hActEq, hOut0]; rfl
  let rPos : Bool := decide (a0Inv = t1)
  let rew1 : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  have hRewEq : (if a0Inv = t1 then Binary32.one else perceivingNegOne32) = rew1 := by
    dsimp only [rew1, rPos]
    by_cases h : a0Inv = t1
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  let mkMask (a : Fin 2) : ActionMask perceivingProbeInterface.maxActions := singletonMask2 a
  have hPermMkOth : permuteActionMask π (mkMask (otherFin2 a0Inv)) = mkMask (otherFin2 a0) :=
    perc_permute_singleton_other π a0
  have hPermMkA0 : permuteActionMask π (mkMask a0Inv) = mkMask a0 :=
    (permuteActionMask_singletonMask2 π a0Inv).trans (congrArg mkMask (π.right_inv a0))
  let p1 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingMinusObs (mkMask (otherFin2 a0)) rew1
  have hPer1 : W'.percept (1, a0Inv) = p1 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingMinusObs
      (mkMask (otherFin2 a0Inv))
      (if a0Inv = t1 then Binary32.one else perceivingNegOne32))) = p1
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingMinus,
      permutePolyPercept_perceiving, hPermMkOth, hRewEq]
  obtain ⟨a1, r2, hOut1⟩ :
      ∃ a1 r2, Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r1 p1 = (a1, r2) :=
    ⟨_, _, rfl⟩
  have hStep1 := perc_step1 seed a0 rPos r1 hInv1
  dsimp (config := { zetaHave := true }) only at hStep1
  rw [hOut1] at hStep1
  have hL2 : PolyKernel.loop W' ag perceivingProbeStart 2 = ((2, a0Inv), r2) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 1) = _
    rw [hL1]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer1, hActEq r1 p1, hOut1]; rfl
  let p2 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingEmptyObs (mkMask (otherFin2 a0)) rew1
  have hPer2 : W'.percept (2, a0Inv) = p2 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      (mkMask (otherFin2 a0Inv))
      (if a0Inv = t1 then Binary32.one else perceivingNegOne32))) = p2
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving, hPermMkOth, hRewEq]
  obtain ⟨a2, r3, hOut2⟩ :
      ∃ a2 r3, Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r2 p2 = (a2, r3) :=
    ⟨_, _, rfl⟩
  have hStep2 := perc_step2 seed a0 rPos r2 hStep1.2
  dsimp (config := { zetaHave := true }) only at hStep2
  rw [hOut2] at hStep2
  have hL3 : PolyKernel.loop W' ag perceivingProbeStart 3 = ((3, a0Inv), r3) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 2) = _
    rw [hL2]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer2, hActEq r2 p2, hOut2]; rfl
  let p3 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingEmptyObs (mkMask a0) Binary32.zero
  have hPer3 : W'.percept (3, a0Inv) = p3 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      (mkMask a0Inv) Binary32.zero)) = p3
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving, hPermMkA0]
  obtain ⟨a3, r4, hOut3⟩ :
      ∃ a3 r4, Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r3 p3 = (a3, r4) :=
    ⟨_, _, rfl⟩
  have hStep3 := perc_step3 seed a0 rPos r3 hStep2.2
  dsimp (config := { zetaHave := true }) only at hStep3
  rw [hOut3] at hStep3
  have hL4 : PolyKernel.loop W' ag perceivingProbeStart 4 = ((4, a0Inv), r4) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 3) = _
    rw [hL3]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer3, hActEq r3 p3, hOut3]; rfl
  let p4 : PolyPercept perceivingProbeWireInterface.iface :=
    perceivingProbePercept perceivingEmptyObs (mkMask (otherFin2 a0)) Binary32.zero
  have hPer4 : W'.percept (4, a0Inv) = p4 := by
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      (mkMask (otherFin2 a0Inv)) Binary32.zero)) = p4
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving, hPermMkOth]
  obtain ⟨a4, r5, hOut4⟩ :
      ∃ a4 r5, Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r4 p4 = (a4, r5) :=
    ⟨_, _, rfl⟩
  have hStep4 := perc_step4 seed a0 rPos r4 hStep3.2
  dsimp (config := { zetaHave := true }) only at hStep4
  rw [hOut4] at hStep4
  have hL5 : PolyKernel.loop W' ag perceivingProbeStart 5 = ((5, a0Inv), r5) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 4) = _
    rw [hL4]; unfold PolyKernel.interact; dsimp (config := { zetaHave := true }) only
    rw [hPer4, hActEq r4 p4, hOut4]; rfl
  let p5 : PolyPercept perceivingProbeWireInterface.iface := perceivingProbePercept
    (if hasCue then perceivingMinusObs else perceivingPlusObs)
    (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hPer5 : W'.percept (5, a0Inv) = p5 := by
    change permutePolyPercept π (relabelPolyPercept σ p5) = p5
    rw [relabelPolyPercept_perceiving]
    cases hasCue <;> dsimp only [p5]
    · rw [ite_eq_right Bool.false_ne_true, relabelStructuredObs_perceivingPlus,
        permutePolyPercept_perceiving, permuteActionMask_all_eq]
    · rw [ite_eq_left rfl, relabelStructuredObs_perceivingMinus,
        permutePolyPercept_perceiving, permuteActionMask_all_eq]
  have hAct5 : PolyKernel.actionAt W' ag perceivingProbeStart 5 =
      (Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r5 p5).1 := by
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL5, hPer5, hActEq]
  have hPick5 := perc_step5_picks seed a0 rPos hasCue hNoExp r5 hStep4.2
  dsimp (config := { zetaHave := true }) only at hPick5
  refine (congrArg (fun a : Fin perceivingProbeInterface.maxActions.word.toNat =>
    (π.invFun a).val) (hAct5.trans hPick5)).trans ?_
  have hTF : (true == false) = false := rfl
  have hFT : (false == true) = false := rfl
  cases hR : rPos with
  | true =>
    have hEqT : a0Inv = t1 := of_decide_eq_true hR
    cases hasCue
    · simp only [Bool.not_false, beq_self_eq_true, ↓reduceIte, perceivingGoalAction,
        Bool.false_eq_true]
      exact congrArg Fin.val hEqT
    · simp only [Bool.not_true, hTF, Bool.false_eq_true, ↓reduceIte, perceivingGoalAction]
      rw [perc_actionPerm_other_inv]
      exact congrArg (fun x => (otherFin2 x).val) hEqT
  | false =>
    have hNeT : a0Inv ≠ t1 := of_decide_eq_false hR
    have hOtherT : otherFin2 a0Inv = t1 :=
      (fin2_eq_or_eq_other a0Inv t1).resolve_left hNeT.symm |>.symm
    cases hasCue
    · simp only [Bool.not_false, hFT, Bool.false_eq_true, ↓reduceIte, perceivingGoalAction]
      rw [perc_actionPerm_other_inv]
      exact congrArg Fin.val hOtherT
    · simp only [Bool.not_true, beq_self_eq_true, ↓reduceIte, perceivingGoalAction]
      change a0Inv.val = (otherFin2 t1).val
      rw [← hOtherT, otherFin2_other]

theorem csluSeed0_noExplore5 : seedExploresAt 5 csluSeedToRng 0 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_0]; decide
private theorem csluSeed1_noExplore5 : seedExploresAt 5 csluSeedToRng 1 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_1]; decide
private theorem csluSeed2_noExplore5 : seedExploresAt 5 csluSeedToRng 2 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_2]; decide
private theorem csluSeed3_noExplore5 : seedExploresAt 5 csluSeedToRng 3 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_3]; decide
private theorem csluSeed4_noExplore5 : seedExploresAt 5 csluSeedToRng 4 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_4]; decide
private theorem csluSeed5_noExplore5 : seedExploresAt 5 csluSeedToRng 5 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_5]; decide
private theorem csluSeed6_noExplore5 : seedExploresAt 5 csluSeedToRng 6 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_6]; decide
private theorem csluSeed7_noExplore5 : seedExploresAt 5 csluSeedToRng 7 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_7]; decide
private theorem csluSeed8_noExplore5 : seedExploresAt 5 csluSeedToRng 8 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_8]; decide
private theorem csluSeed9_noExplore5 : seedExploresAt 5 csluSeedToRng 9 = false := by
  unfold seedExploresAt; rw [csluSeedToRng_9]; decide

theorem csluDefaultProbeSeedDist_failProb5_le :
    csluDefaultProbeSeedDist.failProb
      (fun s => seedExploresAt 5 csluSeedToRng s = true) ≤ 1 / 4 := by
  have hAllFalse : ∀ s ∈ csluDefaultProbeSeedDist.support,
      seedExploresAt 5 csluSeedToRng s = false := by
    intro s hs
    have hMem : s ∈ csluDefaultProbeSeedList := by
      have hSupp : csluDefaultProbeSeedSupport = csluDefaultProbeSeedList.toFinset := by decide
      exact List.mem_toFinset.mp (hSupp ▸ hs)
    simp only [csluDefaultProbeSeedList, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact csluSeed0_noExplore5
    · exact csluSeed1_noExplore5
    · exact csluSeed2_noExplore5
    · exact csluSeed3_noExplore5
    · exact csluSeed4_noExplore5
    · exact csluSeed5_noExplore5
    · exact csluSeed6_noExplore5
    · exact csluSeed7_noExplore5
    · exact csluSeed8_noExplore5
    · exact csluSeed9_noExplore5
  have hZero : csluDefaultProbeSeedDist.failProb
      (fun s => seedExploresAt 5 csluSeedToRng s = true) = 0 := by
    rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [hAllFalse s hs]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hZero]; norm_num

theorem csluDefaultProbeSeedDist_expect5_le :
    csluDefaultProbeSeedDist.expect (fun s => if seedExploresAt 5 csluSeedToRng s then 1 else 0) ≤
      1 / 4 := by
  have hEq : csluDefaultProbeSeedDist.expect
        (fun s => if seedExploresAt 5 csluSeedToRng s then (1 : ℚ) else 0) =
      csluDefaultProbeSeedDist.failProb (fun s => seedExploresAt 5 csluSeedToRng s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    by_cases h : seedExploresAt 5 csluSeedToRng s = true
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hEq]; exact csluDefaultProbeSeedDist_failProb5_le

end AcornVerif.V2.CsluPerceiving
