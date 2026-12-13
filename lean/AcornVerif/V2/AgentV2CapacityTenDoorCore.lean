module

public import AcornAgentV2.Step
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2CapacityMemory

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityTenDoorCore

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap Acorn.V2.Agent
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2CapacityMemory
open AcornVerif.Intent.Frame2Implementation

def v2ValProj10 (m : Acorn.V2.Agent.WireState tenDoorWireInterface)
    (p : PolyPercept tenDoorPolyInterface) :
    Vector Binary32 tenDoorPolyInterface.maxActions.word.toNat :=
  let r := m.r2a2.toState tenDoorWireInterface
  let obs := (encodeObsCosted defaultR2A2CapOps r.cfg p.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps r obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps r obs fwd.1).val
  Vector.ofFn fun a : Fin 10 => getB32 qVals a.val

private theorem tenDoorPercept_empty_obs (rew : Binary32) :
    (tenDoorPolyPercept rew).obs.tokens = [] ∧
      ∀ j : Fin tenDoorWireInterface.iface.maxScalars,
        (tenDoorPolyPercept rew).obs.scalarMask.get j = false :=
  ⟨rfl, fun j => Fin.elim0 j⟩

private theorem r2a2Cap_tenDoor_probe2_bias (seed : UInt64) (hit : Bool) :
    let w := tenDoorWireInterface
    let r0 := r2a2CapWireFactory.init w seed
    let p0 := tenDoorPolyPercept Binary32.zero
    let step0 := r2a2CapWireFactory.step w r0 p0
    let p1 := tenDoorPolyPercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := r2a2CapWireFactory.step w step0.2 p1
    ZeroObsInv w step1.2 ∧
    step1.2.rng = Rng.advance 4 (v2SeedToRng seed) ∧
    step1.2.stepCount = 2 ∧
    getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    ∀ b : Fin 10, b ≠ step0.1 → getB32 step1.2.head.wBias b.val = .zero := by
  dsimp only
  let w := tenDoorWireInterface
  let r0 := r2a2CapWireFactory.init w seed
  let p0 := tenDoorPolyPercept Binary32.zero
  let step0 := r2a2CapWireFactory.step w r0 p0
  let p1 := tenDoorPolyPercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := r2a2CapWireFactory.step w step0.2 p1
  have hInv0 : ZeroObsInv w r0 := r2a2CapInit_zeroObsInv w seed
  have hF0 := r2a2CapInit_fields w seed
  have h0Empty := tenDoorPercept_empty_obs Binary32.zero
  have hStep0 := r2a2CapStep_zeroObs_inv w r0 p0 hInv0
    (by rw [hF0.2.1]; decide) h0Empty.1 h0Empty.2
  have hStep0Eq : step0 = r2a2CapStep w r0 p0 := r2a2CapWireFactory_step_eq w r0 p0
  have hInv1 : ZeroObsInv w step0.2 := hStep0Eq.symm ▸ hStep0.2.1
  have hCnt1 : step0.2.stepCount = 1 := by rw [hStep0Eq, hStep0.2.2.2.1, hF0.2.1]
  have hRng1 : step0.2.rng = Rng.advance 2 (v2SeedToRng seed) := by
    rw [hStep0Eq, hStep0.2.2.1, r2a2CapInit_rng]; rfl
  have hSigHead1 : step0.2.sigmaR = r0.sigmaR ∧ step0.2.head = r0.head := by
    rw [hStep0Eq]; exact hStep0.2.2.2.2.2.1 hF0.2.2.2.2.1
  obtain ⟨pr1, hPr1Eq, hPr1Act, hPr1Q⟩ := hStep0.2.2.2.2.1
  have hPr1' : step0.2.prev = some pr1 := by rw [hStep0Eq]; exact hPr1Eq
  have h1Empty := tenDoorPercept_empty_obs (if hit then Binary32.one else Binary32.one.negate)
  have hStep1 := r2a2CapStep_zeroObs_inv w step0.2 p1 hInv1
    (by rw [hCnt1]; decide) h1Empty.1 h1Empty.2
  have hStep1Eq : step1 = r2a2CapStep w step0.2 p1 := r2a2CapWireFactory_step_eq w step0.2 p1
  have hUpd1 := hStep1.2.2.2.2.2.2 pr1 hPr1'
  have hRng2 : step1.2.rng = Rng.advance 4 (v2SeedToRng seed) := by
    rw [hStep1Eq, hStep1.2.2.1, hRng1, ← Rng.advance_add]
  have hCnt2 : step1.2.stepCount = 2 := by rw [hStep1Eq, hStep1.2.2.2.1, hCnt1]
  have hPrAct : pr1.action = step0.1 :=
    hPr1Act.trans (hStep0.1.symm.trans (congrArg Prod.fst hStep0Eq.symm))
  have hS0Sig : step0.2.sigmaR = .zero := by rw [hSigHead1.1]; exact hF0.2.2.2.1
  have hS0WB : ∀ i, getB32 step0.2.head.wBias i = .zero := fun i => by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.1 i
  have hS0HB : ∀ i, getB32 step0.2.head.hBias i = .zero := fun i => by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 i
  have hS0VB : ∀ i, getB32 step0.2.head.vBias i = .zero := fun i => by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 i
  have hS0BB : getB32 step0.2.head.betaBias pr1.action.val = r2a2BetaBiasInitConst := by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 pr1.action.val pr1.action.isLt
  have hPrQ0 : pr1.qVal = .zero := by rw [hPr1Q]; exact hF0.2.2.2.2.2.2.2.2.1 _
  have hWBA0 : getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
    rw [← hPrAct, hStep1Eq, hUpd1.2.1, hS0Sig, hS0WB, hS0BB, hS0HB, hS0VB, hS0WB, hPrQ0]
    cases hit
    · dsimp only [p1, tenDoorPolyPercept]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact r2a2BiasScalarStep_neg1
    · dsimp only [p1, tenDoorPolyPercept]
      simp only [↓reduceIte]
      exact r2a2BiasScalarStep_pos1
  have hWBOther : ∀ b : Fin 10, b ≠ step0.1 → getB32 step1.2.head.wBias b.val = .zero := by
    intro b hb
    have hNe : b ≠ pr1.action := by rw [hPrAct]; exact hb
    rw [hStep1Eq, (hUpd1.2.2.2.2.2 b hNe).1, hS0WB]
  have hInv2 : ZeroObsInv w step1.2 := by rw [hStep1Eq]; exact hStep1.2.1
  exact ⟨hInv2, hRng2, hCnt2, hWBA0, hWBOther⟩

theorem v2WireFactory_tenDoor_separated (seed : UInt64) (hit : Bool) :
    let m0 := v2WireFactory.init tenDoorWireInterface seed
    let p0 := tenDoorPolyPercept Binary32.zero
    let step0 := v2WireFactory.step tenDoorWireInterface m0 p0
    let p1 := tenDoorPolyPercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := v2WireFactory.step tenDoorWireInterface step0.2 p1
    let vals2 := v2ValProj10 step1.2 p0
    (∀ b : Fin 10, b ≠ step0.1 → vals2.get b = Binary32.zero) ∧
      vals2.get step0.1 = (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
      (step1.2.r2a2.toState tenDoorWireInterface).rng = Rng.advance 4 (v2SeedToRng seed) ∧
      (v2WireFactory.step tenDoorWireInterface step1.2 p0).1 =
        (selectActionRawCosted (w := tenDoorWireInterface) defaultR2A2CapOps
          (Config.forWire tenDoorWireInterface) vals2.toArray
          (ActionMask.all tenDoorPolyInterface.maxActions)
          (Rng.advance 4 (v2SeedToRng seed))).val.1 := by
  dsimp only
  let w := tenDoorWireInterface
  let m0 := v2WireFactory.init w seed
  let r0 := r2a2CapWireFactory.init w seed
  let p0 : PolyPercept w.iface := tenDoorPolyPercept Binary32.zero
  let step0 := v2WireFactory.step w m0 p0
  let rStep0 := r2a2CapWireFactory.step w r0 p0
  let p1 : PolyPercept w.iface :=
    tenDoorPolyPercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := v2WireFactory.step w step0.2 p1
  let rStep1 := r2a2CapWireFactory.step w rStep0.2 p1
  have hE0 := v2WireStep_r2a2_equiv w m0 r0 p0 (v2WireInit_r2a2_equiv w seed)
  have hE1 := v2WireStep_r2a2_equiv w step0.2 rStep0.2 p1 hE0.2
  have hE2 := v2WireStep_r2a2_equiv w step1.2 rStep1.2 p0 hE1.2
  have hB := r2a2Cap_tenDoor_probe2_bias seed hit
  dsimp only at hB
  have hHeadEq : (step1.2.r2a2.toState w).head = rStep1.2.head := hE1.2.2.2.2.2.2.2.2.1
  have hRngEq : (step1.2.r2a2.toState w).rng = Rng.advance 4 (v2SeedToRng seed) :=
    hE1.2.2.2.1.trans hB.2.1
  have hValGet : ∀ a : Fin 10, (v2ValProj10 step1.2 p0).get a =
      getB32 rStep1.2.head.wBias a.val := fun a => by
    unfold v2ValProj10; dsimp only
    change (Vector.ofFn (fun a : Fin 10 => _))[a.val]'a.isLt = _
    rw [Vector.getElem_ofFn]
    have hLin : ∀ i, getB32 (step1.2.r2a2.toState w).head.wLin i = .zero := by
      rw [hHeadEq]; exact hB.1.wLin_zero
    have hNl : ∀ i, getB32 (step1.2.r2a2.toState w).head.wNl i = .zero := by
      rw [hHeadEq]; exact hB.1.wNl_zero
    rw [evalQValues_eq_wBias_of_zero_lin_nl w (step1.2.r2a2.toState w) _ _ hLin hNl a, hHeadEq]
  have hOtherEq : ∀ b : Fin 10, b ≠ step0.1 → (v2ValProj10 step1.2 p0).get b = .zero := by
    intro b hb
    rw [hValGet b]
    exact hB.2.2.2.2 b (hE0.1 ▸ hb)
  have hA0Eq : (v2ValProj10 step1.2 p0).get step0.1 =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
    rw [hValGet step0.1, hE0.1]; exact hB.2.2.2.1
  have hStep2R := r2a2CapStep_zeroObs_inv w rStep1.2 p0 hB.1
    (by rw [hB.2.2.1]; decide) (tenDoorPercept_empty_obs Binary32.zero).1
    (tenDoorPercept_empty_obs Binary32.zero).2
  have hStep2Act : (v2WireFactory.step w step1.2 p0).1 =
      (selectActionRawCosted (w := w) defaultR2A2CapOps (Config.forWire w)
        (v2ValProj10 step1.2 p0).toArray (ActionMask.all tenDoorPolyInterface.maxActions)
        (Rng.advance 4 (v2SeedToRng seed))).val.1 := by
    rw [hE2.1, r2a2CapWireFactory_step_eq, hStep2R.1, hB.1.cfg_eq, hB.2.1]
    have hCongr := selectActionRaw_congr_qVals w (Config.forWire w) rStep1.2.head.wBias
      (v2ValProj10 step1.2 p0).toArray (ActionMask.all tenDoorPolyInterface.maxActions)
      (Rng.advance 4 (v2SeedToRng seed)) (fun a => by
        unfold getB32
        have hSz : a.val < (v2ValProj10 step1.2 p0).toArray.size := by
          rw [Vector.size_toArray]; exact a.isLt
        rw [dite_eq_left hSz]
        exact (hValGet a).symm)
    exact congrArg Prod.fst hCongr
  exact ⟨hOtherEq, hA0Eq, hRngEq, hStep2Act⟩

end AcornVerif.V2.AgentV2CapacityTenDoorCore
