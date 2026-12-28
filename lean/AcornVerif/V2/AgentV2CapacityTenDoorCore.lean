module

public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2CapacityMemory

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityTenDoorCore

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2CapacityMemory
open AcornVerif.Intent.Frame2Implementation

def v2ValProj10 (m : Acorn.V2.Agent.WireState tenDoorWireInterface)
    (p : PolyPercept tenDoorPolyInterface) :
    Vector Binary32 tenDoorPolyInterface.maxActions.word.toNat :=
  let c := m.cslu.toState tenDoorWireInterface
  let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c.cfg)
    c.cfg.baseCfg p.obs).val
  let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps c.cfg c.mem obs).val
  let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps c obs fwdRec.2.2).val
  let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps c obs
    fwdB.1 fwdRec.2.2).val
  Vector.ofFn fun a : Fin 10 => getB32 qVals a.val

private theorem tenDoorPercept_empty_obs (rew : Binary32) :
    (tenDoorPolyPercept rew).obs.tokens = [] ∧
      ∀ j : Fin tenDoorWireInterface.iface.maxScalars,
        (tenDoorPolyPercept rew).obs.scalarMask.get j = false :=
  ⟨rfl, fun j => Fin.elim0 j⟩

theorem v2WireFactory_tenDoor_separated (seed : UInt64) (hit : Bool) :
    let m0 := v2WireFactory.init tenDoorWireInterface seed
    let p0 := tenDoorPolyPercept Binary32.zero
    let step0 := v2WireFactory.step tenDoorWireInterface m0 p0
    let p1 := tenDoorPolyPercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := v2WireFactory.step tenDoorWireInterface step0.2 p1
    let vals2 := v2ValProj10 step1.2 p0
    (∀ b : Fin 10, b ≠ step0.1 →
      (vals2.get b).Finite ∧ |numerical32 (vals2.get b)| ≤ 11 / 1000) ∧
      (vals2.get step0.1).Finite ∧
      |numerical32 (vals2.get step0.1) - (if hit then 1 / 16 else -(1 / 16))| ≤ 11 / 1000 ∧
      (step1.2.cslu.toState tenDoorWireInterface).actRng = Rng.advance 4 (csluSeedToRng seed) ∧
      (v2WireFactory.step tenDoorWireInterface step1.2 p0).1 =
        (selectActionRawCosted (w := tenDoorWireInterface) defaultR2A2CapOps
          (Config.forWire tenDoorWireInterface) vals2.toArray
          (ActionMask.all tenDoorPolyInterface.maxActions)
          (Rng.advance 4 (csluSeedToRng seed))).val.1 := by
  dsimp only
  let w := tenDoorWireInterface
  let m0 := v2WireFactory.init w seed
  let r0 := Acorn.Cslu.csluWireFactory.init w seed
  let p0 : PolyPercept w.iface := tenDoorPolyPercept Binary32.zero
  let step0 := v2WireFactory.step w m0 p0
  let rStep0 := Acorn.Cslu.csluWireFactory.step w r0 p0
  let p1 : PolyPercept w.iface :=
    tenDoorPolyPercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := v2WireFactory.step w step0.2 p1
  let rStep1 := Acorn.Cslu.csluWireFactory.step w rStep0.2 p1
  have hE0 := v2WireStep_cslu_equiv_lt16 w m0 r0 p0 (v2WireInit_cslu_equiv w seed)
    (by rw [v2WireInit_or2_stepIdx]; decide) (by rw [v2WireInit_or3_stepIdx]; decide)
  have hE1 := v2WireStep_cslu_equiv_lt16 w step0.2 rStep0.2 p1 hE0.2.1
    (by rw [hE0.2.2.1, v2WireInit_or2_stepIdx]; decide)
    (by rw [hE0.2.2.2, v2WireInit_or3_stepIdx]; decide)
  have hE2 := v2WireStep_cslu_equiv_lt16 w step1.2 rStep1.2 p0 hE1.2.1
    (by rw [hE1.2.2.1, hE0.2.2.1, v2WireInit_or2_stepIdx]; decide)
    (by rw [hE1.2.2.2, hE0.2.2.2, v2WireInit_or3_stepIdx]; decide)
  have hSep := cslu_probe2_sep w seed p0 p1 hit
    (tenDoorPercept_empty_obs _).1 (tenDoorPercept_empty_obs _).2
    (tenDoorPercept_empty_obs _).1 (tenDoorPercept_empty_obs _).2 rfl
  dsimp only at hSep
  have hRngEq : (step1.2.cslu.toState w).actRng = Rng.advance 4 (csluSeedToRng seed) :=
    hE1.2.1.actRngEq.trans hSep.2.1
  have hQEq := evalQValuesCslu_eq_of_equiv (step1.2.cslu.toState w) rStep1.2 p0 hE1.2.1
  dsimp only at hQEq
  have hValGet : ∀ a : Fin 10, (v2ValProj10 step1.2 p0).get a =
      getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps rStep1.2
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps rStep1.2.cfg)
          rStep1.2.cfg.baseCfg p0.obs).val
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps rStep1.2
          (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps rStep1.2.cfg)
            rStep1.2.cfg.baseCfg p0.obs).val
          (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps rStep1.2.cfg rStep1.2.mem
            (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps rStep1.2.cfg)
              rStep1.2.cfg.baseCfg p0.obs).val).val.2.2).val.1
        (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps rStep1.2.cfg rStep1.2.mem
          (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps rStep1.2.cfg)
            rStep1.2.cfg.baseCfg p0.obs).val).val.2.2).val a.val := fun a => by
    unfold v2ValProj10
    change (Vector.ofFn (fun a : Fin 10 => getB32 _ a.val))[a.val]'a.isLt = _
    rw [Vector.getElem_ofFn]
    exact congrArg (fun q => getB32 q a.val) hQEq
  dsimp only [rStep1, rStep0, r0] at hValGet
  have hOther : ∀ b : Fin 10, b ≠ step0.1 →
      ((v2ValProj10 step1.2 p0).get b).Finite ∧
      |numerical32 ((v2ValProj10 step1.2 p0).get b)| ≤ 11 / 1000 := by
    intro b hb
    have hQ := hSep.2.2.2.2.2.1 b
    rw [← hValGet b] at hQ
    have hWB : getB32 rStep1.2.head.wBias b.val = .zero :=
      hSep.2.2.2.2.1 b (by rw [← hE0.1]; exact hb)
    dsimp only [rStep1, rStep0, r0] at hWB
    rw [hWB, AcornVerif.Intent.CsluImplementation.Internal.zero32_val, sub_zero] at hQ
    exact hQ
  have hA0 : ((v2ValProj10 step1.2 p0).get step0.1).Finite ∧
      |numerical32 ((v2ValProj10 step1.2 p0).get step0.1) -
        (if hit then 1 / 16 else -(1 / 16))| ≤ 11 / 1000 := by
    have hQ := hSep.2.2.2.2.2.1 step0.1
    rw [← hValGet step0.1] at hQ
    have hWB : getB32 rStep1.2.head.wBias step0.1.val =
        (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
      rw [hE0.1]; exact hSep.2.2.2.1
    dsimp only [rStep1, rStep0, r0] at hWB
    rw [hWB] at hQ
    refine ⟨hQ.1, ?_⟩
    cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      have hN : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
      rw [hN] at hQ; exact hQ.2
    · simp only [↓reduceIte] at hQ ⊢
      have hN : numerical32 r2a2BiasPos1Const = 1 / 16 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
      rw [hN] at hQ; exact hQ.2
  have hStep2Act : (v2WireFactory.step w step1.2 p0).1 =
      (selectActionRawCosted (w := w) defaultR2A2CapOps (Config.forWire w)
        (v2ValProj10 step1.2 p0).toArray (ActionMask.all tenDoorPolyInterface.maxActions)
        (Rng.advance 4 (csluSeedToRng seed))).val.1 := by
    rw [hE2.1]
    have hActR := hSep.2.2.2.2.2.2
    have hAvail : p0.available = ActionMask.all tenDoorPolyInterface.maxActions := rfl
    have hSeedRng : Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15) = csluSeedToRng seed := rfl
    rw [hAvail, hSeedRng] at hActR
    refine hActR.trans ?_
    exact congrArg Prod.fst (selectActionRaw_congr_qVals w (Config.forWire w) _
      (v2ValProj10 step1.2 p0).toArray (ActionMask.all tenDoorPolyInterface.maxActions)
      (Rng.advance 4 (csluSeedToRng seed)) fun a => by
        have hR : getB32 (v2ValProj10 step1.2 p0).toArray a.val =
            (v2ValProj10 step1.2 p0).get a := by
          unfold getB32
          have hSz : a.val < (v2ValProj10 step1.2 p0).toArray.size := by
            rw [Vector.size_toArray]; exact a.isLt
          rw [dite_eq_left hSz]; rfl
        rw [hR]
        exact (hValGet a).symm)
  exact ⟨hOther, hA0.1, hA0.2, hRngEq, hStep2Act⟩

end AcornVerif.V2.AgentV2CapacityTenDoorCore
