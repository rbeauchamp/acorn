module

public import AcornVerif.V2.AgentV2PerceivingFrame2Select

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Dyn

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2PerceivingFrame2Rep
open AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.Intent.Frame2Implementation

theorem perc_singleton_allowed (a x : Fin 2) :
    ((singletonMask2 a : ActionMask perceivingProbeInterface.maxActions).allowed[x] = true) ↔
      x = a := by
  rw [singletonMask2_allowed]; simp

structure PercInv1 (seed : UInt64) (a0 : Fin 2)
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Config.forWire perceivingProbeWireInterface
  rng_eq : s.rng = Rng.advance 2 (v2SeedToRng seed)
  stepCount_eq : s.stepCount = 1
  gtAccrual_zero : s.gtAccrual = .zero
  sigmaR_zero : s.sigmaR = .zero
  valB_zero : ∀ u, getB32 s.sparse.valB u = .zero
  gateB_zero : ∀ u, getB32 s.sparse.gateB u = .zero
  vSp_zero : ∀ u, getB32 s.sparse.vSp u = .zero
  valW_bound : ∀ k, (getB32 s.sparse.valW k).Finite ∧ |numerical32 (getB32 s.sparse.valW k)| ≤ 1 / 4
  gateW_bound : ∀ k,
    (getB32 s.sparse.gateW k).Finite ∧ |numerical32 (getB32 s.sparse.gateW k)| ≤ 1 / 4
  wBias_zero : ∀ i, getB32 s.head.wBias i = .zero
  hBias_zero : ∀ i, getB32 s.head.hBias i = .zero
  vBias_zero : ∀ i, getB32 s.head.vBias i = .zero
  betaBias_init : ∀ i, i < 2 → getB32 s.head.betaBias i = r2a2BetaBiasInitConst
  wLin_zero : ∀ i, getB32 s.head.wLin i = .zero
  hLin_zero : ∀ i, getB32 s.head.hLin i = .zero
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaLin_init : ∀ i, i < 128 → getB32 s.head.betaLin i = r2a2BetaLinInitConst
  wNl_zero : ∀ i, getB32 s.head.wNl i = .zero
  hNl_zero : ∀ i, getB32 s.head.hNl i = .zero
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  betaNl_init : ∀ i, i < 128 → getB32 s.head.betaNl i = r2a2BetaLinInitConst
  sizes : s.head.wBias.size = 2 ∧ s.head.betaBias.size = 2 ∧ s.head.hBias.size = 2 ∧
    s.head.vBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.sparse.valB.size = 64 ∧ s.sparse.gateB.size = 64
  prev_eq : ∃ pr, s.prev = some pr ∧ pr.action = a0 ∧ pr.qVal = .zero ∧
    (∀ i,
      getB32 pr.obs i = if 32 ≤ i ∧ i < 36 then cPos32 else if 48 ≤ i ∧
      i < 52 then cPos32 else .zero) ∧
    (∀ u, u < 64 → (getB32 pr.feats u).Finite ∧ |numerical32 (getB32 pr.feats u)| ≤ percB0 u)

structure PercInv2 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Config.forWire perceivingProbeWireInterface
  rng_eq : s.rng = Rng.advance 4 (v2SeedToRng seed)
  stepCount_eq : s.stepCount = 2
  gtAccrual_zero : s.gtAccrual = .zero
  sigmaR_one : s.sigmaR = Binary32.one
  valB_zero : ∀ u, getB32 s.sparse.valB u = .zero
  gateB_zero : ∀ u, getB32 s.sparse.gateB u = .zero
  vSp_zero : ∀ u, getB32 s.sparse.vSp u = .zero
  valW_bound : ∀ k, (getB32 s.sparse.valW k).Finite ∧ |numerical32 (getB32 s.sparse.valW k)| ≤ 1 / 4
  gateW_bound : ∀ k,
    (getB32 s.sparse.gateW k).Finite ∧ |numerical32 (getB32 s.sparse.gateW k)| ≤ 1 / 4
  wBias_a0 : getB32 s.head.wBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  hBias_a0 : getB32 s.head.hBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  vBias_a0 : getB32 s.head.vBias a0.val = .zero
  wBias_a1 : getB32 s.head.wBias (otherFin2 a0).val = .zero
  hBias_a1 : getB32 s.head.hBias (otherFin2 a0).val = .zero
  vBias_a1 : getB32 s.head.vBias (otherFin2 a0).val = .zero
  betaBias_init : ∀ i, i < 2 → getB32 s.head.betaBias i = r2a2BetaBiasInitConst
  wLin_a0 : ∀ i, i < 64 → getB32 s.head.wLin (a0.val * 64 + i) =
    if 32 ≤ i ∧ i < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero
  wLin_a1 : ∀ i, i < 64 → getB32 s.head.wLin ((otherFin2 a0).val * 64 + i) = .zero
  hLin_a1 : ∀ i, i < 64 → getB32 s.head.hLin ((otherFin2 a0).val * 64 + i) = .zero
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaLin_init : ∀ i, i < 128 → getB32 s.head.betaLin i = r2a2BetaLinInitConst
  wNl_a0 : ∀ u, u < 64 → (getB32 s.head.wNl (a0.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u))| ≤ percB0 u / 500
  wNl_a1 : ∀ u, u < 64 → getB32 s.head.wNl ((otherFin2 a0).val * 64 + u) = .zero
  hNl_a1 : ∀ u, u < 64 → getB32 s.head.hNl ((otherFin2 a0).val * 64 + u) = .zero
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  betaNl_init : ∀ i, i < 128 → getB32 s.head.betaNl i = r2a2BetaLinInitConst
  sizes : s.head.wBias.size = 2 ∧ s.head.betaBias.size = 2 ∧ s.head.hBias.size = 2 ∧
    s.head.vBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.sparse.valB.size = 64 ∧ s.sparse.gateB.size = 64
  prev_eq : ∃ pr, s.prev = some pr ∧ pr.action = otherFin2 a0 ∧ pr.qVal = .zero ∧
    (∀ i,
      getB32 pr.obs i = if 32 ≤ i ∧ i < 36 then cNeg32 else if 48 ≤ i ∧
      i < 52 then cPos32 else .zero) ∧
    (∀ u, u < 64 → (getB32 pr.feats u).Finite ∧ |numerical32 (getB32 pr.feats u)| ≤ percB0 u)

structure PercInv3 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Config.forWire perceivingProbeWireInterface
  rng_eq : s.rng = Rng.advance 6 (v2SeedToRng seed)
  stepCount_eq : s.stepCount = 3
  gtAccrual_zero : s.gtAccrual = .zero
  sigmaR_one : s.sigmaR = Binary32.one
  valB_zero : ∀ u, getB32 s.sparse.valB u = .zero
  gateB_zero : ∀ u, getB32 s.sparse.gateB u = .zero
  vSp_zero : ∀ u, getB32 s.sparse.vSp u = .zero
  valW_bound : ∀ k, (getB32 s.sparse.valW k).Finite ∧ |numerical32 (getB32 s.sparse.valW k)| ≤ 1 / 4
  gateW_bound : ∀ k,
    (getB32 s.sparse.gateW k).Finite ∧ |numerical32 (getB32 s.sparse.gateW k)| ≤ 1 / 4
  wBias_a0 : getB32 s.head.wBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  hBias_a0 : getB32 s.head.hBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  vBias_a0 : getB32 s.head.vBias a0.val = .zero
  wBias_a1 : getB32 s.head.wBias (otherFin2 a0).val =
    if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  hBias_a1 : getB32 s.head.hBias (otherFin2 a0).val =
    if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  vBias_a1 : getB32 s.head.vBias (otherFin2 a0).val = .zero
  betaBias_init : ∀ i, i < 2 → getB32 s.head.betaBias i = r2a2BetaBiasInitConst
  wLin_a0 : ∀ i, i < 64 → getB32 s.head.wLin (a0.val * 64 + i) =
    if 32 ≤ i ∧ i < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero
  wLin_a1 : ∀ i, i < 64 → getB32 s.head.wLin ((otherFin2 a0).val * 64 + i) =
    if 32 ≤ i ∧ i < 36 then (if rPos then wStepM else wStepP)
    else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaLin_init : ∀ i, i < 128 → getB32 s.head.betaLin i = r2a2BetaLinInitConst
  wNl_bound : ∀ a : Fin 2, ∀ u, u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a.val * 64 + u))| ≤ percB0 u / 500
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  betaNl_init : ∀ i, i < 128 → getB32 s.head.betaNl i = r2a2BetaLinInitConst
  sizes : s.head.wBias.size = 2 ∧ s.head.betaBias.size = 2 ∧ s.head.hBias.size = 2 ∧
    s.head.vBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.sparse.valB.size = 64 ∧ s.sparse.gateB.size = 64
  prev_eq : ∃ pr, s.prev = some pr ∧ pr.action = otherFin2 a0 ∧ pr.qVal = .zero ∧
    (∀ i, getB32 pr.obs i = .zero) ∧ (∀ u, getB32 pr.feats u = .zero) ∧
    (∀ u, getB32 pr.pPre u = .zero) ∧ (∀ u, getB32 pr.qPre u = .zero)

structure PercInv4 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Config.forWire perceivingProbeWireInterface
  rng_eq : s.rng = Rng.advance 8 (v2SeedToRng seed)
  stepCount_eq : s.stepCount = 4
  gtAccrual_zero : s.gtAccrual = .zero
  sigmaR_one : s.sigmaR = Binary32.one
  valB_bound : ∀ u, (getB32 s.sparse.valB u).Finite ∧
    (u % 2 = 0 → getB32 s.sparse.valB u = .zero) ∧
      |numerical32 (getB32 s.sparse.valB u)| ≤ 96 / 10000
  gateB_bound : ∀ u, (getB32 s.sparse.gateB u).Finite ∧
    (u % 2 = 0 → getB32 s.sparse.gateB u = .zero) ∧
      |numerical32 (getB32 s.sparse.gateB u)| ≤ 96 / 10000
  vSp_even : ∀ u, u % 2 = 0 → getB32 s.sparse.vSp u = .zero
  valW_bound : ∀ k, (getB32 s.sparse.valW k).Finite ∧ |numerical32 (getB32 s.sparse.valW k)| ≤ 1 / 4
  gateW_bound : ∀ k,
    (getB32 s.sparse.gateW k).Finite ∧ |numerical32 (getB32 s.sparse.gateW k)| ≤ 1 / 4
  wBias_a0 : getB32 s.head.wBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  betaBias_a0 : getB32 s.head.betaBias a0.val = r2a2BetaBiasInitConst
  wBias_a1 : getB32 s.head.wBias (otherFin2 a0).val = if rPos then s3pWBias else s3mWBias
  wLin_a0 : ∀ i, i < 64 → getB32 s.head.wLin (a0.val * 64 + i) =
    if 32 ≤ i ∧ i < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero
  wLin_a1 : ∀ i, i < 64 → getB32 s.head.wLin ((otherFin2 a0).val * 64 + i) =
    if 32 ≤ i ∧ i < 36 then (if rPos then wStepM else wStepP)
    else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaLin_init : ∀ i, i < 128 → getB32 s.head.betaLin i = r2a2BetaLinInitConst
  wNl_bound : ∀ a : Fin 2, ∀ u, u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a.val * 64 + u))| ≤ percB0 u / 500
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  betaNl_init : ∀ i, i < 128 → getB32 s.head.betaNl i = r2a2BetaLinInitConst
  sizes : s.head.wBias.size = 2 ∧ s.head.betaBias.size = 2 ∧ s.head.hBias.size = 2 ∧
    s.head.vBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.sparse.valB.size = 64 ∧ s.sparse.gateB.size = 64
  prev_eq : ∃ pr, s.prev = some pr ∧ pr.action = a0 ∧
    pr.qVal = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    (∀ i, getB32 pr.obs i = .zero) ∧ (∀ u, getB32 pr.feats u = .zero) ∧
    (∀ u, getB32 pr.pPre u = .zero) ∧ (∀ u, getB32 pr.qPre u = .zero)

structure PercInv5 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Config.forWire perceivingProbeWireInterface
  rng_eq : s.rng = Rng.advance 10 (v2SeedToRng seed)
  valB_bound : ∀ u, (getB32 s.sparse.valB u).Finite ∧
    (u % 2 = 0 → getB32 s.sparse.valB u = .zero) ∧
      |numerical32 (getB32 s.sparse.valB u)| ≤ 192 / 10000
  gateB_bound : ∀ u, (getB32 s.sparse.gateB u).Finite ∧
    (u % 2 = 0 → getB32 s.sparse.gateB u = .zero) ∧
      |numerical32 (getB32 s.sparse.gateB u)| ≤ 192 / 10000
  valW_bound : ∀ k, (getB32 s.sparse.valW k).Finite ∧ |numerical32 (getB32 s.sparse.valW k)| ≤ 1 / 4
  gateW_bound : ∀ k,
    (getB32 s.sparse.gateW k).Finite ∧ |numerical32 (getB32 s.sparse.gateW k)| ≤ 1 / 4
  wBias_a0 : (getB32 s.head.wBias a0.val).Finite ∧
    |numerical32 (getB32 s.head.wBias a0.val) - (if rPos then 1 / 16 else -(1 / 16))| ≤ 1 / 4000
  wBias_a1 : getB32 s.head.wBias (otherFin2 a0).val = if rPos then s3pWBias else s3mWBias
  wLin_a0 : ∀ i, i < 64 → getB32 s.head.wLin (a0.val * 64 + i) =
    if 32 ≤ i ∧ i < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero
  wLin_a1 : ∀ i, i < 64 → getB32 s.head.wLin ((otherFin2 a0).val * 64 + i) =
    if 32 ≤ i ∧ i < 36 then (if rPos then wStepM else wStepP)
    else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero
  wNl_bound : ∀ a : Fin 2, ∀ u, u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a.val * 64 + u))| ≤ percB0 u / 500

theorem fin2_idx_split (a0 : Fin 2) (i : Nat) (hi : i < 128) :
    (∃ k, k < 64 ∧ i = a0.val * 64 + k) ∨ (∃ k, k < 64 ∧ i = (otherFin2 a0).val * 64 + k) := by
  rcases a0 with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · by_cases h64 : i < 64
    · exact Or.inl ⟨i, h64, by simp⟩
    · exact Or.inr ⟨i - 64, by omega, by simp [otherFin2]; omega⟩
  · by_cases h64 : i < 64
    · exact Or.inr ⟨i, h64, by simp [otherFin2]⟩
    · exact Or.inl ⟨i - 64, by omega, by simp; omega⟩

private theorem fin2_block_disjoint (a0 : Fin 2) (k : Nat) (hk : k < 64) :
    a0.val * 64 + k < (otherFin2 a0).val * 64 ∨ (otherFin2 a0).val * 64 + 64 ≤ a0.val * 64 + k := by
  rcases a0 with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · left
    change 0 * 64 + k < (otherFin2 ⟨0, by decide⟩).val * 64
    have hO : (otherFin2 ⟨0, by decide⟩).val = 1 := rfl
    rw [hO]; omega
  · right
    change (otherFin2 ⟨1, by decide⟩).val * 64 + 64 ≤ 1 * 64 + k
    have hO : (otherFin2 ⟨1, by decide⟩).val = 0 := rfl
    rw [hO]; omega

theorem r2a2Step_unfold_perc
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeWireInterface.iface)
    (act : Fin perceivingProbeWireInterface.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Rng.Xoshiro256)
    (hAct : (selectActionRawCosted defaultR2A2CapOps s.cfg
      (evalQValuesCosted defaultR2A2CapOps s
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val
        (forwardBankCosted defaultR2A2CapOps s
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val).val.1).val
      p.available s.rng).val.1 = act)
    (hRng : (selectActionRawCosted defaultR2A2CapOps s.cfg
      (evalQValuesCosted defaultR2A2CapOps s
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val
        (forwardBankCosted defaultR2A2CapOps s
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val).val.1).val
      p.available s.rng).val.2 = rng1)
    (hQ : getB32 (evalQValuesCosted defaultR2A2CapOps s
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val
        (forwardBankCosted defaultR2A2CapOps s
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val).val.1).val
      act.val = qAct) :
    let obs := (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val
    let fwd := (forwardBankCosted defaultR2A2CapOps s obs).val
    r2a2CapWireFactory.step perceivingProbeWireInterface s p =
      (act, { (stepCoreUpdateCosted defaultR2A2CapOps perceivingProbeWireInterface s
        obs fwd.1 fwd.2.1 fwd.2.2 act qAct rng1
        (admitOp defaultR2A2CapOps p.reward)).val.2 with cfg := s.cfg }) := by
  let w := perceivingProbeWireInterface
  set obs := (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val
  set fwd := (forwardBankCosted defaultR2A2CapOps s obs).val
  set qVals := (evalQValuesCosted defaultR2A2CapOps s obs fwd.1).val
  have hLegRaw : p.available.allowed[(selectActionRawCosted defaultR2A2CapOps s.cfg qVals
      p.available s.rng).val.1] = true :=
    selectActionRaw_legal w s.cfg qVals p.available s.rng
  have hLegAct : p.available.allowed[act] = true :=
    Eq.mp (congrArg (fun x => p.available.allowed[x] = true) hAct) hLegRaw
  have hCoreEq : (stepCoreCosted defaultR2A2CapOps w s p.obs p.available
      (admitOp defaultR2A2CapOps p.reward)).val =
      (stepCoreUpdateCosted defaultR2A2CapOps w s obs fwd.1 fwd.2.1 fwd.2.2 act qAct rng1
        (admitOp defaultR2A2CapOps p.reward)).val := by
    unfold stepCoreCosted
    simp only [costedBind_val]
    rw [CostedWith.ite_val, ite_eq_left hLegRaw, CostedWith.pure_val]
    rw [hAct, hRng, hQ]
  have hStepAct : (stepCoreUpdateCosted defaultR2A2CapOps w s obs fwd.1 fwd.2.1 fwd.2.2
      act qAct rng1 (admitOp defaultR2A2CapOps p.reward)).val.1 = act := by
    unfold stepCoreUpdateCosted; simp only [costedBind_val, CostedWith.op_val]
  rw [r2a2CapWireFactory_step_eq, r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
  have hCongr := congrArg (fun res : Fin w.iface.maxActions.word.toNat ×
      Acorn.R2A2Cap.AgentState w =>
    (if p.available.allowed[res.1] = true then res.1 else p.available.firstLegal,
      { res.2 with cfg := s.cfg })) hCoreEq
  refine hCongr.trans ?_
  have hLegStep : p.available.allowed[(stepCoreUpdateCosted defaultR2A2CapOps w s obs fwd.1
      fwd.2.1 fwd.2.2 act qAct rng1 (admitOp defaultR2A2CapOps p.reward)).val.1] = true :=
    Eq.mp (congrArg (fun x => p.available.allowed[x] = true) hStepAct.symm) hLegAct
  rw [ite_eq_left hLegStep, hStepAct]

theorem updateHeadBetas_lin_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    (updateHeadBetasCosted defaultR2A2CapOps s pr td).val.lin =
      (updateBlockBetasCosted defaultR2A2CapOps s.cfg .linear s.cfg.obsDim
        (pr.action.val * s.cfg.obsDim) td pr.obs
        s.head.betaLin s.head.hLin s.head.vLin).val := by
  unfold updateHeadBetasCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateHeadBetas_nl_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    (updateHeadBetasCosted defaultR2A2CapOps s pr td).val.nl =
      (updateBlockBetasCosted defaultR2A2CapOps s.cfg .nonlinear s.cfg.bankSize
        (pr.action.val * s.cfg.bankSize) td pr.feats
        s.head.betaNl s.head.hNl s.head.vNl).val := by
  unfold updateHeadBetasCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateHeadBetas_bBiasNew_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    (updateHeadBetasCosted defaultR2A2CapOps s pr td).val.bBiasNew =
      let p := computeDb defaultR2A2CapOps s.cfg td Binary32.one
        (getB32 s.head.hBias pr.action.val) (getB32 s.head.vBias pr.action.val)
      let b0 := updateBetaOp defaultR2A2CapOps s.cfg .bias
        (getB32 s.head.betaBias pr.action.val) p.2
      let a0s := stepSizeOp defaultR2A2CapOps b0
      if s.cfg.etaBias.less a0s then
        let sc := admitOp defaultR2A2CapOps (s.cfg.etaBias.div a0s)
        updateBetaOp defaultR2A2CapOps s.cfg .bias b0 (admitOp defaultR2A2CapOps (Portable.ln sc))
      else b0 := by
  unfold updateHeadBetasCosted
  simp only [costedBind_val, CostedWith.op_val]
  split <;> rfl

theorem updateHeadBetas_vBiasNew_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    (updateHeadBetasCosted defaultR2A2CapOps s pr td).val.vBiasNew =
      (computeDb defaultR2A2CapOps s.cfg td Binary32.one
        (getB32 s.head.hBias pr.action.val) (getB32 s.head.vBias pr.action.val)).1 := by
  unfold updateHeadBetasCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateHeadBetas_effABias_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    (updateHeadBetasCosted defaultR2A2CapOps s pr td).val.effABias =
      let p := computeDb defaultR2A2CapOps s.cfg td Binary32.one
        (getB32 s.head.hBias pr.action.val) (getB32 s.head.vBias pr.action.val)
      let b0 := updateBetaOp defaultR2A2CapOps s.cfg .bias
        (getB32 s.head.betaBias pr.action.val) p.2
      let a0s := stepSizeOp defaultR2A2CapOps b0
      if s.cfg.etaBias.less a0s then
        let sc := admitOp defaultR2A2CapOps (s.cfg.etaBias.div a0s)
        admitOp defaultR2A2CapOps (a0s.mul sc)
      else a0s := by
  unfold updateHeadBetasCosted
  simp only [costedBind_val, CostedWith.op_val]
  split <;> rfl

theorem updateReadoutWeights_hLin_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.hLin =
      (updateWeightSliceCosted defaultR2A2CapOps s.cfg.weightBound.negate s.cfg.weightBound
        td upd.lin.2.2.1 s.cfg.obsDim (pr.action.val * s.cfg.obsDim) pr.obs
        s.head.wLin upd.lin.1 s.head.hLin).val.2 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_hNl_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.hNl =
      (updateWeightSliceCosted defaultR2A2CapOps s.cfg.weightBound.negate s.cfg.weightBound
        td upd.nl.2.2.1 s.cfg.bankSize (pr.action.val * s.cfg.bankSize) pr.feats
        s.head.wNl upd.nl.1 s.head.hNl).val.2 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_hBias_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.hBias =
      setB32 s.head.hBias pr.action.val
        ((((getB32 s.head.hBias pr.action.val).mul
            (clampNonnegOp defaultR2A2CapOps (Binary32.one.sub upd.effABias))).add
          (upd.effABias.mul td)).saturate s.cfg.weightBound.negate s.cfg.weightBound) := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_vBias_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.vBias =
      setB32 s.head.vBias pr.action.val upd.vBiasNew := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_wLin_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.wLin =
      (updateWeightSliceCosted defaultR2A2CapOps s.cfg.weightBound.negate s.cfg.weightBound
        td upd.lin.2.2.1 s.cfg.obsDim (pr.action.val * s.cfg.obsDim) pr.obs
        s.head.wLin upd.lin.1 s.head.hLin).val.1 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_wNl_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.wNl =
      (updateWeightSliceCosted defaultR2A2CapOps s.cfg.weightBound.negate s.cfg.weightBound
        td upd.nl.2.2.1 s.cfg.bankSize (pr.action.val * s.cfg.bankSize) pr.feats
        s.head.wNl upd.nl.1 s.head.hNl).val.1 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_wBias_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.wBias =
      setB32 s.head.wBias pr.action.val
        (((getB32 s.head.wBias pr.action.val).add (upd.effABias.mul td)).saturate
          s.cfg.weightBound.negate s.cfg.weightBound) := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_betaBias_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.betaBias =
      setB32 s.head.betaBias pr.action.val upd.bBiasNew := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_betaLin_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.betaLin = upd.lin.2.1 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_vLin_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.vLin = upd.lin.2.2.2 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_betaNl_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.betaNl = upd.nl.2.1 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_vNl_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val.vNl = upd.nl.2.2.2 := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem updateReadoutWeights_bias_sizes_eq (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (upd : HeadBetaUpdates) :
    let hd := (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val
    hd.wBias.size = s.head.wBias.size ∧ hd.betaBias.size = s.head.betaBias.size ∧
      hd.hBias.size = s.head.hBias.size ∧ hd.vBias.size = s.head.vBias.size := by
  unfold updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val, setB32_size_eq, and_self]

theorem perc_applyRewNorm_eq (sigmaR rew : Binary32) :
    applyRewNorm defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface) sigmaR rew =
      (if (abs32 rew == .zero) = true then (sigmaR, .zero)
       else
         let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
           sigmaR (abs32 rew)
         (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rew sigmaR')) := by
  unfold applyRewNorm; dsimp (config := { zetaHave := true }) only
  rw [cfgForWire_lambdaV, cfgForWire_oneMinusLambdaV, cfgForWire_normMin]

theorem perc_applyRewNorm_zero :
    applyRewNorm defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
      Binary32.one (admitOp defaultR2A2CapOps Binary32.zero) = (Binary32.one, .zero) := by
  rw [perc_applyRewNorm_eq]; decide

private theorem perc_computeDb_eq (td x h v : Binary32) :
    computeDb defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface) td x h v =
      (if (abs32 x == .zero) = true then (v, .zero)
       else
         let g := admitOp defaultR2A2CapOps ((td.mul x).mul h)
         let vn := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
           v (abs32 g)
         let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vn
         let lin := admitOp defaultR2A2CapOps (defaultMetaStep.mul u)
         let ito := admitOp defaultR2A2CapOps (defaultItoKappa.mul (lin.mul lin))
         (vn, admitOp defaultR2A2CapOps (lin.sub ito))) := by
  unfold computeDb; dsimp (config := { zetaHave := true }) only
  rw [cfgForWire_lambdaV, cfgForWire_oneMinusLambdaV,
    cfgForWire_normMin, cfgForWire_metaStep, cfgForWire_itoKappa]

theorem perc_updateBetaBias_eq (b db : Binary32) :
    updateBetaOp defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface) .bias b db =
      ((admit32 b).add (admit32 db)).saturate defaultBetaMin r2a2BetaBiasMaxConst := by
  unfold updateBetaOp defaultR2A2CapOps updateBeta32 Config.betaMaxOf; dsimp only
  rw [cfgForWire_betaMin, cfgForWire_betaMaxBias]

private theorem perc_applyRewNorm_unit_zero (rPos : Bool) :
    let td := if rPos then Binary32.one else perceivingNegOne32
    applyRewNorm defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface) .zero td =
      (Binary32.one, td) := by
  dsimp only; rw [perc_applyRewNorm_eq]; cases rPos <;> decide +kernel

private theorem perc_applyRewNorm_unit_one (rPos : Bool) :
    let td := if rPos then Binary32.one else perceivingNegOne32
    applyRewNorm defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface) Binary32.one td =
      (Binary32.one, td) := by
  dsimp only; rw [perc_applyRewNorm_eq]; cases rPos <;> decide +kernel

private theorem perc_td_unit_eq (rPos : Bool) :
    let td := if rPos then Binary32.one else perceivingNegOne32
    (td.add ((defaultGamma.mul .zero).sub .zero)).project ⟨0x43800000⟩ = td := by
  cases rPos <;> decide +kernel

private theorem perc_admit_unit (rPos : Bool) :
    admitOp defaultR2A2CapOps (if rPos then Binary32.one else perceivingNegOne32) =
      if rPos then Binary32.one else perceivingNegOne32 := by
  cases rPos <;> decide +kernel

private theorem perc_bias1_w_eval (rPos : Bool) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let r : Binary32 := if rPos then Binary32.one else perceivingNegOne32
    let p := computeDb defaultR2A2CapOps cfg r Binary32.one .zero .zero
    let b0 := updateBetaOp defaultR2A2CapOps cfg .bias r2a2BetaBiasInitConst p.2
    let a0s := stepSizeOp defaultR2A2CapOps b0
    let eff := if cfg.etaBias.less a0s then
      let sc := admitOp defaultR2A2CapOps (cfg.etaBias.div a0s)
      admitOp defaultR2A2CapOps (a0s.mul sc)
      else a0s
    (Binary32.zero.add (eff.mul r)).saturate cfg.weightBound.negate cfg.weightBound =
      if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const := by
  dsimp only
  rw [perc_computeDb_eq, perc_updateBetaBias_eq, cfgForWire_etaBias, cfgForWire_weightBound]
  cases rPos <;> decide +kernel

private theorem perc_bias1_h_eval (rPos : Bool) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let r : Binary32 := if rPos then Binary32.one else perceivingNegOne32
    let p := computeDb defaultR2A2CapOps cfg r Binary32.one .zero .zero
    let b0 := updateBetaOp defaultR2A2CapOps cfg .bias r2a2BetaBiasInitConst p.2
    let a0s := stepSizeOp defaultR2A2CapOps b0
    let eff := if cfg.etaBias.less a0s then
      let sc := admitOp defaultR2A2CapOps (cfg.etaBias.div a0s)
      admitOp defaultR2A2CapOps (a0s.mul sc)
      else a0s
    ((Binary32.zero.mul (clampNonnegOp defaultR2A2CapOps (Binary32.one.sub eff))).add
        (eff.mul r)).saturate cfg.weightBound.negate cfg.weightBound =
      if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const := by
  dsimp only
  rw [perc_computeDb_eq, perc_updateBetaBias_eq, cfgForWire_etaBias, cfgForWire_weightBound]
  cases rPos <;> decide +kernel

private theorem perc_bias1_v_eval (rPos : Bool) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let r : Binary32 := if rPos then Binary32.one else perceivingNegOne32
    (computeDb defaultR2A2CapOps cfg r Binary32.one .zero .zero).1 = .zero := by
  dsimp only; rw [perc_computeDb_eq]; cases rPos <;> decide +kernel

private theorem perc_bias1_b_eval (rPos : Bool) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let r : Binary32 := if rPos then Binary32.one else perceivingNegOne32
    let p := computeDb defaultR2A2CapOps cfg r Binary32.one .zero .zero
    let b0 := updateBetaOp defaultR2A2CapOps cfg .bias r2a2BetaBiasInitConst p.2
    let a0s := stepSizeOp defaultR2A2CapOps b0
    (if cfg.etaBias.less a0s then
      let sc := admitOp defaultR2A2CapOps (cfg.etaBias.div a0s)
      updateBetaOp defaultR2A2CapOps cfg .bias b0 (admitOp defaultR2A2CapOps (Portable.ln sc))
      else b0) = r2a2BetaBiasInitConst := by
  dsimp only
  rw [perc_computeDb_eq, perc_updateBetaBias_eq, perc_updateBetaBias_eq, cfgForWire_etaBias]
  cases rPos <;> decide +kernel

private theorem perc_bias1_from_zeros (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (pr : PrevRecord perceivingProbeWireInterface.iface.maxActions.word.toNat)
    (a : Fin 2) (rPos : Bool)
    (hCfg : s.cfg = Config.forWire perceivingProbeWireInterface) (hAct : pr.action = a)
    (hW : getB32 s.head.wBias a.val = .zero) (hH : getB32 s.head.hBias a.val = .zero)
    (hV : getB32 s.head.vBias a.val = .zero)
    (hB : getB32 s.head.betaBias a.val = r2a2BetaBiasInitConst)
    (hSzW : s.head.wBias.size = 2) (hSzB : s.head.betaBias.size = 2)
    (hSzH : s.head.hBias.size = 2) (hSzV : s.head.vBias.size = 2) :
    let td : Binary32 := if rPos then Binary32.one else perceivingNegOne32
    let upd := (updateHeadBetasCosted defaultR2A2CapOps s pr td).val
    let hd := (updateReadoutWeightsCosted defaultR2A2CapOps s pr td upd).val
    getB32 hd.wBias a.val = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    getB32 hd.hBias a.val = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    getB32 hd.vBias a.val = .zero ∧
    getB32 hd.betaBias a.val = r2a2BetaBiasInitConst := by
  dsimp only
  let td : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  set upd := (updateHeadBetasCosted defaultR2A2CapOps s pr td).val
  have hEff : upd.effABias =
      (let cfg := Config.forWire perceivingProbeWireInterface
       let p := computeDb defaultR2A2CapOps cfg td Binary32.one .zero .zero
       let b0 := updateBetaOp defaultR2A2CapOps cfg .bias r2a2BetaBiasInitConst p.2
       let a0s := stepSizeOp defaultR2A2CapOps b0
       if cfg.etaBias.less a0s then
         let sc := admitOp defaultR2A2CapOps (cfg.etaBias.div a0s)
         admitOp defaultR2A2CapOps (a0s.mul sc)
       else a0s) := by
    dsimp only [upd]; rw [updateHeadBetas_effABias_eq, hCfg, hAct, hH, hV, hB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [updateReadoutWeights_wBias_eq, hCfg, hAct,
      getB32_setB32_eq _ _ _ (by rw [hSzW]; exact a.isLt), hW, hEff]
    exact perc_bias1_w_eval rPos
  · rw [updateReadoutWeights_hBias_eq, hCfg, hAct,
      getB32_setB32_eq _ _ _ (by rw [hSzH]; exact a.isLt), hH, hEff]
    exact perc_bias1_h_eval rPos
  · rw [updateReadoutWeights_vBias_eq, hAct,
      getB32_setB32_eq _ _ _ (by rw [hSzV]; exact a.isLt)]
    dsimp only [upd]; rw [updateHeadBetas_vBiasNew_eq, hCfg, hAct, hH, hV]
    exact perc_bias1_v_eval rPos
  · rw [updateReadoutWeights_betaBias_eq, hAct,
      getB32_setB32_eq _ _ _ (by rw [hSzB]; exact a.isLt)]
    dsimp only [upd]; rw [updateHeadBetas_bBiasNew_eq, hCfg, hAct, hH, hV, hB]
    exact perc_bias1_b_eval rPos

private theorem updateWeightSlice_out_h (td : Binary32) (base : Nat)
    (xs ws bs hs : Array Binary32) (j : Nat) (hj : j < base ∨ base + 64 ≤ j) :
    getB32 (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate defaultWeightBound
      td Binary32.one 64 base xs ws bs hs).val.2 j = getB32 hs j := by
  unfold updateWeightSliceCosted; rw [foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  have hRec : ∀ rem i (wA hA : Array Binary32), i + rem = 64 → getB32 hA j = getB32 hs j →
      getB32 (foldNatRec rem i (wA, hA) (fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let ai :=
          admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps (getB32 bs idx)).mul
          Binary32.one)
        let step := (ai.mul td).mul xi
        let wNew :=
          ((getB32 p.1 idx).add step).saturate defaultWeightBound.negate defaultWeightBound
        let decay := clampNonnegOp defaultR2A2CapOps (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew :=
          (((getB32 p.2 idx).mul decay).add step).saturate defaultWeightBound.negate
          defaultWeightBound
        (setB32 p.1 idx wNew, setB32 p.2 idx hNew))).2 j = getB32 hs j := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ h; exact h
    | succ rem ih =>
      intro i wA hA hSum h; unfold foldNatRec; dsimp only
      exact ih (i + 1) _ _ (by omega) (by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact h)
  exact hRec 64 0 ws hs rfl rfl

private def td3Val (rPos : Bool) : Binary32 :=
  if rPos then ⟨0x3d733333⟩ else ⟨0xbd733333⟩

private theorem perc_td3_eval (rPos : Bool) :
    let qA0 : Binary32 := if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
    (Binary32.zero.add ((defaultGamma.mul qA0).sub .zero)).project ⟨0x43800000⟩ = td3Val rPos := by
  cases rPos <;> decide +kernel

private theorem perc_td3_bounds (rPos : Bool) :
    (td3Val rPos).Finite ∧ |numerical32 (td3Val rPos)| ≤ 1 := by
  cases rPos
  · refine ⟨by decide, ?_⟩
    have hN : numerical32 (⟨0xbd733333⟩ : Binary32) = -(15938355 / 268435456) := by
      change (-1 : ℚ) * 15938355 * (2 : ℚ) ^ (-28 : Int) = -(15938355 / 268435456); norm_num
    simp only [td3Val, Bool.false_eq_true, ↓reduceIte]; rw [hN]; norm_num
  · refine ⟨by decide, ?_⟩
    have hN : numerical32 (⟨0x3d733333⟩ : Binary32) = 15938355 / 268435456 := by
      change (1 : ℚ) * 15938355 * (2 : ℚ) ^ (-28 : Int) = 15938355 / 268435456; norm_num
    simp only [td3Val, ↓reduceIte]; rw [hN]; norm_num

private theorem perc_bias3_eval (rPos : Bool) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let qA0 : Binary32 := if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
    let td := td3Val rPos
    let p := computeDb defaultR2A2CapOps cfg td Binary32.one qA0 .zero
    let b0 := updateBetaOp defaultR2A2CapOps cfg .bias r2a2BetaBiasInitConst p.2
    let a0s := stepSizeOp defaultR2A2CapOps b0
    let eff := if cfg.etaBias.less a0s then
      let sc := admitOp defaultR2A2CapOps (cfg.etaBias.div a0s)
      admitOp defaultR2A2CapOps (a0s.mul sc)
      else a0s
    (qA0.add (eff.mul td)).saturate cfg.weightBound.negate cfg.weightBound =
      if rPos then s3pWBias else s3mWBias := by
  dsimp only
  rw [perc_computeDb_eq, perc_updateBetaBias_eq, cfgForWire_etaBias, cfgForWire_weightBound]
  cases rPos <;> decide +kernel

private theorem perc_init_sizes (seed : UInt64) :
    let r0 := r2a2CapWireFactory.init perceivingProbeWireInterface seed
    r0.head.wBias.size = 2 ∧ r0.head.betaBias.size = 2 ∧ r0.head.hBias.size = 2 ∧
    r0.head.vBias.size = 2 ∧ r0.head.wLin.size = 128 ∧ r0.head.wNl.size = 128 ∧
    r0.sparse.valB.size = 64 ∧ r0.sparse.gateB.size = 64 := by
  dsimp only
  rw [r2a2CapWireFactory_init_eq]
  unfold AgentState.initial AgentState.initialWith; dsimp only
  have hA : perceivingProbeWireInterface.iface.maxActions.word.toNat = 2 := rfl
  rw [hA, cfgForWire_obsDim, cfgForWire_bankSize]
  exact ⟨Array.size_replicate, Array.size_replicate, Array.size_replicate, Array.size_replicate,
    Array.size_replicate, Array.size_replicate, Array.size_replicate, Array.size_replicate⟩

private theorem stepCoreUpdate_prev_none_noGt (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Rng.Xoshiro256) (rew : Binary32) (hNone : s.prev = none)
    (hGt :
      let s1 : Acorn.R2A2Cap.AgentState w := { s with rng := rng1, prev := none }
      let u := (updateUtilitiesCosted defaultR2A2CapOps s1 feats).val
      let s2 : Acorn.R2A2Cap.AgentState w := { u with stepCount := u.stepCount + 1 }
      (applyGtReplacementCosted defaultR2A2CapOps s2).val = (s2, none)) :
    (stepCoreUpdateCosted defaultR2A2CapOps w s obs feats pPre qPre act qAct rng1 rew).val.2 =
      let s1 : Acorn.R2A2Cap.AgentState w := { s with rng := rng1, prev := none }
      let u := (updateUtilitiesCosted defaultR2A2CapOps s1 feats).val
      let pr : PrevRecord w.iface.maxActions.word.toNat :=
        { obs := obs, feats := feats, pPre := pPre, qPre := qPre, action := act, qVal := qAct }
      { u with stepCount := u.stepCount + 1, prev := some pr } := by
  unfold stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val, hNone, CostedWith.pure_val, hGt]

private theorem perc_step0_mkInv1 (seed : UInt64)
    (r0 u0 : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (obs0 feats0 pPre0 qPre0 : Array Binary32) (act0 : Fin 2)
    (hCfg : r0.cfg = Config.forWire perceivingProbeWireInterface)
    (hCnt : r0.stepCount = 0) (hGt0 : r0.gtAccrual = .zero) (hSig0 : r0.sigmaR = .zero)
    (hRng0 : r0.rng = v2SeedToRng seed)
    (hValB : ∀ i, getB32 r0.sparse.valB i = .zero)
    (hGateB : ∀ i, getB32 r0.sparse.gateB i = .zero)
    (hVSp : ∀ i, getB32 r0.sparse.vSp i = .zero)
    (hValW : ∀ k,
      (getB32 r0.sparse.valW k).Finite ∧ |numerical32 (getB32 r0.sparse.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 r0.sparse.gateW k).Finite ∧
      |numerical32 (getB32 r0.sparse.gateW k)| ≤ 1 / 4)
    (hWB : ∀ i, getB32 r0.head.wBias i = .zero) (hHB : ∀ i, getB32 r0.head.hBias i = .zero)
    (hVB : ∀ i, getB32 r0.head.vBias i = .zero)
    (hBB : ∀ i, i < 2 → getB32 r0.head.betaBias i = r2a2BetaBiasInitConst)
    (hWL : ∀ i, getB32 r0.head.wLin i = .zero) (hHL : ∀ i, getB32 r0.head.hLin i = .zero)
    (hVL : ∀ i, getB32 r0.head.vLin i = .zero)
    (hBL : ∀ i, i < 128 → getB32 r0.head.betaLin i = r2a2BetaLinInitConst)
    (hWN : ∀ i, getB32 r0.head.wNl i = .zero) (hHN : ∀ i, getB32 r0.head.hNl i = .zero)
    (hVN : ∀ i, getB32 r0.head.vNl i = .zero)
    (hBN : ∀ i, i < 128 → getB32 r0.head.betaNl i = r2a2BetaLinInitConst)
    (hSizes0 : r0.head.wBias.size = 2 ∧ r0.head.betaBias.size = 2 ∧ r0.head.hBias.size = 2 ∧
      r0.head.vBias.size = 2 ∧ r0.head.wLin.size = 128 ∧ r0.head.wNl.size = 128 ∧
      r0.sparse.valB.size = 64 ∧ r0.sparse.gateB.size = 64)
    (hObs0Eq : ∀ i, getB32 obs0 i =
      if 32 ≤ i ∧ i < 36 then cPos32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hFwd0 : ∀ u, u < 64 → (getB32 feats0 u).Finite ∧ |numerical32 (getB32 feats0 u)| ≤ percB0 u)
    (hURng : u0.rng = Rng.advance 2 r0.rng) (hUCnt : u0.stepCount = r0.stepCount)
    (hUGt : u0.gtAccrual = r0.gtAccrual) (hUSig : u0.sigmaR = r0.sigmaR)
    (hUSp : u0.sparse = r0.sparse) (hUHd : u0.head = r0.head) :
    let pr : PrevRecord perceivingProbeWireInterface.iface.maxActions.word.toNat :=
      { obs := obs0, feats := feats0, pPre := pPre0, qPre := qPre0, action := act0, qVal := .zero }
    PercInv1 seed act0 { u0 with stepCount := u0.stepCount + 1, prev := some pr, cfg := r0.cfg } :=
  { cfg_eq := hCfg
    rng_eq := by rw [hURng, hRng0]
    stepCount_eq := by rw [hUCnt, hCnt]
    gtAccrual_zero := hUGt.trans hGt0
    sigmaR_zero := hUSig.trans hSig0
    valB_zero := by rw [hUSp]; exact hValB
    gateB_zero := by rw [hUSp]; exact hGateB
    vSp_zero := by rw [hUSp]; exact hVSp
    valW_bound := by rw [hUSp]; exact hValW
    gateW_bound := by rw [hUSp]; exact hGateW
    wBias_zero := by rw [hUHd]; exact hWB
    hBias_zero := by rw [hUHd]; exact hHB
    vBias_zero := by rw [hUHd]; exact hVB
    betaBias_init := by rw [hUHd]; exact hBB
    wLin_zero := by rw [hUHd]; exact hWL
    hLin_zero := by rw [hUHd]; exact hHL
    vLin_zero := by rw [hUHd]; exact hVL
    betaLin_init := by rw [hUHd]; exact hBL
    wNl_zero := by rw [hUHd]; exact hWN
    hNl_zero := by rw [hUHd]; exact hHN
    vNl_zero := by rw [hUHd]; exact hVN
    betaNl_init := by rw [hUHd]; exact hBN
    sizes := by rw [hUHd, hUSp]; exact hSizes0
    prev_eq := ⟨_, rfl, rfl, rfl, hObs0Eq, hFwd0⟩ }

private theorem perc_step0_core (seed : UInt64)
    (r0 : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (hCfg : r0.cfg = Config.forWire perceivingProbeWireInterface)
    (hCnt : r0.stepCount = 0) (hGt0 : r0.gtAccrual = .zero) (hSig0 : r0.sigmaR = .zero)
    (hPrev0 : r0.prev = none) (hRng0 : r0.rng = v2SeedToRng seed)
    (hValB : ∀ i, getB32 r0.sparse.valB i = .zero)
    (hGateB : ∀ i, getB32 r0.sparse.gateB i = .zero)
    (hVSp : ∀ i, getB32 r0.sparse.vSp i = .zero)
    (hValW : ∀ k,
      (getB32 r0.sparse.valW k).Finite ∧ |numerical32 (getB32 r0.sparse.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 r0.sparse.gateW k).Finite ∧
      |numerical32 (getB32 r0.sparse.gateW k)| ≤ 1 / 4)
    (hWB : ∀ i, getB32 r0.head.wBias i = .zero) (hHB : ∀ i, getB32 r0.head.hBias i = .zero)
    (hVB : ∀ i, getB32 r0.head.vBias i = .zero)
    (hBB : ∀ i, i < 2 → getB32 r0.head.betaBias i = r2a2BetaBiasInitConst)
    (hWL : ∀ i, getB32 r0.head.wLin i = .zero) (hHL : ∀ i, getB32 r0.head.hLin i = .zero)
    (hVL : ∀ i, getB32 r0.head.vLin i = .zero)
    (hBL : ∀ i, i < 128 → getB32 r0.head.betaLin i = r2a2BetaLinInitConst)
    (hWN : ∀ i, getB32 r0.head.wNl i = .zero) (hHN : ∀ i, getB32 r0.head.hNl i = .zero)
    (hVN : ∀ i, getB32 r0.head.vNl i = .zero)
    (hBN : ∀ i, i < 128 → getB32 r0.head.betaNl i = r2a2BetaLinInitConst)
    (hSizes0 : r0.head.wBias.size = 2 ∧ r0.head.betaBias.size = 2 ∧ r0.head.hBias.size = 2 ∧
      r0.head.vBias.size = 2 ∧ r0.head.wLin.size = 128 ∧ r0.head.wNl.size = 128 ∧
      r0.sparse.valB.size = 64 ∧ r0.sparse.gateB.size = 64) :
    let w := perceivingProbeWireInterface
    let p0 :=
      perceivingProbePercept perceivingPlusObs (ActionMask.all perceivingProbeInterface.maxActions)
      Binary32.zero
    let out := r2a2CapWireFactory.step w r0 p0
    PercInv1 seed out.1 out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let p0 : PolyPercept w.iface := perceivingProbePercept perceivingPlusObs
    (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  have hObs0 := encodeObs_perc true
  have hObsSup0 := percObs_support_bounds true
  obtain ⟨obs0, hObsDef⟩ : ∃ x,
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps r0.cfg p0.obs).val = x := ⟨_, rfl⟩
  have hObs0Eq : ∀ i, getB32 obs0 i =
      if 32 ≤ i ∧ i < 36 then cPos32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero := by
    intro i; rw [← hObsDef, hCfg]; exact hObs0 i
  obtain ⟨fwd0, hFwdDef⟩ : ∃ x, (forwardBankCosted defaultR2A2CapOps r0 obs0).val = x := ⟨_, rfl⟩
  have hFwd0 : ∀ u, u < 64 →
      (getB32 fwd0.1 u).Finite ∧ |numerical32 (getB32 fwd0.1 u)| ≤ percB0 u := by
    rw [← hFwdDef]
    exact forwardBank_perc_bound r0 obs0 0 hCfg hValW hGateW (Or.inl rfl)
      (fun u => ⟨by rw [hValB u]; exact b32_zero_fin,
        fun _ => hValB u, fun _ => hValB u, by rw [hValB u, b32_zero_num, abs_zero]⟩)
      (fun u => ⟨by rw [hGateB u]; exact b32_zero_fin,
        fun _ => hGateB u, fun _ => hGateB u, by rw [hGateB u, b32_zero_num, abs_zero]⟩)
      (fun i => by rw [← hObsDef, hCfg]; exact hObsSup0 i)
  obtain ⟨qVals0, hQValsDef⟩ : ∃ x,
      (evalQValuesCosted defaultR2A2CapOps r0 obs0 fwd0.1).val = x := ⟨_, rfl⟩
  have hQ0 : ∀ a : Fin 2, getB32 qVals0 a.val = .zero := fun a => by
    rw [← hQValsDef]
    exact (evalQValues_eq_wBias_of_zero_lin_nl w r0 obs0 fwd0.1 hWL hWN a).trans (hWB a.val)
  have hSelRng0 := selectActionRaw_rng w r0.cfg qVals0 p0.available r0.rng
  obtain ⟨act0, hAct0⟩ : ∃ a : Fin 2,
      (@selectActionRawCosted w defaultR2A2CapOps r0.cfg qVals0 p0.available r0.rng).val.1 = a :=
    ⟨_, rfl⟩
  let rng1 := Rng.advance 2 r0.rng
  have hAct0' : (selectActionRawCosted defaultR2A2CapOps r0.cfg
      (evalQValuesCosted defaultR2A2CapOps r0
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps r0.cfg p0.obs).val
        (forwardBankCosted defaultR2A2CapOps r0
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps r0.cfg p0.obs).val).val.1).val
      p0.available r0.rng).val.1 = act0 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hAct0
  have hRng0' : (selectActionRawCosted defaultR2A2CapOps r0.cfg
      (evalQValuesCosted defaultR2A2CapOps r0
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps r0.cfg p0.obs).val
        (forwardBankCosted defaultR2A2CapOps r0
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps r0.cfg p0.obs).val).val.1).val
      p0.available r0.rng).val.2 = rng1 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hSelRng0
  have hQ0' : getB32 (evalQValuesCosted defaultR2A2CapOps r0
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps r0.cfg p0.obs).val
      (forwardBankCosted defaultR2A2CapOps r0
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps r0.cfg p0.obs).val).val.1).val
      act0.val = .zero := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hQ0 act0
  have hStepEq := r2a2Step_unfold_perc r0 p0 act0 .zero rng1 hAct0' hRng0' hQ0'
  dsimp only at hStepEq
  rw [hObsDef, hFwdDef] at hStepEq
  let r0' : Acorn.R2A2Cap.AgentState w := { r0 with rng := rng1, prev := none }
  obtain ⟨u0, hUDef⟩ : ∃ x, (updateUtilitiesCosted defaultR2A2CapOps r0' fwd0.1).val = x :=
    ⟨_, rfl⟩
  have hU := r2a2_updateUtilities_preserves r0' fwd0.1
  rw [hUDef] at hU
  have hMat : u0.stepCount + 1 < u0.cfg.maturity := by
    rw [hU.2.2.1, hU.1]; dsimp only [r0']; rw [hCfg, hCnt, cfgForWire_maturity]; decide
  have hGt0' : (applyGtReplacementCosted defaultR2A2CapOps
      { u0 with stepCount := u0.stepCount + 1 }).val =
      ({ u0 with stepCount := u0.stepCount + 1 }, none) :=
    r2a2_applyGt_noReplace { u0 with stepCount := u0.stepCount + 1 } hMat (hU.2.2.2.1.trans hGt0)
  have hCoreEq := stepCoreUpdate_prev_none_noGt perceivingProbeWireInterface r0 obs0 fwd0.1 fwd0.2.1
    fwd0.2.2 act0 .zero rng1 (admitOp defaultR2A2CapOps p0.reward) hPrev0 (by
      dsimp only
      change (applyGtReplacementCosted defaultR2A2CapOps
        { (updateUtilitiesCosted defaultR2A2CapOps r0' fwd0.1).val with
          stepCount :=
            (updateUtilitiesCosted defaultR2A2CapOps r0' fwd0.1).val.stepCount + 1 }).val = _
      rw [hUDef]; exact hGt0')
  dsimp only at hCoreEq
  change (stepCoreUpdateCosted defaultR2A2CapOps perceivingProbeWireInterface r0 obs0 fwd0.1
    fwd0.2.1 fwd0.2.2 act0 .zero rng1 (admitOp defaultR2A2CapOps p0.reward)).val.2 =
    let u := (updateUtilitiesCosted defaultR2A2CapOps r0' fwd0.1).val
    let pr : PrevRecord perceivingProbeWireInterface.iface.maxActions.word.toNat :=
      { obs := obs0, feats := fwd0.1, pPre := fwd0.2.1, qPre := fwd0.2.2,
        action := act0, qVal := .zero }
    { u with stepCount := u.stepCount + 1, prev := some pr } at hCoreEq
  rw [hUDef] at hCoreEq
  change PercInv1 seed (r2a2CapWireFactory.step w r0 p0).1 (r2a2CapWireFactory.step w r0 p0).2
  rw [hStepEq]; dsimp only; rw [hCoreEq]
  exact perc_step0_mkInv1 seed r0 u0 obs0 fwd0.1 fwd0.2.1 fwd0.2.2 act0
    hCfg hCnt hGt0 hSig0 hRng0 hValB hGateB hVSp hValW hGateW
    hWB hHB hVB hBB hWL hHL hVL hBL hWN hHN hVN hBN hSizes0 hObs0Eq hFwd0
    hU.2.1 hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2.1 hU.2.2.2.2.2.1 hU.2.2.2.2.2.2.1

theorem perc_step0 (seed : UInt64) :
    let w := perceivingProbeWireInterface
    let r0 := r2a2CapWireFactory.init w seed
    let p0 :=
      perceivingProbePercept perceivingPlusObs (ActionMask.all perceivingProbeInterface.maxActions)
      Binary32.zero
    let out := r2a2CapWireFactory.step w r0 p0
    PercInv1 seed out.1 out.2 := by
  have hF0 := r2a2CapInit_fields perceivingProbeWireInterface seed
  have hSp0 := r2a2CapInit_sparseWeights_bounds perceivingProbeWireInterface seed
  exact perc_step0_core seed (r2a2CapWireFactory.init perceivingProbeWireInterface seed)
    hF0.1 hF0.2.1 hF0.2.2.1 hF0.2.2.2.1 hF0.2.2.2.2.1
    (r2a2CapInit_rng perceivingProbeWireInterface seed)
    hF0.2.2.2.2.2.1 hF0.2.2.2.2.2.2.1 hF0.2.2.2.2.2.2.2.1
    (fun k => ⟨(hSp0 k).1, (hSp0 k).2.1⟩) (fun k => ⟨(hSp0 k).2.2.1, (hSp0 k).2.2.2⟩)
    hF0.2.2.2.2.2.2.2.2.1 hF0.2.2.2.2.2.2.2.2.2.1 hF0.2.2.2.2.2.2.2.2.2.2.1
    hF0.2.2.2.2.2.2.2.2.2.2.2.1 hF0.2.2.2.2.2.2.2.2.2.2.2.2.1
    hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (perc_init_sizes seed)

theorem perc_step1 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s1 : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (h1 : PercInv1 seed a0 s1) :
    let w := perceivingProbeWireInterface
    let p1 := perceivingProbePercept perceivingMinusObs (singletonMask2 (otherFin2 a0))
      (if rPos then Binary32.one else perceivingNegOne32)
    let out := r2a2CapWireFactory.step w s1 p1
    out.1 = otherFin2 a0 ∧ PercInv2 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let p1 : PolyPercept w.iface := perceivingProbePercept perceivingMinusObs
    (singletonMask2 (otherFin2 a0)) (if rPos then Binary32.one else perceivingNegOne32)
  obtain ⟨obs1, hObsDef⟩ : ∃ x,
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s1.cfg p1.obs).val = x := ⟨_, rfl⟩
  have hObs1Eq : ∀ i, getB32 obs1 i =
      if 32 ≤ i ∧ i < 36 then cNeg32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero := by
    intro i; rw [← hObsDef, h1.cfg_eq]; exact encodeObs_perc false i
  obtain ⟨fwd1, hFwdDef⟩ : ∃ x, (forwardBankCosted defaultR2A2CapOps s1 obs1).val = x := ⟨_, rfl⟩
  have hFwd1 : ∀ u, u < 64 →
      (getB32 fwd1.1 u).Finite ∧ |numerical32 (getB32 fwd1.1 u)| ≤ percB0 u := by
    rw [← hFwdDef]
    exact forwardBank_perc_bound s1 obs1 0 h1.cfg_eq h1.valW_bound h1.gateW_bound
      (Or.inl rfl)
      (fun u => ⟨by rw [h1.valB_zero u]; exact b32_zero_fin,
        fun _ => h1.valB_zero u, fun _ => h1.valB_zero u,
        by rw [h1.valB_zero u, b32_zero_num, abs_zero]⟩)
      (fun u => ⟨by rw [h1.gateB_zero u]; exact b32_zero_fin,
        fun _ => h1.gateB_zero u, fun _ => h1.gateB_zero u,
        by rw [h1.gateB_zero u, b32_zero_num, abs_zero]⟩)
      (fun i => by rw [← hObsDef, h1.cfg_eq]; exact percObs_support_bounds false i)
  obtain ⟨qVals1, hQValsDef⟩ : ∃ x,
      (evalQValuesCosted defaultR2A2CapOps s1 obs1 fwd1.1).val = x := ⟨_, rfl⟩
  have hQ1 : ∀ a : Fin 2, getB32 qVals1 a.val = .zero := fun a => by
    rw [← hQValsDef]
    exact (evalQValues_eq_wBias_of_zero_lin_nl w s1 obs1 fwd1.1 h1.wLin_zero h1.wNl_zero a).trans
      (h1.wBias_zero a.val)
  have hSelAct1 : (@selectActionRawCosted w defaultR2A2CapOps s1.cfg qVals1 p1.available
    s1.rng).val.1 =
      otherFin2 a0 :=
    selectActionRaw_singleton w s1.cfg qVals1 p1.available (otherFin2 a0)
      (fun x => perc_singleton_allowed (otherFin2 a0) x) s1.rng
  have hSelRng1 := selectActionRaw_rng w s1.cfg qVals1 p1.available s1.rng
  let rng2 := Rng.advance 2 s1.rng
  have hSelAct1' : (selectActionRawCosted defaultR2A2CapOps s1.cfg
      (evalQValuesCosted defaultR2A2CapOps s1
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s1.cfg p1.obs).val
        (forwardBankCosted defaultR2A2CapOps s1
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s1.cfg p1.obs).val).val.1).val
      p1.available s1.rng).val.1 = otherFin2 a0 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hSelAct1
  have hSelRng1' : (selectActionRawCosted defaultR2A2CapOps s1.cfg
      (evalQValuesCosted defaultR2A2CapOps s1
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s1.cfg p1.obs).val
        (forwardBankCosted defaultR2A2CapOps s1
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s1.cfg p1.obs).val).val.1).val
      p1.available s1.rng).val.2 = rng2 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hSelRng1
  have hQ1' : getB32 (evalQValuesCosted defaultR2A2CapOps s1
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s1.cfg p1.obs).val
      (forwardBankCosted defaultR2A2CapOps s1
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s1.cfg p1.obs).val).val.1).val
      (otherFin2 a0).val = .zero := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hQ1 (otherFin2 a0)
  have hStepEq := r2a2Step_unfold_perc s1 p1 (otherFin2 a0) .zero rng2 hSelAct1' hSelRng1' hQ1'
  dsimp only at hStepEq
  rw [hObsDef, hFwdDef] at hStepEq
  change (r2a2CapWireFactory.step w s1 p1).1 = otherFin2 a0 ∧
    PercInv2 seed a0 rPos (r2a2CapWireFactory.step w s1 p1).2
  rw [hStepEq]; refine ⟨rfl, ?_⟩; dsimp only
  obtain ⟨pr1, hPr1, hPrAct, hPrQ, hPrObs, hPrFeats⟩ := h1.prev_eq
  unfold stepCoreUpdateCosted; simp only [costedBind_val, CostedWith.op_val, hPr1]
  let td1 : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  have hAdRew : admitOp defaultR2A2CapOps p1.reward = td1 := perc_admit_unit rPos
  have hRn : applyRewNorm defaultR2A2CapOps s1.cfg s1.sigmaR (admitOp defaultR2A2CapOps p1.reward) =
      (Binary32.one, td1) := by
    rw [hAdRew, h1.cfg_eq, h1.sigmaR_zero]; exact perc_applyRewNorm_unit_zero rPos
  have hTdEq : (td1.add ((s1.cfg.gamma.mul .zero).sub pr1.qVal)).project ⟨0x43800000⟩ = td1 := by
    rw [h1.cfg_eq, cfgForWire_gamma, hPrQ]; exact perc_td_unit_eq rPos
  have hTdF : td1.Finite := by cases rPos <;> [exact b32_negOne_fin; exact b32_one_fin]
  have hTdB : |numerical32 td1| ≤ 1 := by
    cases rPos <;> dsimp only [td1]
    · simp only [Bool.false_eq_true, ↓reduceIte, b32_negOne_num]; norm_num
    · simp only [↓reduceIte, b32_one_num]; norm_num
  unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, hRn, hTdEq]
  let s1' : Acorn.R2A2Cap.AgentState w :=
    { cfg := s1.cfg, rng := rng2, stepCount := s1.stepCount, gtAccrual := s1.gtAccrual,
      sigmaR := Binary32.one, sparse := s1.sparse, head := s1.head, stats := s1.stats,
      prev := some pr1 }
  have hBaseCase : a0.val * 64 = 0 ∨ a0.val * 64 = 64 := by
    rcases a0 with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> [left;
      right] <;> rfl
  have hLinB := updateBlockBetas_zero_hs_unit_xs .linear (a0.val * 64) td1 pr1.obs
    s1.head.betaLin s1.head.hLin s1.head.vLin (Or.inl rfl)
    (by rcases hBaseCase with h | h <;> omega) hTdF hTdB
    (fun i _ => by
      rw [hPrObs i]
      by_cases hA : 32 ≤ i ∧ i < 36
      · rw [ite_eq_left hA]; exact ⟨cPos32_fin, by rw [cPos32_num]; norm_num⟩
      · rw [ite_eq_right hA]
        by_cases hB : 48 ≤ i ∧ i < 52
        · rw [ite_eq_left hB]; exact ⟨cPos32_fin, by rw [cPos32_num]; norm_num⟩
        · rw [ite_eq_right hB]; exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
    h1.betaLin_init (fun i _ => h1.hLin_zero _) h1.vLin_zero
  have hNlB := updateBlockBetas_zero_hs_unit_xs .nonlinear (a0.val * 64) td1 pr1.feats
    s1.head.betaNl s1.head.hNl s1.head.vNl (Or.inr rfl)
    (by rcases hBaseCase with h | h <;> omega) hTdF hTdB
    (fun u hu => ⟨(hPrFeats u hu).1, (hPrFeats u hu).2.trans (percB0_le_one hu)⟩)
    h1.betaNl_init (fun i _ => h1.hNl_zero _) h1.vNl_zero
  obtain ⟨upd1, hUpdDef⟩ : ∃ x, (updateHeadBetasCosted defaultR2A2CapOps s1' pr1 td1).val = x :=
    ⟨_, rfl⟩
  have hUpdLin : upd1.lin = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .linear 64
      (a0.val * 64) td1 pr1.obs s1.head.betaLin s1.head.hLin s1.head.vLin).val := by
    rw [← hUpdDef, updateHeadBetas_lin_eq]; dsimp only [s1']
    rw [h1.cfg_eq, hPrAct, cfgForWire_obsDim]
  have hUpdNl : upd1.nl = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .nonlinear 64
      (a0.val * 64) td1 pr1.feats s1.head.betaNl s1.head.hNl s1.head.vNl).val := by
    rw [← hUpdDef, updateHeadBetas_nl_eq]; dsimp only [s1']
    rw [h1.cfg_eq, hPrAct, cfgForWire_bankSize]
  have hWLin1 := updateWeightSlice_perc_lin rPos true (a0.val * 64) pr1.obs s1.head.wLin upd1.lin.1
    s1.head.hLin hBaseCase h1.sizes.2.2.2.2.1 (fun i => by simpa using hPrObs i)
    (fun i _ => h1.wLin_zero _) (by rw [hUpdLin]; exact hLinB.1)
  have hWNl1 := updateWeightSlice_perc_nl rPos (a0.val * 64) pr1.feats s1.head.wNl upd1.nl.1
    s1.head.hNl hBaseCase h1.sizes.2.2.2.2.2.1 hPrFeats
    (fun u _ => h1.wNl_zero _) (by rw [hUpdNl]; exact hNlB.1)
  have hSp1 := updateSparseBank_zero_action_wNl s1.sparse s1.head.wNl pr1 td1 hTdF
    (fun i => by
      rw [hPrObs i]; split
      · exact cPos32_fin
      · split
        · exact cPos32_fin
        · exact b32_zero_fin)
    (fun u _ => h1.wNl_zero _) h1.valB_zero h1.gateB_zero h1.vSp_zero
    h1.valW_bound h1.gateW_bound ⟨h1.sizes.2.2.2.2.2.2.1, h1.sizes.2.2.2.2.2.2.2⟩
  obtain ⟨hd1, hHdDef⟩ : ∃ x,
      (updateReadoutWeightsCosted defaultR2A2CapOps s1' pr1 td1 upd1).val = x := ⟨_, rfl⟩
  obtain ⟨sp1, hSpDef⟩ : ∃ x,
      (updateSparseBankWeightsCosted defaultR2A2CapOps s1.cfg s1.sparse s1.head.wNl pr1 td1).val =
      x := ⟨_, rfl⟩
  have hSp1Eq : sp1 = (updateSparseBankWeightsCosted defaultR2A2CapOps (Config.forWire w)
      s1.sparse s1.head.wNl pr1 td1).val := by rw [← hSpDef, h1.cfg_eq]
  obtain ⟨u1, hUDef⟩ : ∃ x,
      (updateUtilitiesCosted defaultR2A2CapOps { s1' with sparse := sp1, head := hd1 }
        fwd1.1).val = x := ⟨_, rfl⟩
  have hU := r2a2_updateUtilities_preserves { s1' with sparse := sp1, head := hd1 } fwd1.1
  rw [hUDef] at hU
  have hMat : u1.stepCount + 1 < u1.cfg.maturity := by
    rw [hU.2.2.1, hU.1]; dsimp only [s1']
    rw [h1.cfg_eq, h1.stepCount_eq, cfgForWire_maturity]; decide
  have hGt := r2a2_applyGt_noReplace { u1 with stepCount := u1.stepCount + 1 }
    hMat (hU.2.2.2.1.trans h1.gtAccrual_zero)
  have hUpdGoal : (updateHeadBetasCosted defaultR2A2CapOps
      { cfg := s1.cfg, rng := rng2, stepCount := s1.stepCount, gtAccrual := s1.gtAccrual,
        sigmaR := Binary32.one, sparse := s1.sparse, head := s1.head, stats := s1.stats,
        prev := some pr1 } pr1 td1).val = upd1 := hUpdDef
  have hHdGoal : (updateReadoutWeightsCosted defaultR2A2CapOps
      { cfg := s1.cfg, rng := rng2, stepCount := s1.stepCount, gtAccrual := s1.gtAccrual,
        sigmaR := Binary32.one, sparse := s1.sparse, head := s1.head, stats := s1.stats,
        prev := some pr1 } pr1 td1 upd1).val = hd1 := hHdDef
  have hUGoal : (updateUtilitiesCosted defaultR2A2CapOps
      { cfg := s1.cfg, rng := rng2, stepCount := s1.stepCount, gtAccrual := s1.gtAccrual,
        sigmaR := Binary32.one, sparse := sp1, head := hd1, stats := s1.stats,
        prev := some pr1 } fwd1.1).val = u1 := hUDef
  rw [hUpdGoal, hHdGoal, hSpDef, hUGoal, hGt]; dsimp only
  have hBias1 : getB32 hd1.wBias a0.val = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
      getB32 hd1.hBias a0.val = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
      getB32 hd1.vBias a0.val = .zero ∧
      getB32 hd1.betaBias a0.val = r2a2BetaBiasInitConst := by
    rw [← hHdDef, ← hUpdDef]
    exact perc_bias1_from_zeros s1' pr1 a0 rPos h1.cfg_eq hPrAct (h1.wBias_zero a0.val)
      (h1.hBias_zero a0.val) (h1.vBias_zero a0.val) (h1.betaBias_init a0.val a0.isLt)
      h1.sizes.1 h1.sizes.2.1 h1.sizes.2.2.1 h1.sizes.2.2.2.1
  have hNeVal : (otherFin2 a0).val ≠ a0.val := fun h => otherFin2_ne a0 (Fin.ext h)
  have hHdWLin : hd1.wLin = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td1 Binary32.one 64 (a0.val * 64) pr1.obs s1.head.wLin upd1.lin.1
      s1.head.hLin).val.1 := by
    rw [← hHdDef, updateReadoutWeights_wLin_eq]; dsimp only [s1']
    rw [h1.cfg_eq, hPrAct, cfgForWire_obsDim, cfgForWire_weightBound, hUpdLin, hLinB.2.2.1]
  have hHdHLin : hd1.hLin = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td1 Binary32.one 64 (a0.val * 64) pr1.obs s1.head.wLin upd1.lin.1
      s1.head.hLin).val.2 := by
    rw [← hHdDef, updateReadoutWeights_hLin_eq]; dsimp only [s1']
    rw [h1.cfg_eq, hPrAct, cfgForWire_obsDim, cfgForWire_weightBound, hUpdLin, hLinB.2.2.1]
  have hHdWNl : hd1.wNl = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td1 Binary32.one 64 (a0.val * 64) pr1.feats s1.head.wNl upd1.nl.1
      s1.head.hNl).val.1 := by
    rw [← hHdDef, updateReadoutWeights_wNl_eq]; dsimp only [s1']
    rw [h1.cfg_eq, hPrAct, cfgForWire_bankSize, cfgForWire_weightBound, hUpdNl, hNlB.2.2.1]
  have hHdHNl : hd1.hNl = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td1 Binary32.one 64 (a0.val * 64) pr1.feats s1.head.wNl upd1.nl.1
      s1.head.hNl).val.2 := by
    rw [← hHdDef, updateReadoutWeights_hNl_eq]; dsimp only [s1']
    rw [h1.cfg_eq, hPrAct, cfgForWire_bankSize, cfgForWire_weightBound, hUpdNl, hNlB.2.2.1]
  refine
    { cfg_eq := h1.cfg_eq
      rng_eq := by rw [hU.2.1]; dsimp only [s1', rng2]; rw [h1.rng_eq, ← Rng.advance_add]
      stepCount_eq := by rw [hU.2.2.1]; dsimp only [s1']; rw [h1.stepCount_eq]
      gtAccrual_zero := hU.2.2.2.1.trans h1.gtAccrual_zero
      sigmaR_one := hU.2.2.2.2.1
      valB_zero := by rw [hU.2.2.2.2.2.1, hSp1Eq]; exact hSp1.2.2.1
      gateB_zero := by rw [hU.2.2.2.2.2.1, hSp1Eq]; exact hSp1.2.2.2.1
      vSp_zero := by rw [hU.2.2.2.2.2.1, hSp1Eq]; exact hSp1.2.2.2.2.1
      valW_bound := by rw [hU.2.2.2.2.2.1, hSp1Eq]; exact hSp1.2.2.2.2.2.1
      gateW_bound := by rw [hU.2.2.2.2.2.1, hSp1Eq]; exact hSp1.2.2.2.2.2.2
      wBias_a0 := by rw [hU.2.2.2.2.2.2.1]; exact hBias1.1
      hBias_a0 := by rw [hU.2.2.2.2.2.2.1]; exact hBias1.2.1
      vBias_a0 := by rw [hU.2.2.2.2.2.2.1]; exact hBias1.2.2.1
      wBias_a1 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_wBias_eq]
        dsimp only [s1']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h1.wBias_zero _
      hBias_a1 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_hBias_eq]
        dsimp only [s1']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h1.hBias_zero _
      vBias_a1 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vBias_eq]
        dsimp only [s1']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h1.vBias_zero _
      betaBias_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1]
        by_cases hEq : i = a0.val
        · rw [hEq]; exact hBias1.2.2.2
        · rw [← hHdDef, updateReadoutWeights_betaBias_eq]; dsimp only [s1']
          rw [hPrAct, getB32_setB32_ne _ _ _ _ hEq]; exact h1.betaBias_init i hi
      wLin_a0 := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, hHdWLin]
        simpa using hWLin1.2.1 i hi
      wLin_a1 := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, hHdWLin]
        have hDisj : (otherFin2 a0).val * 64 + i < a0.val * 64 ∨
            a0.val * 64 + 64 ≤ (otherFin2 a0).val * 64 + i := by
          have := fin2_block_disjoint (otherFin2 a0) i hi; rwa [otherFin2_other] at this
        rw [hWLin1.2.2 _ hDisj]; exact h1.wLin_zero _
      hLin_a1 := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, hHdHLin]
        have hDisj : (otherFin2 a0).val * 64 + i < a0.val * 64 ∨
            a0.val * 64 + 64 ≤ (otherFin2 a0).val * 64 + i := by
          have := fin2_block_disjoint (otherFin2 a0) i hi; rwa [otherFin2_other] at this
        rw [updateWeightSlice_out_h td1 (a0.val * 64) _ _ _ _ _ hDisj]; exact h1.hLin_zero _
      vLin_zero := fun i => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vLin_eq, hUpdLin]
        exact hLinB.2.2.2 i
      betaLin_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_betaLin_eq, hUpdLin]
        exact hLinB.2.1 i hi
      wNl_a0 := fun u hu => by rw [hU.2.2.2.2.2.2.1, hHdWNl]; exact hWNl1.2.1 u hu
      wNl_a1 := fun u hu => by
        rw [hU.2.2.2.2.2.2.1, hHdWNl]
        have hDisj : (otherFin2 a0).val * 64 + u < a0.val * 64 ∨
            a0.val * 64 + 64 ≤ (otherFin2 a0).val * 64 + u := by
          have := fin2_block_disjoint (otherFin2 a0) u hu; rwa [otherFin2_other] at this
        rw [hWNl1.2.2 _ hDisj]; exact h1.wNl_zero _
      hNl_a1 := fun u hu => by
        rw [hU.2.2.2.2.2.2.1, hHdHNl]
        have hDisj : (otherFin2 a0).val * 64 + u < a0.val * 64 ∨
            a0.val * 64 + 64 ≤ (otherFin2 a0).val * 64 + u := by
          have := fin2_block_disjoint (otherFin2 a0) u hu; rwa [otherFin2_other] at this
        rw [updateWeightSlice_out_h td1 (a0.val * 64) _ _ _ _ _ hDisj]; exact h1.hNl_zero _
      vNl_zero := fun i => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vNl_eq, hUpdNl]
        exact hNlB.2.2.2 i
      betaNl_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_betaNl_eq, hUpdNl]
        exact hNlB.2.1 i hi
      sizes := by
        rw [hU.2.2.2.2.2.2.1, hU.2.2.2.2.2.1, hSp1Eq, ← hHdDef]
        have hBS := updateReadoutWeights_bias_sizes_eq w s1' pr1 td1 upd1
        exact ⟨hBS.1.trans h1.sizes.1, hBS.2.1.trans h1.sizes.2.1,
          hBS.2.2.1.trans h1.sizes.2.2.1, hBS.2.2.2.trans h1.sizes.2.2.2.1,
          by rw [hHdDef, hHdWLin]; exact hWLin1.1, by rw [hHdDef, hHdWNl]; exact hWNl1.1,
          hSp1.1, hSp1.2.1⟩
      prev_eq := ⟨_, rfl, rfl, rfl, hObs1Eq, hFwd1⟩ }

theorem perc_step2 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2) :
    let w := perceivingProbeWireInterface
    let p2 := perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0))
      (if rPos then Binary32.one else perceivingNegOne32)
    let out := r2a2CapWireFactory.step w s2 p2
    out.1 = otherFin2 a0 ∧ PercInv3 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let p2 : PolyPercept w.iface := perceivingProbePercept perceivingEmptyObs
    (singletonMask2 (otherFin2 a0)) (if rPos then Binary32.one else perceivingNegOne32)
  obtain ⟨obs2, hObsDef⟩ : ∃ x,
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s2.cfg p2.obs).val = x := ⟨_, rfl⟩
  have hObs2Z : ∀ i, getB32 obs2 i = .zero := by
    rw [← hObsDef]
    exact encodeObs_allZero s2.cfg p2.obs rfl (fun j => by
      simp [p2, perceivingProbePercept, perceivingEmptyObs, Vector.get])
  obtain ⟨fwd2, hFwdDef⟩ : ∃ x, (forwardBankCosted defaultR2A2CapOps s2 obs2).val = x := ⟨_, rfl⟩
  have hFwd2 : (∀ u, getB32 fwd2.1 u = .zero) ∧
      (∀ u, getB32 fwd2.2.1 u = .zero) ∧ (∀ u, getB32 fwd2.2.2 u = .zero) := by
    rw [← hFwdDef]
    exact forwardBank_allZero w s2 obs2 hObs2Z h2.valB_zero h2.gateB_zero
      (fun k => (h2.valW_bound k).1) (fun k => (h2.gateW_bound k).1)
  obtain ⟨qVals2, hQValsDef⟩ : ∃ x,
      (evalQValuesCosted defaultR2A2CapOps s2 obs2 fwd2.1).val = x := ⟨_, rfl⟩
  have hQ2A1 : getB32 qVals2 (otherFin2 a0).val = .zero := by
    have hLinZ : ∀ i,
      i < 64 → getB32 s2.head.wLin ((otherFin2 a0).val * 64 + i) = .zero := h2.wLin_a1
    have hNlZ : ∀ i, i < 64 → getB32 s2.head.wNl ((otherFin2 a0).val * 64 + i) = .zero := h2.wNl_a1
    have hDotZ : ∀ (ws xs : Array Binary32) (base : Nat), (∀ i,
      i < 64 → getB32 ws (base + i) = .zero) →
        ∀ rem i (acc : Binary32), i + rem = 64 →
          foldNatRec rem i acc (fun cur j =>
            let wi := getB32 ws (base + j)
            if wi == .zero then cur else
              admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 xs j)))) = acc := by
      intro ws xs base hWZ rem; induction rem with
      | zero => intro _ _ _; rfl
      | succ rem ih =>
        intro i acc hS; unfold foldNatRec; dsimp only
        rw [hWZ i (by omega)]; simp only [beq_self_eq_true, ↓reduceIte];
          exact ih (i + 1) acc (by omega)
    let evalOne := fun j =>
      (CostedWith.bind
        (foldNatCosted s2.cfg.obsDim (getB32 s2.head.wBias j) fun cur i =>
          let wi := getB32 s2.head.wLin (j * s2.cfg.obsDim + i)
          CostedWith.op .readoutDot
            (if wi == .zero then cur else
              admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs2 i)))))
        fun q1 =>
          CostedWith.bind
            (foldNatCosted s2.cfg.bankSize q1 fun cur i =>
              let wi := getB32 s2.head.wNl (j * s2.cfg.bankSize + i)
              CostedWith.op .readoutDot
                (if wi == .zero then cur
                 else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 fwd2.1 i)))))
            fun q2 => CostedWith.op .readoutDot q2).val
    have hFoldEq : qVals2 =
      foldNatRec 2 0 (Array.mkEmpty 2) (fun out j => out.push (evalOne j)) := by
      rw [← hQValsDef]; unfold evalQValuesCosted; rw [foldNatCosted_val]; unfold foldNat
      have hE : ∀ (out : Array Binary32) j,
          (CostedWith.bind
            (foldNatCosted s2.cfg.obsDim (getB32 s2.head.wBias j) fun cur i =>
              let wi := getB32 s2.head.wLin (j * s2.cfg.obsDim + i)
              CostedWith.op .readoutDot
                (if wi == .zero then cur
                 else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs2 i)))))
            fun q1 =>
              CostedWith.bind
                (foldNatCosted s2.cfg.bankSize q1 fun cur i =>
                  let wi := getB32 s2.head.wNl (j * s2.cfg.bankSize + i)
                  CostedWith.op .readoutDot
                    (if wi == .zero then cur
                     else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 fwd2.1 i)))))
                fun q2 => CostedWith.op .readoutDot (out.push q2)).val = out.push (evalOne j) := by
        intro out j; simp [evalOne, costedBind_val, CostedWith.op_val]
      change foldNatRec 2 0 (Array.mkEmpty 2) _ = _
      unfold foldNatRec; dsimp only; rw [hE]; unfold foldNatRec; dsimp only; rw [hE]; rfl
    have hPush2 : getB32 (foldNatRec 2 0 (Array.mkEmpty 2) fun out j => out.push (evalOne j))
        (otherFin2 a0).val = evalOne (otherFin2 a0).val := by
      rcases otherFin2 a0 with ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
    rw [hFoldEq, hPush2]; dsimp only [evalOne]
    simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val, h2.cfg_eq, cfgForWire_obsDim,
      cfgForWire_bankSize, h2.wBias_a1]
    unfold foldNat
    rw [hDotZ s2.head.wLin obs2 _ hLinZ 64 0 .zero rfl,
      hDotZ s2.head.wNl fwd2.1 _ hNlZ 64 0 .zero rfl]
  have hSelAct2 : (@selectActionRawCosted w defaultR2A2CapOps s2.cfg qVals2 p2.available
    s2.rng).val.1 =
      otherFin2 a0 :=
    selectActionRaw_singleton w s2.cfg qVals2 p2.available (otherFin2 a0)
      (fun x => perc_singleton_allowed (otherFin2 a0) x) s2.rng
  have hSelRng2 := selectActionRaw_rng w s2.cfg qVals2 p2.available s2.rng
  let rng3 := Rng.advance 2 s2.rng
  have hSelAct2' : (selectActionRawCosted defaultR2A2CapOps s2.cfg
      (evalQValuesCosted defaultR2A2CapOps s2
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s2.cfg p2.obs).val
        (forwardBankCosted defaultR2A2CapOps s2
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s2.cfg p2.obs).val).val.1).val
      p2.available s2.rng).val.1 = otherFin2 a0 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hSelAct2
  have hSelRng2' : (selectActionRawCosted defaultR2A2CapOps s2.cfg
      (evalQValuesCosted defaultR2A2CapOps s2
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s2.cfg p2.obs).val
        (forwardBankCosted defaultR2A2CapOps s2
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s2.cfg p2.obs).val).val.1).val
      p2.available s2.rng).val.2 = rng3 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hSelRng2
  have hQ2A1' : getB32 (evalQValuesCosted defaultR2A2CapOps s2
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s2.cfg p2.obs).val
      (forwardBankCosted defaultR2A2CapOps s2
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s2.cfg p2.obs).val).val.1).val
      (otherFin2 a0).val = .zero := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hQ2A1
  have hStepEq := r2a2Step_unfold_perc s2 p2 (otherFin2 a0) .zero rng3 hSelAct2' hSelRng2' hQ2A1'
  dsimp only at hStepEq
  rw [hObsDef, hFwdDef] at hStepEq
  change (r2a2CapWireFactory.step w s2 p2).1 = otherFin2 a0 ∧
    PercInv3 seed a0 rPos (r2a2CapWireFactory.step w s2 p2).2
  rw [hStepEq]; refine ⟨rfl, ?_⟩; dsimp only
  obtain ⟨pr2, hPr2, hPrAct, hPrQ, hPrObs, hPrFeats⟩ := h2.prev_eq
  unfold stepCoreUpdateCosted; simp only [costedBind_val, CostedWith.op_val, hPr2]
  let td2 : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  have hAdRew : admitOp defaultR2A2CapOps p2.reward = td2 := perc_admit_unit rPos
  have hRn : applyRewNorm defaultR2A2CapOps s2.cfg s2.sigmaR (admitOp defaultR2A2CapOps p2.reward) =
      (Binary32.one, td2) := by
    rw [hAdRew, h2.cfg_eq, h2.sigmaR_one]; exact perc_applyRewNorm_unit_one rPos
  have hTdEq : (td2.add ((s2.cfg.gamma.mul .zero).sub pr2.qVal)).project ⟨0x43800000⟩ = td2 := by
    rw [h2.cfg_eq, cfgForWire_gamma, hPrQ]; exact perc_td_unit_eq rPos
  have hTdF : td2.Finite := by cases rPos <;> [exact b32_negOne_fin; exact b32_one_fin]
  have hTdB : |numerical32 td2| ≤ 1 := by
    cases rPos <;> dsimp only [td2]
    · simp only [Bool.false_eq_true, ↓reduceIte, b32_negOne_num]; norm_num
    · simp only [↓reduceIte, b32_one_num]; norm_num
  unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, hRn, hTdEq]
  let s2' : Acorn.R2A2Cap.AgentState w :=
    { cfg := s2.cfg, rng := rng3, stepCount := s2.stepCount, gtAccrual := s2.gtAccrual,
      sigmaR := Binary32.one, sparse := s2.sparse, head := s2.head, stats := s2.stats,
      prev := some pr2 }
  let a1 := otherFin2 a0
  have hBaseCase : a1.val * 64 = 0 ∨ a1.val * 64 = 64 := by
    rcases a1 with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> [left;
      right] <;> rfl
  have hLinB := updateBlockBetas_zero_hs_unit_xs .linear (a1.val * 64) td2 pr2.obs
    s2.head.betaLin s2.head.hLin s2.head.vLin (Or.inl rfl)
    (by rcases hBaseCase with h | h <;> omega) hTdF hTdB
    (fun i _ => by
      rw [hPrObs i]
      by_cases hA : 32 ≤ i ∧ i < 36
      · rw [ite_eq_left hA]; exact ⟨cNeg32_fin, by rw [cNeg32_num]; norm_num⟩
      · rw [ite_eq_right hA]
        by_cases hB : 48 ≤ i ∧ i < 52
        · rw [ite_eq_left hB]; exact ⟨cPos32_fin, by rw [cPos32_num]; norm_num⟩
        · rw [ite_eq_right hB]; exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
    h2.betaLin_init h2.hLin_a1 h2.vLin_zero
  have hNlB := updateBlockBetas_zero_hs_unit_xs .nonlinear (a1.val * 64) td2 pr2.feats
    s2.head.betaNl s2.head.hNl s2.head.vNl (Or.inr rfl)
    (by rcases hBaseCase with h | h <;> omega) hTdF hTdB
    (fun u hu => ⟨(hPrFeats u hu).1, (hPrFeats u hu).2.trans (percB0_le_one hu)⟩)
    h2.betaNl_init h2.hNl_a1 h2.vNl_zero
  obtain ⟨upd2, hUpdDef⟩ : ∃ x, (updateHeadBetasCosted defaultR2A2CapOps s2' pr2 td2).val = x :=
    ⟨_, rfl⟩
  have hUpdLin : upd2.lin = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .linear 64
      (a1.val * 64) td2 pr2.obs s2.head.betaLin s2.head.hLin s2.head.vLin).val := by
    rw [← hUpdDef, updateHeadBetas_lin_eq]; dsimp only [s2', a1]
    rw [h2.cfg_eq, hPrAct, cfgForWire_obsDim]
  have hUpdNl : upd2.nl = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .nonlinear 64
      (a1.val * 64) td2 pr2.feats s2.head.betaNl s2.head.hNl s2.head.vNl).val := by
    rw [← hUpdDef, updateHeadBetas_nl_eq]; dsimp only [s2', a1]
    rw [h2.cfg_eq, hPrAct, cfgForWire_bankSize]
  have hWLin2 := updateWeightSlice_perc_lin rPos false (a1.val * 64) pr2.obs s2.head.wLin upd2.lin.1
    s2.head.hLin hBaseCase h2.sizes.2.2.2.2.1 (fun i => by simpa using hPrObs i)
    h2.wLin_a1 (by rw [hUpdLin]; exact hLinB.1)
  have hWNl2 := updateWeightSlice_perc_nl rPos (a1.val * 64) pr2.feats s2.head.wNl upd2.nl.1
    s2.head.hNl hBaseCase h2.sizes.2.2.2.2.2.1 hPrFeats
    h2.wNl_a1 (by rw [hUpdNl]; exact hNlB.1)
  have hSp2 := updateSparseBank_zero_action_wNl s2.sparse s2.head.wNl pr2 td2 hTdF
    (fun i => by
      rw [hPrObs i]; split
      · exact cNeg32_fin
      · split
        · exact cPos32_fin
        · exact b32_zero_fin)
    (fun u hu => by rw [hPrAct]; exact h2.wNl_a1 u hu) h2.valB_zero h2.gateB_zero h2.vSp_zero
    h2.valW_bound h2.gateW_bound ⟨h2.sizes.2.2.2.2.2.2.1, h2.sizes.2.2.2.2.2.2.2⟩
  obtain ⟨hd2, hHdDef⟩ : ∃ x,
      (updateReadoutWeightsCosted defaultR2A2CapOps s2' pr2 td2 upd2).val = x := ⟨_, rfl⟩
  obtain ⟨sp2, hSpDef⟩ : ∃ x,
      (updateSparseBankWeightsCosted defaultR2A2CapOps s2.cfg s2.sparse s2.head.wNl pr2 td2).val =
      x := ⟨_, rfl⟩
  have hSp2Eq : sp2 = (updateSparseBankWeightsCosted defaultR2A2CapOps (Config.forWire w)
      s2.sparse s2.head.wNl pr2 td2).val := by rw [← hSpDef, h2.cfg_eq]
  obtain ⟨u2, hUDef⟩ : ∃ x,
      (updateUtilitiesCosted defaultR2A2CapOps { s2' with sparse := sp2, head := hd2 }
        fwd2.1).val = x := ⟨_, rfl⟩
  have hU := r2a2_updateUtilities_preserves { s2' with sparse := sp2, head := hd2 } fwd2.1
  rw [hUDef] at hU
  have hMat : u2.stepCount + 1 < u2.cfg.maturity := by
    rw [hU.2.2.1, hU.1]; dsimp only [s2']
    rw [h2.cfg_eq, h2.stepCount_eq, cfgForWire_maturity]; decide
  have hGt := r2a2_applyGt_noReplace { u2 with stepCount := u2.stepCount + 1 }
    hMat (hU.2.2.2.1.trans h2.gtAccrual_zero)
  have hUpdGoal : (updateHeadBetasCosted defaultR2A2CapOps
      { cfg := s2.cfg, rng := rng3, stepCount := s2.stepCount, gtAccrual := s2.gtAccrual,
        sigmaR := Binary32.one, sparse := s2.sparse, head := s2.head, stats := s2.stats,
        prev := some pr2 } pr2 td2).val = upd2 := hUpdDef
  have hHdGoal : (updateReadoutWeightsCosted defaultR2A2CapOps
      { cfg := s2.cfg, rng := rng3, stepCount := s2.stepCount, gtAccrual := s2.gtAccrual,
        sigmaR := Binary32.one, sparse := s2.sparse, head := s2.head, stats := s2.stats,
        prev := some pr2 } pr2 td2 upd2).val = hd2 := hHdDef
  have hUGoal : (updateUtilitiesCosted defaultR2A2CapOps
      { cfg := s2.cfg, rng := rng3, stepCount := s2.stepCount, gtAccrual := s2.gtAccrual,
        sigmaR := Binary32.one, sparse := sp2, head := hd2, stats := s2.stats,
        prev := some pr2 } fwd2.1).val = u2 := hUDef
  rw [hUpdGoal, hHdGoal, hSpDef, hUGoal, hGt]; dsimp only
  have hBias2 : getB32 hd2.wBias a1.val = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
      getB32 hd2.hBias a1.val = (if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
      getB32 hd2.vBias a1.val = .zero ∧
      getB32 hd2.betaBias a1.val = r2a2BetaBiasInitConst := by
    rw [← hHdDef, ← hUpdDef]
    exact perc_bias1_from_zeros s2' pr2 a1 rPos h2.cfg_eq hPrAct h2.wBias_a1 h2.hBias_a1 h2.vBias_a1
      (h2.betaBias_init _ (otherFin2 a0).isLt)
      h2.sizes.1 h2.sizes.2.1 h2.sizes.2.2.1 h2.sizes.2.2.2.1
  have hNeVal : a0.val ≠ a1.val := fun h => otherFin2_ne a0 (Fin.ext h.symm)
  have hHdWLin : hd2.wLin = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td2 Binary32.one 64 (a1.val * 64) pr2.obs s2.head.wLin upd2.lin.1
      s2.head.hLin).val.1 := by
    rw [← hHdDef, updateReadoutWeights_wLin_eq]; dsimp only [s2', a1]
    rw [h2.cfg_eq, hPrAct, cfgForWire_obsDim, cfgForWire_weightBound, hUpdLin, hLinB.2.2.1]
  have hHdWNl : hd2.wNl = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td2 Binary32.one 64 (a1.val * 64) pr2.feats s2.head.wNl upd2.nl.1
      s2.head.hNl).val.1 := by
    rw [← hHdDef, updateReadoutWeights_wNl_eq]; dsimp only [s2', a1]
    rw [h2.cfg_eq, hPrAct, cfgForWire_bankSize, cfgForWire_weightBound, hUpdNl, hNlB.2.2.1]
  refine
    { cfg_eq := h2.cfg_eq
      rng_eq := by rw [hU.2.1]; dsimp only [s2', rng3]; rw [h2.rng_eq, ← Rng.advance_add]
      stepCount_eq := by rw [hU.2.2.1]; dsimp only [s2']; rw [h2.stepCount_eq]
      gtAccrual_zero := hU.2.2.2.1.trans h2.gtAccrual_zero
      sigmaR_one := hU.2.2.2.2.1
      valB_zero := by rw [hU.2.2.2.2.2.1, hSp2Eq]; exact hSp2.2.2.1
      gateB_zero := by rw [hU.2.2.2.2.2.1, hSp2Eq]; exact hSp2.2.2.2.1
      vSp_zero := by rw [hU.2.2.2.2.2.1, hSp2Eq]; exact hSp2.2.2.2.2.1
      valW_bound := by rw [hU.2.2.2.2.2.1, hSp2Eq]; exact hSp2.2.2.2.2.2.1
      gateW_bound := by rw [hU.2.2.2.2.2.1, hSp2Eq]; exact hSp2.2.2.2.2.2.2
      wBias_a0 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_wBias_eq]
        dsimp only [s2']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h2.wBias_a0
      hBias_a0 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_hBias_eq]
        dsimp only [s2']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h2.hBias_a0
      vBias_a0 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vBias_eq]
        dsimp only [s2']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h2.vBias_a0
      wBias_a1 := by rw [hU.2.2.2.2.2.2.1]; exact hBias2.1
      hBias_a1 := by rw [hU.2.2.2.2.2.2.1]; exact hBias2.2.1
      vBias_a1 := by rw [hU.2.2.2.2.2.2.1]; exact hBias2.2.2.1
      betaBias_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1]
        by_cases hEq : i = a1.val
        · rw [hEq]; exact hBias2.2.2.2
        · rw [← hHdDef, updateReadoutWeights_betaBias_eq]; dsimp only [s2']
          rw [hPrAct, getB32_setB32_ne _ _ _ _ hEq]; exact h2.betaBias_init i hi
      wLin_a0 := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, hHdWLin]
        rw [hWLin2.2.2 _ (fin2_block_disjoint a0 i hi)]; exact h2.wLin_a0 i hi
      wLin_a1 := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, hHdWLin]
        have h := hWLin2.2.1 i hi
        dsimp only [a1, td2] at h ⊢
        have hTF : (true == false) = false := rfl
        cases rPos <;>
          simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hTF] at h ⊢ <;>
          exact h
      vLin_zero := fun i => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vLin_eq, hUpdLin]
        exact hLinB.2.2.2 i
      betaLin_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_betaLin_eq, hUpdLin]
        exact hLinB.2.1 i hi
      wNl_bound := fun a u hu => by
        rw [hU.2.2.2.2.2.2.1, hHdWNl]
        rcases fin2_eq_or_eq_other a0 a with hEq | hEq
        · rw [hEq, hWNl2.2.2 _ (fin2_block_disjoint a0 u hu)]; exact h2.wNl_a0 u hu
        · rw [hEq]; exact hWNl2.2.1 u hu
      vNl_zero := fun i => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vNl_eq, hUpdNl]
        exact hNlB.2.2.2 i
      betaNl_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_betaNl_eq, hUpdNl]
        exact hNlB.2.1 i hi
      sizes := by
        rw [hU.2.2.2.2.2.2.1, hU.2.2.2.2.2.1, hSp2Eq, ← hHdDef]
        have hBS := updateReadoutWeights_bias_sizes_eq w s2' pr2 td2 upd2
        exact ⟨hBS.1.trans h2.sizes.1, hBS.2.1.trans h2.sizes.2.1,
          hBS.2.2.1.trans h2.sizes.2.2.1, hBS.2.2.2.trans h2.sizes.2.2.2.1,
          by rw [hHdDef, hHdWLin]; exact hWLin2.1, by rw [hHdDef, hHdWNl]; exact hWNl2.1,
          hSp2.1, hSp2.2.1⟩
      prev_eq := ⟨_, rfl, rfl, rfl, hObs2Z, hFwd2.1, hFwd2.2.1, hFwd2.2.2⟩ }

theorem perc_step3 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s3 : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (h3 : PercInv3 seed a0 rPos s3) :
    let w := perceivingProbeWireInterface
    let p3 : PolyPercept w.iface :=
    perceivingProbePercept perceivingEmptyObs (singletonMask2 a0) Binary32.zero
    let out := r2a2CapWireFactory.step w s3 p3
    out.1 = a0 ∧ PercInv4 seed a0 rPos out.2 := by
  dsimp only
  let w := perceivingProbeWireInterface
  let p3 : PolyPercept w.iface :=
    perceivingProbePercept perceivingEmptyObs (singletonMask2 a0) Binary32.zero
  obtain ⟨obs3, hObsDef⟩ : ∃ x,
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s3.cfg p3.obs).val = x := ⟨_, rfl⟩
  have hObs3Z : ∀ i, getB32 obs3 i = .zero := by
    rw [← hObsDef]
    exact encodeObs_allZero s3.cfg p3.obs rfl (fun j => by
      simp [p3, perceivingProbePercept, perceivingEmptyObs, Vector.get])
  obtain ⟨fwd3, hFwdDef⟩ : ∃ x, (forwardBankCosted defaultR2A2CapOps s3 obs3).val = x := ⟨_, rfl⟩
  have hFwd3 : (∀ u, getB32 fwd3.1 u = .zero) ∧
      (∀ u, getB32 fwd3.2.1 u = .zero) ∧ (∀ u, getB32 fwd3.2.2 u = .zero) := by
    rw [← hFwdDef]
    exact forwardBank_allZero w s3 obs3 hObs3Z h3.valB_zero h3.gateB_zero
      (fun k => (h3.valW_bound k).1) (fun k => (h3.gateW_bound k).1)
  obtain ⟨qVals3, hQValsDef⟩ : ∃ x,
      (evalQValuesCosted defaultR2A2CapOps s3 obs3 fwd3.1).val = x := ⟨_, rfl⟩
  have hWLinF : ∀ i,
    (getB32 s3.head.wLin i).Finite ∧ |numerical32 (getB32 s3.head.wLin i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [h3.wLin_a0 k hk]; split
        · cases rPos
          · exact ⟨wStepM_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
          · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
        · split
          · cases rPos
            · exact ⟨wStepM_fin, by
                simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
            · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
          · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
      · rw [h3.wLin_a1 k hk]; split
        · cases rPos
          · exact ⟨wStepP_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepP_num]; norm_num⟩
          · exact ⟨wStepM_fin, by simp only [↓reduceIte, wStepM_num]; norm_num⟩
        · split
          · cases rPos
            · exact ⟨wStepM_fin, by
                simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
            · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
          · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
    · unfold getB32; rw [dite_eq_right (by rw [h3.sizes.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hWNlF : ∀ i, (getB32 s3.head.wNl i).Finite ∧ |numerical32 (getB32 s3.head.wNl i)| ≤ 1 := by
    intro i
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · have h := h3.wNl_bound a0 k hk
        exact ⟨h.1, h.2.trans (by linarith [percB0_le_one hk])⟩
      · have h := h3.wNl_bound (otherFin2 a0) k hk
        exact ⟨h.1, h.2.trans (by linarith [percB0_le_one hk])⟩
    · unfold getB32; rw [dite_eq_right (by rw [h3.sizes.2.2.2.2.2.1]; omega)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hQ3A0 : getB32 qVals3 a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const := by
    rw [← hQValsDef]
    have hEq := evalQValues_of_zeroObs_zeroFeats s3 obs3 fwd3.1 h3.cfg_eq hObs3Z hFwd3.1
      (fun i => (hWLinF i).1) (fun i => (hWNlF i).1) a0
      (by rw [h3.wBias_a0]; cases rPos <;> [exact r2a2BiasNeg1_fin; exact r2a2BiasPos1_fin])
      (by rw [h3.wBias_a0]; cases rPos
          · simp only [Bool.false_eq_true, ↓reduceIte, r2a2BiasNeg1_num]; norm_num
          · simp only [↓reduceIte, r2a2BiasPos1_num]; norm_num)
      (by rw [h3.wBias_a0]; cases rPos
          · simp only [Bool.false_eq_true, ↓reduceIte, r2a2BiasNeg1_num]; norm_num
          · simp only [↓reduceIte, r2a2BiasPos1_num]; norm_num)
    exact hEq.trans h3.wBias_a0
  have hSelAct3 : (@selectActionRawCosted w defaultR2A2CapOps s3.cfg qVals3 p3.available
    s3.rng).val.1 = a0 :=
    selectActionRaw_singleton w s3.cfg qVals3 p3.available a0
      (fun x => perc_singleton_allowed a0 x) s3.rng
  have hSelRng3 := selectActionRaw_rng w s3.cfg qVals3 p3.available s3.rng
  let rng4 := Rng.advance 2 s3.rng
  let qA0 : Binary32 := if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  have hSelAct3' : (selectActionRawCosted defaultR2A2CapOps s3.cfg
      (evalQValuesCosted defaultR2A2CapOps s3
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s3.cfg p3.obs).val
        (forwardBankCosted defaultR2A2CapOps s3
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s3.cfg p3.obs).val).val.1).val
      p3.available s3.rng).val.1 = a0 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hSelAct3
  have hSelRng3' : (selectActionRawCosted defaultR2A2CapOps s3.cfg
      (evalQValuesCosted defaultR2A2CapOps s3
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s3.cfg p3.obs).val
        (forwardBankCosted defaultR2A2CapOps s3
          (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s3.cfg p3.obs).val).val.1).val
      p3.available s3.rng).val.2 = rng4 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hSelRng3
  have hQ3A0' : getB32 (evalQValuesCosted defaultR2A2CapOps s3
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s3.cfg p3.obs).val
      (forwardBankCosted defaultR2A2CapOps s3
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps s3.cfg p3.obs).val).val.1).val
      a0.val = qA0 := by
    rw [hObsDef, hFwdDef, hQValsDef]; exact hQ3A0
  have hStepEq := r2a2Step_unfold_perc s3 p3 a0 qA0 rng4 hSelAct3' hSelRng3' hQ3A0'
  dsimp only at hStepEq
  rw [hObsDef, hFwdDef] at hStepEq
  change (r2a2CapWireFactory.step w s3 p3).1 = a0 ∧
    PercInv4 seed a0 rPos (r2a2CapWireFactory.step w s3 p3).2
  rw [hStepEq]; refine ⟨rfl, ?_⟩; dsimp only
  obtain ⟨pr3, hPr3, hPrAct, hPrQ, hPrObs, hPrFeats, hPrP, hPrQPre⟩ := h3.prev_eq
  unfold stepCoreUpdateCosted; simp only [costedBind_val, CostedWith.op_val, hPr3]
  have hP3R : p3.reward = Binary32.zero := rfl
  have hRn : applyRewNorm defaultR2A2CapOps s3.cfg s3.sigmaR (admitOp defaultR2A2CapOps p3.reward) =
      (Binary32.one, .zero) := by
    rw [hP3R, h3.cfg_eq, h3.sigmaR_one]; exact perc_applyRewNorm_zero
  let td3 : Binary32 := td3Val rPos
  have hTdEq : (Binary32.zero.add ((s3.cfg.gamma.mul qA0).sub pr3.qVal)).project ⟨0x43800000⟩ =
    td3 := by
    rw [h3.cfg_eq, cfgForWire_gamma, hPrQ]; exact perc_td3_eval rPos
  have hTdFB : td3.Finite ∧ |numerical32 td3| ≤ 1 := perc_td3_bounds rPos
  unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, hRn, hTdEq]
  let s3' : Acorn.R2A2Cap.AgentState w :=
    { cfg := s3.cfg, rng := rng4, stepCount := s3.stepCount, gtAccrual := s3.gtAccrual,
      sigmaR := Binary32.one, sparse := s3.sparse, head := s3.head, stats := s3.stats,
      prev := some pr3 }
  let a1 := otherFin2 a0
  have hLinB := updateBlockBetas_zero_xs (Config.forWire w) .linear 64 (a1.val * 64) 128 td3
    pr3.obs s3.head.betaLin s3.head.hLin s3.head.vLin (by have := a1.isLt; omega) hPrObs
    h3.betaLin_init h3.vLin_zero (cfgForWire_betaMin w) (cfgForWire_betaMaxLin w)
    (Or.inl (cfgForWire_etaLin w))
  have hNlB := updateBlockBetas_zero_xs (Config.forWire w) .nonlinear 64 (a1.val * 64) 128 td3
    pr3.feats s3.head.betaNl s3.head.hNl s3.head.vNl (by have := a1.isLt; omega) hPrFeats
    h3.betaNl_init h3.vNl_zero (cfgForWire_betaMin w) (cfgForWire_betaMaxNl w)
    (Or.inr (cfgForWire_etaNl w))
  obtain ⟨upd3, hUpdDef⟩ : ∃ x, (updateHeadBetasCosted defaultR2A2CapOps s3' pr3 td3).val = x :=
    ⟨_, rfl⟩
  have hUpdLin : upd3.lin = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .linear 64
      (a1.val * 64) td3 pr3.obs s3.head.betaLin s3.head.hLin s3.head.vLin).val := by
    rw [← hUpdDef, updateHeadBetas_lin_eq]
    dsimp only [s3', a1]
    rw [h3.cfg_eq, hPrAct, cfgForWire_obsDim]
  have hUpdNl : upd3.nl = (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .nonlinear 64
      (a1.val * 64) td3 pr3.feats s3.head.betaNl s3.head.hNl s3.head.vNl).val := by
    rw [← hUpdDef, updateHeadBetas_nl_eq]
    dsimp only [s3', a1]
    rw [h3.cfg_eq, hPrAct, cfgForWire_bankSize]
  have hWLin3 := updateWeightSlice_zero_xs_preserves td3 (a1.val * 64) pr3.obs s3.head.wLin
    upd3.lin.1 s3.head.hLin (by have := a1.isLt; omega) h3.sizes.2.2.2.2.1 hTdFB.1
    (hTdFB.2.trans (by norm_num)) hPrObs hWLinF (by rw [hUpdLin]; exact hLinB.1)
  have hWNl3 := updateWeightSlice_zero_xs_preserves td3 (a1.val * 64) pr3.feats s3.head.wNl
    upd3.nl.1 s3.head.hNl (by have := a1.isLt; omega) h3.sizes.2.2.2.2.2.1 hTdFB.1
    (hTdFB.2.trans (by norm_num)) hPrFeats hWNlF (by rw [hUpdNl]; exact hNlB.1)
  have hSp3 := updateSparseBank_zeroObs_step s3.sparse s3.head.wNl pr3 td3 0 le_rfl (by norm_num)
    hTdFB.1 hTdFB.2
    (fun u hu => by
      have h := h3.wNl_bound pr3.action u hu
      exact ⟨h.1, h.2.trans (by linarith [percB0_le_one hu])⟩)
    hPrObs hPrP hPrQPre
    (fun u => ⟨by rw [h3.valB_zero u]; exact b32_zero_fin, fun _ => h3.valB_zero u,
      by rw [h3.valB_zero u, b32_zero_num, abs_zero]⟩)
    (fun u => ⟨by rw [h3.gateB_zero u]; exact b32_zero_fin, fun _ => h3.gateB_zero u,
      by rw [h3.gateB_zero u, b32_zero_num, abs_zero]⟩)
    (fun u _ => h3.vSp_zero u) h3.valW_bound h3.gateW_bound
    ⟨h3.sizes.2.2.2.2.2.2.1, h3.sizes.2.2.2.2.2.2.2⟩
  obtain ⟨hd3, hHdDef⟩ : ∃ x,
      (updateReadoutWeightsCosted defaultR2A2CapOps s3' pr3 td3 upd3).val = x := ⟨_, rfl⟩
  obtain ⟨sp3, hSpDef⟩ : ∃ x,
      (updateSparseBankWeightsCosted defaultR2A2CapOps s3.cfg s3.sparse s3.head.wNl pr3 td3).val =
      x := ⟨_, rfl⟩
  have hSp3Eq : sp3 = (updateSparseBankWeightsCosted defaultR2A2CapOps (Config.forWire w)
      s3.sparse s3.head.wNl pr3 td3).val := by rw [← hSpDef, h3.cfg_eq]
  obtain ⟨u3, hUDef⟩ : ∃ x,
      (updateUtilitiesCosted defaultR2A2CapOps { s3' with sparse := sp3, head := hd3 }
        fwd3.1).val = x := ⟨_, rfl⟩
  have hU := r2a2_updateUtilities_preserves { s3' with sparse := sp3, head := hd3 } fwd3.1
  rw [hUDef] at hU
  have hMat : u3.stepCount + 1 < u3.cfg.maturity := by
    rw [hU.2.2.1, hU.1]; dsimp only [s3']
    rw [h3.cfg_eq, h3.stepCount_eq, cfgForWire_maturity]; decide
  have hGt := r2a2_applyGt_noReplace { u3 with stepCount := u3.stepCount + 1 }
    hMat (hU.2.2.2.1.trans h3.gtAccrual_zero)
  have hUpdGoal : (updateHeadBetasCosted defaultR2A2CapOps
      { cfg := s3.cfg, rng := rng4, stepCount := s3.stepCount, gtAccrual := s3.gtAccrual,
        sigmaR := Binary32.one, sparse := s3.sparse, head := s3.head, stats := s3.stats,
        prev := some pr3 } pr3 td3).val = upd3 := hUpdDef
  have hHdGoal : (updateReadoutWeightsCosted defaultR2A2CapOps
      { cfg := s3.cfg, rng := rng4, stepCount := s3.stepCount, gtAccrual := s3.gtAccrual,
        sigmaR := Binary32.one, sparse := s3.sparse, head := s3.head, stats := s3.stats,
        prev := some pr3 } pr3 td3 upd3).val = hd3 := hHdDef
  have hUGoal : (updateUtilitiesCosted defaultR2A2CapOps
      { cfg := s3.cfg, rng := rng4, stepCount := s3.stepCount, gtAccrual := s3.gtAccrual,
        sigmaR := Binary32.one, sparse := sp3, head := hd3, stats := s3.stats,
        prev := some pr3 } fwd3.1).val = u3 := hUDef
  rw [hUpdGoal, hHdGoal, hSpDef, hUGoal, hGt]; dsimp only
  have hWB3A1 : getB32 hd3.wBias a1.val = if rPos then s3pWBias else s3mWBias := by
    rw [← hHdDef, updateReadoutWeights_wBias_eq, ← hUpdDef, updateHeadBetas_effABias_eq]
    dsimp only [s3', a1]
    rw [hPrAct, h3.cfg_eq, getB32_setB32_eq _ _ _ (by rw [h3.sizes.1]; exact (otherFin2 a0).isLt),
      h3.wBias_a1, h3.hBias_a1, h3.vBias_a1, h3.betaBias_init _ (otherFin2 a0).isLt]
    exact perc_bias3_eval rPos
  have hNeVal : a0.val ≠ a1.val := fun h => otherFin2_ne a0 (Fin.ext h.symm)
  have hHdWLin : hd3.wLin = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td3 Binary32.one 64 (a1.val * 64) pr3.obs s3.head.wLin upd3.lin.1
      s3.head.hLin).val.1 := by
    rw [← hHdDef, updateReadoutWeights_wLin_eq]
    dsimp only [s3', a1]
    rw [h3.cfg_eq, hPrAct, cfgForWire_obsDim, cfgForWire_weightBound, hUpdLin, hLinB.2.2.1]
  have hHdWNl : hd3.wNl = (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td3 Binary32.one 64 (a1.val * 64) pr3.feats s3.head.wNl upd3.nl.1
      s3.head.hNl).val.1 := by
    rw [← hHdDef, updateReadoutWeights_wNl_eq]
    dsimp only [s3', a1]
    rw [h3.cfg_eq, hPrAct, cfgForWire_bankSize, cfgForWire_weightBound, hUpdNl, hNlB.2.2.1]
  have hWLinExact : ∀ i, getB32 hd3.wLin i = getB32 s3.head.wLin i := fun i => by
    rw [hHdWLin]
    refine hWLin3.2.2 i ?_
    by_cases hi : i < 128
    · rcases fin2_idx_split a0 i hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [h3.wLin_a0 k hk]; split
        · right
          cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
            norm_num
        · split
          · right
            cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
              norm_num
          · left; rfl
      · rw [h3.wLin_a1 k hk]; split
        · right
          cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
            norm_num
        · split
          · right
            cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;>
              norm_num
          · left; rfl
    · left; unfold getB32; rw [dite_eq_right (by rw [h3.sizes.2.2.2.2.1]; omega)]
  refine
    { cfg_eq := h3.cfg_eq
      rng_eq := by rw [hU.2.1]; dsimp only [s3', rng4]; rw [h3.rng_eq, ← Rng.advance_add]
      stepCount_eq := by rw [hU.2.2.1]; dsimp only [s3']; rw [h3.stepCount_eq]
      gtAccrual_zero := hU.2.2.2.1.trans h3.gtAccrual_zero
      sigmaR_one := hU.2.2.2.2.1
      valB_bound := fun u => by
        rw [hU.2.2.2.2.2.1, hSp3Eq]
        have h := hSp3.2.2.1 u
        exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      gateB_bound := fun u => by
        rw [hU.2.2.2.2.2.1, hSp3Eq]
        have h := hSp3.2.2.2.1 u
        exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      vSp_even := fun u hu => by rw [hU.2.2.2.2.2.1, hSp3Eq]; exact hSp3.2.2.2.2.1 u hu
      valW_bound := by rw [hU.2.2.2.2.2.1, hSp3Eq]; exact hSp3.2.2.2.2.2.1
      gateW_bound := by rw [hU.2.2.2.2.2.1, hSp3Eq]; exact hSp3.2.2.2.2.2.2
      wBias_a0 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_wBias_eq]
        dsimp only [s3']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]; exact h3.wBias_a0
      betaBias_a0 := by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_betaBias_eq]
        dsimp only [s3']; rw [hPrAct, getB32_setB32_ne _ _ _ _ hNeVal]
        exact h3.betaBias_init a0.val a0.isLt
      wBias_a1 := by rw [hU.2.2.2.2.2.2.1]; exact hWB3A1
      wLin_a0 := fun i hi => by rw [hU.2.2.2.2.2.2.1, hWLinExact]; exact h3.wLin_a0 i hi
      wLin_a1 := fun i hi => by rw [hU.2.2.2.2.2.2.1, hWLinExact]; exact h3.wLin_a1 i hi
      vLin_zero := fun i => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vLin_eq, hUpdLin]
        exact hLinB.2.2.2 i
      betaLin_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_betaLin_eq, hUpdLin]
        exact hLinB.2.1 i hi
      wNl_bound := fun a u hu => by
        rw [hU.2.2.2.2.2.2.1, hHdWNl]
        have hP := hWNl3.2.1 (a.val * 64 + u)
        exact ⟨hP.1, by rw [hP.2]; exact (h3.wNl_bound a u hu).2⟩
      vNl_zero := fun i => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_vNl_eq, hUpdNl]
        exact hNlB.2.2.2 i
      betaNl_init := fun i hi => by
        rw [hU.2.2.2.2.2.2.1, ← hHdDef, updateReadoutWeights_betaNl_eq, hUpdNl]
        exact hNlB.2.1 i hi
      sizes := by
        rw [hU.2.2.2.2.2.2.1, hU.2.2.2.2.2.1, hSp3Eq, ← hHdDef]
        have hBS := updateReadoutWeights_bias_sizes_eq w s3' pr3 td3 upd3
        exact ⟨hBS.1.trans h3.sizes.1, hBS.2.1.trans h3.sizes.2.1,
          hBS.2.2.1.trans h3.sizes.2.2.1, hBS.2.2.2.trans h3.sizes.2.2.2.1,
          by rw [hHdDef, hHdWLin]; exact hWLin3.1, by rw [hHdDef, hHdWNl]; exact hWNl3.1,
          hSp3.1, hSp3.2.1⟩
      prev_eq := ⟨_, rfl, rfl, rfl, hObs3Z, hFwd3.1, hFwd3.2.1, hFwd3.2.2⟩ }

end AcornVerif.V2.AgentV2PerceivingFrame2Dyn
