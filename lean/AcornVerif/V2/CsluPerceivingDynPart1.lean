module

public import AcornVerif.V2.CsluBridgePart2
public import AcornVerif.V2.CsluBridgePart3b1
public import AcornVerif.V2.CsluPerceivingDynPart1a

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

private theorem initPool1ValW_perc_props (sp : SparseParams) (hSz : sp.valW.size = 512)
    (hB : ∀ k, (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4) :
    let sp1 := Acorn.Cslu.initPool1ValW sp (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    sp1.valW.size = 512 ∧ sp1.valB = sp.valB ∧ sp1.gateW = sp.gateW ∧
    sp1.gateB = sp.gateB ∧ sp1.vSp = sp.vSp ∧
    (∀ k, k < 256 → (getB32 sp1.valW k).Finite ∧ |numerical32 (getB32 sp1.valW k)| ≤ 1 / 4) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 sp1.valW (u * 8) = Binary32.one) ∧
    (∀ k, (getB32 sp1.valW k).Finite ∧ |numerical32 (getB32 sp1.valW k)| ≤ 1) := by
  dsimp only
  unfold Acorn.Cslu.initPool1ValW foldNat; dsimp only
  have hB64 : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.bankSize = 64 := rfl
  have hF16 : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn = 16 := rfl
  rw [hB64, hF16]
  have hRec : ∀ rem start (arr : Array Binary32), start + rem = 32 → arr.size = 512 →
      (∀ k, k < 256 → (getB32 arr k).Finite ∧ |numerical32 (getB32 arr k)| ≤ 1 / 4) →
      (∀ k, (getB32 arr k).Finite ∧ |numerical32 (getB32 arr k)| ≤ 1) →
      (∀ pu, pu < start → getB32 arr ((32 + pu) * 8) = Binary32.one) →
      let out := foldNatRec rem start arr fun a pu => setB32 a ((32 + pu) * 8) Binary32.one
      out.size = 512 ∧
      (∀ k, k < 256 → (getB32 out k).Finite ∧ |numerical32 (getB32 out k)| ≤ 1 / 4) ∧
      (∀ k, (getB32 out k).Finite ∧ |numerical32 (getB32 out k)| ≤ 1) ∧
      (∀ pu, pu < 32 → getB32 out ((32 + pu) * 8) = Binary32.one) := by
    intro rem; induction rem with
    | zero =>
      intro start arr hS hSzA hP0 hAll hDone
      have : start = 32 := by omega
      subst this; exact ⟨hSzA, hP0, hAll, hDone⟩
    | succ rem ih =>
      intro start arr hS hSzA hP0 hAll hDone
      unfold foldNatRec; dsimp only
      refine ih (start + 1) _ (by omega) (by rw [setB32_size_eq, hSzA])
        (fun k hk => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hP0 k hk)
        (fun k => by
          by_cases hE : k = (32 + start) * 8
          · rw [hE, getB32_setB32_eq _ _ _ (by omega)]
            exact ⟨b32_one_fin, by rw [b32_one_num]; norm_num⟩
          · rw [getB32_setB32_ne _ _ _ _ hE]; exact hAll k)
        (fun pu hpu => by
          by_cases hE : pu = start
          · subst hE; rw [getB32_setB32_eq _ _ _ (by omega)]
          · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hDone pu (by omega))
  have hR := hRec 32 0 sp.valW rfl hSz (fun k _ => hB k)
    (fun k => ⟨(hB k).1, (hB k).2.trans (by norm_num)⟩) (fun _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨hR.1, rfl, rfl, rfl, rfl, hR.2.1, fun u h1 h2 => ?_, hR.2.2.1⟩
  have hU : 32 + (u - 32) = u := by omega
  rw [← hU]; exact hR.2.2.2 (u - 32) (by omega)

private theorem initMemHead_odd_zero (r0 : Rng.Xoshiro256) :
    ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 1 →
      getB32 (Acorn.Cslu.initMemReadout Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) 2 r0).1.wMem
        (a.val * 16 + i) = .zero := by
  unfold Acorn.Cslu.initMemReadout foldNat; dsimp only
  have hMU : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).memUnits = 16 := rfl
  rw [hMU]
  have hRec : ∀ rem start (arr : Array Binary32) (r : Rng.Xoshiro256),
      start + rem = 16 → arr.size = 32 →
      (∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 1 → getB32 arr (a.val * 16 + i) = .zero) →
      ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 1 →
        getB32 (foldNatRec rem start (arr, r) fun p u =>
          if u % 2 == 0 then
            Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps p.1 16 u
              2 Acorn.Cslu.defaultWmScale p.2
          else (p.1, p.2)).1 (a.val * 16 + i) = .zero := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ hP a i hi hO; exact hP a i hi hO
    | succ rem ih =>
      intro start arr r hS hSz hP a i hi hO
      unfold foldNatRec; beta_reduce
      by_cases hEv : (start % 2 == 0) = true
      · rw [ite_eq_left hEv]
        have hStEv : start % 2 = 0 := beq_iff_eq.mp hEv
        have hCol := initBalancedCol_act2_props arr start hSz (by omega) r
        let nxt := Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps arr 16 start
          2 Acorn.Cslu.defaultWmScale r
        refine ih (start + 1) nxt.1 nxt.2 (by omega) hCol.1 (fun b j hj hJO => ?_) a i hi hO
        rw [hCol.2.1 (b.val * 16 + j)
          (by rcases b with ⟨v, hv⟩; dsimp only; omega)
          (by rcases b with ⟨v, hv⟩; dsimp only; omega)]
        exact hP b j hj hJO
      · rw [ite_eq_right hEv]
        exact ih (start + 1) arr r (by omega) hSz hP a i hi hO
  exact hRec 16 0 (Array.replicate 32 Binary32.zero) r0 rfl Array.size_replicate
    (fun _ _ _ _ => AgentV2Frame2.getB32_replicate_zero _ _)

theorem r2a2OpsFor_admitOp (cfg : Acorn.Cslu.Config) (x : Binary32) :
    admitOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) x =
      admitOp defaultR2A2CapOps x := rfl

theorem r2a2OpsFor_stepSizeOp (cfg : Acorn.Cslu.Config) (b : Binary32) :
    stepSizeOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) b =
      stepSizeOp defaultR2A2CapOps b := rfl

theorem r2a2OpsFor_updateBetaOp (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (blk : Block) (b db : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg blk b db =
      updateBetaOp defaultR2A2CapOps bcfg blk b db := rfl

theorem r2a2OpsFor_computeDb (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (td xi hi vOld : Binary32) :
    computeDb (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg td xi hi vOld =
      computeDb defaultR2A2CapOps bcfg td xi hi vOld := rfl

private theorem r2a2OpsFor_initRandomWeights (cfg : Acorn.Cslu.Config) (count : Nat)
    (rng : Acorn.Rng.Xoshiro256) :
    initRandomWeights (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) count rng =
      initRandomWeights defaultR2A2CapOps count rng := by
  unfold initRandomWeights foldNat
  have hRec : ∀ rem start (acc : Array Binary32 × Acorn.Rng.Xoshiro256),
      foldNatRec rem start acc (fun acc _ =>
        let (w, nextRng) := smallInitWeight
          (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) acc.2
        (acc.1.push w, nextRng)) =
      foldNatRec rem start acc (fun acc _ =>
        let (w, nextRng) := smallInitWeight defaultR2A2CapOps acc.2
        (acc.1.push w, nextRng)) := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro start acc; unfold foldNatRec; dsimp only
      have hSw : smallInitWeight (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) acc.2 =
          smallInitWeight defaultR2A2CapOps acc.2 := rfl
      rw [hSw]; exact ih (start + 1) _
  exact hRec count 0 _

private theorem r2a2OpsFor_initialWith (cfg : Acorn.Cslu.Config) (w : WireInterface)
    (bcfg : Config) (seed : UInt64) :
    AgentState.initialWith (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) w bcfg seed =
      AgentState.initialWith defaultR2A2CapOps w bcfg seed := by
  unfold AgentState.initialWith
  simp only [r2a2OpsFor_initRandomWeights, r2a2OpsFor_updateBetaOp]

theorem cslu_init_perc_props (seed : UInt64) : PercInitProps seed := by
  have hF0 := csluInit_fields perceivingProbeWireInterface seed
  have hEx0 := csluInit_mem_extra perceivingProbeWireInterface seed
  have hWM0 := csluInit_wMem_act2 perceivingProbeWireInterface rfl seed
  have hWf := Acorn.Cslu.csluWireInit_wellFormed perceivingProbeWireInterface seed
  have hActRng := csluInit_actRng perceivingProbeWireInterface seed
  have hBaseF := r2a2CapInit_fields perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)
  have hBaseSp :=
    r2a2CapInit_sparseWeights_bounds perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)
  have hBaseEq :
      AgentState.initialWith
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
        perceivingProbeWireInterface
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
        (seed ^^^ 0xbf58476d1ce4e5b9) =
      r2a2CapWireFactory.init perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9) := by
    rw [r2a2CapWireFactory_init_eq]; unfold AgentState.initial
    rw [r2a2OpsFor_initialWith, cslu_perc_cfg_base]
  have hAct2 : perceivingProbeWireInterface.iface.maxActions.word.toNat = 2 := rfl
  have hValWBaseSz :
      (r2a2CapWireFactory.init perceivingProbeWireInterface
        (seed ^^^ 0xbf58476d1ce4e5b9)).sparse.valW.size = 512 := by
    rw [r2a2CapWireFactory_init_eq]
    unfold AgentState.initial AgentState.initialWith; dsimp only
    rw [cfgForWire_bankSize, cfgForWire_fanIn]
    exact initRandomWeights_size defaultR2A2CapOps (64 * (16 / 2)) _
  have hBaseSz :
      (r2a2CapWireFactory.init perceivingProbeWireInterface
        (seed ^^^ 0xbf58476d1ce4e5b9)).head.wNl.size = 128 := by
    rw [r2a2CapWireFactory_init_eq]
    unfold AgentState.initial AgentState.initialWith; dsimp only
    exact Array.size_replicate
  have hInitEq : percInit seed =
      Acorn.Cslu.CsluState.initialWith Acorn.Cslu.defaultCsluOps perceivingProbeWireInterface
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) seed := by
    unfold percInit; rw [Acorn.Cslu.csluWireFactory_init_eq]; rfl
  have hP1 := initPool1ValW_perc_props
    (r2a2CapWireFactory.init perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)).sparse
    hValWBaseSz (fun k => ⟨(hBaseSp k).1, (hBaseSp k).2.1⟩)
  have hCr := initCrossExtra_perc_props
    (r2a2CapWireFactory.init perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)).rng
  have hHd := initPool1WNl_perc_props
    (r2a2CapWireFactory.init perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)).head
    (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
      (r2a2CapWireFactory.init perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)).rng).2
    hBaseSz hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZRep : ∀ (n i : Nat), getB32 (Array.replicate n Binary32.zero) i = .zero :=
    fun n i => AgentV2Frame2.getB32_replicate_zero n i
  have hSpEq : (percInit seed).sparse = Acorn.Cslu.initPool1ValW
      (r2a2CapWireFactory.init perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)).sparse
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) := by
    rw [hInitEq]; unfold Acorn.Cslu.CsluState.initialWith; dsimp only; rw [hBaseEq]
  have hCrEq : (percInit seed).cross = (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
      (r2a2CapWireFactory.init perceivingProbeWireInterface
        (seed ^^^ 0xbf58476d1ce4e5b9)).rng).1 := by
    rw [hInitEq]; unfold Acorn.Cslu.CsluState.initialWith; dsimp only; rw [hBaseEq]
  have hHdEq : (percInit seed).head = (Acorn.Cslu.initPool1WNl Acorn.Cslu.defaultCsluOps
      (r2a2CapWireFactory.init perceivingProbeWireInterface (seed ^^^ 0xbf58476d1ce4e5b9)).head
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) 2
      (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        (r2a2CapWireFactory.init perceivingProbeWireInterface
          (seed ^^^ 0xbf58476d1ce4e5b9)).rng).2).1 := by
    rw [hInitEq]; unfold Acorn.Cslu.CsluState.initialWith; dsimp only; rw [hAct2, hBaseEq]
  have hMemEq : (percInit seed).mem =
      Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) := by
    rw [hInitEq]; unfold Acorn.Cslu.CsluState.initialWith; rfl
  refine
    { cfg := hF0.1
      stepCount := hF0.2.1
      actRng := hActRng
      sigmaR := hF0.2.2.2.1
      prev := hF0.2.2.2.2.1
      gtP0 := hF0.2.2.2.2.2.1
      gtP1 := hF0.2.2.2.2.2.2.1
      valB := by rw [hSpEq, hP1.2.1]; exact hBaseF.2.2.2.2.2.1
      gateB := by rw [hSpEq, hP1.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.1
      vSp := by rw [hSpEq, hP1.2.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.2.1
      valWP0 := by rw [hSpEq]; exact hP1.2.2.2.2.2.1
      valWP1 := by rw [hSpEq]; exact hP1.2.2.2.2.2.2.1
      valWAll := by rw [hSpEq]; exact hP1.2.2.2.2.2.2.2
      gateW := by rw [hSpEq, hP1.2.2.1]; exact fun k => ⟨(hBaseSp k).2.2.1, (hBaseSp k).2.2.2⟩
      pool1ValIdx := by rw [hCrEq]; exact hCr.2.1
      gateWMem := by rw [hCrEq]; exact hCr.2.2
      wBias := hF0.2.2.2.2.2.2.2.1
      hBias := hF0.2.2.2.2.2.2.2.2.1
      vBias := hF0.2.2.2.2.2.2.2.2.2.1
      betaBias := hF0.2.2.2.2.2.2.2.2.2.2.1
      wLin := by rw [hHdEq, hHd.2.2.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.1
      hLin := by rw [hHdEq, hHd.2.2.2.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      vLin := by rw [hHdEq, hHd.2.2.2.2.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      betaLin := by
        rw [hHdEq, hHd.2.2.2.2.2.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      wNlP0 := by rw [hHdEq]; exact hHd.2.2.2.2.2.2.2.2.2.2.2.2.1
      wNlP1 := by rw [hHdEq]; exact hHd.2.2.2.2.2.2.2.2.2.2.2.2.2
      hNl := by
        rw [hHdEq, hHd.2.2.2.2.2.2.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      vNl := by
        rw [hHdEq, hHd.2.2.2.2.2.2.2.2.2.2.1]; exact hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      betaNl := by
        rw [hHdEq, hHd.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hBaseF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      wMem := hWM0
      wMemOdd := by
        rw [hInitEq]; unfold Acorn.Cslu.CsluState.initialWith; dsimp only; rw [hAct2]
        exact initMemHead_odd_zero _
      betaMem := hEx0.2.2
      hMem := by
        rw [hInitEq]; unfold Acorn.Cslu.CsluState.initialWith Acorn.Cslu.initMemReadout
        exact fun i => hZRep _ i
      vMem := by
        rw [hInitEq]; unfold Acorn.Cslu.CsluState.initialWith Acorn.Cslu.initMemReadout
        exact fun i => hZRep _ i
      bg := hF0.2.2.2.2.2.2.2.2.2.2.2.2.1
      bv := hF0.2.2.2.2.2.2.2.2.2.2.2.1
      wg := by rw [hMemEq]; unfold Acorn.Cslu.initRecState; exact fun i => hZRep _ i
      wv := by rw [hMemEq]; unfold Acorn.Cslu.initRecState; exact fun i => hZRep _ i
      hCur := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      eBg := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      eBv := hEx0.1
      eWg := by rw [hMemEq]; unfold Acorn.Cslu.initRecState; exact fun i => hZRep _ i
      eWv := by rw [hMemEq]; unfold Acorn.Cslu.initRecState; exact fun i => hZRep _ i
      vBg := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      vBv := hEx0.2.1
      vWg := by rw [hMemEq]; unfold Acorn.Cslu.initRecState; exact fun i => hZRep _ i
      vWv := by rw [hMemEq]; unfold Acorn.Cslu.initRecState; exact fun i => hZRep _ i
      inIdx := by rw [hMemEq]; exact initRecState_inIdx_perc
      wf := hWf }

set_option maxRecDepth 16384 in
private theorem unitAct32_gate_zero_eq :
    Acorn.Cslu.unitAct32 .gate .zero = ⟨0x3f000000⟩ := by decide

theorem unitAct32_gate_negZero :
    Acorn.Cslu.unitAct32 .gate ⟨0x80000000⟩ = Acorn.Cslu.unitAct32 .gate .zero :=
  CsluBridge.unitAct32_gate_negZero.trans unitAct32_gate_zero_eq.symm

theorem unitAct32_value_zero :
    Acorn.Cslu.unitAct32 .value .zero = .zero := by
  unfold Acorn.Cslu.unitAct32 Portable.tanh; decide

theorem unitAct32_value_negZero :
    Acorn.Cslu.unitAct32 .value ⟨0x80000000⟩ = .zero := by
  unfold Acorn.Cslu.unitAct32 Portable.tanh; decide

private theorem mul64_pos_zero_eq (x : Binary64) (hx : x.Finite) (hPos : 0 < numerical64 x) :
    x.mul PortableTrig.zero64 = PortableTrig.zero64 := by
  have hFin := (model_decoded64_finite x).mpr hx
  have hDec : ∃ m e hm, decoded64 x = .finite .positive m e hm := by
    cases hD : decoded64 x with
    | notANumber => rw [hD] at hFin; simp [Float.Model.UnpackedFloat.isFinite] at hFin
    | infinity _ => rw [hD] at hFin; simp [Float.Model.UnpackedFloat.isFinite] at hFin
    | zero _ =>
      change unpackedValue (decoded64 x) > 0 at hPos
      rw [hD] at hPos; simp [unpackedValue] at hPos
    | finite s m e hm =>
      cases s with
      | positive => exact ⟨m, e, hm, rfl⟩
      | negative =>
        change unpackedValue (decoded64 x) > 0 at hPos
        rw [hD] at hPos
        unfold unpackedValue signCoefficient at hPos
        have hP : (0 : ℚ) ≤ (m : ℚ) * (2 : ℚ) ^ e := by positivity
        linarith only [hPos, hP]
  rcases hDec with ⟨m, e, hm, hD⟩
  apply congrArg Binary64.mk
  change UInt64.ofBitVec (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
    (Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
      (Float.Model.ofBits x.bits).unpack
      (Float.Model.ofBits PortableTrig.zero64.bits).unpack)) = _
  rw [model_ofBits64_decoded x hx, model_ofBits64_decoded PortableTrig.zero64 zero64_finite, hD]
  rfl

private theorem csluStep32_zero_initGate_zero (i : Nat) (hi : i < 16) :
    Acorn.Cslu.csluStep32 .zero
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) .zero = .zero := by
  have hgF := unitAct32_gate_init_fin i hi
  have hgB := g0Val_all_bounds i hi
  have hgEq : numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) = g0Val i := rfl
  unfold Acorn.Cslu.csluStep32; dsimp only
  rw [admit32_of_finite Binary32.zero b32_zero_fin, admit32_of_finite _ hgF]
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  rw [hW0]
  have hg64 := widen_fin_val _ hgF
  have hOm := binary64_sub_finite_error PortableTrig.one64
    (Conversion.widen (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)))
    one64_finite hg64.1 (by
      rw [one64_val, hg64.2, hgEq, abs_le]
      constructor <;> linarith only [hgB.1, hgB.2])
  have hOmPos : 0 < numerical64 (PortableTrig.one64.sub
      (Conversion.widen (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)))) := by
    have hE := abs_le.mp hOm.2
    rw [one64_val, hg64.2, hgEq] at hE
    linarith only [hE.1, hgB.2]
  have hgPos : 0 < numerical64
      (Conversion.widen (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))) := by
    rw [hg64.2, hgEq]; linarith only [hgB.1]
  rw [mul64_pos_zero_eq _ hOm.1 hOmPos, mul64_pos_zero_eq _ hg64.1 hgPos]
  decide

private theorem foldNatRec_push3_get
    (f : (Array Binary32 × Array Binary32 × Array Binary32) → Nat →
      (Array Binary32 × Array Binary32 × Array Binary32))
    (uFn : Nat → Binary32 × Binary32 × Binary32)
    (n : Nat) (hStep : ∀ gs vs hs k, k < n →
      f (gs, vs, hs) k = (gs.push (uFn k).1, vs.push (uFn k).2.1, hs.push (uFn k).2.2))
    (rem start : Nat) (gs vs hs : Array Binary32)
    (hS : start + rem = n) (hSg : gs.size = start) (hSv : vs.size = start) (hSh : hs.size = start)
    (hP : ∀ j, j < start →
      getB32 gs j = (uFn j).1 ∧ getB32 vs j = (uFn j).2.1 ∧ getB32 hs j = (uFn j).2.2)
    (i : Nat) (hi : i < n) :
    let out := foldNatRec rem start (gs, vs, hs) f
    getB32 out.1 i = (uFn i).1 ∧ getB32 out.2.1 i = (uFn i).2.1 ∧
    getB32 out.2.2 i = (uFn i).2.2 := by
  induction rem generalizing start gs vs hs with
  | zero => exact hP i (by omega)
  | succ rem ih =>
    unfold foldNatRec; dsimp only
    rw [hStep gs vs hs start (by omega)]
    refine ih (start + 1) _ _ _ (by omega) (by rw [Array.size_push, hSg])
      (by rw [Array.size_push, hSv]) (by rw [Array.size_push, hSh]) (fun j hj => ?_)
    by_cases hE : j = start
    · subst hE
      refine ⟨?_, ?_, ?_⟩ <;>
        (unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
         simp [Array.getElem_push, hSg, hSv, hSh])
    · have hLtG : j < gs.size := by omega
      have hLtV : j < vs.size := by omega
      have hLtH : j < hs.size := by omega
      have hPj := hP j (by omega)
      refine ⟨?_, ?_, ?_⟩
      · unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp only [Array.getElem_push, hLtG, ↓reduceDIte]
        have := hPj.1; unfold getB32 at this; rw [dite_eq_left hLtG] at this; exact this
      · unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp only [Array.getElem_push, hLtV, ↓reduceDIte]
        have := hPj.2.1; unfold getB32 at this; rw [dite_eq_left hLtV] at this; exact this
      · unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp only [Array.getElem_push, hLtH, ↓reduceDIte]
        have := hPj.2.2; unfold getB32 at this; rw [dite_eq_left hLtH] at this; exact this

theorem recForwardCosted_get (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (obs : Array Binary32) (hMU : cfg.memUnits = 16) (i : Nat) (hi : i < 16) :
    let out := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg rec obs).val
    let u := (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i).val
    getB32 out.1 i = u.1 ∧ getB32 out.2.1 i = u.2.1 ∧ getB32 out.2.2 i = u.2.2 := by
  dsimp only
  unfold Acorn.Cslu.recForwardCosted
  rw [foldNatCosted_val]; unfold foldNat
  exact foldNatRec_push3_get _ (fun k =>
      (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs k).val)
    cfg.memUnits
    (fun gs vs hs k _ => by
      dsimp only
      rw [costedBind_val]
      rcases hUk : (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs
        k).val with ⟨g, v, hNext⟩
      simp only [CostedWith.op_val])
    cfg.memUnits 0 (Array.mkEmpty cfg.memUnits) (Array.mkEmpty cfg.memUnits)
    (Array.mkEmpty cfg.memUnits) (Nat.zero_add _) rfl rfl rfl
    (fun _ h => absurd h (Nat.not_lt_zero _)) i (by omega)

theorem recForward_perc_zero_params (rec : Acorn.Cslu.RecState) (obs : Array Binary32)
    (hBg : ∀ i, i < 16 → getB32 rec.params.bg i = Acorn.Cslu.initBgForUnit i)
    (hBv : ∀ i, i < 16 → getB32 rec.params.bv i = .zero)
    (hWg : ∀ idx, getB32 rec.params.wg idx = .zero)
    (hWv : ∀ idx, getB32 rec.params.wv idx = .zero)
    (hHCur : ∀ i, i < 16 → getB32 rec.dyn.hCur i = .zero)
    (hObsF : ∀ j, (getB32 obs j).Finite) :
    let out := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs).val
    ∀ i, i < 16 →
      getB32 out.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      getB32 out.2.1 i = .zero ∧
      getB32 out.2.2 i = .zero := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  have hSF : cfg.sparseFanIn = 16 := by rw [← hCfgDef]; rfl
  have hUnit : ∀ i, i < 16 →
      (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i).val =
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i), .zero, .zero) := by
    intro i hi
    unfold Acorn.Cslu.recForwardUnitCosted
    simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val]
    rw [hSF, hBg i hi, hBv i hi, hHCur i hi]
    have hBgF := (initBgForUnit_finite_bounds i hi).1
    have hBgB := (initBgForUnit_finite_bounds i hi).2
    have hAdBg : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Acorn.Cslu.initBgForUnit i) =
        Acorn.Cslu.initBgForUnit i := admit32_of_finite _ hBgF
    have hAd0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
      unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
    rw [hAdBg, hAd0]
    have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
    have hWBg := widen_fin_val (Acorn.Cslu.initBgForUnit i) hBgF
    have hLoop : ∀ rem start (zg zv : Binary64), start + rem = 16 →
        zg.Finite → numerical64 zg = numerical32 (Acorn.Cslu.initBgForUnit i) →
        IsZero64 zv →
        let p := foldNatRec rem start (zg, zv) fun p k =>
          let idx := i * 16 + k
          let ch := getNat rec.wiring.inIdx idx
          let xk := getB32 obs ch
          if xk == .zero then p
          else
            let x64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps xk)
            let wg64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 rec.params.wg idx))
            let wv64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 rec.params.wv idx))
            (p.1.add (wg64.mul x64), p.2.add (wv64.mul x64))
        p.1.Finite ∧ numerical64 p.1 = numerical32 (Acorn.Cslu.initBgForUnit i) ∧ IsZero64 p.2 := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
      | succ rem ih =>
        intro start zg zv hS hZgF hZgV hZvZ
        unfold foldNatRec; dsimp only
        by_cases hX0 : (getB32 obs (getNat rec.wiring.inIdx (i * 16 + start)) == .zero) = true
        · rw [ite_eq_left hX0]; exact ih (start + 1) zg zv (by omega) hZgF hZgV hZvZ
        · rw [ite_eq_right hX0, hWg, hWv, hAd0, hW0]
          have hXF := hObsF (getNat rec.wiring.inIdx (i * 16 + start))
          rw [admitCsluOp_default, admit32_of_finite _ hXF]
          have hWXF := (widen_fin_val _ hXF).1
          have hMZ := mul64_zero_left isZero64_zero hWXF
          have hZg' := add64_zero_right hZgF hMZ (by
            rw [hZgV, abs_le]; constructor <;> linarith only [hBgB.1, hBgB.2])
          have hZv' := add64_zero_left hZvZ hMZ
          exact ih (start + 1) _ _ (by omega) hZg'.1 (hZg'.2.trans hZgV) hZv'
    unfold foldNat
    have hL := hLoop 16 0 (Conversion.widen (Acorn.Cslu.initBgForUnit i))
      (Conversion.widen Binary32.zero) rfl hWBg.1 hWBg.2 (by rw [hW0]; exact isZero64_zero)
    set p := foldNatRec 16 0
      (Conversion.widen (Acorn.Cslu.initBgForUnit i), Conversion.widen Binary32.zero)
      (fun p k =>
        let idx := i * 16 + k
        let ch := getNat rec.wiring.inIdx idx
        let xk := getB32 obs ch
        if xk == .zero then p
        else
          let x64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps xk)
          let wg64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 rec.params.wg idx))
          let wv64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 rec.params.wv idx))
          (p.1.add (wg64.mul x64), p.2.add (wv64.mul x64)))
    have hNarG := narrow_eq_of_val hL.1 hBgF (by
      rw [abs_le]; constructor <;> linarith only [hBgB.1, hBgB.2]) hL.2.1
    have hBgEq : Acorn.Cslu.unitAct32 .gate
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.1)) =
        Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) := by
      rw [admitCsluOp_default, admit32_of_finite _ hNarG.1]
      by_cases hNz : numerical32 (Acorn.Cslu.initBgForUnit i) = 0
      · have hBg0 : Acorn.Cslu.initBgForUnit i = .zero := by
          by_cases hK0 : i / 2 = 0
          · unfold Acorn.Cslu.initBgForUnit; rw [hK0]; rfl
          · exfalso
            have hNeg : ∀ k, k < 8 → k ≠ 0 →
                (Acorn.Cslu.initBgForUnit (2 * k)).less .zero = true := by decide
            have hEq : Acorn.Cslu.initBgForUnit i = Acorn.Cslu.initBgForUnit (2 * (i / 2)) := by
              unfold Acorn.Cslu.initBgForUnit; congr 1; omega
            have hLt := hNeg (i / 2) (by omega) hK0
            rw [← hEq, numerical32_less _ _ hBgF b32_zero_fin, decide_eq_true_eq,
              b32_zero_num] at hLt
            linarith only [hLt, hNz]
        rw [hBg0]
        rcases zero_or_negZero_of_numerical_eq_zero _ hNarG.1 (hNarG.2.trans hNz) with hZ | hZ
        · rw [hZ]
        · rw [hZ, unitAct32_gate_negZero]
      · rw [eq_of_numerical32_eq_ne_zero _ _ hNarG.1 hBgF hNarG.2 hNz]
    have hNarV : Acorn.Cslu.unitAct32 .value
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.2)) = .zero := by
      have hNVZ := narrow_of_isZero64 hL.2.2
      rw [admitCsluOp_default]
      rcases isZero32_cases hNVZ with hZ | hZ
      · rw [hZ, unitAct32_value_zero]
      · rw [hZ, unitAct32_value_negZero]
    have hCS : Acorn.Cslu.csluStep32 .zero
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) .zero = .zero :=
      csluStep32_zero_initGate_zero i hi
    change (Acorn.Cslu.unitAct32 .gate
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.1)),
      Acorn.Cslu.unitAct32 .value
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.2)),
      Acorn.Cslu.csluStep32 .zero
        (Acorn.Cslu.unitAct32 .gate
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.1)))
        (Acorn.Cslu.unitAct32 .value
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.2)))) = _
    rw [hBgEq, hNarV, hCS]
  intro i hi
  have hG := recForwardCosted_get cfg rec obs hMU i hi
  dsimp only at hG
  rw [hUnit i hi] at hG
  exact hG

end AcornVerif.V2.CsluPerceiving
