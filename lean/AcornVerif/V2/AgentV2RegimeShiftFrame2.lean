module

public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

private structure ArmState where
  w : Binary32
  beta : Binary32
  h : Binary32
  v : Binary32
  deriving DecidableEq

private def initArm : ArmState := ⟨.zero, r2a2BetaBiasInitConst, .zero, .zero⟩

private def stepArm (sig : Binary32) (a : ArmState) (r qCur qPrev : Binary32) :
    Binary32 × ArmState :=
  let res := r2a2BiasScalarStep sig a.w a.beta a.h a.v r qCur qPrev
  (res.1, ⟨res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩)

private def tie32 (x y : Binary32) : Bool :=
  if !isFiniteBits32 x.bits || !isFiniteBits32 y.bits then false
  else
    let rawDiff := y.sub x
    if !isFiniteBits32 rawDiff.bits then false
    else !rawDiff.less defaultTieWindow.negate && !defaultTieWindow.less rawDiff

private theorem selectTie32_eq_tie32 (x y : Binary32) :
    selectTie32 (Config.forWire binaryProbeWireInterface) x y = tie32 x y := by
  unfold selectTie32 tie32
  rw [cfgForWire_tieWindow]

private def checkSep (lo hi : Binary32) : Bool :=
  lo.less hi && !hi.less lo && !hi.less hi && tie32 hi hi && !tie32 lo hi

private theorem checkSep_parts {lo hi : Binary32} (h : checkSep lo hi = true) :
    lo.less hi = true ∧ hi.less lo = false ∧ hi.less hi = false ∧
    selectTie32 (Config.forWire binaryProbeWireInterface) hi hi = true ∧
    selectTie32 (Config.forWire binaryProbeWireInterface) lo hi = false := by
  unfold checkSep at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [selectTie32_eq_tie32, selectTie32_eq_tie32]
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private structure RsBiasState (a0 : Fin 2)
    (st : Acorn.R2A2Cap.AgentState binaryProbeWireInterface)
    (sig : Binary32) (armA armB : ArmState) : Prop where
  sigEq : st.sigmaR = sig
  wA : getB32 st.head.wBias a0.val = armA.w
  betaA : getB32 st.head.betaBias a0.val = armA.beta
  hA : getB32 st.head.hBias a0.val = armA.h
  vA : getB32 st.head.vBias a0.val = armA.v
  wB : getB32 st.head.wBias (otherFin2 a0).val = armB.w
  betaB : getB32 st.head.betaBias (otherFin2 a0).val = armB.beta
  hB : getB32 st.head.hBias (otherFin2 a0).val = armB.h
  vB : getB32 st.head.vBias (otherFin2 a0).val = armB.v

private theorem rsBiasState_step (a0 : Fin 2)
    (st : Acorn.R2A2Cap.AgentState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeWireInterface.iface)
    (sig : Binary32) (armA armB : ArmState)
    (hInv : ZeroObsInv binaryProbeWireInterface st)
    (hBias : RsBiasState a0 st sig armA armB)
    (hCnt : st.stepCount < 399)
    (pr : PrevRecord binaryProbeWireInterface.iface.maxActions.word.toNat)
    (hPr : st.prev = some pr) :
    let res := r2a2CapWireFactory.step binaryProbeWireInterface st p
    let act := (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps
      st.cfg st.head.wBias p.available st.rng).val.1
    let qAct := getB32 st.head.wBias act.val
    let updA := stepArm sig armA p.reward qAct pr.qVal
    let updB := stepArm sig armB p.reward qAct pr.qVal
    res.1 = act ∧
    ZeroObsInv binaryProbeWireInterface res.2 ∧
    res.2.rng = Rng.advance 2 st.rng ∧
    res.2.stepCount = st.stepCount + 1 ∧
    (∃ pr', res.2.prev = some pr' ∧ pr'.action = act ∧ pr'.qVal = qAct) ∧
    (pr.action = a0 → RsBiasState a0 res.2 updA.1 updA.2 armB) ∧
    (pr.action = otherFin2 a0 → RsBiasState a0 res.2 updB.1 armA updB.2) := by
  dsimp only
  have hEmpty := binaryProbePercept_empty_obs p
  have hStep := r2a2CapStep_zeroObs_inv binaryProbeWireInterface st p hInv hCnt hEmpty.1 hEmpty.2
  have hEq : r2a2CapWireFactory.step binaryProbeWireInterface st p =
      r2a2CapStep binaryProbeWireInterface st p := r2a2CapWireFactory_step_eq _ _ _
  have hUpd := hStep.2.2.2.2.2.2 pr hPr
  dsimp only at hUpd
  refine ⟨by rw [hEq]; exact hStep.1, by rw [hEq]; exact hStep.2.1,
    by rw [hEq]; exact hStep.2.2.1, by rw [hEq]; exact hStep.2.2.2.1,
    by rw [hEq]; exact hStep.2.2.2.2.1, ?_, ?_⟩
  · intro hPrA
    have hNe : otherFin2 a0 ≠ pr.action := by rw [hPrA]; exact otherFin2_ne a0
    have hOth := hUpd.2.2.2.2.2 (otherFin2 a0) hNe
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq, hUpd.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]; rfl
    · rw [hEq, ← hPrA, hUpd.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]; rfl
    · rw [hEq, ← hPrA, hUpd.2.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]
      rfl
    · rw [hEq, ← hPrA, hUpd.2.2.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]
      rfl
    · rw [hEq, ← hPrA, hUpd.2.2.2.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA,
        hBias.vA]
      rfl
    · rw [hEq, hOth.1, hBias.wB]
    · rw [hEq, hOth.2.1, hBias.betaB]
    · rw [hEq, hOth.2.2.1, hBias.hB]
    · rw [hEq, hOth.2.2.2, hBias.vB]
  · intro hPrB
    have hNe : a0 ≠ pr.action := by rw [hPrB]; exact (otherFin2_ne a0).symm
    have hOth := hUpd.2.2.2.2.2 a0 hNe
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq, hUpd.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]; rfl
    · rw [hEq, hOth.1, hBias.wA]
    · rw [hEq, hOth.2.1, hBias.betaA]
    · rw [hEq, hOth.2.2.1, hBias.hA]
    · rw [hEq, hOth.2.2.2, hBias.vA]
    · rw [hEq, ← hPrB, hUpd.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]; rfl
    · rw [hEq, ← hPrB, hUpd.2.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]
      rfl
    · rw [hEq, ← hPrB, hUpd.2.2.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]
      rfl
    · rw [hEq, ← hPrB, hUpd.2.2.2.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB,
        hBias.vB]
      rfl

private def rsS1_0 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbd800000⟩, ⟨0xc0317218⟩, ⟨0xbd800000⟩, ⟨0x0⟩⟩)
private def rsS2_0 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x0⟩, ⟨0xc0317218⟩, ⟨0x0⟩, ⟨0x0⟩⟩)
private def rsS3_00 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbd800000⟩, ⟨0xc0317218⟩, ⟨0xbd800000⟩, ⟨0x0⟩⟩)
private def rsS4_00 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbe093654⟩, ⟨0xc02c87cd⟩, ⟨0xbe04e496⟩, ⟨0x3d87999a⟩⟩)
private def rsS5_00 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbe0dbc73⟩, ⟨0xc02be0ba⟩, ⟨0xbe005b28⟩, ⟨0x3d866a8e⟩⟩)
private def rsS6_00 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbe0d8fbc⟩, ⟨0xc02be70e⟩, ⟨0xbdeedde0⟩, ⟨0x3d851418⟩⟩)
private def rsS3_01 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3d800000⟩, ⟨0xc0317218⟩, ⟨0x3d800000⟩, ⟨0x0⟩⟩)
private def rsS4_01 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3e093654⟩, ⟨0xc02c87cd⟩, ⟨0x3e04e496⟩, ⟨0x3d87999a⟩⟩)
private def rsS5_01 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3e0dbc73⟩, ⟨0xc02be0ba⟩, ⟨0x3e005b28⟩, ⟨0x3d866a8e⟩⟩)
private def rsS6_01 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3e0d8fbc⟩, ⟨0xc02be70e⟩, ⟨0x3deedde0⟩, ⟨0x3d851418⟩⟩)
private def rsS1_1 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3d800000⟩, ⟨0xc0317218⟩, ⟨0x3d800000⟩, ⟨0x0⟩⟩)
private def rsS2_1 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3b733333⟩, ⟨0xc0317218⟩, ⟨0x3b733333⟩, ⟨0x0⟩⟩)
private def rsS3_10 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3b9d9bd8⟩, ⟨0xc036c53e⟩, ⟨0x3a9f4f40⟩, ⟨0x3d806666⟩⟩)
private def rsS4_10 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbd651855⟩, ⟨0xc036e06a⟩, ⟨0xbd741a83⟩, ⟨0x3d7e48e0⟩⟩)
private def rsS5_10 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbd72c883⟩, ⟨0xc03696fa⟩, ⟨0xbd73b6ac⟩, ⟨0x3d7be21e⟩⟩)
private def rsS6_10 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0xbd72df62⟩, ⟨0xc036967e⟩, ⟨0xbd65bf2d⟩, ⟨0x3d795d88⟩⟩)
private def rsS3_11 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3e04e496⟩, ⟨0xc02c87cd⟩, ⟨0x3e0092d8⟩, ⟨0x3d7f3333⟩⟩)
private def rsS4_11 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3e540e10⟩, ⟨0xc0279d82⟩, ⟨0x3e465d9a⟩, ⟨0x3e0863b7⟩⟩)
private def rsS5_11 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3e591730⟩, ⟨0xc0271d38⟩, ⟨0x3e3cd4d9⟩, ⟨0x3e07288f⟩⟩)
private def rsS6_11 : Binary32 × ArmState :=
  (⟨0x3f800000⟩, ⟨⟨0x3e58a9d8⟩, ⟨0xc02727bb⟩, ⟨0x3e2e8b2d⟩, ⟨0x3e05d14d⟩⟩)

set_option maxRecDepth 16384 in
private theorem rsS1_0_eq : stepArm .zero initArm Binary32.one.negate .zero .zero = rsS1_0 := by
  decide
set_option maxRecDepth 16384 in
private theorem rsS2_0_eq : stepArm rsS1_0.1 initArm .zero .zero .zero = rsS2_0 := by decide
set_option maxRecDepth 16384 in
private theorem rsS3_00_eq :
    stepArm rsS2_0.1 rsS2_0.2 Binary32.one.negate rsS2_0.2.w .zero = rsS3_00 := by decide
set_option maxRecDepth 16384 in
private theorem rsS4_00_eq :
    stepArm rsS3_00.1 rsS3_00.2 Binary32.one.negate rsS3_00.2.w rsS2_0.2.w = rsS4_00 := by decide
set_option maxRecDepth 16384 in
private theorem rsS5_00_eq :
    stepArm rsS4_00.1 rsS4_00.2 .zero rsS4_00.2.w rsS3_00.2.w = rsS5_00 := by decide
set_option maxRecDepth 16384 in
private theorem rsS6_00_eq :
    stepArm rsS5_00.1 rsS5_00.2 .zero rsS5_00.2.w rsS4_00.2.w = rsS6_00 := by decide
set_option maxRecDepth 16384 in
private theorem rsS3_01_eq :
    stepArm rsS2_0.1 rsS2_0.2 Binary32.one rsS2_0.2.w .zero = rsS3_01 := by decide
set_option maxRecDepth 16384 in
private theorem rsS4_01_eq :
    stepArm rsS3_01.1 rsS3_01.2 Binary32.one rsS3_01.2.w rsS2_0.2.w = rsS4_01 := by decide
set_option maxRecDepth 16384 in
private theorem rsS5_01_eq :
    stepArm rsS4_01.1 rsS4_01.2 .zero rsS4_01.2.w rsS3_01.2.w = rsS5_01 := by decide
set_option maxRecDepth 16384 in
private theorem rsS6_01_eq :
    stepArm rsS5_01.1 rsS5_01.2 .zero rsS5_01.2.w rsS4_01.2.w = rsS6_01 := by decide
set_option maxRecDepth 16384 in
private theorem rsS1_1_eq : stepArm .zero initArm Binary32.one .zero .zero = rsS1_1 := by decide
set_option maxRecDepth 16384 in
private theorem rsS2_1_eq : stepArm rsS1_1.1 initArm .zero rsS1_1.2.w .zero = rsS2_1 := by decide
set_option maxRecDepth 16384 in
private theorem rsS3_10_eq :
    stepArm rsS2_1.1 rsS1_1.2 Binary32.one.negate rsS1_1.2.w rsS1_1.2.w = rsS3_10 := by decide
set_option maxRecDepth 16384 in
private theorem rsS4_10_eq :
    stepArm rsS3_10.1 rsS3_10.2 Binary32.one.negate rsS3_10.2.w rsS1_1.2.w = rsS4_10 := by decide
set_option maxRecDepth 16384 in
private theorem rsS5_10_eq :
    stepArm rsS4_10.1 rsS4_10.2 .zero rsS4_10.2.w rsS3_10.2.w = rsS5_10 := by decide
set_option maxRecDepth 16384 in
private theorem rsS6_10_eq :
    stepArm rsS5_10.1 rsS5_10.2 .zero rsS5_10.2.w rsS4_10.2.w = rsS6_10 := by decide
set_option maxRecDepth 16384 in
private theorem rsS3_11_eq :
    stepArm rsS2_1.1 rsS1_1.2 Binary32.one rsS1_1.2.w rsS1_1.2.w = rsS3_11 := by decide
set_option maxRecDepth 16384 in
private theorem rsS4_11_eq :
    stepArm rsS3_11.1 rsS3_11.2 Binary32.one rsS3_11.2.w rsS1_1.2.w = rsS4_11 := by decide
set_option maxRecDepth 16384 in
private theorem rsS5_11_eq :
    stepArm rsS4_11.1 rsS4_11.2 .zero rsS4_11.2.w rsS3_11.2.w = rsS5_11 := by decide
set_option maxRecDepth 16384 in
private theorem rsS6_11_eq :
    stepArm rsS5_11.1 rsS5_11.2 .zero rsS5_11.2.w rsS4_11.2.w = rsS6_11 := by decide

private def rsS3 (hit1 same : Bool) : Binary32 × ArmState :=
  match hit1, same with
  | false, false => rsS3_00 | false, true => rsS3_01
  | true,  false => rsS3_10 | true,  true => rsS3_11

private def rsS4 (hit1 same : Bool) : Binary32 × ArmState :=
  match hit1, same with
  | false, false => rsS4_00 | false, true => rsS4_01
  | true,  false => rsS4_10 | true,  true => rsS4_11

private def rsS5 (hit1 same : Bool) : Binary32 × ArmState :=
  match hit1, same with
  | false, false => rsS5_00 | false, true => rsS5_01
  | true,  false => rsS5_10 | true,  true => rsS5_11

private def rsS6 (hit1 same : Bool) : Binary32 × ArmState :=
  match hit1, same with
  | false, false => rsS6_00 | false, true => rsS6_01
  | true,  false => rsS6_10 | true,  true => rsS6_11

private theorem rsS3_step_eq (hit1 same : Bool) :
    stepArm (if hit1 then rsS2_1 else rsS2_0).1
      (if hit1 then (if hit1 then rsS1_1 else rsS1_0).2 else (if hit1 then rsS2_1 else rsS2_0).2)
      (if same then Binary32.one else Binary32.one.negate)
      (if hit1 then (if hit1 then rsS1_1 else rsS1_0).2 else (if hit1 then rsS2_1 else rsS2_0).2).w
      (if hit1 then rsS1_1.2.w else Binary32.zero) = rsS3 hit1 same := by
  cases hit1 <;> cases same
  · exact rsS3_00_eq
  · exact rsS3_01_eq
  · exact rsS3_10_eq
  · exact rsS3_11_eq

private theorem rsS4_step_eq (hit1 same : Bool) :
    stepArm (rsS3 hit1 same).1 (rsS3 hit1 same).2
      (if same then Binary32.one else Binary32.one.negate)
      (rsS3 hit1 same).2.w
      (if hit1 then (if hit1 then rsS1_1 else rsS1_0).2
       else (if hit1 then rsS2_1 else rsS2_0).2).w =
      rsS4 hit1 same := by
  cases hit1 <;> cases same
  · exact rsS4_00_eq
  · exact rsS4_01_eq
  · exact rsS4_10_eq
  · exact rsS4_11_eq

private theorem rsS5_step_eq (hit1 same : Bool) :
    stepArm (rsS4 hit1 same).1 (rsS4 hit1 same).2 Binary32.zero
      (rsS4 hit1 same).2.w (rsS3 hit1 same).2.w = rsS5 hit1 same := by
  cases hit1 <;> cases same
  · exact rsS5_00_eq
  · exact rsS5_01_eq
  · exact rsS5_10_eq
  · exact rsS5_11_eq

private theorem rsS6_step_eq (hit1 same : Bool) :
    stepArm (rsS5 hit1 same).1 (rsS5 hit1 same).2 Binary32.zero
      (rsS5 hit1 same).2.w (rsS4 hit1 same).2.w = rsS6 hit1 same := by
  cases hit1 <;> cases same
  · exact rsS6_00_eq
  · exact rsS6_01_eq
  · exact rsS6_10_eq
  · exact rsS6_11_eq

private def rsFinalWeights (hit1 same : Bool) : Binary32 × Binary32 :=
  match hit1, same with
  | false, false => (rsS1_0.2.w, rsS6_00.2.w)
  | false, true  => (rsS1_0.2.w, rsS6_01.2.w)
  | true,  false => (rsS6_10.2.w, rsS2_1.2.w)
  | true,  true  => (rsS6_11.2.w, rsS2_1.2.w)

private theorem rsFinalWeights_sep (hit1 same : Bool) :
    let p := rsFinalWeights hit1 same
    checkSep (if hit1 == same then p.2 else p.1) (if hit1 == same then p.1 else p.2) = true := by
  cases hit1 <;> cases same <;> decide

def seedExploresAt2Or7 (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  seedExploresAt 2 seedToRng seed || seedExploresAt 7 seedToRng seed

theorem v2Seed0_noExplore27 : seedExploresAt2Or7 v2SeedToRng 0 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_0]; decide

private theorem v2Seed1_noExplore27 : seedExploresAt2Or7 v2SeedToRng 1 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_1]; decide
private theorem v2Seed2_noExplore27 : seedExploresAt2Or7 v2SeedToRng 2 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_2]; decide
private theorem v2Seed3_noExplore27 : seedExploresAt2Or7 v2SeedToRng 3 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_3]; decide
private theorem v2Seed4_noExplore27 : seedExploresAt2Or7 v2SeedToRng 4 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_4]; decide
private theorem v2Seed5_noExplore27 : seedExploresAt2Or7 v2SeedToRng 5 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_5]; decide
private theorem v2Seed6_noExplore27 : seedExploresAt2Or7 v2SeedToRng 6 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_6]; decide
private theorem v2Seed7_noExplore27 : seedExploresAt2Or7 v2SeedToRng 7 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_7]; decide
private theorem v2Seed8_noExplore27 : seedExploresAt2Or7 v2SeedToRng 8 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_8]; decide
private theorem v2Seed9_noExplore27 : seedExploresAt2Or7 v2SeedToRng 9 = false := by
  unfold seedExploresAt2Or7 seedExploresAt; rw [v2SeedToRng_9]; decide

private theorem defaultProbeSeedList_v2_count27_le :
    defaultProbeSeedList.countP (fun s => seedExploresAt2Or7 v2SeedToRng s) ≤ 2 := by
  have h0 : defaultProbeSeedList.countP (fun s => seedExploresAt2Or7 v2SeedToRng s) = 0 := by
    rw [List.countP_eq_zero]
    intro s hs
    simp only [defaultProbeSeedList, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [v2Seed0_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed1_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed2_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed3_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed4_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed5_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed6_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed7_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed8_noExplore27]; exact Bool.false_ne_true
    · rw [v2Seed9_noExplore27]; exact Bool.false_ne_true
  rw [h0]; exact Nat.zero_le 2

private theorem q_zero_le_tenth : (0 : ℚ) ≤ 1 / 10 := by norm_num
private theorem q_two_mul_tenth_le_quarter : (2 : ℚ) * (1 / 10) ≤ 1 / 4 := by norm_num
private theorem q_0_lt_quarter : (0 : ℚ) < 1 / 4 := by norm_num
private theorem q_quarter_lt_half : (1 / 4 : ℚ) < 1 / 2 := by norm_num

private theorem rsSeedList_sum_eq (p : UInt64 → Bool) :
    ∀ xs : List UInt64,
      (xs.map fun s => if p s = true then (1 : ℚ) / 10 else 0).sum = (xs.countP p : ℚ) * (1 / 10)
  | [] => by simp only [List.map_nil, List.sum_nil, List.countP_nil, Nat.cast_zero, zero_mul]
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, rsSeedList_sum_eq p rest]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.add_zero]
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

private theorem defaultProbeSeedDist_v2_failProb27_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2Or7 v2SeedToRng s = true) ≤ 1 / 4 := by
  have hSupp : defaultProbeSeedSupport = defaultProbeSeedList.toFinset := by decide
  have hNodup : defaultProbeSeedList.Nodup := by decide
  rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
  have hCongr : (∑ a ∈ defaultProbeSeedDist.support,
      @ite ℚ (seedExploresAt2Or7 v2SeedToRng a = true) (Classical.propDecidable _)
        (defaultProbeSeedDist.weight a) 0) =
      ∑ a ∈ defaultProbeSeedSupport,
        if seedExploresAt2Or7 v2SeedToRng a = true then (1 : ℚ) / 10 else 0 :=
    Finset.sum_congr rfl fun s _ => by
      dsimp only [defaultProbeSeedDist]
      by_cases h : seedExploresAt2Or7 v2SeedToRng s = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  refine le_trans (le_of_eq hCongr) ?_
  rw [hSupp, List.sum_toFinset _ hNodup, rsSeedList_sum_eq]
  have hCntQ : ((defaultProbeSeedList.countP
      (fun s => seedExploresAt2Or7 v2SeedToRng s) : Nat) : ℚ) ≤ 2 :=
    Nat.cast_le.mpr defaultProbeSeedList_v2_count27_le
  exact (mul_le_mul_of_nonneg_right hCntQ q_zero_le_tenth).trans q_two_mul_tenth_le_quarter

private theorem defaultProbeSeedDist_v2_expect27_le :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2Or7 v2SeedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 := by
  have hEq : defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2Or7 v2SeedToRng s then (1 : ℚ) else 0) =
      defaultProbeSeedDist.failProb (fun s => seedExploresAt2Or7 v2SeedToRng s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
    dsimp only
    by_cases h : seedExploresAt2Or7 v2SeedToRng s = true
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hEq]; exact defaultProbeSeedDist_v2_failProb27_le

private theorem permute_relabel_rs_all
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (r : Binary32) :
    permutePolyPercept π (relabelPolyPercept σ
      (regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) r)) =
      regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) r := by
  rw [relabelPolyPercept_regimeShift]
  unfold permutePolyPercept regimeShiftPercept; dsimp only
  rw [AcornVerif.V2.AgentV2Frame2Bridge.permuteActionMask_all]

private theorem permute_relabel_rs_singleton
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (a : Fin 2) (r : Binary32) :
    permutePolyPercept π (relabelPolyPercept σ (regimeShiftPercept (singletonMask2 a) r)) =
      regimeShiftPercept (singletonMask2 (π.toFun a)) r := by
  rw [relabelPolyPercept_regimeShift]
  unfold permutePolyPercept regimeShiftPercept; dsimp only
  rw [permuteActionMask_singletonMask2]

private theorem perm_otherFin2 (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (a : Fin 2) : π.toFun (otherFin2 (π.invFun a)) = otherFin2 a := by
  have hNe : π.toFun (otherFin2 (π.invFun a)) ≠ a := fun hEq =>
    otherFin2_ne (π.invFun a) (by
      have h1 := congrArg π.invFun hEq
      exact (π.left_inv (otherFin2 (π.invFun a))).symm.trans h1)
  exact (fin2_eq_or_eq_other a _).resolve_left hNe

private theorem select_singleton2 (cfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (a : Fin 2) (rng : Rng.Xoshiro256) :
    (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps cfg qVals
      (singletonMask2 a) rng).val.1 = a :=
  selectActionRaw_singleton binaryProbeWireInterface cfg qVals (singletonMask2 a) a
    (fun x =>
      let x' : Fin 2 := x
      (congrArg (· = true) (singletonMask2_allowed a x')).to_iff.trans decide_eq_true_iff) rng

private theorem select_unique_arm (target : Fin 2)
    (st : Acorn.R2A2Cap.AgentState binaryProbeWireInterface)
    (hCfg : st.cfg = Config.forWire binaryProbeWireInterface)
    (hNoExp : st.rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps st.cfg.epsilon)) = false)
    (wLo wHi : Binary32)
    (hHi : getB32 st.head.wBias target.val = wHi)
    (hLo : getB32 st.head.wBias (otherFin2 target).val = wLo)
    (hSep : checkSep wLo wHi = true) :
    (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps st.cfg st.head.wBias
      (ActionMask.all binaryProbeInterface.maxActions) st.rng).val.1 = target := by
  have hP := checkSep_parts hSep
  refine selectActionRaw_picks_unique_argmax binaryProbeWireInterface st.cfg st.head.wBias
    (ActionMask.all binaryProbeInterface.maxActions) target st.rng hNoExp
    (Vector.getElem_replicate target.isLt) ?_ ?_ ?_
  · rw [hHi, hCfg]; exact hP.2.2.2.1
  · rw [hHi]; exact hP.2.2.1
  · intro a _ hNe
    have hO : a = otherFin2 target := (fin2_eq_or_eq_other target a).resolve_left hNe
    rw [hO, hLo, hHi, hCfg]
    exact ⟨hP.1, hP.2.1, hP.2.2.2.2⟩

private theorem noExp_of_seedExploresAt {step : Nat} {seed : UInt64}
    (st : Acorn.R2A2Cap.AgentState binaryProbeWireInterface)
    (hCfg : st.cfg = Config.forWire binaryProbeWireInterface)
    (hRng : st.rng = Rng.advance (2 * step) (v2SeedToRng seed))
    (hF : seedExploresAt step v2SeedToRng seed = false) :
    st.rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps st.cfg.epsilon)) = false := by
  rw [hRng, hCfg, cfgForWire_epsilon]
  have hAdEps : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
    unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
  rw [hAdEps]
  unfold seedExploresAt at hF
  exact hF

private theorem loop_step_eq {I : PolyInterface} (W : PolyWorld I) (A : PolyAgent I)
    (s0 : W.State) (t : Nat) (st : W.State) (m : A.Memory)
    (hL : PolyKernel.loop W A s0 t = (st, m)) (p : PolyPercept I) (hP : W.percept st = p) :
    PolyKernel.perceptAt W A s0 t = p ∧
    PolyKernel.actionAt W A s0 t = (A.act m p).1 ∧
    PolyKernel.loop W A s0 (t + 1) = (W.step st (A.act m p).1, (A.act m p).2) := by
  have hSt : PolyKernel.stateAt W A s0 t = st := congrArg Prod.fst hL
  have hMem : PolyKernel.memoryAt W A s0 t = m := congrArg Prod.snd hL
  have hPer : PolyKernel.perceptAt W A s0 t = p := by
    unfold PolyKernel.perceptAt; rw [hSt, hP]
  have hAct : PolyKernel.actionAt W A s0 t = (A.act m p).1 := by
    unfold PolyKernel.actionAt; rw [hMem, hPer]
  have hNext : PolyKernel.loop W A s0 (t + 1) = (W.step st (A.act m p).1, (A.act m p).2) := by
    change PolyKernel.interact W A (PolyKernel.loop W A s0 t) = _
    rw [hL]
    unfold PolyKernel.interact
    rw [hP]
  exact ⟨hPer, hAct, hNext⟩

private theorem v2_actionAt_eq_r2a2_bin
    (world : PolyWorld binaryProbeInterface) (seed : UInt64) (s0 : world.State) (t : Nat) :
    PolyKernel.actionAt world (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
        s0 t =
      PolyKernel.actionAt world
        (wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed) s0 t :=
  v2WireFactory_actionAt_eq_r2a2Cap binaryProbeWireInterface world seed s0 t

private theorem rs_singleton_step
    (world : PolyWorld binaryProbeInterface) (seed : UInt64)
    (t : Nat) (s0 st stNext : world.State)
    (r : Acorn.R2A2Cap.WireState binaryProbeWireInterface)
    (pr : PrevRecord binaryProbeWireInterface.iface.maxActions.word.toNat)
    (a0 : Fin 2) (hit1 : Bool) (sigma : Binary32) (armActive armOther : ArmState)
    (rew : Binary32) (nextPair : Binary32 × ArmState)
    (hLoop : PolyKernel.loop world
      (wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed)
      s0 t = (st, r))
    (hP : world.percept st =
      regimeShiftPercept (singletonMask2 (if hit1 then a0 else otherFin2 a0)) rew)
    (hStNext : world.step st (if hit1 then a0 else otherFin2 a0) = stNext)
    (hInv : ZeroObsInv binaryProbeWireInterface r)
    (hBias : RsBiasState a0 r sigma
      (if hit1 then armActive else armOther) (if hit1 then armOther else armActive))
    (hCnt : r.stepCount < 399)
    (hPr : r.prev = some pr)
    (hPrA : pr.action = if hit1 then a0 else otherFin2 a0)
    (hPairEq : stepArm sigma armActive rew armActive.w pr.qVal = nextPair) :
    ∃ (r' : Acorn.R2A2Cap.WireState binaryProbeWireInterface)
      (pr' : PrevRecord binaryProbeWireInterface.iface.maxActions.word.toNat),
      PolyKernel.loop world
        (wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed)
        s0 (t + 1) = (stNext, r') ∧
      ZeroObsInv binaryProbeWireInterface r' ∧
      r'.rng = Rng.advance 2 r.rng ∧
      r'.stepCount = r.stepCount + 1 ∧
      r'.prev = some pr' ∧
      pr'.action = (if hit1 then a0 else otherFin2 a0) ∧
      pr'.qVal = armActive.w ∧
      RsBiasState a0 r' nextPair.1
        (if hit1 then nextPair.2 else armOther) (if hit1 then armOther else nextPair.2) := by
  let ag : PolyAgent binaryProbeInterface :=
    wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let p : PolyPercept binaryProbeInterface :=
    regimeShiftPercept (singletonMask2 a2) rew
  have hActEq : ag.act r p = r2a2CapWireFactory.step binaryProbeWireInterface r p :=
    wireFactoryPolyAgent_act_eq r2a2CapWireFactory binaryProbeWireInterface seed
      (r2a2CapWireFactory_legal binaryProbeWireInterface) r p
  have hS := loop_step_eq world ag s0 t st r hLoop p hP
  have hStep := rsBiasState_step a0 r p sigma
    (if hit1 then armActive else armOther) (if hit1 then armOther else armActive)
    hInv hBias hCnt pr hPr
  obtain ⟨actOut, r', hOut⟩ :
      ∃ a s, r2a2CapWireFactory.step binaryProbeWireInterface r p = (a, s) := ⟨_, _, rfl⟩
  have hAct : actOut = a2 := by
    have h1 : actOut = (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps
        r.cfg r.head.wBias p.available r.rng).val.1 := by
      have := hStep.1; rw [hOut] at this; exact this
    exact h1.trans (select_singleton2 r.cfg r.head.wBias a2 r.rng)
  have hSelEq : (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps
      r.cfg r.head.wBias p.available r.rng).val.1 = a2 := by
    have := hStep.1; rw [hOut] at this; exact this.symm.trans hAct
  have hLNext : PolyKernel.loop world ag s0 (t + 1) = (stNext, r') := by
    rw [hS.2.2, hActEq, hOut]
    change (world.step st actOut, r') = (stNext, r')
    rw [hAct]; exact congrArg (·, r') hStNext
  have hInv' : ZeroObsInv binaryProbeWireInterface r' := by
    have := hStep.2.1; rw [hOut] at this; exact this
  have hRng' : r'.rng = Rng.advance 2 r.rng := by
    have := hStep.2.2.1; rw [hOut] at this; exact this
  have hCnt' : r'.stepCount = r.stepCount + 1 := by
    have := hStep.2.2.2.1; rw [hOut] at this; exact this
  obtain ⟨pr', hPrEq', hPrAct', hPrQ'⟩ := hStep.2.2.2.2.1
  rw [hOut] at hPrEq'
  have hQAct : getB32 r.head.wBias
      (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps r.cfg
        r.head.wBias p.available r.rng).val.1.val = armActive.w := by
    rw [hSelEq]
    cases hHit : hit1
    · dsimp only [a2]; rw [hHit]; simpa only [hHit, Bool.false_eq_true, ↓reduceIte] using hBias.wB
    · dsimp only [a2]; rw [hHit]; simpa only [hHit, ↓reduceIte] using hBias.wA
  have hBias' : RsBiasState a0 r' nextPair.1
      (if hit1 then nextPair.2 else armOther) (if hit1 then armOther else nextPair.2) := by
    cases hHit : hit1
    · simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hPrA ⊢
      have hRaw := hStep.2.2.2.2.2.2 hPrA
      rw [hOut, hQAct] at hRaw
      simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hRaw
      change RsBiasState a0 r' (stepArm sigma armActive rew armActive.w pr.qVal).1 armOther
        (stepArm sigma armActive rew armActive.w pr.qVal).2 at hRaw
      rw [hPairEq] at hRaw; exact hRaw
    · simp only [hHit, ↓reduceIte] at hPrA ⊢
      have hRaw := hStep.2.2.2.2.2.1 hPrA
      rw [hOut, hQAct] at hRaw
      simp only [hHit, ↓reduceIte] at hRaw
      change RsBiasState a0 r' (stepArm sigma armActive rew armActive.w pr.qVal).1
        (stepArm sigma armActive rew armActive.w pr.qVal).2 armOther at hRaw
      rw [hPairEq] at hRaw; exact hRaw
  exact ⟨r', pr', hLNext, hInv', hRng', hCnt', hPrEq', hPrAct'.trans hSelEq,
    hPrQ'.trans hQAct, hBias'⟩

private theorem rs_phase_0_to_3 (seed : UInt64)
    (hNo2 : seedExploresAt 2 v2SeedToRng seed = false)
    (idx : Fin 2 × Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let world : PolyWorld binaryProbeInterface :=
      permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx))
    let ag : PolyAgent binaryProbeInterface :=
      wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed
    ∃ (a0 : Fin 2) (r3 : Acorn.R2A2Cap.WireState binaryProbeWireInterface)
      (pr3 : PrevRecord binaryProbeWireInterface.iface.maxActions.word.toNat),
      let hit1 : Bool := decide ((π.invFun a0).val = idx.1.val)
      let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
      let s1Pair := if hit1 then rsS1_1 else rsS1_0
      let s2Pair := if hit1 then rsS2_1 else rsS2_0
      (π.invFun (PolyKernel.actionAt world ag regimeShiftStart 2)).val = idx.1.val ∧
      π.invFun a2 = idx.1 ∧
      PolyKernel.loop world ag regimeShiftStart 3 = ((3, π.invFun a0, idx.1), r3) ∧
      ZeroObsInv binaryProbeWireInterface r3 ∧
      r3.rng = Rng.advance 6 (v2SeedToRng seed) ∧
      r3.stepCount = 3 ∧
      r3.prev = some pr3 ∧
      pr3.action = a2 ∧
      pr3.qVal = (if hit1 then rsS1_1.2.w else Binary32.zero) ∧
      RsBiasState a0 r3 s2Pair.1 s1Pair.2 s2Pair.2 := by
  dsimp only
  let world : PolyWorld binaryProbeInterface :=
    permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx))
  let ag : PolyAgent binaryProbeInterface :=
    wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed
  have hActEq : ∀ m p, ag.act m p = r2a2CapWireFactory.step binaryProbeWireInterface m p :=
    wireFactoryPolyAgent_act_eq r2a2CapWireFactory binaryProbeWireInterface seed
      (r2a2CapWireFactory_legal binaryProbeWireInterface)
  obtain ⟨r0, hR0⟩ : ∃ s, r2a2CapWireFactory.init binaryProbeWireInterface seed = s := ⟨_, rfl⟩
  have hInv0 : ZeroObsInv binaryProbeWireInterface r0 :=
    hR0 ▸ r2a2CapInit_zeroObsInv binaryProbeWireInterface seed
  have hF0 := r2a2CapInit_fields binaryProbeWireInterface seed
  rw [hR0] at hF0
  have hL0 : PolyKernel.loop world ag regimeShiftStart 0 = (regimeShiftStart, r0) := hR0.symm ▸ rfl
  let p0 : PolyPercept binaryProbeWireInterface.iface :=
    regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  have hS0 := loop_step_eq world ag regimeShiftStart 0 regimeShiftStart r0 hL0 p0
    (permute_relabel_rs_all π σ Binary32.zero)
  obtain ⟨a0, r1, hOut0⟩ :
      ∃ (a : Fin 2) (s : Acorn.R2A2Cap.WireState binaryProbeWireInterface),
        r2a2CapWireFactory.step binaryProbeWireInterface r0 p0 = (a, s) := ⟨_, _, rfl⟩
  have hL1 : PolyKernel.loop world ag regimeShiftStart 1 =
      ((1, π.invFun a0, ⟨0, by decide⟩), r1) := by
    rw [hS0.2.2, hActEq r0 p0, hOut0]; rfl
  have hStep0 := r2a2CapStep_zeroObs_inv binaryProbeWireInterface r0 p0 hInv0
    (by rw [hF0.2.1]; decide) (binaryProbePercept_empty_obs p0).1
    (binaryProbePercept_empty_obs p0).2
  have hEq0 : (a0, r1) = r2a2CapStep binaryProbeWireInterface r0 p0 :=
    hOut0.symm.trans (r2a2CapWireFactory_step_eq _ _ _)
  have hInv1 : ZeroObsInv binaryProbeWireInterface r1 := by
    have := hStep0.2.1; rw [← hEq0] at this; exact this
  have hRng1 : r1.rng = Rng.advance 2 (v2SeedToRng seed) := by
    have := hStep0.2.2.1; rw [← hEq0, ← hR0, r2a2CapInit_rng] at this; exact this
  have hCnt1 : r1.stepCount = 1 := by
    have := hStep0.2.2.2.1; rw [← hEq0, hF0.2.1] at this; exact this
  have hSH1 : r1.sigmaR = r0.sigmaR ∧ r1.head = r0.head := by
    have := hStep0.2.2.2.2.2.1 hF0.2.2.2.2.1; rw [← hEq0] at this; exact this
  obtain ⟨pr1, hPr1Eq, hPr1Act, hPr1Q⟩ := hStep0.2.2.2.2.1
  rw [← hEq0] at hPr1Eq
  have hPr1A : pr1.action = a0 := by
    have := hStep0.1; rw [← hEq0] at this; exact hPr1Act.trans this.symm
  have hPr1Q0 : pr1.qVal = .zero := by rw [hPr1Q]; exact hF0.2.2.2.2.2.2.2.2.1 _
  have hBias1 : RsBiasState a0 r1 .zero initArm initArm :=
    ⟨hSH1.1.trans hF0.2.2.2.1,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.1 _,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 _ a0.isLt,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 _,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 _,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.1 _,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 _ (otherFin2 a0).isLt,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 _,
     by rw [hSH1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 _⟩
  let hit1 : Bool := decide ((π.invFun a0).val = idx.1.val)
  let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
  let p1 : PolyPercept binaryProbeWireInterface.iface :=
    regimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
  have hP1 : world.percept (1, π.invFun a0, ⟨0, by decide⟩) = p1 := by
    let a0Inv : Fin 2 := π.invFun a0
    change permutePolyPercept π (relabelPolyPercept σ
      (regimeShiftPercept (singletonMask2 (otherFin2 a0Inv))
        (if a0Inv = idx.1 then Binary32.one else Binary32.one.negate))) = p1
    rw [permute_relabel_rs_singleton]
    have hPerm : π.toFun (otherFin2 a0Inv) = otherFin2 a0 := perm_otherFin2 π a0
    rw [hPerm]
    apply congrArg (regimeShiftPercept (singletonMask2 (otherFin2 a0)))
    dsimp only [rew1, hit1, a0Inv]
    by_cases hV : (π.invFun a0).val = idx.1.val
    · have hE : a0Inv = idx.1 := Fin.ext hV
      simp only [hV, decide_true, ↓reduceIte]; exact ite_eq_left hE
    · have hE : a0Inv ≠ idx.1 := fun h => hV (congrArg Fin.val h)
      simp only [hV, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ite_eq_right hE
  have hS1 := loop_step_eq world ag regimeShiftStart 1 _ r1 hL1 p1 hP1
  obtain ⟨act1, r2, hOut1⟩ :
      ∃ a s, r2a2CapWireFactory.step binaryProbeWireInterface r1 p1 = (a, s) := ⟨_, _, rfl⟩
  have hStep1 := rsBiasState_step a0 r1 p1 .zero initArm initArm hInv1 hBias1
    (by rw [hCnt1]; decide) pr1 hPr1Eq
  have hAct1 : act1 = otherFin2 a0 := by
    have := hStep1.1; rw [hOut1] at this
    exact this.trans (select_singleton2 r1.cfg r1.head.wBias (otherFin2 a0) r1.rng)
  have hSel1 : (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps r1.cfg
      r1.head.wBias p1.available r1.rng).val.1 = otherFin2 a0 := by
    have := hStep1.1; rw [hOut1] at this; exact this.symm.trans hAct1
  have hL2 : PolyKernel.loop world ag regimeShiftStart 2 =
      ((2, π.invFun a0, ⟨0, by decide⟩), r2) := by
    rw [hS1.2.2, hActEq r1 p1, hOut1]; rfl
  have hInv2 : ZeroObsInv binaryProbeWireInterface r2 := by
    have := hStep1.2.1; rw [hOut1] at this; exact this
  have hRng2 : r2.rng = Rng.advance 4 (v2SeedToRng seed) := by
    have := hStep1.2.2.1; rw [hOut1, hRng1, ← Rng.advance_add] at this; exact this
  have hCnt2 : r2.stepCount = 2 := by
    have := hStep1.2.2.2.1; rw [hOut1, hCnt1] at this; exact this
  obtain ⟨pr2, hPr2Eq, hPr2Act, hPr2Q⟩ := hStep1.2.2.2.2.1
  rw [hOut1] at hPr2Eq
  have hPr2A : pr2.action = otherFin2 a0 := hPr2Act.trans hSel1
  have hPr2Q0 : pr2.qVal = .zero := by rw [hPr2Q, hSel1]; exact hBias1.wB
  let s1Pair := if hit1 then rsS1_1 else rsS1_0
  have hBias2 : RsBiasState a0 r2 s1Pair.1 s1Pair.2 initArm := by
    have hRaw := hStep1.2.2.2.2.2.1 hPr1A
    rw [hOut1, hSel1, hBias1.wB, hPr1Q0] at hRaw
    have hEq1 : stepArm .zero initArm p1.reward .zero .zero = s1Pair := by
      change stepArm .zero initArm rew1 .zero .zero = s1Pair
      dsimp only [rew1, s1Pair]
      cases hit1
      · exact rsS1_0_eq
      · exact rsS1_1_eq
    rw [← hEq1]; exact hRaw
  have hS2 := loop_step_eq world ag regimeShiftStart 2 _ r2 hL2 p0
    (permute_relabel_rs_all π σ Binary32.zero)
  obtain ⟨act2, r3, hOut2⟩ :
      ∃ a s, r2a2CapWireFactory.step binaryProbeWireInterface r2 p0 = (a, s) := ⟨_, _, rfl⟩
  have hStep2 := rsBiasState_step a0 r2 p0 s1Pair.1 s1Pair.2 initArm hInv2 hBias2
    (by rw [hCnt2]; decide) pr2 hPr2Eq
  have hNoExp2 := noExp_of_seedExploresAt r2 hInv2.cfg_eq hRng2 hNo2
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  have hAct2 : act2 = a2 := by
    have h1 := hStep2.1; rw [hOut2] at h1
    refine h1.trans ?_
    cases hHit : hit1
    · have hWA : getB32 r2.head.wBias a0.val = rsS1_0.2.w := by
        simpa only [s1Pair, hHit, Bool.false_eq_true, ↓reduceIte] using hBias2.wA
      dsimp only [a2]; rw [hHit]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact select_unique_arm (otherFin2 a0) r2 hInv2.cfg_eq hNoExp2 rsS1_0.2.w initArm.w
        hBias2.wB (by rw [otherFin2_other]; exact hWA) (by decide)
    · have hWA : getB32 r2.head.wBias a0.val = rsS1_1.2.w := by
        simpa only [s1Pair, hHit, ↓reduceIte] using hBias2.wA
      dsimp only [a2]; rw [hHit]; simp only [↓reduceIte]
      exact select_unique_arm a0 r2 hInv2.cfg_eq hNoExp2 initArm.w rsS1_1.2.w
        hWA hBias2.wB (by decide)
  have hSel2 : (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps r2.cfg
      r2.head.wBias p0.available r2.rng).val.1 = a2 := by
    have := hStep2.1; rw [hOut2] at this; exact this.symm.trans hAct2
  have hAct2Eq : PolyKernel.actionAt world ag regimeShiftStart 2 = a2 := by
    have h1 : (ag.act r2 p0).1 = a2 := by rw [hActEq r2 p0, hOut2]; exact hAct2
    exact hS2.2.1.trans h1
  have hAct2Val : (π.invFun a2).val = idx.1.val := by
    dsimp only [a2]
    cases hHit : hit1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNe : (π.invFun a0).val ≠ idx.1.val := of_decide_eq_false hHit
      have hInvNe : (π.invFun (otherFin2 a0)).val ≠ (π.invFun a0).val := fun hV =>
        otherFin2_ne a0 (by
          have hF : π.invFun (otherFin2 a0) = π.invFun a0 := Fin.ext hV
          have hT := congrArg π.toFun hF
          exact (π.right_inv (otherFin2 a0)).symm.trans (hT.trans (π.right_inv a0)))
      exact fin2_eq_of_ne_both hInvNe hNe
    · simp only [↓reduceIte]; exact of_decide_eq_true hHit
  have hA2Inv : π.invFun a2 = idx.1 := Fin.ext hAct2Val
  have hL3 : PolyKernel.loop world ag regimeShiftStart 3 = ((3, π.invFun a0, idx.1), r3) := by
    rw [hS2.2.2, hActEq r2 p0, hOut2]
    change ((3, π.invFun a0, π.invFun act2), r3) = ((3, π.invFun a0, idx.1), r3)
    rw [hAct2, hA2Inv]; rfl
  have hInv3 : ZeroObsInv binaryProbeWireInterface r3 := by
    have := hStep2.2.1; rw [hOut2] at this; exact this
  have hRng3 : r3.rng = Rng.advance 6 (v2SeedToRng seed) := by
    have := hStep2.2.2.1; rw [hOut2, hRng2, ← Rng.advance_add] at this; exact this
  have hCnt3 : r3.stepCount = 3 := by
    have := hStep2.2.2.2.1; rw [hOut2, hCnt2] at this; exact this
  obtain ⟨pr3, hPr3Eq, hPr3Act, hPr3Q⟩ := hStep2.2.2.2.2.1
  rw [hOut2] at hPr3Eq
  have hQAct2 : getB32 r2.head.wBias a2.val = if hit1 then rsS1_1.2.w else Binary32.zero := by
    cases hHit : hit1
    · dsimp only [a2]; rw [hHit]; exact hBias2.wB
    · dsimp only [a2]; rw [hHit]
      simpa only [s1Pair, hHit, ↓reduceIte] using hBias2.wA
  let s2Pair := if hit1 then rsS2_1 else rsS2_0
  have hBias3 : RsBiasState a0 r3 s2Pair.1 s1Pair.2 s2Pair.2 := by
    have hRaw := hStep2.2.2.2.2.2.2 hPr2A
    rw [hOut2, hSel2, hQAct2, hPr2Q0] at hRaw
    have hEq2 : stepArm s1Pair.1 initArm p0.reward
        (if hit1 then rsS1_1.2.w else Binary32.zero) .zero = s2Pair := by
      change stepArm s1Pair.1 initArm .zero (if hit1 then rsS1_1.2.w else .zero) .zero = s2Pair
      dsimp only [s1Pair, s2Pair]
      cases hit1
      · exact rsS2_0_eq
      · exact rsS2_1_eq
    rw [← hEq2]; exact hRaw
  exact ⟨a0, r3, pr3, (congrArg (fun a => (π.invFun a).val) hAct2Eq).trans hAct2Val,
    hA2Inv, hL3, hInv3, hRng3, hCnt3, hPr3Eq, hPr3Act.trans hSel2,
    (hPr3Q.trans (congrArg (fun x => getB32 r2.head.wBias x.val) hSel2)).trans hQAct2, hBias3⟩

theorem v2WireFactory_regimeShift_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt2Or7 v2SeedToRng seed = false)
    (idx : Fin 2 × Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx))
    (π.invFun (PolyKernel.actionAt w
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
      regimeShiftStart 2)).val = idx.1.val ∧
    (π.invFun (PolyKernel.actionAt w
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
      regimeShiftStart 7)).val = idx.2.val := by
  dsimp only
  let world : PolyWorld binaryProbeInterface :=
    permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx))
  have hLift2 := v2_actionAt_eq_r2a2_bin world seed regimeShiftStart 2
  have hLift7 := v2_actionAt_eq_r2a2_bin world seed regimeShiftStart 7
  have hNo2 : seedExploresAt 2 v2SeedToRng seed = false := by
    unfold seedExploresAt2Or7 at hNoExp; exact (Bool.or_eq_false_iff.mp hNoExp).1
  have hNo7 : seedExploresAt 7 v2SeedToRng seed = false := by
    unfold seedExploresAt2Or7 at hNoExp; exact (Bool.or_eq_false_iff.mp hNoExp).2
  let ag : PolyAgent binaryProbeInterface :=
    wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed
  have hActEq : ∀ m p, ag.act m p = r2a2CapWireFactory.step binaryProbeWireInterface m p :=
    wireFactoryPolyAgent_act_eq r2a2CapWireFactory binaryProbeWireInterface seed
      (r2a2CapWireFactory_legal binaryProbeWireInterface)
  obtain ⟨a0, r3, pr3, hAct2Val, hA2Inv, hL3, hInv3, hRng3, hCnt3, hPr3Eq, hPr3A, hPr3Q, hBias3⟩ :=
    rs_phase_0_to_3 seed hNo2 idx π σ
  let hit1 : Bool := decide ((π.invFun a0).val = idx.1.val)
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let s1Pair := if hit1 then rsS1_1 else rsS1_0
  let s2Pair := if hit1 then rsS2_1 else rsS2_0
  let same : Bool := decide (idx.1.val = idx.2.val)
  let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
  have hPiA2 : π.toFun idx.1 = a2 := (congrArg π.toFun hA2Inv).symm.trans (π.right_inv a2)
  have hP34 : ∀ t : Nat, t = 3 ∨ t = 4 →
      world.percept (t, π.invFun a0, idx.1) =
        regimeShiftPercept (singletonMask2 a2) rew3 := by
    intro t ht
    have hPer : world.percept (t, π.invFun a0, idx.1) =
        permutePolyPercept π (relabelPolyPercept σ
          (regimeShiftPercept (singletonMask2 idx.1)
            (if idx.1 = idx.2 then Binary32.one else Binary32.one.negate))) := by
      rcases ht with rfl | rfl <;> rfl
    rw [hPer, permute_relabel_rs_singleton, hPiA2]
    apply congrArg (regimeShiftPercept (singletonMask2 a2))
    dsimp only [rew3, same]
    by_cases hV : idx.1.val = idx.2.val
    · have hE : idx.1 = idx.2 := Fin.ext hV
      simp only [hE, decide_true, ↓reduceIte]
    · have hE : idx.1 ≠ idx.2 := fun h => hV (congrArg Fin.val h)
      simp only [hE, hV, decide_false, Bool.false_eq_true, ↓reduceIte]
  let armAct3 := if hit1 then s1Pair.2 else s2Pair.2
  let armOther := if hit1 then s2Pair.2 else s1Pair.2
  have hBias3' : RsBiasState a0 r3 s2Pair.1
      (if hit1 then armAct3 else armOther) (if hit1 then armOther else armAct3) := by
    cases hH : hit1
    · simpa only [armAct3, armOther, hH, Bool.false_eq_true, ↓reduceIte] using hBias3
    · simpa only [armAct3, armOther, hH, ↓reduceIte] using hBias3
  obtain ⟨r4, pr4, hL4, hInv4, hRng4, hCnt4, hPr4Eq, hPr4A, hPr4Q, hBias4⟩ :=
    rs_singleton_step world seed 3 regimeShiftStart (3, π.invFun a0, idx.1) (4, π.invFun a0, idx.1)
      r3 pr3 a0 hit1 s2Pair.1 armAct3 armOther rew3 (rsS3 hit1 same) hL3 (hP34 3 (Or.inl rfl)) rfl
      hInv3 hBias3' (by rw [hCnt3]; decide) hPr3Eq hPr3A (by
        rw [hPr3Q]; exact rsS3_step_eq hit1 same)
  obtain ⟨r5, pr5, hL5, hInv5, hRng5, hCnt5, hPr5Eq, hPr5A, hPr5Q, hBias5⟩ :=
    rs_singleton_step world seed 4 regimeShiftStart (4, π.invFun a0, idx.1) (5, π.invFun a0, idx.1)
      r4 pr4 a0 hit1 (rsS3 hit1 same).1 (rsS3 hit1 same).2 armOther rew3 (rsS4 hit1 same)
      hL4 (hP34 4 (Or.inr rfl)) rfl hInv4 hBias4 (by rw [hCnt4, hCnt3]; decide) hPr4Eq hPr4A (by
        rw [hPr4Q]; exact rsS4_step_eq hit1 same)
  have hP56 : ∀ t : Nat, t = 5 ∨ t = 6 →
      world.percept (t, π.invFun a0, idx.1) =
        regimeShiftPercept (singletonMask2 a2) Binary32.zero := by
    intro t ht
    have hPer : world.percept (t, π.invFun a0, idx.1) =
        permutePolyPercept π (relabelPolyPercept σ
          (regimeShiftPercept (singletonMask2 idx.1) Binary32.zero)) := by
      rcases ht with rfl | rfl <;> rfl
    rw [hPer, permute_relabel_rs_singleton, hPiA2]
  obtain ⟨r6, pr6, hL6, hInv6, hRng6, hCnt6, hPr6Eq, hPr6A, hPr6Q, hBias6⟩ :=
    rs_singleton_step world seed 5 regimeShiftStart (5, π.invFun a0, idx.1) (6, π.invFun a0, idx.1)
      r5 pr5 a0 hit1 (rsS4 hit1 same).1 (rsS4 hit1 same).2 armOther Binary32.zero (rsS5 hit1 same)
      hL5 (hP56 5 (Or.inl rfl)) rfl hInv5 hBias5 (by rw [hCnt5, hCnt4, hCnt3]; decide) hPr5Eq hPr5A
      (by rw [hPr5Q]; exact rsS5_step_eq hit1 same)
  obtain ⟨r7, _, hL7, hInv7, hRng7, hCnt7, _, _, _, hBias7⟩ :=
    rs_singleton_step world seed 6 regimeShiftStart (6, π.invFun a0, idx.1) (7, π.invFun a0, idx.1)
      r6 pr6 a0 hit1 (rsS5 hit1 same).1 (rsS5 hit1 same).2 armOther Binary32.zero (rsS6 hit1 same)
      hL6 (hP56 6 (Or.inr rfl)) rfl hInv6 hBias6 (by rw [hCnt6, hCnt5, hCnt4, hCnt3]; decide)
      hPr6Eq hPr6A (by rw [hPr6Q]; exact rsS6_step_eq hit1 same)
  have hRng7Eq : r7.rng = Rng.advance 14 (v2SeedToRng seed) := by
    rw [hRng7, hRng6, hRng5, hRng4, hRng3,
      ← Rng.advance_add, ← Rng.advance_add, ← Rng.advance_add, ← Rng.advance_add]
  have hW7 : getB32 r7.head.wBias a0.val = (rsFinalWeights hit1 same).1 ∧
      getB32 r7.head.wBias (otherFin2 a0).val = (rsFinalWeights hit1 same).2 := by
    have hA := hBias7.wA
    have hB := hBias7.wB
    cases hH : hit1 <;> cases hS : same <;>
      (simp only [armOther, s1Pair, s2Pair, rsS6, rsFinalWeights, hH, hS,
        Bool.false_eq_true, ↓reduceIte] at hA hB ⊢; exact ⟨hA, hB⟩)
  let p0 : PolyPercept binaryProbeWireInterface.iface :=
    regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  have hS7 := loop_step_eq world ag regimeShiftStart 7 _ r7 hL7 p0
    (permute_relabel_rs_all π σ Binary32.zero)
  have hStep7 := r2a2CapStep_zeroObs_inv binaryProbeWireInterface r7 p0 hInv7
    (by rw [hCnt7, hCnt6, hCnt5, hCnt4, hCnt3]; decide) (binaryProbePercept_empty_obs p0).1
    (binaryProbePercept_empty_obs p0).2
  have hNoExp7 := noExp_of_seedExploresAt r7 hInv7.cfg_eq hRng7Eq hNo7
  let target7 : Fin 2 := if hit1 == same then a0 else otherFin2 a0
  have hAct7 : PolyKernel.actionAt world ag regimeShiftStart 7 = target7 := by
    have hRaw7 : PolyKernel.actionAt world ag regimeShiftStart 7 =
        (r2a2CapStep binaryProbeWireInterface r7 p0).1 :=
      hS7.2.1.trans ((congrArg Prod.fst (hActEq r7 p0)).trans
        (congrArg Prod.fst (r2a2CapWireFactory_step_eq binaryProbeWireInterface r7 p0)))
    rw [hRaw7, hStep7.1]
    have hSep7 := rsFinalWeights_sep hit1 same
    dsimp only at hSep7
    cases hHS : (hit1 == same)
    · rw [hHS] at hSep7; simp only [Bool.false_eq_true, ↓reduceIte] at hSep7
      dsimp only [target7]; rw [hHS]
      exact select_unique_arm (otherFin2 a0) r7 hInv7.cfg_eq hNoExp7
        (rsFinalWeights hit1 same).1 (rsFinalWeights hit1 same).2
        hW7.2 (by rw [otherFin2_other]; exact hW7.1) hSep7
    · rw [hHS] at hSep7; simp only [↓reduceIte] at hSep7
      dsimp only [target7]; rw [hHS]
      exact select_unique_arm a0 r7 hInv7.cfg_eq hNoExp7
        (rsFinalWeights hit1 same).2 (rsFinalWeights hit1 same).1
        hW7.1 hW7.2 hSep7
  have hAct7Val : (π.invFun target7).val = idx.2.val := by
    dsimp only [target7]
    cases hHit : hit1 <;> cases hSame : same
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact fin2_eq_of_ne_both (of_decide_eq_false hHit) (of_decide_eq_false hSame)
    · simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
      have hNe1 : (π.invFun a0).val ≠ idx.1.val := of_decide_eq_false hHit
      have hEq2 : idx.1.val = idx.2.val := of_decide_eq_true hSame
      have hInvNe : (π.invFun (otherFin2 a0)).val ≠ (π.invFun a0).val := fun hV =>
        otherFin2_ne a0 (by
          have hF : π.invFun (otherFin2 a0) = π.invFun a0 := Fin.ext hV
          have hT := congrArg π.toFun hF
          exact (π.right_inv (otherFin2 a0)).symm.trans (hT.trans (π.right_inv a0)))
      rw [← hEq2]
      exact fin2_eq_of_ne_both hInvNe hNe1
    · simp only [Bool.true_eq_false, beq_iff_eq, ↓reduceIte]
      have hEq1 : (π.invFun a0).val = idx.1.val := of_decide_eq_true hHit
      have hNe2 : idx.1.val ≠ idx.2.val := of_decide_eq_false hSame
      have hInvNe : (π.invFun (otherFin2 a0)).val ≠ (π.invFun a0).val := fun hV =>
        otherFin2_ne a0 (by
          have hF : π.invFun (otherFin2 a0) = π.invFun a0 := Fin.ext hV
          have hT := congrArg π.toFun hF
          exact (π.right_inv (otherFin2 a0)).symm.trans (hT.trans (π.right_inv a0)))
      rw [hEq1] at hInvNe
      exact fin2_eq_of_ne_both hInvNe hNe2
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact (of_decide_eq_true hHit).trans (of_decide_eq_true hSame)
  exact ⟨(congrArg (fun a => (π.invFun a).val) hLift2).trans hAct2Val,
         (congrArg (fun a => (π.invFun a).val) (hLift7.trans hAct7)).trans hAct7Val⟩

private def regimeShiftDetSpec : TrackBRungSpec Unit binaryProbeInterface where
  scope := .monolithicTrackB
  task := regimeShiftProbeTask
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftHighProbSpec : TrackBHighProbSpec UInt64 binaryProbeInterface where
  scope := .monolithicTrackB
  family := regimeShiftProbeClass
  spec := PolyHighProbSpec.ofPolyTask regimeShiftProbeTask defaultProbeSeedDist (1 / 4)
    q_0_lt_quarter (by norm_num)
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftRegretSpec : TrackBExpectedRegretSpec UInt64 binaryProbeInterface where
  scope := .monolithicTrackB
  family := regimeShiftProbeClass
  spec := regimeShiftProbeExpectedRegretSpec defaultProbeSeedDist (1 / 4)
  maxHorizon := 7
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftTrackBCandidate {Seed : Type} (seedOf : Seed → UInt64) :
    TrackBCandidate Seed binaryProbeInterface where
  seeded :=
    { agent := fun s => wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface (seedOf s) }
  costSite := AgentSite
  codec _ := exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg)
  actCosted _ := v2ProbeStepCosted
  actMatches _ := fun m p =>
    (v2ProbeStepCosted_matches m p).trans
      (wireFactoryPolyAgent_act_eq v2WireFactory binaryProbeWireInterface _
        (v2WireFactory_legal binaryProbeWireInterface) m p).symm
  stepWork _ := v2StepWork probeCfg
  stepWithin _ := v2ProbeStepCosted_within

private theorem v2WireRegimeShift_work_le_env :
    v2StepWork probeCfg (fun _ => 1) ≤ v2WireProbeEnvelope.maxWorkPerStep := by
  change v2StepWork probeCfg (fun _ => 1) ≤
    (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear probeCfg

private theorem rs_actionAt_id (idx : Fin 2 × Fin 2) (seed : UInt64) (t : Nat) :
    PolyKernel.actionAt (regimeShiftProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t =
      PolyKernel.actionAt
        (permutePolyWorld (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (regimeShiftProbeWorld idx)))
        (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t :=
  ((actionAt_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (regimeShiftProbeWorld idx))
    (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t).trans
    (actionAt_relabelPolyWorld_id (regimeShiftProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t)).symm

private theorem ite_zero_one_le_one (P : Prop) [Decidable P] :
    (if P then (0 : ℚ) else 1) ≤ 1 := by
  by_cases h : P
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]

private theorem frame2_det_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {hor cut fw : Nat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.2.2.2⟩
  intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩

private theorem frame2_highProb_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hFp : ∀ Bad, d₂.failProb Bad = d₁.failProb Bad)
    {hor cut fw : Nat} {del : Rat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₁, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₂, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i; rw [hFp]; exact hBase.2.2.2.2.1 i
  · intro π σ i; rw [hFp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i

private theorem frame2_expectedRegret_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hExp : ∀ f, d₂.expect f = d₁.expect f)
    {minH maxH cut fw : Nat}
    {reg : (i : F.Index) → Nat → (Nat → (F.world i).State × I.Act) → Rat}
    {bnd : Nat → Rat} {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₁, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₂, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i h hMin; rw [hExp]; exact hBase.2.2.2.2.1 i h hMin
  · intro π σ i h hMin; rw [hExp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i h hMin

theorem v2WireFactory_regimeShift_meets_frame2_det :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryDetView Acorn.V2.Agent.WireState v2WireProbeEnvelope 0
        v2WireFactory) := by
  have hJoint : ∀ idx : Fin 2 × Fin 2,
      PolyJointRelabelTraceInvariant (regimeShiftProbeWorld idx) regimeShiftStart
        (regimeShiftProbeTask.Goal idx)
        (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded.agent :=
    fun idx π σ _ => v2WireFactory_regimeShift_joint_solves 0 v2Seed0_noExplore27 idx π σ
  have hMeets : PolyDeterministicMeets regimeShiftProbeTask
      (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded := fun _ idx => by
    have hId := hJoint idx (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface) ()
    exact ⟨(congrArg Fin.val (rs_actionAt_id idx 0 2)).trans hId.1,
      (congrArg Fin.val (rs_actionAt_id idx 0 7)).trans hId.2⟩
  have hTr : TrackBRungStatement regimeShiftDetSpec
      (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            regimeShiftProbe_freezes32_fails rival
              (free.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
          beatsReactive := fun rival react =>
            regimeShiftProbe_freezes32_fails rival
              (react.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
          beatsRewardOnly := fun h => Bool.noConfusion h
          beatsStopsLearning := fun rival _ t ht w hw post postLegal =>
            regimeShiftProbe_freezes32_fails _
              (((polyFreezeWindowAt_freezesWithWindowOnClass regimeShiftProbeClass t w rival
                post postLegal).mono_time ht).mono_window hw)
          beatsPublicSolver := fun stream _ =>
            regimeShiftProbe_freezes32_fails (binaryProbeOpenLoopComparator stream)
              ((binaryProbeOpenLoopComparator_experienceFree stream).freezesWithWindowOnClass
                regimeShiftProbeClass 3 2)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  exact frame2_det_transfer (fun _ _ _ => le_rfl) (trackBRung_meets_frame2 hTr)

theorem v2WireFactory_regimeShift_meets_frame2_highProb :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryHighProbView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelHighProbInvariant regimeShiftHighProbSpec.spec
      (regimeShiftTrackBCandidate id).seeded := by
    intro π σ idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot => ?_)
      defaultProbeSeedDist_v2_failProb27_le
    cases hE : seedExploresAt2Or7 v2SeedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (v2WireFactory_regimeShift_joint_solves s hE idx π σ))
  have hMeets : PolyMeetsHighProb regimeShiftHighProbSpec.spec
      (regimeShiftTrackBCandidate id).seeded := fun idx => by
    have hId := hJoint (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface) idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot hIdSol => ?_) hId
    exact hNot ⟨(congrArg Fin.val (rs_actionAt_id idx s 2)).trans hIdSol.1,
      (congrArg Fin.val (rs_actionAt_id idx s 7)).trans hIdSol.2⟩
  have hTr : TrackBHighProbStatement regimeShiftHighProbSpec (regimeShiftTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            regimeShiftProbe_unionRivalMixture_highProb_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) q_0_lt_quarter q_quarter_lt_half defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  have hDistFp : ∀ Bad : UInt64 → Prop,
      defaultProbeIntentSeedDist.failProb Bad =
        (ofFrame2SeedDist defaultProbeSeedDist).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_failProb]
  exact frame2_highProb_transfer hDistFp (fun _ _ _ => le_rfl) (trackBHighProb_meets_frame2 hTr)

theorem v2WireFactory_regimeShift_meets_frame2_expectedRegret :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryExpectedRegretView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelExpectedRegretInvariant regimeShiftRegretSpec.spec
      (regimeShiftTrackBCandidate id).seeded := by
    intro π σ idx _ _
    refine le_trans (defaultProbeSeedDist.expect_mono fun s _ => ?_)
      defaultProbeSeedDist_v2_expect27_le
    unfold regimeShiftRegretSpec regimeShiftProbeExpectedRegretSpec regimeShiftProbeRegret
    dsimp only
    cases hE : seedExploresAt2Or7 v2SeedToRng s with
    | true => exact ite_zero_one_le_one _
    | false =>
      have hSol := v2WireFactory_regimeShift_joint_solves s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s)
            regimeShiftStart 2)).val = idx.1.val ∧
          (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s)
            regimeShiftStart 7)).val = idx.2.val
          then (0 : ℚ) else 1) = 0
        rw [ite_eq_left hSol])
  have hTr : TrackBExpectedRegretStatement regimeShiftRegretSpec
      (regimeShiftTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          horizonActive := le_rfl
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            regimeShiftProbe_unionRivalMixture_regret_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) q_quarter_lt_half defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  have hDistExp : ∀ f : UInt64 → Rat,
      defaultProbeIntentSeedDist.expect f =
        (ofFrame2SeedDist defaultProbeSeedDist).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_expect]
  exact frame2_expectedRegret_transfer hDistExp (fun _ _ _ => le_rfl)
    (trackBExpectedRegret_meets_frame2 hTr)

end AcornVerif.V2.AgentV2RegimeShiftFrame2
