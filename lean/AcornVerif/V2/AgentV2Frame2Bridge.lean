module

public import AcornVerif.Intent.Frame2Implementation
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.CsluBridgePart3b

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2Bridge

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open Acorn.V2.Agent
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.Intent.Frame2Implementation AcornVerif.Intent.Frame2.Linkage

abbrev probeCfg : AgentConfig := AgentConfig.forWire binaryProbeWireInterface

private theorem q_quarter_pos : (0 : ℚ) < 1 / 4 := div_pos zero_lt_one (by decide : (0 : ℚ) < 4)

private theorem q_quarter_lt_half : (1 / 4 : ℚ) < 1 / 2 :=
  one_div_lt_one_div_of_lt (by decide : (0 : ℚ) < 2) (by decide : (2 : ℚ) < 4)

theorem permuteActionMask_all {n : Word.Count} (π : ActionPerm n.word.toNat) :
    permuteActionMask π (ActionMask.all n) = ActionMask.all n := by
  cases h : permuteActionMask π (ActionMask.all n) with
  | mk allowed _ =>
    have hEq : allowed = (ActionMask.all n).allowed := by
      apply Vector.ext; intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      dsimp only [permuteActionMask] at hGet
      rw [← hGet, Vector.getElem_ofFn]
      exact (Vector.getElem_replicate (π.invFun ⟨i, hi⟩).isLt).trans
        (Vector.getElem_replicate hi).symm
    subst hEq; rfl

theorem binaryProbePercept_empty_obs (p : PolyPercept binaryProbeInterface) :
    p.obs.tokens = [] ∧
      ∀ i : Fin binaryProbeInterface.maxScalars, p.obs.scalarMask.get i = false := by
  rcases p with ⟨⟨toks, hToks, _, _⟩, _, _, _⟩
  exact ⟨List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hToks),
    fun i => (Nat.not_lt_zero i.val i.isLt).elim⟩

theorem v2WireFactory_polyKernel_equiv_cslu_lt16 (w : WireInterface)
    (world : AcornVerif.PolyKernel.PolyWorld w.iface) (seed : UInt64) (s0 : world.State) :
    let agV := wireFactoryPolyAgent v2WireFactory w seed
    let agC := wireFactoryPolyAgent Acorn.Cslu.csluWireFactory w seed
    ∀ t : Nat, t < Acorn.Or3.or3MinEvalSeen →
      AcornVerif.PolyKernel.stateAt world agV s0 t =
        AcornVerif.PolyKernel.stateAt world agC s0 t ∧
      Acorn.Cslu.CsluStateEquiv w
        ((AcornVerif.PolyKernel.memoryAt world agV s0 t).cslu.toState w)
        (AcornVerif.PolyKernel.memoryAt world agC s0 t) ∧
      AcornVerif.PolyKernel.actionAt world agV s0 t =
        AcornVerif.PolyKernel.actionAt world agC s0 t := by
  dsimp only
  let agV := wireFactoryPolyAgent v2WireFactory w seed
  let agC := wireFactoryPolyAgent Acorn.Cslu.csluWireFactory w seed
  have hActV : ∀ m p, agV.act m p = v2WireFactory.step w m p :=
    wireFactoryPolyAgent_act_eq v2WireFactory w seed (v2WireFactory_legal w)
  have hActC : ∀ m p, agC.act m p = Acorn.Cslu.csluWireFactory.step w m p :=
    wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory w seed
      (Acorn.Cslu.csluWireFactory_legal w)
  have hPair : ∀ t : Nat, t ≤ Acorn.Or3.or3MinEvalSeen →
      AcornVerif.PolyKernel.stateAt world agV s0 t =
        AcornVerif.PolyKernel.stateAt world agC s0 t ∧
      Acorn.Cslu.CsluStateEquiv w
        ((AcornVerif.PolyKernel.memoryAt world agV s0 t).cslu.toState w)
        (AcornVerif.PolyKernel.memoryAt world agC s0 t) ∧
      (AcornVerif.PolyKernel.memoryAt world agV s0 t).or2.val.base.stepIdx.toNat = t ∧
      (AcornVerif.PolyKernel.memoryAt world agV s0 t).or3.val.fifo.stepIdx.toNat = t := by
    intro t; induction t with
    | zero =>
      intro _
      exact ⟨rfl, v2WireInit_cslu_equiv w seed,
        congrArg UInt64.toNat (v2WireInit_or2_stepIdx w seed),
        congrArg UInt64.toNat (v2WireInit_or3_stepIdx w seed)⟩
    | succ k ih =>
      intro hLe
      obtain ⟨hSt, hEq, h2, h3⟩ := ih (Nat.le_of_succ_le hLe)
      have hPer : AcornVerif.PolyKernel.perceptAt world agV s0 k =
          AcornVerif.PolyKernel.perceptAt world agC s0 k := by
        unfold AcornVerif.PolyKernel.perceptAt; rw [hSt]
      let p := AcornVerif.PolyKernel.perceptAt world agC s0 k
      let mV := AcornVerif.PolyKernel.memoryAt world agV s0 k
      let mC := AcornVerif.PolyKernel.memoryAt world agC s0 k
      have h2Lt : mV.or2.val.base.stepIdx.toNat < Acorn.Or2.minEvalSeen := by
        rw [h2]; change k < Acorn.Or3.or3MinEvalSeen; omega
      have h3Lt : mV.or3.val.fifo.stepIdx.toNat < Acorn.Or3.or3MinEvalSeen := by
        rw [h3]; omega
      have hStep := v2WireStep_cslu_equiv_lt16 w mV mC p hEq h2Lt h3Lt
      have hActK : AcornVerif.PolyKernel.actionAt world agV s0 k =
          AcornVerif.PolyKernel.actionAt world agC s0 k := by
        unfold AcornVerif.PolyKernel.actionAt; rw [hPer, hActV mV p, hActC mC p]; exact hStep.1
      have hStNext : AcornVerif.PolyKernel.stateAt world agV s0 (k + 1) =
          AcornVerif.PolyKernel.stateAt world agC s0 (k + 1) := by
        change world.step (AcornVerif.PolyKernel.stateAt world agV s0 k)
            (AcornVerif.PolyKernel.actionAt world agV s0 k) =
          world.step (AcornVerif.PolyKernel.stateAt world agC s0 k)
            (AcornVerif.PolyKernel.actionAt world agC s0 k)
        rw [hSt, hActK]
      have hMemVNext : AcornVerif.PolyKernel.memoryAt world agV s0 (k + 1) =
          (v2WireFactory.step w mV p).2 := by
        change (agV.act mV (AcornVerif.PolyKernel.perceptAt world agV s0 k)).2 = _
        rw [hPer, hActV mV p]
      have hMemCNext : AcornVerif.PolyKernel.memoryAt world agC s0 (k + 1) =
          (Acorn.Cslu.csluWireFactory.step w mC p).2 := by
        change (agC.act mC p).2 = _
        rw [hActC mC p]
      refine ⟨hStNext, ?_, ?_, ?_⟩
      · rw [hMemVNext, hMemCNext]; exact hStep.2.1
      · rw [hMemVNext, hStep.2.2.1, h2]
      · rw [hMemVNext, hStep.2.2.2, h3]
  intro t ht
  obtain ⟨hSt, hEq, h2, h3⟩ := hPair t (Nat.le_of_lt ht)
  have hPer : AcornVerif.PolyKernel.perceptAt world agV s0 t =
      AcornVerif.PolyKernel.perceptAt world agC s0 t := by
    unfold AcornVerif.PolyKernel.perceptAt; rw [hSt]
  have hActT : AcornVerif.PolyKernel.actionAt world agV s0 t =
      AcornVerif.PolyKernel.actionAt world agC s0 t := by
    unfold AcornVerif.PolyKernel.actionAt; rw [hPer, hActV, hActC]
    exact (v2WireStep_cslu_equiv_lt16 w _ _ _ hEq
      (by rw [h2]; exact ht) (by rw [h3]; exact ht)).1
  exact ⟨hSt, hEq, hActT⟩

theorem v2WireFactory_actionAt_eq_cslu_lt16 (w : WireInterface)
    (world : AcornVerif.PolyKernel.PolyWorld w.iface) (seed : UInt64) (s0 : world.State)
    (t : Nat) (ht : t < Acorn.Or3.or3MinEvalSeen) :
    AcornVerif.PolyKernel.actionAt world (wireFactoryPolyAgent v2WireFactory w seed) s0 t =
      AcornVerif.PolyKernel.actionAt world
        (wireFactoryPolyAgent Acorn.Cslu.csluWireFactory w seed) s0 t :=
  (v2WireFactory_polyKernel_equiv_cslu_lt16 w world seed s0 t ht).2.2

theorem evalQValuesCslu_eq_of_equiv {w : WireInterface} (s1 s2 : Acorn.Cslu.WireState w)
    (p : PolyPercept w.iface) (hEq : Acorn.Cslu.CsluStateEquiv w s1 s2) :
    let obs1 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg)
      s1.cfg.baseCfg p.obs).val
    let fwdRec1 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s1.cfg s1.mem obs1).val
    let fwdB1 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s1 obs1
      fwdRec1.2.2).val
    let qVals1 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s1 obs1
      fwdB1.1 fwdRec1.2.2).val
    let obs2 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg)
      s2.cfg.baseCfg p.obs).val
    let fwdRec2 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s2.cfg s2.mem obs2).val
    let fwdB2 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
      fwdRec2.2.2).val
    let qVals2 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
      fwdB2.1 fwdRec2.2.2).val
    qVals1 = qVals2 := by
  dsimp only
  have hCfg : s1.cfg = s2.cfg := hEq.cfg1.trans hEq.cfg2.symm
  have hRecEq : (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s1.cfg s1.mem
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg)
        s1.cfg.baseCfg p.obs).val).val =
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s2.cfg s2.mem
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg)
        s2.cfg.baseCfg p.obs).val).val := by
    rw [hCfg]
    unfold Acorn.Cslu.recForwardCosted Acorn.Cslu.recForwardUnitCosted
    have hP := hEq.memEq.paramsEq; have hH := hEq.memEq.hCurEq; have hI := hEq.memEq.inIdxEq
    rw [hP, hH, hI]
  rw [hRecEq]
  set hNext2 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s2.cfg s2.mem
    (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg)
      s2.cfg.baseCfg p.obs).val).val.2.2
  have hBankEq : (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s1
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s1.cfg)
        s1.cfg.baseCfg p.obs).val hNext2).val =
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg)
        s2.cfg.baseCfg p.obs).val hNext2).val := by
    unfold Acorn.Cslu.forwardBankCsluCosted
    rw [hCfg, hEq.sparseEq, hEq.crossEq]
  rw [hBankEq]
  unfold Acorn.Cslu.evalQValuesCsluCosted
  rw [hCfg, hEq.headEq, hEq.memHeadEq]

def v2ValProj (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) : Vector Binary32 2 :=
  let st := m.cslu.toState binaryProbeWireInterface
  let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps st.cfg)
    st.cfg.baseCfg p.obs).val
  let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps st.cfg st.mem obs).val
  let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps st obs fwdRec.2.2).val
  let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps st obs fwdB.1
    fwdRec.2.2).val
  Vector.ofFn fun a : Fin 2 => getB32 qVals a.val

theorem v2WireFactory_probe2_separated (seed : UInt64) (hit : Bool) :
    let m0 := v2WireFactory.init binaryProbeWireInterface seed
    let p0 := binaryProbePercept Binary32.zero
    let step0 := v2WireFactory.step binaryProbeWireInterface m0 p0
    let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := v2WireFactory.step binaryProbeWireInterface step0.2 p1
    let vals2 := v2ValProj step1.2 p0
    (vals2.get (otherFin2 step0.1)).Finite ∧
      |numerical32 (vals2.get (otherFin2 step0.1))| ≤ 11 / 1000 ∧
      (vals2.get step0.1).Finite ∧
      |numerical32 (vals2.get step0.1)| ≤ 16 ∧
      (1 : ℚ) / 200000 ≤ (if hit then 1 else -1) * numerical32 (vals2.get step0.1) := by
  dsimp only
  let w := binaryProbeWireInterface
  let m0 := v2WireFactory.init w seed
  let r0 := Acorn.Cslu.csluWireFactory.init w seed
  let p0 : PolyPercept w.iface := binaryProbePercept Binary32.zero
  let step0 := v2WireFactory.step w m0 p0
  let rStep0 := Acorn.Cslu.csluWireFactory.step w r0 p0
  let p1 : PolyPercept w.iface :=
    binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := v2WireFactory.step w step0.2 p1
  let rStep1 := Acorn.Cslu.csluWireFactory.step w rStep0.2 p1
  have hE0 := v2WireStep_cslu_equiv_lt16 w m0 r0 p0 (v2WireInit_cslu_equiv w seed)
    (by rw [v2WireInit_or2_stepIdx]; decide) (by rw [v2WireInit_or3_stepIdx]; decide)
  have hE1 := v2WireStep_cslu_equiv_lt16 w step0.2 rStep0.2 p1 hE0.2.1
    (by rw [hE0.2.2.1, v2WireInit_or2_stepIdx]; decide)
    (by rw [hE0.2.2.2, v2WireInit_or3_stepIdx]; decide)
  have hSep := cslu_probe2_sep w seed p0 p1 hit (binaryProbePercept_empty_obs p0).1
    (binaryProbePercept_empty_obs p0).2 (binaryProbePercept_empty_obs p1).1
    (binaryProbePercept_empty_obs p1).2 rfl
  dsimp only at hSep
  have hQEq := evalQValuesCslu_eq_of_equiv (step1.2.cslu.toState w) rStep1.2 p0 hE1.2.1
  dsimp only at hQEq
  have hValGet : ∀ a : Fin 2, (v2ValProj step1.2 p0).get a =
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
    unfold v2ValProj
    change (Vector.ofFn (fun a : Fin 2 => getB32 _ a.val))[a.val]'a.isLt = _
    rw [Vector.getElem_ofFn]
    exact congrArg (fun q => getB32 q a.val) hQEq
  dsimp only [rStep1, rStep0, r0] at hValGet
  have hOth := hSep.2.2.2.2.2.1 (otherFin2 step0.1)
  have hA0 := hSep.2.2.2.2.2.1 step0.1
  rw [← hValGet (otherFin2 step0.1)] at hOth
  rw [← hValGet step0.1] at hA0
  have hOthBias : getB32 rStep1.2.head.wBias (otherFin2 step0.1).val = .zero :=
    hSep.2.2.2.2.1 (otherFin2 step0.1) (by rw [← hE0.1]; exact otherFin2_ne step0.1)
  have hA0Bias : getB32 rStep1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
    rw [hE0.1]; exact hSep.2.2.2.1
  rw [hOthBias, AcornVerif.Intent.CsluImplementation.Internal.zero32_val, sub_zero] at hOth
  rw [hA0Bias] at hA0
  refine ⟨hOth.1, hOth.2, hA0.1, ?_, ?_⟩
  · cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hA0
      have hN : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
      rw [hN] at hA0; have hE := abs_le.mp hA0.2; rw [abs_le]; constructor <;> linarith
    · simp only [↓reduceIte] at hA0
      have hN : numerical32 r2a2BiasPos1Const = 1 / 16 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
      rw [hN] at hA0; have hE := abs_le.mp hA0.2; rw [abs_le]; constructor <;> linarith
  · cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hA0 ⊢
      have hN : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
      rw [hN] at hA0; have hE := abs_le.mp hA0.2
      dsimp only [step1, step0, m0, p0, p1, w] at hE
      simp only [Bool.false_eq_true, ↓reduceIte] at hE; linarith
    · simp only [↓reduceIte] at hA0 ⊢
      have hN : numerical32 r2a2BiasPos1Const = 1 / 16 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
      rw [hN] at hA0; have hE := abs_le.mp hA0.2
      dsimp only [step1, step0, m0, p0, p1, w] at hE
      simp only [↓reduceIte] at hE; linarith

private theorem binaryProbe_pick_of_sep (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (target : Fin 2) (a0 : Fin 2)
    (qVals2 : Array Binary32) (act2 : Fin 2) (seed : UInt64)
    (hNoExp' : (Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15))).nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps
        (Config.forWire binaryProbeWireInterface).epsilon)) = false)
    (hOthQ : (getB32 qVals2 (otherFin2 a0).val).Finite ∧
      |numerical32 (getB32 qVals2 (otherFin2 a0).val)| ≤ 11 / 1000)
    (hA0Q : (getB32 qVals2 a0.val).Finite ∧
      |numerical32 (getB32 qVals2 a0.val) -
        numerical32 (if decide ((π.invFun a0).val = target.val)
          then r2a2BiasPos1Const else r2a2BiasNeg1Const)| ≤ 11 / 1000)
    (hAct2 : act2 = (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps
      (Config.forWire binaryProbeWireInterface) qVals2
      (ActionMask.all binaryProbeInterface.maxActions)
      (Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)))).val.1) :
    (π.invFun act2).val = target.val := by
  cases hHit : decide ((π.invFun a0).val = target.val) with
  | true =>
    have hHitEq : (π.invFun a0).val = target.val := of_decide_eq_true hHit
    simp only [hHit, ↓reduceIte] at hA0Q
    have hPos1 : numerical32 r2a2BiasPos1Const = 1 / 16 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
    rw [hPos1] at hA0Q
    have hE0 := abs_le.mp hA0Q.2; have hEO := abs_le.mp hOthQ.2
    have hS := b32_sep_of_numerical binaryProbeWireInterface hOthQ.1 hA0Q.1
      (hOthQ.2.trans (by norm_num)) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    have hBest := selectActionRaw_picks_unique_argmax binaryProbeWireInterface
      (Config.forWire binaryProbeWireInterface) qVals2
      (ActionMask.all binaryProbeInterface.maxActions)
      a0 (Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)))
      hNoExp' (ActionMask.all_legal (iface := binaryProbeInterface) a0) hS.2.2.2.1 hS.2.2.1
      fun a _ hNe => by
        have hAO : a = otherFin2 a0 := (fin2_eq_or_eq_other a0 a).resolve_left hNe
        rw [hAO]; exact ⟨hS.1, hS.2.1, hS.2.2.2.2⟩
    rw [hAct2, hBest]; exact hHitEq
  | false =>
    have hHitNe : (π.invFun a0).val ≠ target.val := of_decide_eq_false hHit
    simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hA0Q
    have hNeg1 : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
    rw [hNeg1] at hA0Q
    have hE0 := abs_le.mp hA0Q.2; have hEO := abs_le.mp hOthQ.2
    have hS := b32_sep_of_numerical binaryProbeWireInterface hA0Q.1 hOthQ.1
      (abs_le.mpr ⟨by linarith, by linarith⟩) (hOthQ.2.trans (by norm_num)) (by linarith)
    have hBest := selectActionRaw_picks_unique_argmax binaryProbeWireInterface
      (Config.forWire binaryProbeWireInterface) qVals2
      (ActionMask.all binaryProbeInterface.maxActions)
      (otherFin2 a0) (Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)))
      hNoExp' (ActionMask.all_legal _) hS.2.2.2.1 hS.2.2.1 fun a _ hNe => by
        have hA0' : a = a0 := (fin2_eq_or_eq_other a0 a).resolve_right hNe
        rw [hA0']; exact ⟨hS.1, hS.2.1, hS.2.2.2.2⟩
    rw [hAct2, hBest]
    have hInvNe : (π.invFun (otherFin2 a0)).val ≠ (π.invFun a0).val := fun hVal =>
      otherFin2_ne a0 (by
        have hF : π.invFun (otherFin2 a0) = π.invFun a0 := Fin.ext hVal
        have := congrArg π.toFun hF
        exact (π.right_inv (otherFin2 a0)).symm.trans (this.trans (π.right_inv a0)))
    exact fin2_eq_of_ne_both hInvNe hHitNe

theorem v2WireFactory_binaryProbe_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt2 csluSeedToRng seed = false)
    (target : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
    (π.invFun (AcornVerif.PolyKernel.actionAt w
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) (0, false) 2)).val =
      target.val := by
  dsimp only
  let world : AcornVerif.PolyKernel.PolyWorld binaryProbeWireInterface.iface :=
    permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
  have hActLift :=
    v2WireFactory_actionAt_eq_cslu_lt16 binaryProbeWireInterface world seed (0, false) 2 (by decide)
  refine (congrArg (fun a => (π.invFun a).val) hActLift).trans ?_
  let ag := wireFactoryPolyAgent Acorn.Cslu.csluWireFactory binaryProbeWireInterface seed
  have hActEq : ∀ m p, ag.act m p = Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface m p :=
    wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory binaryProbeWireInterface seed
      (Acorn.Cslu.csluWireFactory_legal binaryProbeWireInterface)
  have hPerPerm : ∀ r,
      permutePolyPercept π (relabelPolyPercept σ (binaryProbePercept r)) =
        binaryProbePercept r := fun r => by
    rw [relabelPolyPercept_binaryProbe]
    unfold permutePolyPercept binaryProbePercept; dsimp only; rw [permuteActionMask_all]
  obtain ⟨r0, hR0Def⟩ :
      ∃ x : ag.Memory, Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed = x := ⟨_, rfl⟩
  have hMem0 : AcornVerif.PolyKernel.memoryAt world ag (0, false) 0 = r0 := hR0Def
  let p0 : PolyPercept binaryProbeWireInterface.iface := binaryProbePercept Binary32.zero
  have hPer0 : AcornVerif.PolyKernel.perceptAt world ag (0, false) 0 = p0 := by
    unfold AcornVerif.PolyKernel.perceptAt; exact hPerPerm Binary32.zero
  obtain ⟨step0, hStep0Def⟩ :
      ∃ x, Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r0 p0 = x := ⟨_, rfl⟩
  have hAct0 : AcornVerif.PolyKernel.actionAt world ag (0, false) 0 = step0.1 := by
    unfold AcornVerif.PolyKernel.actionAt; rw [hMem0, hPer0]
    exact (congrArg Prod.fst (hActEq r0 p0)).trans (congrArg Prod.fst hStep0Def)
  have hMem1 : AcornVerif.PolyKernel.memoryAt world ag (0, false) 1 = step0.2 := by
    change (ag.act (AcornVerif.PolyKernel.memoryAt world ag (0, false) 0)
      (AcornVerif.PolyKernel.perceptAt world ag (0, false) 0)).2 = step0.2
    rw [hMem0, hPer0]
    exact (congrArg Prod.snd (hActEq r0 p0)).trans (congrArg Prod.snd hStep0Def)
  let hit : Bool := decide ((π.invFun step0.1).val = target.val)
  have hSt1 : AcornVerif.PolyKernel.stateAt world ag (0, false) 1 = (1, hit) := by
    change world.step (0, false) (AcornVerif.PolyKernel.actionAt world ag (0, false) 0) = (1, hit)
    rw [hAct0]; rfl
  let p1 : PolyPercept binaryProbeWireInterface.iface :=
    binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
  have hPer1 : AcornVerif.PolyKernel.perceptAt world ag (0, false) 1 = p1 := by
    unfold AcornVerif.PolyKernel.perceptAt; rw [hSt1]; exact hPerPerm _
  obtain ⟨step1, hStep1Def⟩ :
      ∃ x, Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface step0.2 p1 = x := ⟨_, rfl⟩
  have hMem2 : AcornVerif.PolyKernel.memoryAt world ag (0, false) 2 = step1.2 := by
    change (ag.act (AcornVerif.PolyKernel.memoryAt world ag (0, false) 1)
      (AcornVerif.PolyKernel.perceptAt world ag (0, false) 1)).2 = step1.2
    rw [hMem1, hPer1]
    exact (congrArg Prod.snd (hActEq step0.2 p1)).trans (congrArg Prod.snd hStep1Def)
  have hSt2 : AcornVerif.PolyKernel.stateAt world ag (0, false) 2 = (2, false) := by
    change world.step (AcornVerif.PolyKernel.stateAt world ag (0, false) 1)
      (AcornVerif.PolyKernel.actionAt world ag (0, false) 1) = (2, false)
    rw [hSt1]; rfl
  have hPer2 : AcornVerif.PolyKernel.perceptAt world ag (0, false) 2 = p0 := by
    unfold AcornVerif.PolyKernel.perceptAt; rw [hSt2]; exact hPerPerm Binary32.zero
  have hAct2 : AcornVerif.PolyKernel.actionAt world ag (0, false) 2 =
      (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface step1.2 p0).1 := by
    unfold AcornVerif.PolyKernel.actionAt; rw [hMem2, hPer2]
    exact congrArg Prod.fst (hActEq step1.2 p0)
  have hSep := cslu_probe2_sep binaryProbeWireInterface seed p0 p1 hit
    (binaryProbePercept_empty_obs p0).1 (binaryProbePercept_empty_obs p0).2
    (binaryProbePercept_empty_obs p1).1 (binaryProbePercept_empty_obs p1).2 rfl
  dsimp only at hSep
  rw [hR0Def, hStep0Def, hStep1Def] at hSep
  have hNoExp' : (Rng.advance 4 (Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15))).nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps
        (Config.forWire binaryProbeWireInterface).epsilon)) = false := by
    rw [cfgForWire_epsilon]
    have hAdEps : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
      unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
    rw [hAdEps]; exact hNoExp
  obtain ⟨obs2, hObs2Def⟩ : ∃ x,
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps step1.2.cfg)
        step1.2.cfg.baseCfg p0.obs).val = x := ⟨_, rfl⟩
  obtain ⟨fwdRec2, hFwdRec2Def⟩ : ∃ x,
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps step1.2.cfg
        step1.2.mem obs2).val = x := ⟨_, rfl⟩
  obtain ⟨fwdB2, hFwdB2Def⟩ : ∃ x,
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps step1.2 obs2
        fwdRec2.2.2).val = x := ⟨_, rfl⟩
  obtain ⟨qVals2, hQVals2Def⟩ : ∃ x,
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps step1.2 obs2
        fwdB2.1 fwdRec2.2.2).val = x := ⟨_, rfl⟩
  rw [hObs2Def, hFwdRec2Def, hFwdB2Def, hQVals2Def] at hSep
  have hOthQ := hSep.2.2.2.2.2.1 (otherFin2 step0.1)
  have hA0Q := hSep.2.2.2.2.2.1 step0.1
  rw [hSep.2.2.2.2.1 (otherFin2 step0.1) (otherFin2_ne step0.1),
    AcornVerif.Intent.CsluImplementation.Internal.zero32_val, sub_zero] at hOthQ
  rw [hSep.2.2.2.1] at hA0Q
  rw [hAct2]
  exact binaryProbe_pick_of_sep π target step0.1 qVals2 _ seed hNoExp' hOthQ hA0Q
    hSep.2.2.2.2.2.2

theorem csluSeed0_noExplore2 : seedExploresAt2 csluSeedToRng 0 = false := by
  unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_0]; decide

private theorem defaultProbeSeedDist_cslu_failProb2_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2 csluSeedToRng s = true) ≤ 1 / 4 := by
  have hAllFalse : ∀ s ∈ defaultProbeSeedDist.support,
      seedExploresAt2 csluSeedToRng s = false := by
    intro s hs
    have hMem : s ∈ defaultProbeSeedList := by
      have hSupp : defaultProbeSeedSupport = defaultProbeSeedList.toFinset := by decide
      exact List.mem_toFinset.mp (hSupp ▸ hs)
    simp only [defaultProbeSeedList, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact csluSeed0_noExplore2
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_1]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_2]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_3]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_4]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_5]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_6]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_7]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_8]; decide
    · unfold seedExploresAt2 seedExploresAt; rw [csluSeedToRng_9]; decide
  have hZero : defaultProbeSeedDist.failProb
      (fun s => seedExploresAt2 csluSeedToRng s = true) = 0 := by
    rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [hAllFalse s hs]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hZero]; norm_num

private theorem defaultProbeSeedDist_cslu_expect2_le :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 csluSeedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 := by
  have hEq : defaultProbeSeedDist.expect
        (fun s => if seedExploresAt2 csluSeedToRng s then (1 : ℚ) else 0) =
      defaultProbeSeedDist.failProb (fun s => seedExploresAt2 csluSeedToRng s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    by_cases h : seedExploresAt2 csluSeedToRng s = true
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hEq]; exact defaultProbeSeedDist_cslu_failProb2_le

def v2WireFactory_blendedSeam : BlendedMaskedControlSeam v2WireFactory where
  seedToRng := csluSeedToRng
  step_legal m p := v2WireFactory_legal binaryProbeWireInterface m p
  joint_solves_of_not_explores := v2WireFactory_binaryProbe_joint_solves

def v2ProbeStepCosted (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    AgentCosted (PolyAction binaryProbeInterface ×
      Acorn.V2.Agent.WireState binaryProbeWireInterface) := do
  let res ← stepCosted probeCfg m p.obs p.reward p.available p.signals
  CostedWith.pure (res.1, res.2.1)

theorem v2ProbeStepCosted_matches (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    (v2ProbeStepCosted m p).val = v2WireFactory.step binaryProbeWireInterface m p := by
  unfold v2ProbeStepCosted
  rw [CostedWith.bind_val, CostedWith.pure_val]
  have h1 : v2WireFactory.step binaryProbeWireInterface m p =
      v2WireStep binaryProbeWireInterface m p :=
    v2WireFactory_step_eq binaryProbeWireInterface m p
  have h2 := v2WireStep_eq_step binaryProbeWireInterface m p
  have h3 := step_eq_stepCosted_val (AgentConfig.forWire binaryProbeWireInterface) m
    p.obs p.reward p.available p.signals
  exact (congrArg (fun r => (r.1, r.2.1)) h3.symm).trans (h1.trans h2).symm

theorem v2ProbeStepCosted_within (κ : CostsOf AgentSite)
    (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    (v2ProbeStepCosted m p).Within κ (v2StepWork probeCfg κ) := by
  unfold v2ProbeStepCosted
  exact (CostedWith.bind_within_all
    (v2StepCosted_within probeCfg m p.obs p.reward p.available p.signals κ)
    fun _ => CostedWith.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _))

def v2WireProbeEnvelope : AcornVerif.Intent.Frame2.ResourceEnvelope where
  maxBytes := max xoshiroLocalBounds.maxBytes
    (stateFormat_boundedExact probeCfg).bounds.maxBytes
  maxEncodeWork := max xoshiroLocalBounds.maxEncodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxEncodeSteps
  maxDecodeWork := max xoshiroLocalBounds.maxDecodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxDecodeSteps
  maxMemoryBytes := max xoshiroLocalBounds.maxHeapBytes
    (stateFormat_boundedExact probeCfg).bounds.maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat

private theorem v2WireProbe_work_le_env :
    v2StepWork probeCfg (fun _ => 1) ≤
      (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear probeCfg

theorem v2WireFactory_meets_frame2_det :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryDetView Acorn.V2.Agent.WireState v2WireProbeEnvelope 0 v2WireFactory) :=
  wireFactoryDetView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope 0
    (by dsimp only [v2WireFactory_blendedSeam]; exact csluSeed0_noExplore2)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

theorem v2WireFactory_meets_frame2_highProb :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryHighProbView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) :=
  wireFactoryHighProbView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope
    defaultProbeIntentSeedDist q_quarter_pos q_quarter_lt_half
    (by
      dsimp only [v2WireFactory_blendedSeam]
      have hEq :
          defaultProbeIntentSeedDist.failProb (fun s => seedExploresAt2 csluSeedToRng s = true) =
            (toFrame2SeedDist defaultProbeIntentSeedDist).failProb
              (fun s => seedExploresAt2 csluSeedToRng s = true) :=
        (toFrame2SeedDist_failProb _ _).symm
      rw [hEq, toFrame2SeedDist_defaultProbeIntentSeedDist]
      exact defaultProbeSeedDist_cslu_failProb2_le)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

theorem v2WireFactory_meets_frame2_expectedRegret :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryExpectedRegretView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) :=
  wireFactoryExpectedRegretView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope
    defaultProbeIntentSeedDist q_quarter_lt_half
    (by
      dsimp only [v2WireFactory_blendedSeam]
      have hEq :
          defaultProbeIntentSeedDist.expect
              (fun s => if seedExploresAt2 csluSeedToRng s then 1 else 0) =
            (toFrame2SeedDist defaultProbeIntentSeedDist).expect
              (fun s => if seedExploresAt2 csluSeedToRng s then 1 else 0) :=
        (toFrame2SeedDist_expect _ _).symm
      change defaultProbeIntentSeedDist.expect
          (fun s => if seedExploresAt2 csluSeedToRng s then 1 else 0) ≤ 1 / 4
      rw [hEq, toFrame2SeedDist_defaultProbeIntentSeedDist]
      exact defaultProbeSeedDist_cslu_expect2_le)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

end AcornVerif.V2.AgentV2Frame2Bridge
