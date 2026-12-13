module

public import AcornPrimitives.R2A2Cap
public import AcornContracts.Wire.Session
public import AcornContractsVerif.Targets.TrackBRung
public import AcornVerif.R2A2CapWork
public import AcornContractsVerif.CurrentOrder
import AcornContractsVerif.CurrentRounding
import AcornVerif.PortableErrorBase

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung

def binaryProbeInterface : PolyInterface := ⟨⟨2, by decide⟩, 0, 0, 0⟩
def binaryProbeWireInterface : WireInterface :=
  ⟨binaryProbeInterface, by decide, by decide, by decide, by decide⟩
def binaryProbePercept (reward : Binary32) : PolyPercept binaryProbeInterface :=
  ⟨⟨[], by decide, #v[], #v[]⟩, ActionMask.all binaryProbeInterface.maxActions, reward, #v[]⟩
def otherFin2 (a : Fin 2) : Fin 2 := ⟨1 - a.val, by omega⟩
theorem otherFin2_ne (a : Fin 2) : otherFin2 a ≠ a :=
  match a with
  | ⟨0, _⟩ => fun h => Nat.one_ne_zero (congrArg Fin.val h)
  | ⟨1, _⟩ => fun h => Nat.zero_ne_one (congrArg Fin.val h)
theorem otherFin2_other (a : Fin 2) : otherFin2 (otherFin2 a) = a :=
  match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
theorem fin2_eq_or_eq_other (a b : Fin 2) : b = a ∨ b = otherFin2 a :=
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => Or.inl rfl | ⟨0, _⟩, ⟨1, _⟩ => Or.inr rfl
  | ⟨1, _⟩, ⟨0, _⟩ => Or.inr rfl | ⟨1, _⟩, ⟨1, _⟩ => Or.inl rfl
theorem fin2_eq_of_ne_both {a b c : Fin 2} (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) :
    a.val = c.val :=
  match a, b, c with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨0, _⟩, _ => (h1 rfl).elim | ⟨1, _⟩, ⟨1, _⟩, _ => (h1 rfl).elim
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (h2 rfl).elim | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (h2 rfl).elim

def singletonMask2 : Fin 2 → ActionMask binaryProbeInterface.maxActions
  | ⟨0, _⟩ => ⟨#v[true, false], ⟨⟨0, by decide⟩, rfl⟩⟩
  | ⟨1, _⟩ => ⟨#v[false, true], ⟨⟨1, by decide⟩, rfl⟩⟩

theorem singletonMask2_allowed (a x : Fin 2) :
    (singletonMask2 a).allowed[x] = decide (x = a) := by
  match a, x with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

theorem permuteActionMask_singletonMask2
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat) (a : Fin 2) :
    permuteActionMask π (singletonMask2 a) = singletonMask2 (π.toFun a) := by
  cases h : permuteActionMask π (singletonMask2 a) with
  | mk allowed _ =>
    have hEq : allowed = (singletonMask2 (π.toFun a)).allowed := by
      apply Vector.ext; intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      dsimp only [permuteActionMask] at hGet
      rw [← hGet, Vector.getElem_ofFn]
      let a' : Fin 2 := π.toFun a
      let x' : Fin 2 := π.invFun ⟨i, hi⟩
      let x : Fin 2 := ⟨i, hi⟩
      change (singletonMask2 a).allowed[x'] = (singletonMask2 a').allowed[x]
      rw [singletonMask2_allowed a x', singletonMask2_allowed a' x]
      by_cases hE : x = a'
      · have hX' : x' = a := by
          change π.invFun x = a
          rw [hE]
          exact π.left_inv a
        rw [decide_eq_true hX', decide_eq_true hE]
      · have hNe : x' ≠ a := fun hInv =>
          hE ((π.right_inv x).symm.trans (congrArg π.toFun hInv))
        rw [decide_eq_false hNe, decide_eq_false hE]
    subst hEq; rfl

theorem relabelPolyPercept_binaryProbe (σ : PolyObsRelabel binaryProbeInterface)
    (p : PolyPercept binaryProbeInterface) : relabelPolyPercept σ p = p := by
  rcases p with ⟨⟨toks, hToks, scals, mask⟩, avail, rew, sigs⟩
  have hNil : toks = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hToks)
  subst hNil
  simp only [relabelPolyPercept, relabelStructuredObs, relabelTokens, permuteList, List.map_nil]
  congr 1
  · congr 1 <;> exact Vector.ext fun _ hi => (Nat.not_lt_zero _ hi).elim
  · exact Vector.ext fun _ hi => (Nat.not_lt_zero _ hi).elim

def binaryProbeWorld (target : Fin 2) : PolyWorld binaryProbeInterface where
  State := ℕ × Bool
  step s a := if s.1 = 0 then (1, decide (a.val = target.val)) else (s.1 + 1, false)
  percept s :=
    if s.1 = 1 then binaryProbePercept (if s.2 then Binary32.one else Binary32.one.negate)
    else binaryProbePercept Binary32.zero

def binaryProbeClass : PolyWorldClass binaryProbeInterface :=
  ⟨Fin 2, binaryProbeWorld, fun _ => (0, false)⟩

theorem binaryProbeWorld_inj {i₁ i₂ : Fin 2}
    (hw : binaryProbeWorld i₁ = binaryProbeWorld i₂) : i₁ = i₂ := by
  have hEv : decide ((0 : Nat) = i₁.val) = decide ((0 : Nat) = i₂.val) :=
    congrArg Prod.snd (congrFun (congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.1) (0, false))
      ⟨0, Nat.zero_lt_two⟩)
  match i₁, i₂ with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact Bool.noConfusion hEv
  | ⟨1, _⟩, ⟨0, _⟩ => exact Bool.noConfusion hEv

theorem binaryProbeWorld_state_fst (target : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (agent : PolyAgent binaryProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target)))
        agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
    have ih := binaryProbeWorld_state_fst target π σ agent t
    change (if (PolyKernel.stateAt w agent (0, false) t).1 = 0
      then (1, decide ((π.invFun (PolyKernel.actionAt w agent (0, false) t)).val = target.val))
      else ((PolyKernel.stateAt w agent (0, false) t).1 + 1, false)).1 = t + 1
    rw [ih]; cases t <;> rfl

theorem binaryProbeWorld_raw_state_fst (target : Fin 2) (agent : PolyAgent binaryProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt (binaryProbeWorld target) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    let w := binaryProbeWorld target; have ih := binaryProbeWorld_raw_state_fst target agent t
    change (if (PolyKernel.stateAt w agent (0, false) t).1 = 0
      then (1, decide ((PolyKernel.actionAt w agent (0, false) t).val = target.val))
      else ((PolyKernel.stateAt w agent (0, false) t).1 + 1, false)).1 = t + 1
    rw [ih]; cases t <;> rfl

def wireFactoryPolyAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64) :
    PolyAgent w.iface where
  Memory := AgentState w
  initial := factory.init w seed
  act m p :=
    let out := factory.step w m p
    (if p.available.allowed[out.1]'out.1.isLt = true then out.1 else p.available.firstLegal, out.2)
  legal _ p := by dsimp only; split <;> [assumption; exact p.available.firstLegal_allowed]

theorem wireFactoryPolyAgent_act_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (m : AgentState w) (p : PolyPercept w.iface) :
    (wireFactoryPolyAgent factory w seed).act m p = factory.step w m p := by
  have hL : p.available.allowed[(factory.step w m p).1]'(factory.step w m p).1.isLt = true :=
    hLegal m p
  dsimp only [wireFactoryPolyAgent]; simp only [hL, ↓reduceIte]

def defaultInitialEpsilon32 : Binary32 := Acorn.R2A2Cap.defaultEpsilon

def seedExploresAt (step : Nat) (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  (Rng.advance (2 * step) (seedToRng seed)).nextF64.1.less
    (Conversion.widen defaultInitialEpsilon32)

def seedExploresAt2 (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  seedExploresAt 2 seedToRng seed

structure BlendedMaskedControlSeam {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) where
  seedToRng : UInt64 → Rng.Xoshiro256
  step_legal : ∀ m p, PolyAction.Legal p.available (factory.step binaryProbeWireInterface m p).1
  joint_solves_of_not_explores : ∀ (seed : UInt64),
    seedExploresAt2 seedToRng seed = false →
    ∀ (target : Fin 2)
      (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
      (σ : PolyObsRelabel binaryProbeInterface),
      let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
      (π.invFun (PolyKernel.actionAt w
        (wireFactoryPolyAgent factory binaryProbeWireInterface seed) (0, false) 2)).val =
        target.val

def r2a2BetaBiasInitConst : Binary32 := ⟨0xc0317218⟩
def r2a2BetaBiasMaxConst : Binary32 := ⟨0xc021a58a⟩
def r2a2BetaLinInitConst : Binary32 := ⟨0xc0c7a05b⟩
def r2a2BetaLinMaxConst : Binary32 := ⟨0xbff2d4d4⟩
def r2a2AlphaBiasInitConst : Binary32 := ⟨0x3d800000⟩
def r2a2AlphaLinInitConst : Binary32 := ⟨0x3b000000⟩
def r2a2BiasPos1Const : Binary32 := ⟨0x3d800000⟩
def r2a2BiasNeg1Const : Binary32 := ⟨0xbd800000⟩

set_option maxRecDepth 16384 in
theorem r2a2_ln_biasInit : Portable.ln defaultAlphaInitBias = r2a2BetaBiasInitConst := by decide
set_option maxRecDepth 16384 in
theorem r2a2_ln_biasMax : Portable.ln defaultEtaBias = r2a2BetaBiasMaxConst := by decide
set_option maxRecDepth 16384 in
theorem r2a2_ln_linInit : Portable.ln defaultAlphaInitLin = r2a2BetaLinInitConst := by decide
set_option maxRecDepth 16384 in
theorem r2a2_ln_linMax : Portable.ln defaultEtaLin = r2a2BetaLinMaxConst := by decide
set_option maxRecDepth 16384 in
theorem r2a2_stepSize_biasInit : stepSize32 r2a2BetaBiasInitConst = r2a2AlphaBiasInitConst := by
  decide
set_option maxRecDepth 16384 in
theorem r2a2_stepSize_linInit : stepSize32 r2a2BetaLinInitConst = r2a2AlphaLinInitConst := by
  decide

theorem cfgForWire_obsDim (w : WireInterface) : (Config.forWire w).obsDim = 64 := rfl
theorem cfgForWire_tokenBuckets (w : WireInterface) : (Config.forWire w).tokenBuckets = 32 := rfl
theorem cfgForWire_scalarBuckets (w : WireInterface) : (Config.forWire w).scalarBuckets = 16 := rfl
theorem cfgForWire_bankSize (w : WireInterface) : (Config.forWire w).bankSize = 64 := rfl
theorem cfgForWire_fanIn (w : WireInterface) : (Config.forWire w).fanIn = 16 := rfl
theorem cfgForWire_maturity (w : WireInterface) : (Config.forWire w).maturity = 400 := rfl
theorem cfgForWire_epsilon (w : WireInterface) :
    (Config.forWire w).epsilon = defaultEpsilon := rfl
theorem cfgForWire_gamma (w : WireInterface) :
    (Config.forWire w).gamma = defaultGamma := rfl
theorem cfgForWire_tieWindow (w : WireInterface) :
    (Config.forWire w).tieWindow = defaultTieWindow := rfl
theorem cfgForWire_weightBound (w : WireInterface) :
    (Config.forWire w).weightBound = defaultWeightBound := rfl
theorem cfgForWire_etaBias (w : WireInterface) :
    (Config.forWire w).etaBias = defaultEtaBias := rfl
theorem cfgForWire_etaLin (w : WireInterface) :
    (Config.forWire w).etaLin = defaultEtaLin := rfl
theorem cfgForWire_etaNl (w : WireInterface) :
    (Config.forWire w).etaNl = defaultEtaNl := rfl
theorem cfgForWire_etaSparse (w : WireInterface) :
    (Config.forWire w).etaSparse = defaultEtaSparse := rfl
theorem cfgForWire_betaMin (w : WireInterface) :
    (Config.forWire w).betaMin = defaultBetaMin := rfl
theorem cfgForWire_metaStep (w : WireInterface) :
    (Config.forWire w).metaStep = defaultMetaStep := rfl
theorem cfgForWire_lambdaV (w : WireInterface) :
    (Config.forWire w).lambdaV = defaultLambdaV := rfl
theorem cfgForWire_oneMinusLambdaV (w : WireInterface) :
    (Config.forWire w).oneMinusLambdaV = defaultOneMinusLambdaV := rfl
theorem cfgForWire_normMin (w : WireInterface) :
    (Config.forWire w).normMin = defaultNormMin := rfl
theorem cfgForWire_itoKappa (w : WireInterface) :
    (Config.forWire w).itoKappa = defaultItoKappa := rfl
theorem cfgForWire_alphaInitBias (w : WireInterface) :
    (Config.forWire w).alphaInitBias = defaultAlphaInitBias := rfl
theorem cfgForWire_alphaInitLin (w : WireInterface) :
    (Config.forWire w).alphaInitLin = defaultAlphaInitLin := rfl
theorem cfgForWire_alphaInitNl (w : WireInterface) :
    (Config.forWire w).alphaInitNl = defaultAlphaInitNl := rfl
theorem cfgForWire_betaMaxBias (w : WireInterface) :
    (Config.forWire w).betaMaxBias = r2a2BetaBiasMaxConst := by
  unfold Config.forWire; dsimp only; exact r2a2_ln_biasMax
theorem cfgForWire_betaMaxLin (w : WireInterface) :
    (Config.forWire w).betaMaxLin = r2a2BetaLinMaxConst := by
  unfold Config.forWire; dsimp only; exact r2a2_ln_linMax
theorem cfgForWire_betaMaxNl (w : WireInterface) :
    (Config.forWire w).betaMaxNl = r2a2BetaLinMaxConst := by
  unfold Config.forWire; dsimp only; exact r2a2_ln_linMax

theorem r2a2_updateBeta_biasInit_zero (w : WireInterface) :
    updateBetaOp defaultR2A2CapOps (Config.forWire w) .bias
      (Portable.ln (Config.forWire w).alphaInitBias) .zero = r2a2BetaBiasInitConst := by
  unfold updateBetaOp defaultR2A2CapOps updateBeta32 Config.betaMaxOf
  dsimp only
  rw [cfgForWire_alphaInitBias, cfgForWire_betaMin, cfgForWire_betaMaxBias, r2a2_ln_biasInit]
  decide

theorem r2a2_updateBeta_linInit_zero (w : WireInterface) :
    updateBetaOp defaultR2A2CapOps (Config.forWire w) .linear
      (Portable.ln (Config.forWire w).alphaInitLin) .zero = r2a2BetaLinInitConst := by
  unfold updateBetaOp defaultR2A2CapOps updateBeta32 Config.betaMaxOf
  dsimp only
  rw [cfgForWire_alphaInitLin, cfgForWire_betaMin, cfgForWire_betaMaxLin, r2a2_ln_linInit]
  decide

theorem r2a2_updateBeta_nlInit_zero (w : WireInterface) :
    updateBetaOp defaultR2A2CapOps (Config.forWire w) .nonlinear
      (Portable.ln (Config.forWire w).alphaInitNl) .zero = r2a2BetaLinInitConst := by
  unfold updateBetaOp defaultR2A2CapOps updateBeta32 Config.betaMaxOf
  dsimp only
  rw [cfgForWire_alphaInitNl, cfgForWire_betaMin, cfgForWire_betaMaxNl,
    show defaultAlphaInitNl = defaultAlphaInitLin from rfl, r2a2_ln_linInit]
  decide

theorem getB32_replicate_zero (n i : Nat) : getB32 (Array.replicate n Binary32.zero) i = .zero :=
  Acorn.R2A2Cap.getB32_replicate_zero n i

theorem getB32_replicate_lt (n i : Nat) (v : Binary32) (h : i < n) :
    getB32 (Array.replicate n v) i = v :=
  Acorn.R2A2Cap.getB32_replicate_val n i v h

theorem getB32_setB32_eq (arr : Array Binary32) (i : Nat) (v : Binary32) (h : i < arr.size) :
    getB32 (setB32 arr i v) i = v := by
  unfold setB32 getB32
  rw [dite_eq_left h]
  have hSz : i < (arr.set i v h).size := by rw [Array.size_set]; exact h
  rw [dite_eq_left hSz, Array.getElem_set_self]

theorem getB32_setB32_ne (arr : Array Binary32) (i j : Nat) (v : Binary32) (hNe : j ≠ i) :
    getB32 (setB32 arr i v) j = getB32 arr j := by
  unfold setB32 getB32
  by_cases hi : i < arr.size
  · rw [dite_eq_left hi]
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set i v hi).size := by rw [Array.size_set]; exact hj
      rw [dite_eq_left hj', dite_eq_left hj, Array.getElem_set_ne hi hj (Ne.symm hNe)]
    · have hj' : ¬ j < (arr.set i v hi).size := by rw [Array.size_set]; exact hj
      rw [dite_eq_right hj', dite_eq_right hj]
  · rw [dite_eq_right hi]

theorem setB32_size_eq (arr : Array Binary32) (i : Nat) (v : Binary32) :
    (setB32 arr i v).size = arr.size :=
  Acorn.R2A2Cap.setB32_size arr i v

private theorem initRandomWeights_rng (ops : R2A2CapOps) (count : Nat) (rng : Rng.Xoshiro256) :
    (initRandomWeights ops count rng).2 = Rng.advance count rng := by
  have hRec : ∀ rem i (acc : Array Binary32) (r : Rng.Xoshiro256),
      (foldNatRec rem i (acc, r) (fun a _ =>
        let (w, nr) := smallInitWeight ops a.2; (a.1.push w, nr))).2 = Rng.advance rem r := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro i acc r
      unfold foldNatRec smallInitWeight
      dsimp only
      rw [Rng.nextF64_transition]
      exact ih (i + 1) _ r.next.2
  unfold initRandomWeights foldNat
  exact hRec count 0 (Array.mkEmpty count) rng

theorem r2a2CapInit_rng (w : WireInterface) (seed : UInt64) :
    (r2a2CapWireFactory.init w seed).rng = Rng.advance 1024 (Rng.Xoshiro256.seed seed) := by
  rw [r2a2CapWireFactory_init_eq]
  unfold AgentState.initial AgentState.initialWith
  dsimp only
  rw [initRandomWeights_rng, initRandomWeights_rng, ← Rng.advance_add,
    cfgForWire_bankSize, cfgForWire_fanIn]

private theorem smallInitWeight_bounds (rng : Rng.Xoshiro256) :
    let w := (smallInitWeight defaultR2A2CapOps rng).1
    w.Finite ∧ |numerical32 w| ≤ 1 / 4 := by
  unfold smallInitWeight admitOp defaultR2A2CapOps
  dsimp only
  let u := rng.nextF64.1
  have huF : u.Finite := fraction_finite (Rng.Fraction53.ofWord rng.next.1)
  have huB : 0 ≤ numerical64 u ∧ numerical64 u < 1 := by
    have hLt := fraction_word_lt_one (Rng.Fraction53.ofWord rng.next.1)
    change u.bits.toNat < 0x3ff0000000000000 at hLt
    have hSign0 : u.bits &&& 0x8000000000000000 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [word64_sign_exact]
      have hDiv : u.bits.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hDiv, Nat.zero_mul]; rfl
    have huMag : u.magnitude = u.bits.toNat := by
      unfold Binary64.magnitude
      rw [UInt64.toNat_and, show (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have huKey : u.key = (u.bits.toNat : Int) := by
      unfold Binary64.key
      rw [hSign0, huMag]; rfl
    have hZ64F : (⟨0⟩ : Binary64).Finite := by decide
    have hZ64N : numerical64 ⟨0⟩ = 0 := by decide
    have hZ64K : (⟨0⟩ : Binary64).key = 0 := by decide
    have hO64F : (⟨0x3ff0000000000000⟩ : Binary64).Finite := by decide
    have hO64N : numerical64 ⟨0x3ff0000000000000⟩ = 1 := by
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
    have hO64K : (⟨0x3ff0000000000000⟩ : Binary64).key = 0x3ff0000000000000 := by decide
    refine ⟨?_, ?_⟩
    · rw [← hZ64N]
      exact (numerical64_order ⟨0⟩ u hZ64F huF).mpr (by rw [hZ64K, huKey]; omega)
    · rw [← hO64N]
      have hLe : numerical64 u ≤ numerical64 ⟨0x3ff0000000000000⟩ :=
        (numerical64_order u ⟨0x3ff0000000000000⟩ huF hO64F).mpr (by rw [huKey, hO64K]; omega)
      have hNe : numerical64 u ≠ numerical64 ⟨0x3ff0000000000000⟩ := fun hEq => by
        have hGe := (numerical64_order ⟨0x3ff0000000000000⟩ u hO64F huF).mp (le_of_eq hEq.symm)
        rw [huKey, hO64K] at hGe; omega
      exact lt_of_le_of_ne hLe hNe
  have hHalfF : (⟨0x3fe0000000000000⟩ : Binary64).Finite := by decide
  have hHalfN : numerical64 (⟨0x3fe0000000000000⟩ : Binary64) = 1 / 2 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2; norm_num
  have hSubAbs : |numerical64 u - numerical64 (⟨0x3fe0000000000000⟩ : Binary64)| ≤ 1 / 2 := by
    rw [hHalfN, abs_le]; constructor <;> linarith [huB.1, huB.2]
  have hCent := binary64_sub_finite_error u ⟨0x3fe0000000000000⟩ huF hHalfF
    (hSubAbs.trans (by norm_num))
  have hCentB : |numerical64 (u.sub ⟨0x3fe0000000000000⟩)| ≤ 1 / 2 + 1 / 137438953472 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 (u.sub ⟨0x3fe0000000000000⟩))
      (numerical64 u - numerical64 ⟨0x3fe0000000000000⟩)
    linarith [hCent.2, hSubAbs]
  have hCentR := binary64_sub_roundNearestEven u ⟨0x3fe0000000000000⟩ huF hHalfF hCent.1
  have hHalfR : (numerical64 (⟨0x3fe0000000000000⟩ : Binary64) : ℝ) = 1 / 2 := by
    rw [hHalfN]; norm_num
  have hNegHalf32 : (⟨0xbfe0000000000000⟩ : Binary64).Finite := by decide
  have hNegHalfN : numerical64 (⟨0xbfe0000000000000⟩ : Binary64) = -(1 / 2) := by
    change (-1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = -(1 / 2); norm_num
  have hCentLo : (-(1 / 2) : ℝ) ≤ numerical64 (u.sub ⟨0x3fe0000000000000⟩) := by
    rw [hCentR]
    have hEx := roundNearestEven_exact64 ⟨0xbfe0000000000000⟩ hNegHalf32
    rw [hNegHalfN] at hEx
    have hEx' : (-(1 / 2) : ℝ) = roundNearestEven Format.binary64 (-(1 / 2)) := by
      simpa using hEx.symm
    rw [hEx']
    exact roundNearestEven_mono Format.binary64 (by
      have h0 : (0 : ℝ) ≤ numerical64 u := Rat.cast_nonneg.mpr huB.1
      rw [hHalfR]; linarith)
  have hCentHi : (numerical64 (u.sub ⟨0x3fe0000000000000⟩) : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [hCentR]
    have hEx := roundNearestEven_exact64 ⟨0x3fe0000000000000⟩ hHalfF
    rw [hHalfN] at hEx
    have hEx' : (1 / 2 : ℝ) = roundNearestEven Format.binary64 (1 / 2) := by simpa using hEx.symm
    rw [hEx']
    exact roundNearestEven_mono Format.binary64 (by
      have h1 : (numerical64 u : ℝ) ≤ 1 := by
        have := Rat.cast_le (K := ℝ).mpr (le_of_lt huB.2); simpa using this
      rw [hHalfR]; linarith)
  have hCentExact : |numerical64 (u.sub ⟨0x3fe0000000000000⟩)| ≤ 1 / 2 := by
    rw [abs_le]
    exact ⟨Rat.cast_le (K := ℝ).mp (by simpa using hCentLo),
      Rat.cast_le (K := ℝ).mp (by simpa using hCentHi)⟩
  have hMulAbs : |numerical64 (u.sub ⟨0x3fe0000000000000⟩) *
      numerical64 (⟨0x3fe0000000000000⟩ : Binary64)| ≤ 1 / 4 := by
    rw [hHalfN, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
    linarith [hCentExact]
  have hSc := binary64_mul_finite_error _ _ hCent.1 hHalfF (hMulAbs.trans (by norm_num))
  have hScR := binary64_mul_roundNearestEven _ _ hCent.1 hHalfF hSc.1
  have hQtrF : (⟨0x3fd0000000000000⟩ : Binary64).Finite := by decide
  have hQtrN : numerical64 (⟨0x3fd0000000000000⟩ : Binary64) = 1 / 4 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-54 : Int) = 1 / 4; norm_num
  have hNegQtrF : (⟨0xbfd0000000000000⟩ : Binary64).Finite := by decide
  have hNegQtrN : numerical64 (⟨0xbfd0000000000000⟩ : Binary64) = -(1 / 4) := by
    change (-1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-54 : Int) = -(1 / 4); norm_num
  have hScLo : (-(1 / 4) : ℝ) ≤
      numerical64 ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩) := by
    rw [hScR]
    have hEx := roundNearestEven_exact64 ⟨0xbfd0000000000000⟩ hNegQtrF
    rw [hNegQtrN] at hEx
    have hEx' : (-(1 / 4) : ℝ) = roundNearestEven Format.binary64 (-(1 / 4)) := by
      simpa using hEx.symm
    rw [hEx']
    exact roundNearestEven_mono Format.binary64 (by rw [hHalfR]; linarith)
  have hScHi : (numerical64 ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩) : ℝ) ≤
      (1 / 4 : ℝ) := by
    rw [hScR]
    have hEx := roundNearestEven_exact64 ⟨0x3fd0000000000000⟩ hQtrF
    rw [hQtrN] at hEx
    have hEx' : (1 / 4 : ℝ) = roundNearestEven Format.binary64 (1 / 4) := by simpa using hEx.symm
    rw [hEx']
    exact roundNearestEven_mono Format.binary64 (by rw [hHalfR]; linarith)
  have hScExact :
      |numerical64 ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)| ≤ 1 / 4 := by
    rw [abs_le]
    exact ⟨Rat.cast_le (K := ℝ).mp (by simpa using hScLo),
      Rat.cast_le (K := ℝ).mp (by simpa using hScHi)⟩
  have hNF : (Conversion.narrow
      ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).Finite :=
    narrow_finite_of_abs_lt _ hSc.1 (by
      rw [← Rat.cast_abs]
      have hC := Rat.cast_le (K := ℝ).mpr hScExact
      have hLim : ((1 / 4 : ℚ) : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
        norm_num
      exact lt_of_le_of_lt hC hLim)
  have hNR := narrow_roundNearestEven _ hSc.1 hNF
  have hQtr32F : (⟨0x3e800000⟩ : Binary32).Finite := by decide
  have hQtr32N : numerical32 (⟨0x3e800000⟩ : Binary32) = 1 / 4 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = 1 / 4; norm_num
  have hNegQtr32F : (⟨0xbe800000⟩ : Binary32).Finite := by decide
  have hNegQtr32N : numerical32 (⟨0xbe800000⟩ : Binary32) = -(1 / 4) := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = -(1 / 4); norm_num
  have hNLo : (-(1 / 4) : ℝ) ≤ numerical32 (Conversion.narrow
      ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)) := by
    rw [hNR]
    have hEx := roundNearestEven_exact32 ⟨0xbe800000⟩ hNegQtr32F
    rw [hNegQtr32N] at hEx
    have hEx' : (-(1 / 4) : ℝ) = roundNearestEven Format.binary32 (-(1 / 4)) := by
      simpa using hEx.symm
    rw [hEx']
    exact roundNearestEven_mono Format.binary32 hScLo
  have hNHi : (numerical32 (Conversion.narrow
      ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)) : ℝ) ≤ (1 / 4 : ℝ) := by
    rw [hNR]
    have hEx := roundNearestEven_exact32 ⟨0x3e800000⟩ hQtr32F
    rw [hQtr32N] at hEx
    have hEx' : (1 / 4 : ℝ) = roundNearestEven Format.binary32 (1 / 4) := by simpa using hEx.symm
    rw [hEx']
    exact roundNearestEven_mono Format.binary32 hScHi
  have hAdmitEq : (⟨admitWord32 (Conversion.narrow
      ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).bits⟩ : Binary32) =
      Conversion.narrow ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩) := by
    have hIsFin : isFiniteBits32 (Conversion.narrow
        ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).bits = true := by
      have hlt := (Conversion.narrow
        ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).bits.toNat_lt
      have hmag : (Conversion.narrow
          ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).magnitude =
          (Conversion.narrow
            ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).bits.toNat % 2 ^ 31 := by
        unfold Binary32.magnitude
        rw [UInt32.toNat_and]
        exact Nat.and_two_pow_sub_one_eq_mod _ 31
      have hexp : (((Conversion.narrow
          ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).bits >>> 23) &&& 0xff).toNat =
          ((Conversion.narrow
            ((u.sub ⟨0x3fe0000000000000⟩).mul ⟨0x3fe0000000000000⟩)).bits.toNat / 2 ^ 23) %
            256 := by
        rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
        change (_ >>> 23) &&& 255 = _
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.and_two_pow_sub_one_eq_mod _ 8
      have h255 : (0xff : UInt32).toNat = 255 := rfl
      unfold Binary32.Finite at hNF
      unfold isFiniteBits32
      rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp, h255]
      omega
    unfold admitWord32
    rw [ite_eq_left hIsFin]
  rw [hAdmitEq]
  exact ⟨hNF, abs_le.mpr ⟨Rat.cast_le (K := ℝ).mp (by simpa using hNLo),
    Rat.cast_le (K := ℝ).mp (by simpa using hNHi)⟩⟩

private theorem initRandomWeights_bounds (count : Nat) (rng : Rng.Xoshiro256) :
    ∀ i, (getB32 (initRandomWeights defaultR2A2CapOps count rng).1 i).Finite ∧
      |numerical32 (getB32 (initRandomWeights defaultR2A2CapOps count rng).1 i)| ≤ 1 / 4 := by
  have hRec : ∀ rem idx (acc : Array Binary32) (r : Rng.Xoshiro256),
      (∀ k, (getB32 acc k).Finite ∧ |numerical32 (getB32 acc k)| ≤ 1 / 4) →
      ∀ k, (getB32 (foldNatRec rem idx (acc, r) (fun a _ =>
        let (w, nr) := smallInitWeight defaultR2A2CapOps a.2; (a.1.push w, nr))).1 k).Finite ∧
        |numerical32 (getB32 (foldNatRec rem idx (acc, r) (fun a _ =>
          let (w, nr) := smallInitWeight defaultR2A2CapOps a.2
          (a.1.push w, nr))).1 k)| ≤ 1 / 4 := by
    intro rem
    induction rem with
    | zero => intro _ acc _ h k; exact h k
    | succ rem ih =>
      intro idx acc r h k
      unfold foldNatRec
      dsimp only
      refine ih (idx + 1) (acc.push (smallInitWeight defaultR2A2CapOps r).1)
        (smallInitWeight defaultR2A2CapOps r).2 (fun j => ?_) k
      unfold getB32
      by_cases hLt : j < acc.size
      · have hP : j < (acc.push (smallInitWeight defaultR2A2CapOps r).1).size := by
          rw [Array.size_push]; omega
        rw [dite_eq_left hP, Array.getElem_push_lt hLt]
        have hj := h j
        unfold getB32 at hj
        rwa [dite_eq_left hLt] at hj
      · by_cases hEq : j = acc.size
        · subst hEq
          have hP : acc.size < (acc.push (smallInitWeight defaultR2A2CapOps r).1).size := by
            rw [Array.size_push]; omega
          rw [dite_eq_left hP, Array.getElem_push_eq]
          exact smallInitWeight_bounds r
        · have hP : ¬ j < (acc.push (smallInitWeight defaultR2A2CapOps r).1).size := by
            rw [Array.size_push]; omega
          rw [dite_eq_right hP]
          exact ⟨by decide,
            by rw [show numerical32 Binary32.zero = 0 by decide, abs_zero]; norm_num⟩
  unfold initRandomWeights foldNat
  refine hRec count 0 (Array.mkEmpty count) rng (fun k => ?_)
  unfold getB32
  have hSz : ¬ k < (Array.mkEmpty (α := Binary32) count).size := Nat.not_lt_zero k
  rw [dite_eq_right hSz]
  exact ⟨by decide, by rw [show numerical32 Binary32.zero = 0 by decide, abs_zero]; norm_num⟩

theorem r2a2CapInit_sparseWeights_bounds (w : WireInterface) (seed : UInt64) (i : Nat) :
    let s0 := r2a2CapWireFactory.init w seed
    (getB32 s0.sparse.valW i).Finite ∧ |numerical32 (getB32 s0.sparse.valW i)| ≤ 1 / 4 ∧
    (getB32 s0.sparse.gateW i).Finite ∧ |numerical32 (getB32 s0.sparse.gateW i)| ≤ 1 / 4 := by
  dsimp only
  rw [r2a2CapWireFactory_init_eq]
  unfold AgentState.initial AgentState.initialWith
  dsimp only
  have h1 := initRandomWeights_bounds ((Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2))
    (Rng.Xoshiro256.seed seed) i
  have h2 := initRandomWeights_bounds ((Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2))
    (initRandomWeights defaultR2A2CapOps
      ((Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2))
      (Rng.Xoshiro256.seed seed)).2 i
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem r2a2CapInit_fields (w : WireInterface) (seed : UInt64) :
    let s0 := r2a2CapWireFactory.init w seed
    let n := w.iface.maxActions.word.toNat
    s0.cfg = Config.forWire w ∧
    s0.stepCount = 0 ∧
    s0.gtAccrual = .zero ∧
    s0.sigmaR = .zero ∧
    s0.prev = none ∧
    (∀ i, getB32 s0.sparse.valB i = .zero) ∧
    (∀ i, getB32 s0.sparse.gateB i = .zero) ∧
    (∀ i, getB32 s0.sparse.vSp i = .zero) ∧
    (∀ i, getB32 s0.head.wBias i = .zero) ∧
    (∀ i, getB32 s0.head.hBias i = .zero) ∧
    (∀ i, getB32 s0.head.vBias i = .zero) ∧
    (∀ i, i < n → getB32 s0.head.betaBias i = r2a2BetaBiasInitConst) ∧
    (∀ i, getB32 s0.head.wLin i = .zero) ∧
    (∀ i, getB32 s0.head.hLin i = .zero) ∧
    (∀ i, getB32 s0.head.vLin i = .zero) ∧
    (∀ i, i < n * 64 → getB32 s0.head.betaLin i = r2a2BetaLinInitConst) ∧
    (∀ i, getB32 s0.head.wNl i = .zero) ∧
    (∀ i, getB32 s0.head.hNl i = .zero) ∧
    (∀ i, getB32 s0.head.vNl i = .zero) ∧
    (∀ i, i < n * 64 → getB32 s0.head.betaNl i = r2a2BetaLinInitConst) := by
  dsimp only
  rw [r2a2CapWireFactory_init_eq]
  unfold AgentState.initial AgentState.initialWith
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i hi => by rw [r2a2_updateBeta_biasInit_zero w]; exact getB32_replicate_lt _ i _ hi,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i hi => by
      rw [r2a2_updateBeta_linInit_zero w, cfgForWire_obsDim]
      exact getB32_replicate_lt _ i _ hi,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i => getB32_replicate_zero _ i,
    fun i hi => by
      rw [r2a2_updateBeta_nlInit_zero w, cfgForWire_bankSize]
      exact getB32_replicate_lt _ i _ hi⟩

theorem selectActionRaw_rng (w : WireInterface) (cfg : Config) (qVals : Array Binary32)
    (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256) :
    (selectActionRawCosted defaultR2A2CapOps cfg qVals mask rng).val.2 = Rng.advance 2 rng := by
  unfold selectActionRawCosted pickFromArray
  simp only [costedBind_val, CostedWith.op_val]
  split <;> split <;> rw [Rng.nextF64_transition] <;> rfl

theorem selectActionRaw_singleton (w : WireInterface) (cfg : Config) (qVals : Array Binary32)
    (mask : ActionMask w.iface.maxActions) (a : Fin w.iface.maxActions.word.toNat)
    (hOnly : ∀ x : Fin w.iface.maxActions.word.toNat, mask.allowed[x] = true ↔ x = a)
    (rng : Rng.Xoshiro256) :
    (selectActionRawCosted defaultR2A2CapOps cfg qVals mask rng).val.1 = a := by
  have hPick : ∀ (items : Array (Fin w.iface.maxActions.word.toNat))
      (fb : Fin w.iface.maxActions.word.toNat) (r : Rng.Xoshiro256),
      (∀ k (hk : k < items.size), items[k]'hk = a) → fb = a →
      (pickFromArray items fb r).1 = a := by
    intro items fb r hAll hFb
    unfold pickFromArray; dsimp only
    split
    · exact hAll _ _
    · exact hFb
  have hFold : ∀ rem i (tAcc lAcc : Array (Fin w.iface.maxActions.word.toNat)),
      (∀ k (hk : k < tAcc.size), tAcc[k]'hk = a) →
      (∀ k (hk : k < lAcc.size), lAcc[k]'hk = a) →
      let res := foldNatRec rem i (tAcc, lAcc) (fun p j =>
        if h : j < w.iface.maxActions.word.toNat then
          let x : Fin w.iface.maxActions.word.toNat := ⟨j, h⟩
          if mask.allowed[x] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals j)
              (foldNatCosted w.iface.maxActions.word.toNat
                (getB32 qVals (firstLegalCosted mask).val.val)
                (fun best j' =>
                  CostedWith.op .actionSelect (if h' : j' < w.iface.maxActions.word.toNat then
                    if mask.allowed[(⟨j', h'⟩ : Fin w.iface.maxActions.word.toNat)] = true then
                      if best.less (getB32 qVals j') then getB32 qVals j' else best
                    else best
                  else best))).val
              then p.1.push x else p.1
            (t', p.2.push x)
          else p
        else p)
      (∀ k (hk : k < res.1.size), res.1[k]'hk = a) ∧
      (∀ k (hk : k < res.2.size), res.2[k]'hk = a) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ ht hl; exact ⟨ht, hl⟩
    | succ rem ih =>
      intro i tAcc lAcc ht hl
      unfold foldNatRec; dsimp only
      have hPushA : ∀ (arr : Array (Fin w.iface.maxActions.word.toNat))
          (x : Fin w.iface.maxActions.word.toNat),
          (∀ k (hk : k < arr.size), arr[k]'hk = a) → x = a →
          ∀ k (hk : k < (arr.push x).size), (arr.push x)[k]'hk = a := by
        intro arr x hA hx k hk
        by_cases hK : k < arr.size
        · rw [Array.getElem_push_lt hK]; exact hA k hK
        · have hKEq : k = arr.size := by rw [Array.size_push] at hk; omega
          subst hKEq; rw [Array.getElem_push_eq]; exact hx
      let qMax := (foldNatCosted w.iface.maxActions.word.toNat
        (getB32 qVals (firstLegalCosted mask).val.val)
        (fun best j' =>
          CostedWith.op .actionSelect (if h' : j' < w.iface.maxActions.word.toNat then
            if mask.allowed[(⟨j', h'⟩ : Fin w.iface.maxActions.word.toNat)] = true then
              if best.less (getB32 qVals j') then getB32 qVals j' else best
            else best
          else best))).val
      let stepPair : Array (Fin w.iface.maxActions.word.toNat) ×
          Array (Fin w.iface.maxActions.word.toNat) :=
        if h : i < w.iface.maxActions.word.toNat then
          let x : Fin w.iface.maxActions.word.toNat := ⟨i, h⟩
          if mask.allowed[x] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qMax
              then tAcc.push x else tAcc
            (t', lAcc.push x)
          else (tAcc, lAcc)
        else (tAcc, lAcc)
      have hStep1 : ∀ k (hk : k < stepPair.1.size), stepPair.1[k]'hk = a := by
        dsimp only [stepPair]
        by_cases hLt : i < w.iface.maxActions.word.toNat
        · rw [dite_eq_left hLt]
          by_cases hAll : mask.allowed[(⟨i, hLt⟩ : Fin w.iface.maxActions.word.toNat)] = true
          · rw [ite_eq_left hAll]
            have hEq : (⟨i, hLt⟩ : Fin w.iface.maxActions.word.toNat) = a := (hOnly _).mp hAll
            by_cases hTie : selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qMax = true
            · rw [ite_eq_left hTie]; exact hPushA tAcc _ ht hEq
            · rw [ite_eq_right hTie]; exact ht
          · rw [ite_eq_right hAll]; exact ht
        · rw [dite_eq_right hLt]; exact ht
      have hStep2 : ∀ k (hk : k < stepPair.2.size), stepPair.2[k]'hk = a := by
        dsimp only [stepPair]
        by_cases hLt : i < w.iface.maxActions.word.toNat
        · rw [dite_eq_left hLt]
          by_cases hAll : mask.allowed[(⟨i, hLt⟩ : Fin w.iface.maxActions.word.toNat)] = true
          · rw [ite_eq_left hAll]
            have hEq : (⟨i, hLt⟩ : Fin w.iface.maxActions.word.toNat) = a := (hOnly _).mp hAll
            exact hPushA lAcc _ hl hEq
          · rw [ite_eq_right hAll]; exact hl
        · rw [dite_eq_right hLt]; exact hl
      exact ih (i + 1) stepPair.1 stepPair.2 hStep1 hStep2
  have hFb : (firstLegalCosted mask).val = a := by
    rw [firstLegalCosted_val]
    exact (hOnly _).mp mask.firstLegal_allowed
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val]
  rw [foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  have hF := hFold w.iface.maxActions.word.toNat 0 #[] #[]
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ hk => absurd hk (Nat.not_lt_zero _))
  split
  · exact hPick _ _ _ hF.2 hFb
  · exact hPick _ _ _ hF.1 hFb

theorem selectActionRaw_picks_unique_argmax (w : WireInterface) (cfg : Config)
    (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions)
    (best : Fin w.iface.maxActions.word.toNat) (rng : Rng.Xoshiro256)
    (hNoExp : rng.nextF64.1.less (Conversion.widen (admitOp defaultR2A2CapOps cfg.epsilon)) = false)
    (hBestLeg : mask.allowed[best] = true)
    (hBestTie : selectTieOp defaultR2A2CapOps cfg (getB32 qVals best.val)
      (getB32 qVals best.val) = true)
    (hBestNotSelf : (getB32 qVals best.val).less (getB32 qVals best.val) = false)
    (hOther : ∀ a : Fin w.iface.maxActions.word.toNat, mask.allowed[a] = true → a ≠ best →
      (getB32 qVals a.val).less (getB32 qVals best.val) = true ∧
      (getB32 qVals best.val).less (getB32 qVals a.val) = false ∧
      selectTieOp defaultR2A2CapOps cfg (getB32 qVals a.val) (getB32 qVals best.val) = false) :
    (selectActionRawCosted defaultR2A2CapOps cfg qVals mask rng).val.1 = best := by
  let n := w.iface.maxActions.word.toNat
  let qBest := getB32 qVals best.val
  have hMaxFold : ∀ rem i (acc : Binary32), i + rem = n →
      (acc = qBest ∨ ∃ a : Fin n, mask.allowed[a] = true ∧ a ≠ best ∧ acc = getB32 qVals a.val) →
      ((acc = qBest → foldNatRec rem i acc (fun b j =>
        if h : j < n then
          if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
            if b.less (getB32 qVals j) then getB32 qVals j else b
          else b
        else b) = qBest) ∧
       (i ≤ best.val → foldNatRec rem i acc (fun b j =>
        if h : j < n then
          if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
            if b.less (getB32 qVals j) then getB32 qVals j else b
          else b
        else b) = qBest)) := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hSum _
      exact ⟨fun hEq => hEq, fun hLe => by exfalso; have := best.isLt; omega⟩
    | succ rem ih =>
      intro i acc hSum hAcc
      unfold foldNatRec; dsimp only
      have hiLt : i < n := by omega
      let x : Fin n := ⟨i, hiLt⟩
      let nextAcc : Binary32 :=
        if mask.allowed[x] = true then
          if acc.less (getB32 qVals i) then getB32 qVals i else acc
        else acc
      have hNextValid : nextAcc = qBest ∨
          ∃ a : Fin n, mask.allowed[a] = true ∧ a ≠ best ∧ nextAcc = getB32 qVals a.val := by
        dsimp only [nextAcc]
        by_cases hLeg : mask.allowed[x] = true
        · rw [ite_eq_left hLeg]
          by_cases hLt : acc.less (getB32 qVals i) = true
          · rw [ite_eq_left hLt]
            by_cases hXB : x = best
            · left; exact congrArg (getB32 qVals) (congrArg Fin.val hXB)
            · right; exact ⟨x, hLeg, hXB, rfl⟩
          · rw [ite_eq_right hLt]; exact hAcc
        · rw [ite_eq_right hLeg]; exact hAcc
      have hNextOfBest : acc = qBest → nextAcc = qBest := by
        intro hEq; subst hEq; dsimp only [nextAcc]
        by_cases hLeg : mask.allowed[x] = true
        · rw [ite_eq_left hLeg]
          by_cases hXB : x = best
          · have hI : i = best.val := congrArg Fin.val hXB
            rw [hI, hBestNotSelf]; rfl
          · rw [(hOther x hLeg hXB).2.1]; rfl
        · rw [ite_eq_right hLeg]
      have hStepEq : (if h : i < n then
          if mask.allowed[(⟨i, h⟩ : Fin n)] = true then
            if acc.less (getB32 qVals i) then getB32 qVals i else acc
          else acc
        else acc) = nextAcc := dite_eq_left hiLt
      rw [hStepEq]
      have hRec := ih (i + 1) nextAcc (by omega) hNextValid
      refine ⟨fun hEq => hRec.1 (hNextOfBest hEq), fun hLe => ?_⟩
      by_cases hIEq : i = best.val
      · have hXB : x = best := Fin.ext hIEq
        have hXLeg : mask.allowed[x] = true := by
          simpa only [← hXB] using hBestLeg
        have hNow : nextAcc = qBest := by
          dsimp only [nextAcc]; rw [ite_eq_left hXLeg]
          rcases hAcc with rfl | ⟨a, hALeg, hANe, rfl⟩
          · rw [hIEq, hBestNotSelf]; rfl
          · rw [hIEq, (hOther a hALeg hANe).1]; rfl
        exact hRec.1 hNow
      · exact hRec.2 (by omega)
  have hQMax :
      (foldNatCosted n (getB32 qVals (firstLegalCosted mask).val.val) (fun bestAcc i =>
        CostedWith.op .actionSelect (if h : i < n then
          if mask.allowed[(⟨i, h⟩ : Fin n)] = true then
            if bestAcc.less (getB32 qVals i) then getB32 qVals i else bestAcc
          else bestAcc
        else bestAcc))).val = qBest := by
    rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    have hFlLeg : mask.allowed[(firstLegalCosted mask).val] = true := by
      have hE := firstLegalCosted_val mask
      simpa only [← hE] using mask.firstLegal_allowed
    have hInitValid : getB32 qVals (firstLegalCosted mask).val.val = qBest ∨
        ∃ a : Fin n, mask.allowed[a] = true ∧ a ≠ best ∧
          getB32 qVals (firstLegalCosted mask).val.val = getB32 qVals a.val := by
      by_cases hEq : (firstLegalCosted mask).val = best
      · left; rw [hEq]
      · right; exact ⟨(firstLegalCosted mask).val, hFlLeg, hEq, rfl⟩
    exact (hMaxFold n 0 _ (Nat.zero_add n) hInitValid).2 (Nat.zero_le _)
  have hTied : ∀ rem i (tAcc lAcc : Array (Fin n)), i + rem = n →
      (tAcc = (if i ≤ best.val then #[] else #[best])) →
      (foldNatRec rem i (tAcc, lAcc) (fun p j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals j) qBest
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p)).1 = #[best] := by
    intro rem
    induction rem with
    | zero =>
      intro i tAcc lAcc hSum hT
      have hGt : ¬ i ≤ best.val := by have := best.isLt; omega
      rw [hT, ite_eq_right hGt]; rfl
    | succ rem ih =>
      intro i tAcc lAcc hSum hT
      unfold foldNatRec; dsimp only
      have hiLt : i < n := by omega
      rw [dite_eq_left hiLt]
      let a : Fin n := ⟨i, hiLt⟩
      by_cases hIEq : i = best.val
      · have hAB : a = best := Fin.ext hIEq
        have hALeg : mask.allowed[a] = true := by simpa only [← hAB] using hBestLeg
        have hTieI : selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qBest = true := by
          rw [hIEq]; exact hBestTie
        have hLe : i ≤ best.val := by omega
        have hGt : ¬ i + 1 ≤ best.val := by omega
        rw [ite_eq_left hALeg, ite_eq_left hTieI]
        have hPushEq : tAcc.push a = tAcc.push best := congrArg tAcc.push hAB
        rw [hPushEq]
        exact ih (i + 1) (tAcc.push best) (lAcc.push a) (by omega)
          (by rw [hT, ite_eq_left hLe, ite_eq_right hGt]; rfl)
      · have hANe : a ≠ best := fun h => hIEq (congrArg Fin.val h)
        have hEqT : (if i ≤ best.val then (#[] : Array (Fin n)) else #[best]) =
            if i + 1 ≤ best.val then #[] else #[best] := by
          by_cases hLe : i ≤ best.val
          · have hLe1 : i + 1 ≤ best.val := by omega
            rw [ite_eq_left hLe, ite_eq_left hLe1]
          · have hGt1 : ¬ i + 1 ≤ best.val := by omega
            rw [ite_eq_right hLe, ite_eq_right hGt1]
        by_cases hLeg : mask.allowed[a] = true
        · have hNTie : selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qBest = false :=
            (hOther a hLeg hANe).2.2
          rw [ite_eq_left hLeg, ite_eq_right (by rw [hNTie]; exact Bool.false_ne_true)]
          exact ih (i + 1) tAcc (lAcc.push a) (by omega) (hT.trans hEqT)
        · rw [ite_eq_right hLeg]
          exact ih (i + 1) tAcc lAcc (by omega) (hT.trans hEqT)
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hQMax' :
      (foldNatCosted n (getB32 qVals (firstLegalCosted mask).val.val) (fun bestAcc i =>
        CostedWith.op .actionSelect (if h : i < n then
          let a : Fin n := ⟨i, h⟩
          if mask.allowed[a] = true then
            let q := getB32 qVals i
            if bestAcc.less q then q else bestAcc
          else bestAcc
        else bestAcc))).val = qBest := hQMax
  rw [hQMax', foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  have hTiedEq := hTied n 0 #[] #[] (Nat.zero_add n) (by simp only [Nat.zero_le, ↓reduceIte])
  rw [ite_eq_right (by rw [hNoExp]; exact Bool.false_ne_true)]
  unfold pickFromArray; dsimp only
  rw [hTiedEq]
  have hSz : 0 < (#[best] : Array (Fin n)).size := by simp
  rw [dite_eq_left hSz]
  have hMod : rng.nextF64.2.next.1.toNat % 1 = 0 := Nat.mod_one _
  change (#[best] : Array (Fin n))[rng.nextF64.2.next.1.toNat % 1]'(by omega) = best
  simp only [hMod]; rfl

theorem selectActionRaw_picks_not_worst (w : WireInterface) (cfg : Config)
    (qVals : Array Binary32) (bad : Fin w.iface.maxActions.word.toNat) (rng : Rng.Xoshiro256)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    (hNoExp : rng.nextF64.1.less (Conversion.widen (admitOp defaultR2A2CapOps cfg.epsilon)) = false)
    (hBad : getB32 qVals bad.val = r2a2BiasNeg1Const)
    (hOther : ∀ a : Fin w.iface.maxActions.word.toNat, a ≠ bad → getB32 qVals a.val = .zero)
    (hCfgTie : cfg.tieWindow = defaultTieWindow) :
    (selectActionRawCosted defaultR2A2CapOps cfg qVals
      (ActionMask.all w.iface.maxActions) rng).val.1 ≠ bad := by
  let n := w.iface.maxActions.word.toNat
  have hNegLtZero : r2a2BiasNeg1Const.less Binary32.zero = true := by decide
  have hZeroNotLtZero : Binary32.zero.less Binary32.zero = false := by decide
  have hZeroNotLtNeg : Binary32.zero.less r2a2BiasNeg1Const = false := by decide
  have hTieZero : selectTieOp defaultR2A2CapOps cfg Binary32.zero Binary32.zero = true := by
    dsimp only [selectTieOp, defaultR2A2CapOps, selectTie32]; rw [hCfgTie]; decide
  have hTieNeg : selectTieOp defaultR2A2CapOps cfg r2a2BiasNeg1Const Binary32.zero = false := by
    dsimp only [selectTieOp, defaultR2A2CapOps, selectTie32]; rw [hCfgTie]; decide
  have hExOther : ∃ o : Fin n, o ≠ bad := by
    by_cases h0 : bad.val = 0
    · exact ⟨⟨1, by dsimp only [n]; omega⟩, fun h => by
        have h1 : (1 : Nat) = bad.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by dsimp only [n]; omega⟩, fun h => h0 (congrArg Fin.val h).symm⟩
  obtain ⟨other0, hOther0Ne⟩ := hExOther
  have hAllLeg : ∀ a : Fin n, (ActionMask.all w.iface.maxActions).allowed[a] = true :=
    fun a => ActionMask.all_legal a
  have hMaxFold : ∀ rem i (acc : Binary32), i + rem = n →
      (acc = .zero ∨ acc = r2a2BiasNeg1Const) →
      ((acc = .zero → foldNatRec rem i acc (fun b j =>
        if h : j < n then
          if (ActionMask.all w.iface.maxActions).allowed[(⟨j, h⟩ : Fin n)] = true then
            if b.less (getB32 qVals j) then getB32 qVals j else b
          else b
        else b) = .zero) ∧
       (i ≤ other0.val → foldNatRec rem i acc (fun b j =>
        if h : j < n then
          if (ActionMask.all w.iface.maxActions).allowed[(⟨j, h⟩ : Fin n)] = true then
            if b.less (getB32 qVals j) then getB32 qVals j else b
          else b
        else b) = .zero)) := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hSum _
      exact ⟨fun h => h, fun hLe => by exfalso; have := other0.isLt; omega⟩
    | succ rem ih =>
      intro i acc hSum hAcc
      unfold foldNatRec; dsimp only
      have hiLt : i < n := by omega
      rw [dite_eq_left hiLt, ite_eq_left (hAllLeg ⟨i, hiLt⟩)]
      have hNextValid : (if acc.less (getB32 qVals i) then getB32 qVals i else acc) = .zero ∨
          (if acc.less (getB32 qVals i) then getB32 qVals i else acc) = r2a2BiasNeg1Const := by
        by_cases hEqB : (⟨i, hiLt⟩ : Fin n) = bad
        · have hI : i = bad.val := congrArg Fin.val hEqB
          rw [hI, hBad]; split <;> [exact Or.inr rfl; exact hAcc]
        · rw [hOther ⟨i, hiLt⟩ hEqB]; split <;> [exact Or.inl rfl; exact hAcc]
      have hNextZero : acc = .zero →
          (if acc.less (getB32 qVals i) then getB32 qVals i else acc) = .zero := by
        intro hZ; subst hZ
        by_cases hEqB : (⟨i, hiLt⟩ : Fin n) = bad
        · have hI : i = bad.val := congrArg Fin.val hEqB
          rw [hI, hBad, hZeroNotLtNeg]; rfl
        · rw [hOther ⟨i, hiLt⟩ hEqB, hZeroNotLtZero]; rfl
      have hRec := ih (i + 1) _ (by omega) hNextValid
      refine ⟨fun hZ => hRec.1 (hNextZero hZ), fun hLe => ?_⟩
      by_cases hIO : i = other0.val
      · have hNow : (if acc.less (getB32 qVals i) then getB32 qVals i else acc) = .zero := by
          have hQ0 : getB32 qVals i = .zero := hIO ▸ hOther other0 hOther0Ne
          rw [hQ0]
          rcases hAcc with rfl | rfl
          · rw [hZeroNotLtZero]; rfl
          · rw [hNegLtZero]; rfl
        exact hRec.1 hNow
      · exact hRec.2 (by omega)
  have hQMax :
      (foldNatCosted n (getB32 qVals (firstLegalCosted (ActionMask.all w.iface.maxActions)).val.val)
        (fun bestAcc i =>
          CostedWith.op .actionSelect (if h : i < n then
            let a : Fin n := ⟨i, h⟩
            if (ActionMask.all w.iface.maxActions).allowed[a] = true then
              let q := getB32 qVals i
              if bestAcc.less q then q else bestAcc
            else bestAcc
          else bestAcc))).val = .zero := by
    rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    have hInit : getB32 qVals (firstLegalCosted (ActionMask.all w.iface.maxActions)).val.val =
        .zero ∨
        getB32 qVals (firstLegalCosted (ActionMask.all w.iface.maxActions)).val.val =
        r2a2BiasNeg1Const := by
      by_cases hEq : (firstLegalCosted (ActionMask.all w.iface.maxActions)).val = bad
      · right; rw [hEq, hBad]
      · left; exact hOther _ hEq
    exact (hMaxFold n 0 _ (Nat.zero_add n) hInit).2 (Nat.zero_le _)
  have hTiedProps : ∀ rem i (tAcc lAcc : Array (Fin n)), i + rem = n →
      (∀ k (hk : k < tAcc.size), tAcc[k]'hk ≠ bad) →
      (0 < tAcc.size ∨ i ≤ other0.val) →
      let res := (foldNatRec rem i (tAcc, lAcc) (fun p j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if (ActionMask.all w.iface.maxActions).allowed[a] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals j) .zero
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p)).1
      0 < res.size ∧ ∀ k (hk : k < res.size), res[k]'hk ≠ bad := by
    intro rem
    induction rem with
    | zero =>
      intro i tAcc lAcc hSum hAll hPos
      have hGt : ¬ i ≤ other0.val := by have := other0.isLt; omega
      exact ⟨hPos.resolve_right hGt, hAll⟩
    | succ rem ih =>
      intro i tAcc lAcc hSum hAll hPos
      unfold foldNatRec; dsimp only
      have hiLt : i < n := by omega
      rw [dite_eq_left hiLt, ite_eq_left (hAllLeg ⟨i, hiLt⟩)]
      let a : Fin n := ⟨i, hiLt⟩
      by_cases hEqB : a = bad
      · have hI : i = bad.val := congrArg Fin.val hEqB
        have hNTieI : selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) .zero = false := by
          rw [hI, hBad]; exact hTieNeg
        rw [ite_eq_right (by rw [hNTieI]; exact Bool.false_ne_true)]
        have hNotO : i ≠ other0.val := fun h => hOther0Ne (Fin.ext h.symm |>.trans hEqB)
        exact ih (i + 1) tAcc (lAcc.push a) (by omega) hAll
          (hPos.elim Or.inl (fun hLe => Or.inr (by omega)))
      · rw [hOther a hEqB, ite_eq_left hTieZero]
        refine ih (i + 1) (tAcc.push a) (lAcc.push a) (by omega) (fun k hk => ?_)
          (Or.inl (by rw [Array.size_push]; omega))
        by_cases hK : k < tAcc.size
        · rw [Array.getElem_push_lt hK]; exact hAll k hK
        · have hKEq : k = tAcc.size := by rw [Array.size_push] at hk; omega
          subst hKEq; rw [Array.getElem_push_eq]; exact hEqB
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val]
  rw [hQMax, foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  rw [ite_eq_right (by rw [hNoExp]; exact Bool.false_ne_true)]
  have hT := hTiedProps n 0 #[] #[] (Nat.zero_add n)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (Or.inr (Nat.zero_le _))
  unfold pickFromArray; dsimp only
  rw [dite_eq_left hT.1]
  exact hT.2 _ _

private theorem foldNatRec_push_zero (n : Nat) (f : Nat → Binary32)
    (hf : ∀ k, k < n → f k = .zero) :
    ∀ rem i (acc : Array Binary32), i + rem = n →
      (∀ k, getB32 acc k = .zero) →
      ∀ k, getB32 (foldNatRec rem i acc fun a j => a.push (f j)) k = .zero := by
  intro rem
  induction rem with
  | zero => intro _ acc _ h k; exact h k
  | succ rem ih =>
    intro i acc hSum h k
    unfold foldNatRec; dsimp only
    refine ih (i + 1) (acc.push (f i)) (by omega) (fun j => ?_) k
    unfold getB32
    by_cases hLt : j < acc.size
    · have hP : j < (acc.push (f i)).size := by rw [Array.size_push]; omega
      rw [dite_eq_left hP, Array.getElem_push_lt hLt]
      have hj := h j; unfold getB32 at hj; rwa [dite_eq_left hLt] at hj
    · by_cases hEq : j = acc.size
      · subst hEq
        have hP : acc.size < (acc.push (f i)).size := by rw [Array.size_push]; omega
        rw [dite_eq_left hP, Array.getElem_push_eq]
        exact hf i (by omega)
      · have hP : ¬ j < (acc.push (f i)).size := by rw [Array.size_push]; omega
        rw [dite_eq_right hP]

theorem encodeObs_allZero {maxTokens maxScalars : Nat} (cfg : Config)
    (obs : StructuredObs maxTokens maxScalars)
    (hTok : obs.tokens = []) (hMask : ∀ i : Fin maxScalars, obs.scalarMask.get i = false) :
    ∀ k, getB32 (encodeObsCosted defaultR2A2CapOps cfg obs).val k = .zero := by
  have hRep : ∀ m (v : Binary64), (replicateArrayCosted m v).val = Array.replicate m v := by
    intro m v
    unfold replicateArrayCosted
    simp only [costedBind_val, CostedWith.replicate_val, CostedWith.pure_val]
    rfl
  have hScal :
      (foldNatCosted maxScalars
        (Array.replicate (max 1 cfg.scalarBuckets) PortableTrig.zero64,
         Array.replicate (max 1 cfg.scalarBuckets) PortableTrig.zero64)
        (fun acc i =>
          CostedWith.op .encodeScalar
            (if hI : i < maxScalars then
              let idx : Fin maxScalars := ⟨i, hI⟩
              if obs.scalarMask.get idx = true then
                let b := i % max 1 cfg.scalarBuckets
                let vArr := if h : b < acc.1.size then
                  acc.1.set b ((acc.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
                else acc.1
                let mArr := if h : b < acc.2.size then
                  acc.2.set b ((acc.2[b]'h).add PortableTrig.one64) h
                else acc.2
                (vArr, mArr)
              else acc
            else acc))).val =
      (Array.replicate (max 1 cfg.scalarBuckets) PortableTrig.zero64,
       Array.replicate (max 1 cfg.scalarBuckets) PortableTrig.zero64) := by
    rw [foldNatCosted_val]; unfold foldNat
    have hRec : ∀ rem i (acc : Array Binary64 × Array Binary64),
        foldNatRec rem i acc (fun a j =>
          if hI : j < maxScalars then
            let idx : Fin maxScalars := ⟨j, hI⟩
            if obs.scalarMask.get idx = true then
              let b := j % max 1 cfg.scalarBuckets
              let vArr := if h : b < a.1.size then
                a.1.set b ((a.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
              else a.1
              let mArr := if h : b < a.2.size then
                a.2.set b ((a.2[b]'h).add PortableTrig.one64) h
              else a.2
              (vArr, mArr)
            else a
          else a) = acc := by
      intro rem
      induction rem with
      | zero => intro _ _; rfl
      | succ rem ih =>
        intro i acc
        unfold foldNatRec; dsimp only
        by_cases hI : i < maxScalars
        · rw [dite_eq_left hI, hMask ⟨i, hI⟩]; exact ih (i + 1) acc
        · rw [dite_eq_right hI]; exact ih (i + 1) acc
    simpa only [CostedWith.op_val] using hRec maxScalars 0 _
  have hNT0 : admitOp defaultR2A2CapOps (narrowTanh64 PortableTrig.zero64) = .zero := by
    unfold admitOp defaultR2A2CapOps narrowTanh64
    have hZ : PortableTrig.tanhWide64 PortableTrig.zero64 = PortableTrig.zero64 := by decide
    rw [hZ]; decide
  unfold encodeObsCosted
  simp only [costedBind_val, CostedWith.foldl_val, CostedWith.op_val, hRep, hTok, List.foldl_nil]
  rw [hScal, foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  refine foldNatRec_push_zero cfg.obsDim _ (fun j _ => ?_) cfg.obsDim 0 (Array.mkEmpty cfg.obsDim)
    (Nat.zero_add _) (fun k => by
      unfold getB32
      have hSz : ¬ k < (Array.mkEmpty (α := Binary32) cfg.obsDim).size := Nat.not_lt_zero k
      rw [dite_eq_right hSz])
  split
  · rw [Array.getElem_replicate]; exact hNT0
  · split
    · rw [Array.getElem_replicate]; exact hNT0
    · split
      · rw [Array.getElem_replicate]; exact hNT0
      · exact hNT0

theorem b32_mul_zero_isSignedZero (x : Binary32) :
    x.Finite → x.mul .zero = .zero ∨ x.mul .zero = ⟨0x80000000⟩ := by
  intro hx
  have hZ : Binary32.zero.Finite := by decide
  have hAbs : |numerical32 x * numerical32 Binary32.zero| ≤ 512 := by
    rw [show numerical32 Binary32.zero = 0 by decide, mul_zero, abs_zero]; norm_num
  have hF := (binary32_rounded_mul x .zero hx hZ hAbs).1
  have hR := binary32_mul_roundNearestEven x .zero hx hZ hF
  rw [show numerical32 Binary32.zero = 0 by decide, Rat.cast_zero, mul_zero,
    roundNearestEven_zero] at hR
  have hNum0 : numerical32 (x.mul .zero) = 0 := by simpa using hR
  have hMag0 : (x.mul .zero).magnitude = 0 := by
    by_contra hNe
    have hZKey : Binary32.zero.key = 0 := rfl
    have hK := le_antisymm
      ((numerical32_order (x.mul .zero) .zero hF hZ).mp (le_of_eq (hNum0.trans (by decide))))
      ((numerical32_order .zero (x.mul .zero) hZ hF).mp
        (le_of_eq ((by decide : numerical32 .zero = 0).trans hNum0.symm)))
    rw [Binary32.key_eq_negative, hZKey] at hK
    cases hN : (x.mul .zero).negative <;> rw [hN] at hK
    · rw [ite_eq_right Bool.false_ne_true] at hK; exact hNe (Int.ofNat.inj hK)
    · rw [ite_eq_left rfl] at hK; omega
  have hMod : (x.mul .zero).bits.toNat % 2 ^ 31 = 0 := by
    have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    have hA : ((x.mul .zero).bits &&& 0x7fffffff).toNat = 0 := hMag0
    rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hA
    exact hA
  have hLt := (x.mul .zero).bits.toNat_lt
  have hCases : (x.mul .zero).bits.toNat = 0 ∨ (x.mul .zero).bits.toNat = 2 ^ 31 := by omega
  rcases hCases with h0 | h1
  · left; cases hE : x.mul .zero with | mk b =>
      rw [hE] at h0; exact congrArg Binary32.mk (UInt32.toNat_inj.mp h0)
  · right; cases hE : x.mul .zero with | mk b =>
      rw [hE] at h1; exact congrArg Binary32.mk (UInt32.toNat_inj.mp (h1.trans (by decide)))

theorem b32_zero_add_signedZero (z : Binary32) (hz : z = .zero ∨ z = ⟨0x80000000⟩) :
    Binary32.zero.add z = .zero := by
  rcases hz with rfl | rfl <;> decide

set_option maxRecDepth 16384 in
private theorem portable_sigmoid_zero_eq :
    Portable.sigmoid (admit32 .zero) = ⟨0x3f000000⟩ := by decide

theorem forwardBank_allZero (w : WireInterface) (state : Acorn.R2A2Cap.AgentState w)
    (obs : Array Binary32)
    (hObs : ∀ i, getB32 obs i = .zero)
    (hValB : ∀ u, getB32 state.sparse.valB u = .zero)
    (hGateB : ∀ u, getB32 state.sparse.gateB u = .zero)
    (hValWFin : ∀ k, (getB32 state.sparse.valW k).Finite)
    (hGateWFin : ∀ k, (getB32 state.sparse.gateW k).Finite) :
    let fwd := (forwardBankCosted defaultR2A2CapOps state obs).val
    (∀ u, getB32 fwd.1 u = .zero) ∧
    (∀ u, getB32 fwd.2.1 u = .zero) ∧
    (∀ u, getB32 fwd.2.2 u = .zero) := by
  have hHalfZero : ∀ (ws : Array Binary32) (hFin : ∀ k, (getB32 ws k).Finite)
      (obsDim u kOff rem k : Nat) (row : List Nat),
      (foldFanInHalfRecCosted obsDim u kOff rem k row Binary32.zero
        (fun s j idx =>
          CostedWith.op .sparseForward
            (admitOp defaultR2A2CapOps
              (s.add ((getB32 ws (u * (state.cfg.fanIn / 2) + j)).mul (getB32 obs idx)))))).val.1 =
        .zero := by
    intro ws hFin obsDim u kOff rem
    induction rem with
    | zero => intro _ _ ; unfold foldFanInHalfRecCosted; simp only [CostedWith.op_val]
    | succ rem ih =>
      intro k row
      unfold foldFanInHalfRecCosted
      dsimp only
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStep : ∀ idx, admitOp defaultR2A2CapOps
          (Binary32.zero.add ((getB32 ws (u * (state.cfg.fanIn / 2) + k)).mul
            (getB32 obs idx))) = .zero := fun idx => by
        rw [hObs idx, b32_zero_add_signedZero _ (b32_mul_zero_isSignedZero _ (hFin _))]
        unfold admitOp defaultR2A2CapOps; decide
      rw [hStep]
      exact ih (k + 1) _
  have hSparseZero : ∀ u, sparseUnitOp defaultR2A2CapOps (unitKindOf u) .zero .zero = .zero := by
    intro u
    unfold sparseUnitOp defaultR2A2CapOps sparseUnit32 unitKindOf
    have hTanh0 : Portable.tanh (admit32 .zero) = .zero := by decide
    split <;> dsimp only <;> rw [hTanh0]
    · decide
    · rw [portable_sigmoid_zero_eq]; decide
  have hRows : ∀ rem u rows (acc : Array Binary32 × Array Binary32 × Array Binary32),
      (∀ j, getB32 acc.1 j = .zero) →
      (∀ j, getB32 acc.2.1 j = .zero) →
      (∀ j, getB32 acc.2.2 j = .zero) →
      let out := (foldRowsRecCosted rem u rows acc fun a k row =>
        let base := k * (state.cfg.fanIn / 2)
        let dotStep (ws : Array Binary32) := fun s j idx =>
          CostedWith.op .sparseForward
            (admitOp defaultR2A2CapOps (s.add ((getB32 ws (base + j)).mul (getB32 obs idx))))
        CostedWith.bind
          (foldFanInHalfRecCosted state.cfg.obsDim k 0 (state.cfg.fanIn / 2) 0 row
            (getB32 state.sparse.valB k) (dotStep state.sparse.valW))
          fun (pSum, qRow) =>
            CostedWith.bind
              (foldFanInHalfRecCosted state.cfg.obsDim k (state.cfg.fanIn / 2)
                (state.cfg.fanIn / 2) 0 qRow (getB32 state.sparse.gateB k)
                (dotStep state.sparse.gateW))
              fun (qSum, _) =>
                let act := sparseUnitOp defaultR2A2CapOps (unitKindOf k) pSum qSum
                CostedWith.op .sparseForward
                  (a.1.push act, a.2.1.push pSum, a.2.2.push qSum)).val
      (∀ j, getB32 out.1 j = .zero) ∧
      (∀ j, getB32 out.2.1 j = .zero) ∧
      (∀ j, getB32 out.2.2 j = .zero) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ acc h1 h2 h3
      unfold foldRowsRecCosted; simp only [CostedWith.op_val]
      exact ⟨h1, h2, h3⟩
    | succ rem ih =>
      intro u rows acc h1 h2 h3
      unfold foldRowsRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val]
      simp only [costedBind_val, CostedWith.op_val, hValB u, hGateB u]
      rw [hHalfZero state.sparse.valW hValWFin state.cfg.obsDim u 0 (state.cfg.fanIn / 2) 0,
        hHalfZero state.sparse.gateW hGateWFin state.cfg.obsDim u (state.cfg.fanIn / 2)
          (state.cfg.fanIn / 2) 0, hSparseZero u]
      have hPushZ : ∀ (arr : Array Binary32), (∀ j, getB32 arr j = .zero) →
          ∀ j, getB32 (arr.push .zero) j = .zero := by
        intro arr hA j
        unfold getB32
        by_cases hLt : j < arr.size
        · have hP : j < (arr.push .zero).size := by rw [Array.size_push]; omega
          rw [dite_eq_left hP, Array.getElem_push_lt hLt]
          have hj := hA j; unfold getB32 at hj; rwa [dite_eq_left hLt] at hj
        · by_cases hEq : j = arr.size
          · subst hEq
            have hP : arr.size < (arr.push .zero).size := by rw [Array.size_push]; omega
            rw [dite_eq_left hP, Array.getElem_push_eq]
          · have hP : ¬ j < (arr.push .zero).size := by rw [Array.size_push]; omega
            rw [dite_eq_right hP]
      exact ih (u + 1) _ _ (hPushZ _ h1) (hPushZ _ h2) (hPushZ _ h3)
  have hEmptyZ : ∀ j, getB32 (Array.mkEmpty (α := Binary32) state.cfg.bankSize) j = .zero := by
    intro j; unfold getB32
    have hSz : ¬ j < (Array.mkEmpty (α := Binary32) state.cfg.bankSize).size := Nat.not_lt_zero j
    rw [dite_eq_right hSz]
  unfold forwardBankCosted
  exact hRows state.cfg.bankSize 0 state.cfg.fanInIndices _ hEmptyZ hEmptyZ hEmptyZ

private theorem foldNatRec_dotZero (ws xs : Array Binary32) (base : Nat)
    (hZero : ∀ k, getB32 ws k = .zero) :
    ∀ rem i (s : Binary32),
      foldNatRec rem i s (fun acc j =>
        let wi := getB32 ws (base + j)
        if wi == .zero then acc else admitOp defaultR2A2CapOps (acc.add (wi.mul (getB32 xs j)))) =
        s := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro i s
    unfold foldNatRec; dsimp only
    rw [hZero]; simp only [beq_self_eq_true, ↓reduceIte]
    exact ih (i + 1) s

theorem evalQValues_eq_wBias_of_zero_lin_nl (w : WireInterface)
    (state : Acorn.R2A2Cap.AgentState w) (obs feats : Array Binary32)
    (hLin : ∀ i, getB32 state.head.wLin i = .zero)
    (hNl : ∀ i, getB32 state.head.wNl i = .zero)
    (a : Fin w.iface.maxActions.word.toNat) :
    getB32 (evalQValuesCosted defaultR2A2CapOps state obs feats).val a.val =
      getB32 state.head.wBias a.val := by
  unfold evalQValuesCosted
  rw [foldNatCosted_val]; unfold foldNat
  have hStep : ∀ (out : Array Binary32) (j : Nat),
      (CostedWith.bind
        (foldNatCosted state.cfg.obsDim (getB32 state.head.wBias j) fun s i =>
          let wi := getB32 state.head.wLin (j * state.cfg.obsDim + i)
          CostedWith.op .readoutDot
            (if wi == .zero then s else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 obs i)))))
        fun q1 =>
          CostedWith.bind
            (foldNatCosted state.cfg.bankSize q1 fun s i =>
              let wi := getB32 state.head.wNl (j * state.cfg.bankSize + i)
              CostedWith.op .readoutDot
                (if wi == .zero then s
                 else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 feats i)))))
            fun q2 => CostedWith.op .readoutDot (out.push q2)).val =
        out.push (getB32 state.head.wBias j) := by
    intro out j
    simp only [costedBind_val, CostedWith.op_val, foldNatCosted_val]
    unfold foldNat
    rw [foldNatRec_dotZero state.head.wLin obs (j * state.cfg.obsDim) hLin,
      foldNatRec_dotZero state.head.wNl feats (j * state.cfg.bankSize) hNl]
  have hPush : ∀ rem i (acc : Array Binary32) (hAccSz : acc.size = i),
      ∃ hSzRes : (foldNatRec rem i acc fun out j => out.push (getB32 state.head.wBias j)).size =
          i + rem,
        (∀ k (hk : k < i),
          (foldNatRec rem i acc fun out j => out.push (getB32 state.head.wBias j))[k]'(by omega) =
            acc[k]'(by rw [hAccSz]; exact hk)) ∧
        (∀ k (hk1 : i ≤ k) (hk2 : k < i + rem),
          (foldNatRec rem i acc fun out j => out.push (getB32 state.head.wBias j))[k]'(by omega) =
            getB32 state.head.wBias k) := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hSz
      exact ⟨by simpa only [foldNatRec, Nat.add_zero] using hSz,
        fun _ _ => rfl, fun _ _ _ => by omega⟩
    | succ rem ih =>
      intro i acc hSz
      have hPSz : (acc.push (getB32 state.head.wBias i)).size = i + 1 := by
        rw [Array.size_push, hSz]
      obtain ⟨hRSz, hPre, hPost⟩ := ih (i + 1) (acc.push (getB32 state.head.wBias i)) hPSz
      refine ⟨by unfold foldNatRec; dsimp only; rw [hRSz]; omega,
        fun k hk => ?_, fun k hk1 hk2 => ?_⟩
      · unfold foldNatRec; dsimp only
        exact (hPre k (by omega)).trans (Array.getElem_push_lt (by omega))
      · unfold foldNatRec; dsimp only
        by_cases hEq : k = i
        · subst hEq
          have h1 := hPre k (by omega)
          have h2 : (acc.push (getB32 state.head.wBias k))[k]'(by
              rw [Array.size_push, hSz]; omega) = getB32 state.head.wBias k := by
            simpa only [hSz] using
              Array.getElem_push_eq (xs := acc) (x := getB32 state.head.wBias k)
          exact h1.trans h2
        · exact hPost k (by omega) (by omega)
  have hCon : foldNatRec w.iface.maxActions.word.toNat 0
      (Array.mkEmpty w.iface.maxActions.word.toNat)
      (fun out j =>
        (CostedWith.bind
          (foldNatCosted state.cfg.obsDim (getB32 state.head.wBias j) fun s i =>
            let wi := getB32 state.head.wLin (j * state.cfg.obsDim + i)
            CostedWith.op .readoutDot
              (if wi == .zero then s
               else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 obs i)))))
          fun q1 =>
            CostedWith.bind
              (foldNatCosted state.cfg.bankSize q1 fun s i =>
                let wi := getB32 state.head.wNl (j * state.cfg.bankSize + i)
                CostedWith.op .readoutDot
                  (if wi == .zero then s
                   else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 feats i)))))
              fun q2 => CostedWith.op .readoutDot (out.push q2)).val) =
      foldNatRec w.iface.maxActions.word.toNat 0
        (Array.mkEmpty w.iface.maxActions.word.toNat)
        (fun out j => out.push (getB32 state.head.wBias j)) := by
    have hGen : ∀ rem i (acc : Array Binary32),
        foldNatRec rem i acc (fun out j =>
          (CostedWith.bind
            (foldNatCosted state.cfg.obsDim (getB32 state.head.wBias j) fun s i =>
              let wi := getB32 state.head.wLin (j * state.cfg.obsDim + i)
              CostedWith.op .readoutDot
                (if wi == .zero then s
                 else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 obs i)))))
            fun q1 =>
              CostedWith.bind
                (foldNatCosted state.cfg.bankSize q1 fun s i =>
                  let wi := getB32 state.head.wNl (j * state.cfg.bankSize + i)
                  CostedWith.op .readoutDot
                    (if wi == .zero then s
                     else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 feats i)))))
                fun q2 => CostedWith.op .readoutDot (out.push q2)).val) =
        foldNatRec rem i acc (fun out j => out.push (getB32 state.head.wBias j)) := by
      intro rem; induction rem with
      | zero => intro _ _; rfl
      | succ rem ih => intro i acc; unfold foldNatRec; dsimp only; rw [hStep]; exact ih _ _
    exact hGen _ 0 _
  rw [hCon]
  obtain ⟨hSz, _, hPost⟩ := hPush w.iface.maxActions.word.toNat 0
    (Array.mkEmpty w.iface.maxActions.word.toNat) rfl
  have haLt : a.val < (foldNatRec w.iface.maxActions.word.toNat 0
      (Array.mkEmpty w.iface.maxActions.word.toNat)
      (fun out j => out.push (getB32 state.head.wBias j))).size := by
    rw [hSz, Nat.zero_add]; exact a.isLt
  unfold getB32
  split
  · exact hPost a.val (Nat.zero_le _) (by omega)
  · exact absurd haLt ‹_›

end AcornVerif.V2.AgentV2Frame2
