module

public import Init

@[expose] public section

namespace AcornVerif.Intent.Frame2

structure Bijection (α : Type) where
  toFun : α → α
  invFun : α → α
  leftInv : ∀ x, invFun (toFun x) = x
  rightInv : ∀ x, toFun (invFun x) = x

namespace Bijection

def id (α : Type) : Bijection α where
  toFun x := x
  invFun x := x
  leftInv _ := rfl
  rightInv _ := rfl

def symm {α : Type} (b : Bijection α) : Bijection α where
  toFun := b.invFun
  invFun := b.toFun
  leftInv := b.rightInv
  rightInv := b.leftInv

def comp {α : Type} (second first : Bijection α) : Bijection α where
  toFun x := second.toFun (first.toFun x)
  invFun x := first.invFun (second.invFun x)
  leftInv x := by rw [second.leftInv, first.leftInv]
  rightInv x := by rw [first.rightInv, second.rightInv]

end Bijection

structure Interface where
  Obs : Type
  Mask : Type
  Act : Type
  Reward : Type
  Signal : Type
  legal : Mask → Act → Prop
  permuteMask : Bijection Act → Mask → Mask
  permuteMaskId : ∀ m, permuteMask (Bijection.id Act) m = m
  permuteMaskLegal : ∀ π m a, legal (permuteMask π m) a ↔ legal m (π.invFun a)
  ObsRelabel : Type
  idRelabel : ObsRelabel
  invRelabel : ObsRelabel → ObsRelabel
  relabelObs : ObsRelabel → Obs → Obs
  relabelSignal : ObsRelabel → Signal → Signal
  relabelObsId : ∀ o, relabelObs idRelabel o = o
  relabelObsLeft : ∀ σ o, relabelObs (invRelabel σ) (relabelObs σ o) = o
  relabelObsRight : ∀ σ o, relabelObs σ (relabelObs (invRelabel σ) o) = o
  relabelSignalId : ∀ s, relabelSignal idRelabel s = s
  relabelSignalLeft : ∀ σ s, relabelSignal (invRelabel σ) (relabelSignal σ s) = s
  relabelSignalRight : ∀ σ s, relabelSignal σ (relabelSignal (invRelabel σ) s) = s

structure Percept (I : Interface) where
  obs : I.Obs
  available : I.Mask
  reward : I.Reward
  signals : I.Signal

structure World (I : Interface) where
  State : Type
  percept : State → Percept I
  step : State → I.Act → State

structure WorldClass (I : Interface) where
  Index : Type
  world : Index → World I
  start : (i : Index) → (world i).State

structure Agent (I : Interface) where
  Memory : Type
  initial : Memory
  act : Memory → Percept I → I.Act × Memory
  legal : ∀ m p, I.legal p.available (act m p).1

def closedLoopStep {I : Interface} (W : World I) (A : Agent I)
    (s : W.State) (m : A.Memory) : W.State × A.Memory :=
  let out := A.act m (W.percept s)
  (W.step s out.1, out.2)

def run {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    Nat → W.State × A.Memory
  | 0 => (s₀, A.initial)
  | t + 1 =>
    let p := run W A s₀ t
    closedLoopStep W A p.1 p.2

def stateAt {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) : W.State :=
  (run W A s₀ t).1

def memoryAt {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) : A.Memory :=
  (run W A s₀ t).2

def actionAt {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) : I.Act :=
  (A.act (memoryAt W A s₀ t) (W.percept (stateAt W A s₀ t))).1

def traceOf {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) :
    W.State × I.Act :=
  (stateAt W A s₀ t, actionAt W A s₀ t)

def driven {I : Interface} (A : Agent I) (ps : Nat → Percept I) : Nat → A.Memory
  | 0 => A.initial
  | t + 1 => (A.act (driven A ps t) (ps t)).2

def response {I : Interface} (A : Agent I) (ps : Nat → Percept I) (t : Nat) : I.Act :=
  (A.act (driven A ps t) (ps t)).1

def permutePercept {I : Interface} (π : Bijection I.Act) (p : Percept I) : Percept I where
  obs := p.obs
  available := I.permuteMask π p.available
  reward := p.reward
  signals := p.signals

def permuteWorld {I : Interface} (π : Bijection I.Act) (W : World I) : World I where
  State := W.State
  percept s := permutePercept π (W.percept s)
  step s a := W.step s (π.invFun a)

def relabelPercept {I : Interface} (σ : I.ObsRelabel) (p : Percept I) : Percept I where
  obs := I.relabelObs σ p.obs
  available := p.available
  reward := p.reward
  signals := I.relabelSignal σ p.signals

def relabelWorld {I : Interface} (σ : I.ObsRelabel) (W : World I) : World I where
  State := W.State
  percept s := relabelPercept σ (W.percept s)
  step := W.step

def jointTrace {I : Interface} (π : Bijection I.Act) (σ : I.ObsRelabel)
    (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) : W.State × I.Act :=
  let W' := permuteWorld π (relabelWorld σ W)
  (stateAt W' A s₀ t, π.invFun (actionAt W' A s₀ t))

inductive Scope where
  | compositional
  | monolithicTrackB
  deriving DecidableEq

structure MemoryCodec (M : Type) where
  encode : M → List UInt8
  decode : List UInt8 → Option (M × List UInt8)
  maxBytes : Nat
  encodeWork : Nat
  decodeWork : Nat
  memoryBoundBytes : Nat
  roundtrip : ∀ m rest, decode (encode m ++ rest) = some (m, rest)
  canonical : ∀ bytes m rest, decode bytes = some (m, rest) → bytes = encode m ++ rest
  bounded : ∀ m, (encode m).length ≤ maxBytes

structure ResourceEnvelope where
  maxBytes : Nat
  maxEncodeWork : Nat
  maxDecodeWork : Nat
  maxMemoryBytes : Nat
  maxWorkPerStep : Nat

structure SeedDist (Seed : Type) where
  support : List Seed
  nodup : support.Nodup
  weight : Seed → Rat
  nonneg : ∀ s, s ∈ support → 0 ≤ weight s
  sumOne : (support.map weight).sum = 1

def SeedDist.expect {Seed : Type} (d : SeedDist Seed) (f : Seed → Rat) : Rat :=
  (d.support.map fun s => d.weight s * f s).sum

noncomputable def SeedDist.failProb {Seed : Type} (d : SeedDist Seed) (Bad : Seed → Prop) : Rat :=
  (d.support.map fun s => @ite _ (Bad s) (Classical.propDecidable _) (d.weight s) 0).sum

structure PublicSolvers (I : Interface) where
  Params : Type
  Admissible : Params → Prop
  solver : Params → Agent I

structure Constituents (I : Interface) where
  Id : Type
  agent : Id → Agent I

structure NaiveWiring (I : Interface) (C : Constituents I) where
  Params : Type
  Admissible : Params → Prop
  members : Params → List C.Id
  wire : (p : Params) → ((c : C.Id) → c ∈ members p → Agent I) → Agent I

def NaiveWiring.wired {I : Interface} {C : Constituents I}
    (W : NaiveWiring I C) (p : W.Params) : Agent I :=
  W.wire p fun c _ => C.agent c

structure Candidate (Seed : Type) (I : Interface) where
  agent : Seed → Agent I
  stepWork : (s : Seed) → (agent s).Memory → Percept I → Nat

structure DetTask (I : Interface) (family : WorldClass I) (C : Constituents I) where
  Seed : Type
  horizon : Nat
  cutoff : Nat
  freezeWindow : Nat
  Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop
  envelope : ResourceEnvelope
  publicSolvers : PublicSolvers I
  naiveWiring : NaiveWiring I C
  candidate : Candidate Seed I

structure HighProbSlice (I : Interface) (family : WorldClass I) (C : Constituents I) where
  Seed : Type
  dist : SeedDist Seed
  horizon : Nat
  cutoff : Nat
  freezeWindow : Nat
  failBound : Rat
  Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop
  envelope : ResourceEnvelope
  publicSolvers : PublicSolvers I
  naiveWiring : NaiveWiring I C
  candidate : Candidate Seed I

structure PacTask (I : Interface) (family : WorldClass I) (C : Constituents I) where
  maxFailBound : Rat
  slice : (δ : Rat) → 0 < δ → δ ≤ maxFailBound → HighProbSlice I family C

structure RegretTask (I : Interface) (family : WorldClass I) (C : Constituents I) where
  Seed : Type
  dist : SeedDist Seed
  minHorizon : Nat
  maxHorizon : Nat
  cutoff : Nat
  freezeWindow : Nat
  regret : (i : family.Index) → (h : Nat) → (Nat → (family.world i).State × I.Act) → Rat
  bound : Nat → Rat
  envelope : ResourceEnvelope
  publicSolvers : PublicSolvers I
  naiveWiring : NaiveWiring I C
  candidate : Candidate Seed I

inductive Regime (I : Interface) (family : WorldClass I) (C : Constituents I) where
  | deterministic (task : DetTask I family C)
  | highProb (task : HighProbSlice I family C)
  | pacHighProb (task : PacTask I family C)
  | expectedRegret (task : RegretTask I family C)

structure Evaluation where
  iface : Interface
  scope : Scope
  family : WorldClass iface
  requirePerceiving : Bool
  constituents : Constituents iface
  harnessStep : (i : family.Index) → (A : Agent iface) →
    (family.world i).State → A.Memory → (family.world i).State × A.Memory
  regime : Regime iface family constituents

def Evaluation.evalRun (w : Evaluation) (i : w.family.Index) (A : Agent w.iface) :
    Nat → (w.family.world i).State × A.Memory
  | 0 => (w.family.start i, A.initial)
  | t + 1 =>
    let p := w.evalRun i A t
    w.harnessStep i A p.1 p.2

def Evaluation.evalTrace (w : Evaluation) (i : w.family.Index) (A : Agent w.iface)
    (t : Nat) : (w.family.world i).State × w.iface.Act :=
  let p := w.evalRun i A t
  (p.1, (A.act p.2 ((w.family.world i).percept p.1)).1)

end AcornVerif.Intent.Frame2
