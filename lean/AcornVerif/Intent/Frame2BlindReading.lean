module

public import AcornContractsVerif.LeanIntentBridge
public import AcornVerif.Intent.Frame2Types

@[expose] public section

namespace AcornVerif.Intent.Frame2.BlindReading

def Within {I : Interface} (maxBytes : Nat) (A : Agent I) : Prop :=
  ∃ c : MemoryCodec A.Memory, c.maxBytes ≤ maxBytes

def PolyCodecWithin {I : Interface} (env : ResourceEnvelope) (A : Agent I) : Prop :=
  ∃ c : MemoryCodec A.Memory,
    c.maxBytes ≤ env.maxBytes ∧
    c.encodeWork ≤ env.maxEncodeWork ∧
    c.decodeWork ≤ env.maxDecodeWork ∧
    c.memoryBoundBytes ≤ env.maxMemoryBytes

def CandidateWithin {Seed : Type} {I : Interface}
    (env : ResourceEnvelope) (cand : Candidate Seed I) : Prop :=
  ∀ s : Seed,
    PolyCodecWithin env (cand.agent s) ∧
    ∀ (m : (cand.agent s).Memory) (p : Percept I),
      cand.stepWork s m p ≤ env.maxWorkPerStep

def OuterClosedLoop (w : Evaluation) : Prop :=
  ∀ (i : w.family.Index) (A : Agent w.iface)
    (s : (w.family.world i).State) (m : A.Memory),
    w.harnessStep i A s m = closedLoopStep (w.family.world i) A s m

def BehaviorallyEq {I : Interface} (A B : Agent I) : Prop :=
  ∀ (ps : Nat → Percept I) (t : Nat), response A ps t = response B ps t

def ExperienceFree {I : Interface} (A : Agent I) : Prop :=
  ∀ (ps₁ ps₂ : Nat → Percept I) (t : Nat),
    ps₁ t = ps₂ t → response A ps₁ t = response A ps₂ t

def Reactive {I : Interface} (A : Agent I) : Prop :=
  ∀ (ps₁ ps₂ : Nat → Percept I) (t₁ t₂ : Nat),
    ps₁ t₁ = ps₂ t₂ → response A ps₁ t₁ = response A ps₂ t₂

def SameNonObsPercept {I : Interface} (p₁ p₂ : Percept I) : Prop :=
  p₁.available = p₂.available ∧ p₁.reward = p₂.reward ∧ p₁.signals = p₂.signals

def RewardSignalOnly {I : Interface} (A : Agent I) : Prop :=
  ∀ (ps₁ ps₂ : Nat → Percept I) (t : Nat),
    (∀ k, k ≤ t → SameNonObsPercept (ps₁ k) (ps₂ k)) →
    response A ps₁ t = response A ps₂ t

def dropPrefix {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropPrefix n xs

def pushWindow {α : Type} (cap : Nat) (buf : List α) (x : α) : List α :=
  let next := buf ++ [x]
  dropPrefix (next.length - cap) next

def frozenStep {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p))
    (state : Nat × B.Memory × List (Percept I)) (p : Percept I) :
    { a : I.Act // I.legal p.available a } × (Nat × B.Memory × List (Percept I)) :=
  let t := state.1
  let m := state.2.1
  let buf := state.2.2
  let nextBuf := pushWindow winLen buf p
  if t < freezeAt then
    let out := B.act m p
    (⟨out.1, B.legal m p⟩, (t + 1, out.2, nextBuf))
  else
    (⟨readout m buf p, readoutLegal m buf p⟩, (t + 1, m, nextBuf))

def frozenAgent {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p)) : Agent I where
  Memory := Nat × B.Memory × List (Percept I)
  initial := (0, B.initial, [])
  act state p :=
    let res := frozenStep B freezeAt winLen readout readoutLegal state p
    (res.1.1, res.2)
  legal state p :=
    (frozenStep B freezeAt winLen readout readoutLegal state p).1.2

def ExternallyFrozen {I : Interface} (maxBytes cutoff freezeWindow : Nat)
    (R : Agent I) : Prop :=
  ∃ (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p)),
    Within maxBytes B ∧
    freezeAt ≤ cutoff ∧
    winLen ≤ freezeWindow ∧
    R = frozenAgent B freezeAt winLen readout readoutLegal

def IsPublicSolver {I : Interface} (ps : PublicSolvers I) (R : Agent I) : Prop :=
  ∃ p : ps.Params, ps.Admissible p ∧ R = ps.solver p

def TwoDistinctConstituents {I : Interface} (C : Constituents I) : Prop :=
  ∃ c₁ c₂ : C.Id, c₁ ≠ c₂ ∧ ¬ BehaviorallyEq (C.agent c₁) (C.agent c₂)

def IsConstituent {I : Interface} (C : Constituents I) (R : Agent I) : Prop :=
  ∃ c : C.Id, R = C.agent c

def ExtensionalWiring {I : Interface} {C : Constituents I}
    (W : NaiveWiring I C) (p : W.Params) : Prop :=
  ∀ (env₁ env₂ : (c : C.Id) → c ∈ W.members p → Agent I),
    (∀ c (hc : c ∈ W.members p), BehaviorallyEq (env₁ c hc) (env₂ c hc)) →
    BehaviorallyEq (W.wire p env₁) (W.wire p env₂)

def DependsOnConstituent {I : Interface} {C : Constituents I}
    (W : NaiveWiring I C) (p : W.Params) (c₀ : C.Id) : Prop :=
  c₀ ∈ W.members p ∧
  ∃ (env' : (c : C.Id) → c ∈ W.members p → Agent I),
    (∀ c (hc : c ∈ W.members p), c ≠ c₀ → env' c hc = C.agent c) ∧
    ¬ BehaviorallyEq (W.wired p) (W.wire p env')

def DependsOnTwoDistinct {I : Interface} {C : Constituents I}
    (W : NaiveWiring I C) (p : W.Params) : Prop :=
  ∃ c₁ c₂ : C.Id,
    c₁ ≠ c₂ ∧
    ¬ BehaviorallyEq (C.agent c₁) (C.agent c₂) ∧
    DependsOnConstituent W p c₁ ∧
    DependsOnConstituent W p c₂

def IsNaiveWiring {I : Interface} {C : Constituents I}
    (W : NaiveWiring I C) (R : Agent I) : Prop :=
  ∃ p : W.Params,
    W.Admissible p ∧
    ExtensionalWiring W p ∧
    DependsOnTwoDistinct W p ∧
    R = W.wired p

inductive RouterMode where
  | broadcast
  | selectedOnly
  deriving DecidableEq

noncomputable def routerAgent {I : Interface} (C : Constituents I)
    (mode : RouterMode) (route : Nat → Percept I → C.Id) : Agent I where
  Memory := Nat × ((c : C.Id) → (C.agent c).Memory)
  initial := (0, fun c => (C.agent c).initial)
  act state p :=
    let t := state.1
    let mems := state.2
    let chosen := route t p
    let actOut := ((C.agent chosen).act (mems chosen) p).1
    let nextMems : (c : C.Id) → (C.agent c).Memory :=
      match mode with
      | .broadcast => fun c => ((C.agent c).act (mems c) p).2
      | .selectedOnly => fun c =>
          @ite _ (c = chosen) (Classical.propDecidable _)
            ((C.agent c).act (mems c) p).2
            (mems c)
    (actOut, (t + 1, nextMems))
  legal state p :=
    (C.agent (route state.1 p)).legal (state.2 (route state.1 p)) p

def IsUncoupledRouter {I : Interface} (C : Constituents I) (R : Agent I) : Prop :=
  ∃ (mode : RouterMode) (route : Nat → Percept I → C.Id),
    R = routerAgent C mode route

inductive LegalReachable {I : Interface} (W : World I) (s₀ : W.State) : W.State → Prop where
  | start : LegalReachable W s₀ s₀
  | step {s : W.State} {a : I.Act} :
      LegalReachable W s₀ s →
      I.legal (W.percept s).available a →
      LegalReachable W s₀ (W.step s a)

def AdmissibleCombiner {I : Interface} (family : WorldClass I)
    (Chan : Type) (project : Chan → Percept I → Percept I)
    (combine : (Chan → I.Act) → I.Act) : Prop :=
  ∀ (i : family.Index) (s : (family.world i).State),
    LegalReachable (family.world i) (family.start i) s →
    ∀ (acts : Chan → I.Act),
      (∀ k, I.legal (project k ((family.world i).percept s)).available (acts k)) →
      I.legal ((family.world i).percept s).available (combine acts)

noncomputable def chooseLegalAct {I : Interface} (p : Percept I) (raw : I.Act)
    (fallback : Agent I) : { a : I.Act // I.legal p.available a } :=
  @dite _ (I.legal p.available raw) (Classical.propDecidable _)
    (fun h => ⟨raw, h⟩)
    (fun _ => ⟨(fallback.act fallback.initial p).1, fallback.legal fallback.initial p⟩)

def parallelActs {I : Interface} (C : Constituents I) (Chan : Type)
    (member : Chan → C.Id) (project : Chan → Percept I → Percept I)
    (m : (k : Chan) → (C.agent (member k)).Memory) (p : Percept I) : Chan → I.Act :=
  fun k => ((C.agent (member k)).act (m k) (project k p)).1

noncomputable def parallelAgent {I : Interface} (C : Constituents I)
    (Chan : Type) (member : Chan → C.Id)
    (project : Chan → Percept I → Percept I)
    (combine : (Chan → I.Act) → I.Act)
    (fallback : C.Id) : Agent I where
  Memory := (k : Chan) → (C.agent (member k)).Memory
  initial k := (C.agent (member k)).initial
  act m p :=
    ( (chooseLegalAct p (combine (parallelActs C Chan member project m p)) (C.agent fallback)).1
    , fun k => ((C.agent (member k)).act (m k) (project k p)).2 )
  legal m p :=
    (chooseLegalAct p (combine (parallelActs C Chan member project m p)) (C.agent fallback)).2

def IsParallelChannel {I : Interface} (family : WorldClass I)
    (C : Constituents I) (R : Agent I) : Prop :=
  ∃ (Chan : Type) (member : Chan → C.Id)
    (project : Chan → Percept I → Percept I)
    (combine : (Chan → I.Act) → I.Act)
    (fallback : C.Id),
    AdmissibleCombiner family Chan project combine ∧
    R = parallelAgent C Chan member project combine fallback

def IsBaseRival {I : Interface} (requirePerceiving : Bool)
    (env : ResourceEnvelope) (cutoff freezeWindow : Nat)
    (ps : PublicSolvers I) (R : Agent I) : Prop :=
  ExperienceFree R ∨
  Reactive R ∨
  (requirePerceiving = true ∧ RewardSignalOnly R) ∨
  ExternallyFrozen env.maxBytes cutoff freezeWindow R ∨
  IsPublicSolver ps R

def IsCompositionalRival {I : Interface} (family : WorldClass I)
    (C : Constituents I) (W : NaiveWiring I C) (R : Agent I) : Prop :=
  IsConstituent C R ∨
  IsNaiveWiring W R ∨
  IsUncoupledRouter C R ∨
  IsParallelChannel family C R

def IsUnionRival (w : Evaluation) (env : ResourceEnvelope)
    (cutoff freezeWindow : Nat) (ps : PublicSolvers w.iface)
    (W : NaiveWiring w.iface w.constituents) (R : Agent w.iface) : Prop :=
  IsBaseRival w.requirePerceiving env cutoff freezeWindow ps R ∨
  (w.scope = .compositional ∧ IsCompositionalRival w.family w.constituents W R)

def CutoffHorizonValid (w : Evaluation) : Prop :=
  match w.regime with
  | .deterministic task => 0 < task.cutoff ∧ task.cutoff < task.horizon
  | .highProb task => 0 < task.cutoff ∧ task.cutoff < task.horizon
  | .pacHighProb task =>
      ∀ (δ : Rat) (hpos : 0 < δ) (hle : δ ≤ task.maxFailBound),
        0 < (task.slice δ hpos hle).cutoff ∧
        (task.slice δ hpos hle).cutoff < (task.slice δ hpos hle).horizon
  | .expectedRegret task =>
      0 < task.cutoff ∧ task.cutoff < task.minHorizon ∧ task.minHorizon ≤ task.maxHorizon

def RegimeParamsValid (w : Evaluation) : Prop :=
  match w.regime with
  | .deterministic task => Nonempty task.Seed
  | .highProb task => 0 < task.failBound ∧ task.failBound < 1
  | .pacHighProb task =>
      0 < task.maxFailBound ∧ task.maxFailBound < 1 ∧
      ∀ (δ : Rat) (hpos : 0 < δ) (hle : δ ≤ task.maxFailBound),
        (task.slice δ hpos hle).failBound = δ
  | .expectedRegret task =>
      ∀ (i : w.family.Index) (h : Nat)
        (tr : Nat → (w.family.world i).State × w.iface.Act),
        task.minHorizon ≤ h → h ≤ task.maxHorizon → 0 ≤ task.regret i h tr

def CompositionalConstituentsValid (w : Evaluation) : Prop :=
  w.scope = .compositional → TwoDistinctConstituents w.constituents

def CandidateEnvelopeValid (w : Evaluation) : Prop :=
  match w.regime with
  | .deterministic task => CandidateWithin task.envelope task.candidate
  | .highProb task => CandidateWithin task.envelope task.candidate
  | .pacHighProb task =>
      ∀ (δ : Rat) (hpos : 0 < δ) (hle : δ ≤ task.maxFailBound),
        CandidateWithin (task.slice δ hpos hle).envelope (task.slice δ hpos hle).candidate
  | .expectedRegret task => CandidateWithin task.envelope task.candidate

def HighProbMeetsTask (w : Evaluation)
    (task : HighProbSlice w.iface w.family w.constituents) : Prop :=
  ∀ i : w.family.Index,
    task.dist.failProb (fun s => ¬ task.Goal i (w.evalTrace i (task.candidate.agent s))) ≤
      task.failBound

def CandidateMeetsTask (w : Evaluation) : Prop :=
  match w.regime with
  | .deterministic task =>
      ∀ (s : task.Seed) (i : w.family.Index),
        task.Goal i (w.evalTrace i (task.candidate.agent s))
  | .highProb task => HighProbMeetsTask w task
  | .pacHighProb task =>
      ∀ (δ : Rat) (hpos : 0 < δ) (hle : δ ≤ task.maxFailBound),
        HighProbMeetsTask w (task.slice δ hpos hle)
  | .expectedRegret task =>
      ∀ (i : w.family.Index) (h : Nat),
        task.minHorizon ≤ h → h ≤ task.maxHorizon →
        task.dist.expect (fun s => task.regret i h (w.evalTrace i (task.candidate.agent s))) ≤
          task.bound h

def HighProbBeatsMixtures (w : Evaluation)
    (task : HighProbSlice w.iface w.family w.constituents) : Prop :=
  ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : RivalSeed → Agent w.iface),
    (∀ r, r ∈ rivalDist.support →
      IsUnionRival w task.envelope task.cutoff task.freezeWindow
        task.publicSolvers task.naiveWiring (rival r)) →
    ∃ i : w.family.Index,
      task.failBound < rivalDist.failProb (fun r => ¬ task.Goal i (w.evalTrace i (rival r)))

def BeatsExternalAgentRivals (w : Evaluation) : Prop :=
  match w.regime with
  | .deterministic task =>
      ∀ R : Agent w.iface,
        IsUnionRival w task.envelope task.cutoff task.freezeWindow
          task.publicSolvers task.naiveWiring R →
        ∃ i : w.family.Index, ¬ task.Goal i (w.evalTrace i R)
  | .highProb task => HighProbBeatsMixtures w task
  | .pacHighProb task =>
      ∀ (δ : Rat) (hpos : 0 < δ) (hle : δ ≤ task.maxFailBound),
        HighProbBeatsMixtures w (task.slice δ hpos hle)
  | .expectedRegret task =>
      ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : RivalSeed → Agent w.iface),
        (∀ r, r ∈ rivalDist.support →
          IsUnionRival w task.envelope task.cutoff task.freezeWindow
            task.publicSolvers task.naiveWiring (rival r)) →
        ∃ (i : w.family.Index) (h : Nat),
          task.minHorizon ≤ h ∧ h ≤ task.maxHorizon ∧
          task.bound h < rivalDist.expect (fun r => task.regret i h (w.evalTrace i (rival r)))

def HasDetDisjointUnionCover (w : Evaluation)
    (Goal : (i : w.family.Index) → (Nat → (w.family.world i).State × w.iface.Act) → Prop) : Prop :=
  ∃ assign : w.family.Index → w.constituents.Id,
    ∀ i : w.family.Index, Goal i (w.evalTrace i (w.constituents.agent (assign i)))

def HasRegretDisjointUnionCover (w : Evaluation)
    (minHorizon maxHorizon : Nat)
    (regret : (i : w.family.Index) → (h : Nat) →
      (Nat → (w.family.world i).State × w.iface.Act) → Rat)
    (bound : Nat → Rat) : Prop :=
  ∃ assign : w.family.Index → w.constituents.Id,
    ∀ (i : w.family.Index) (h : Nat),
      minHorizon ≤ h → h ≤ maxHorizon →
      regret i h (w.evalTrace i (w.constituents.agent (assign i))) ≤ bound h

def BeatsDisjointUnionCovers (w : Evaluation) : Prop :=
  w.scope = .compositional →
  match w.regime with
  | .deterministic task => ¬ HasDetDisjointUnionCover w task.Goal
  | .highProb task => ¬ HasDetDisjointUnionCover w task.Goal
  | .pacHighProb task =>
      ∀ (δ : Rat) (hpos : 0 < δ) (hle : δ ≤ task.maxFailBound),
        ¬ HasDetDisjointUnionCover w (task.slice δ hpos hle).Goal
  | .expectedRegret task =>
      ¬ HasRegretDisjointUnionCover w task.minHorizon task.maxHorizon task.regret task.bound

def HighProbJointNonInterference (w : Evaluation)
    (task : HighProbSlice w.iface w.family w.constituents) : Prop :=
  ∀ (π : Bijection w.iface.Act) (σ : w.iface.ObsRelabel) (i : w.family.Index),
    task.dist.failProb (fun s =>
      ¬ task.Goal i (jointTrace π σ (w.family.world i) (task.candidate.agent s) (w.family.start i))) ≤
      task.failBound

def JointNonInterference (w : Evaluation) : Prop :=
  match w.regime with
  | .deterministic task =>
      ∀ (π : Bijection w.iface.Act) (σ : w.iface.ObsRelabel)
        (s : task.Seed) (i : w.family.Index),
        task.Goal i (jointTrace π σ (w.family.world i) (task.candidate.agent s) (w.family.start i))
  | .highProb task => HighProbJointNonInterference w task
  | .pacHighProb task =>
      ∀ (δ : Rat) (hpos : 0 < δ) (hle : δ ≤ task.maxFailBound),
        HighProbJointNonInterference w (task.slice δ hpos hle)
  | .expectedRegret task =>
      ∀ (π : Bijection w.iface.Act) (σ : w.iface.ObsRelabel)
        (i : w.family.Index) (h : Nat),
        task.minHorizon ≤ h → h ≤ task.maxHorizon →
        task.dist.expect (fun s =>
          task.regret i h (jointTrace π σ (w.family.world i) (task.candidate.agent s) (w.family.start i))) ≤
          task.bound h

def frame2Blind : LeanIntent.IntentRecord AcornVerif.Intent.Frame2.Evaluation where
  shape := LeanIntent.Shape.value AcornVerif.Intent.Frame2.Evaluation
  dom :=
    [ { name := "cutoff_lt_horizon", holds := CutoffHorizonValid }
    , { name := "regime_params_valid", holds := RegimeParamsValid }
    , { name := "compositional_two_distinct_constituents", holds := CompositionalConstituentsValid } ]
  props :=
    [ { name := "outer_closed_loop_no_store_overwrite", holds := OuterClosedLoop }
    , { name := "candidate_resource_envelope", holds := CandidateEnvelopeValid }
    , { name := "candidate_meets_task", holds := CandidateMeetsTask }
    , { name := "beats_external_agent_rivals", holds := BeatsExternalAgentRivals }
    , { name := "beats_disjoint_union_covers", holds := BeatsDisjointUnionCovers }
    , { name := "joint_action_obs_non_interference", holds := JointNonInterference } ]
  vocab :=
    [ { name := "Within"
        Arg := Σ I : Interface, Nat × Agent I
        holds := fun (x : Σ I : Interface, Nat × Agent I) => Within x.2.1 x.2.2 }
    , { name := "PolyCodecWithin"
        Arg := Σ I : Interface, ResourceEnvelope × Agent I
        holds := fun (x : Σ I : Interface, ResourceEnvelope × Agent I) =>
          PolyCodecWithin x.2.1 x.2.2 }
    , { name := "CandidateWithin"
        Arg := Σ I : Interface, Σ Seed : Type, ResourceEnvelope × Candidate Seed I
        holds := fun (x : Σ I : Interface, Σ Seed : Type, ResourceEnvelope × Candidate Seed I) =>
          CandidateWithin x.2.2.1 x.2.2.2 }
    , { name := "OuterClosedLoop"
        Arg := Evaluation
        holds := OuterClosedLoop }
    , { name := "ExperienceFree"
        Arg := Σ I : Interface, Agent I
        holds := fun (x : Σ I : Interface, Agent I) => ExperienceFree x.2 }
    , { name := "Reactive"
        Arg := Σ I : Interface, Agent I
        holds := fun (x : Σ I : Interface, Agent I) => Reactive x.2 }
    , { name := "RewardSignalOnly"
        Arg := Σ I : Interface, Agent I
        holds := fun (x : Σ I : Interface, Agent I) => RewardSignalOnly x.2 }
    , { name := "ExternallyFrozen"
        Arg := Σ I : Interface, (Nat × Nat × Nat) × Agent I
        holds := fun (x : Σ I : Interface, (Nat × Nat × Nat) × Agent I) =>
          ExternallyFrozen x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2 }
    , { name := "IsPublicSolver"
        Arg := Σ I : Interface, PublicSolvers I × Agent I
        holds := fun (x : Σ I : Interface, PublicSolvers I × Agent I) =>
          IsPublicSolver x.2.1 x.2.2 }
    , { name := "TwoDistinctConstituents"
        Arg := Σ I : Interface, Constituents I
        holds := fun (x : Σ I : Interface, Constituents I) =>
          TwoDistinctConstituents x.2 }
    , { name := "IsConstituent"
        Arg := Σ I : Interface, Constituents I × Agent I
        holds := fun (x : Σ I : Interface, Constituents I × Agent I) =>
          IsConstituent x.2.1 x.2.2 }
    , { name := "ExtensionalWiring"
        Arg := Σ I : Interface, Σ C : Constituents I, Σ W : NaiveWiring I C, W.Params
        holds := fun (x : Σ I : Interface, Σ C : Constituents I, Σ W : NaiveWiring I C, W.Params) =>
          ExtensionalWiring x.2.2.1 x.2.2.2 }
    , { name := "DependsOnTwoDistinct"
        Arg := Σ I : Interface, Σ C : Constituents I, Σ W : NaiveWiring I C, W.Params
        holds := fun (x : Σ I : Interface, Σ C : Constituents I, Σ W : NaiveWiring I C, W.Params) =>
          DependsOnTwoDistinct x.2.2.1 x.2.2.2 }
    , { name := "IsNaiveWiring"
        Arg := Σ I : Interface, Σ C : Constituents I, NaiveWiring I C × Agent I
        holds := fun (x : Σ I : Interface, Σ C : Constituents I, NaiveWiring I C × Agent I) =>
          IsNaiveWiring x.2.2.1 x.2.2.2 }
    , { name := "IsUncoupledRouter"
        Arg := Σ I : Interface, Constituents I × Agent I
        holds := fun (x : Σ I : Interface, Constituents I × Agent I) =>
          IsUncoupledRouter x.2.1 x.2.2 }
    , { name := "IsParallelChannel"
        Arg := Σ I : Interface, WorldClass I × Constituents I × Agent I
        holds := fun (x : Σ I : Interface, WorldClass I × Constituents I × Agent I) =>
          IsParallelChannel x.2.1 x.2.2.1 x.2.2.2 }
    , { name := "BeatsDisjointUnionCovers"
        Arg := Evaluation
        holds := BeatsDisjointUnionCovers }
    , { name := "JointNonInterference"
        Arg := Evaluation
        holds := JointNonInterference } ]

end AcornVerif.Intent.Frame2.BlindReading
