module

public import AcornContractsVerif.LeanIntentBridge
public import AcornVerif.Intent.Frame2Types

@[expose] public section

namespace AcornVerif.Intent.Frame2

open LeanIntent

def CodecWithin {I : Interface} (env : ResourceEnvelope) (A : Agent I) : Prop :=
  ∃ c : MemoryCodec A.Memory,
    c.maxBytes ≤ env.maxBytes ∧
    c.encodeWork ≤ env.maxEncodeWork ∧
    c.decodeWork ≤ env.maxDecodeWork ∧
    c.memoryBoundBytes ≤ env.maxMemoryBytes ∧
    c.maxBytes ≤ c.memoryBoundBytes

def ExperienceFree {I : Interface} (A : Agent I) : Prop :=
  ∃ advance : A.Memory → A.Memory, ∀ m p, (A.act m p).2 = advance m

def Reactive {I : Interface} (A : Agent I) : Prop :=
  ∃ policy : Percept I → I.Act, ∀ m p, (A.act m p).1 = policy p

def RewardDriven {I : Interface} (A : Agent I) : Prop :=
  ∀ (ps₁ ps₂ : Nat → Percept I) (t : Nat),
    (∀ k, k ≤ t →
      (ps₁ k).reward = (ps₂ k).reward ∧
      (ps₁ k).available = (ps₂ k).available ∧
      (ps₁ k).signals = (ps₂ k).signals) →
    response A ps₁ t = response A ps₂ t

def RunsAsRewardOnly {I : Interface} (family : WorldClass I) (A : Agent I) : Prop :=
  ∃ shadow : Agent I, RewardDriven shadow ∧
    ∀ i t,
      traceOf (family.world i) A (family.start i) t =
        traceOf (family.world i) shadow (family.start i) t

def freezeWindowAt {I : Interface} (cutoff winLen : Nat) (rival : Agent I)
    (postPolicy : rival.Memory → Nat → (Fin winLen → Option (Percept I)) → Percept I → I.Act)
    (postLegal : ∀ m later win curr, I.legal curr.available (postPolicy m later win curr)) :
    Agent I where
  Memory := Nat × rival.Memory × (Fin winLen → Option (Percept I))
  initial := (0, rival.initial, fun _ => none)
  act state percept :=
    if state.1 < cutoff then
      let out := rival.act state.2.1 percept
      (out.1, (state.1 + 1, out.2, state.2.2))
    else
      let action := postPolicy state.2.1 (state.1 - cutoff) state.2.2 percept
      let nextWin : Fin winLen → Option (Percept I) := fun i =>
        match i.val with
        | 0 => some percept
        | k + 1 => if h : k < winLen then state.2.2 ⟨k, h⟩ else none
      (action, (state.1 + 1, state.2.1, nextWin))
  legal state percept := by
    dsimp only
    split
    · exact rival.legal state.2.1 percept
    · exact postLegal state.2.1 (state.1 - cutoff) state.2.2 percept

def IsExternallyFrozen {I : Interface} (env : ResourceEnvelope) (cutoff freezeWindow : Nat)
    (A : Agent I) : Prop :=
  ∃ (rival : Agent I) (_ : CodecWithin env rival) (t : Nat) (_ : t ≤ cutoff)
    (winLen : Nat) (_ : winLen ≤ freezeWindow)
    (postPolicy : rival.Memory → Nat → (Fin winLen → Option (Percept I)) → Percept I → I.Act)
    (postLegal : ∀ m later win curr, I.legal curr.available (postPolicy m later win curr)),
    A = freezeWindowAt t winLen rival postPolicy postLegal

def AgentsDifferWithin {I : Interface} (family : WorldClass I) (horizon : Nat)
    (a₁ a₂ : Agent I) : Prop :=
  ∃ (i : family.Index) (t : Nat), t ≤ horizon ∧
    traceOf (family.world i) a₁ (family.start i) t ≠
      traceOf (family.world i) a₂ (family.start i) t

def HasDistinctConstituents {I : Interface} (family : WorldClass I) (horizon : Nat)
    (C : Constituents I) : Prop :=
  ∃ c₁ c₂ : C.Id, c₁ ≠ c₂ ∧
    AgentsDifferWithin family horizon (C.agent c₁) (C.agent c₂)

def AgentsResponseEquiv {I : Interface} (a₁ a₂ : Agent I) : Prop :=
  ∀ (ps : Nat → Percept I) (t : Nat), response a₁ ps t = response a₂ ps t

def NaiveWiringExtensional {I : Interface} {C : Constituents I}
    (W : NaiveWiring I C) (p : W.Params) : Prop :=
  ∀ (f g : (c : C.Id) → c ∈ W.members p → Agent I),
    (∀ c (hc : c ∈ W.members p), AgentsResponseEquiv (f c hc) (g c hc)) →
    AgentsResponseEquiv (W.wire p f) (W.wire p g)

noncomputable def substConstituent {I : Interface} {C : Constituents I}
    (members : List C.Id) (target : C.Id) (alt : Agent I) :
    (c : C.Id) → c ∈ members → Agent I :=
  fun c _ => @ite _ (c = target) (Classical.propDecidable _) alt (C.agent c)

def NaiveWiringDependsOn {I : Interface} {C : Constituents I}
    (family : WorldClass I) (horizon : Nat) (env : ResourceEnvelope)
    (W : NaiveWiring I C) (p : W.Params) (c : C.Id) : Prop :=
  ∃ alt : Agent I, CodecWithin env alt ∧
    AgentsDifferWithin family horizon
      (W.wired p)
      (W.wire p (substConstituent (W.members p) c alt))

def NaiveWiringCoversDistinct {I : Interface} {C : Constituents I}
    (family : WorldClass I) (horizon : Nat) (env : ResourceEnvelope)
    (W : NaiveWiring I C) : Prop :=
  ∃ p, W.Admissible p ∧ NaiveWiringExtensional W p ∧
    ∃ c₁ ∈ W.members p, ∃ c₂ ∈ W.members p,
      c₁ ≠ c₂ ∧
      AgentsDifferWithin family horizon (C.agent c₁) (C.agent c₂) ∧
      NaiveWiringDependsOn family horizon env W p c₁ ∧
      NaiveWiringDependsOn family horizon env W p c₂

def uncoupledRouterK {I : Interface} {k : Nat}
    (agents : Fin k → Agent I) (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → I.Act → ActChan j)
    (stepGate : Fin k → Nat → Percept I → Bool)
    (combine : Nat → Percept I → ((j : Fin k) → ActChan j) → I.Act)
    (combineLegal : ∀ step p acts, I.legal p.available (combine step p acts)) : Agent I where
  Memory := Nat × ((j : Fin k) → (agents j).Memory)
  initial := (0, fun j => (agents j).initial)
  act mem p :=
    (combine mem.1 p (fun j => actProj j ((agents j).act (mem.2 j) p).1),
      (mem.1 + 1,
        fun j =>
          if stepGate j mem.1 p then ((agents j).act (mem.2 j) p).2 else mem.2 j))
  legal mem p := combineLegal mem.1 p _

def IsUncoupledRouter {I : Interface} (C : Constituents I) (A : Agent I) : Prop :=
  ∃ (k : Nat) (member : Fin k → C.Id) (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → I.Act → ActChan j)
    (stepGate : Fin k → Nat → Percept I → Bool)
    (combine : Nat → Percept I → ((j : Fin k) → ActChan j) → I.Act)
    (combineLegal : ∀ step p acts, I.legal p.available (combine step p acts)),
    A = uncoupledRouterK (fun j => C.agent (member j)) ActChan actProj stepGate combine combineLegal

def IsActiveRival {I : Interface} (scope : Scope) (family : WorldClass I)
    (env : ResourceEnvelope) (cutoff freezeWindow : Nat) (requirePerceiving : Bool)
    (publicSolvers : PublicSolvers I) (C : Constituents I) (W : NaiveWiring I C)
    (A : Agent I) : Prop :=
  ExperienceFree A ∨
  Reactive A ∨
  (requirePerceiving = true ∧ RunsAsRewardOnly family A) ∨
  IsExternallyFrozen env cutoff freezeWindow A ∨
  (∃ p, publicSolvers.Admissible p ∧ A = publicSolvers.solver p) ∨
  (scope = .compositional ∧ ∃ c : C.Id, A = C.agent c) ∨
  (scope = .compositional ∧ ∃ p, W.Admissible p ∧ A = W.wired p) ∨
  (scope = .compositional ∧ IsUncoupledRouter C A)

def actSteps (splitHorizon : Nat) (includeTerminalAct : Bool) : Nat :=
  if includeTerminalAct then splitHorizon + 1 else splitHorizon

inductive ExactReachableAct {I : Interface} (W : World I) (s₀ : W.State)
    (Allow : Nat → W.State → I.Act → Prop) : Nat → W.State → Prop where
  | zero : ExactReachableAct W s₀ Allow 0 s₀
  | succ {t : Nat} {s : W.State} (earlier : ExactReachableAct W s₀ Allow t s)
      (a : I.Act) (legal : I.legal (W.percept s).available a) (allowed : Allow t s a) :
      ExactReachableAct W s₀ Allow (t + 1) (W.step s a)

def ValidTraceWithinAct {I : Interface} (W : World I) (s₀ : W.State)
    (Allow : Nat → W.State → I.Act → Prop) (horizon : Nat) (includeTerminalAct : Bool)
    (tr : Nat → W.State × I.Act) : Prop :=
  (tr 0).1 = s₀ ∧
  (∀ t, t ≤ horizon → I.legal (W.percept (tr t).1).available (tr t).2) ∧
  (∀ t, t < actSteps horizon includeTerminalAct → Allow t (tr t).1 (tr t).2) ∧
  (∀ t, t < horizon → (tr (t + 1)).1 = W.step (tr t).1 (tr t).2)

structure ChannelSplit {I : Interface} (family : WorldClass I) (C : Constituents I)
    (Seed : Type) (inSupport : Seed → Prop) : Type 1 where
  k : Nat
  splitHorizon : Nat
  includeTerminalAct : Bool
  member : Fin k → Seed → Agent I
  memberConstituent : ∀ j s, inSupport s → ∃ c : C.Id, member j s = C.agent c
  AdmissibleAct : (i : family.Index) → Nat → (family.world i).State → I.Act → Prop
  ActChan : Fin k → Type
  actProj : (j : Fin k) → I.Act → ActChan j
  combine : I.Mask → ((j : Fin k) → ActChan j) → I.Act
  combineLegal : ∀ mask acts, I.legal mask (combine mask acts)
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  constituentAdmissible : ∀ j s, inSupport s → ∀ i t, t < splitHorizon →
    AdmissibleAct i t (stateAt (family.world i) (member j s) (family.start i) t)
      (actionAt (family.world i) (member j s) (family.start i) t)
  jointRealizable : ∀ s, inSupport s → ∀ i t, t < actSteps splitHorizon includeTerminalAct →
    ∀ st, ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t st →
    (∀ j, stateProj j i st =
      stateProj j i (stateAt (family.world i) (member j s) (family.start i) t)) →
    ∃ a, I.legal ((family.world i).percept st).available a ∧ AdmissibleAct i t st a ∧
      ∀ j, actProj j a = actProj j (actionAt (family.world i) (member j s) (family.start i) t)
  combineAdmissible : ∀ i t, t < actSteps splitHorizon includeTerminalAct →
    ∀ st, ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t st →
    ∀ acts, (∃ a, I.legal ((family.world i).percept st).available a ∧
      AdmissibleAct i t st a ∧ ∀ j', actProj j' a = acts j') →
    AdmissibleAct i t st (combine ((family.world i).percept st).available acts)
  actProjCombine : ∀ i t, t < actSteps splitHorizon includeTerminalAct →
    ∀ st, ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t st →
    ∀ acts, (∃ a, I.legal ((family.world i).percept st).available a ∧
      AdmissibleAct i t st a ∧ ∀ j', actProj j' a = acts j') →
    ∀ j, actProj j (combine ((family.world i).percept st).available acts) = acts j
  nonInterfering : ∀ j i t, t < splitHorizon →
    ∀ st, ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t st →
    ∀ a, I.legal ((family.world i).percept st).available a → AdmissibleAct i t st a →
    stateProj j i ((family.world i).step st a) =
      stepChan j i (stateProj j i st) (actProj j a)
  MemEquiv : (j : Fin k) → (s : Seed) → (i : family.Index) → (t : Nat) →
    (member j s).Memory → (member j s).Memory → Prop
  memEquivInit : ∀ j s i, MemEquiv j s i 0 (member j s).initial (member j s).initial
  channelLocal : ∀ j s, inSupport s → ∀ i t, t < actSteps splitHorizon includeTerminalAct →
    ∀ m₁ m₂ st₁ st₂,
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t st₁ →
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t st₂ →
    MemEquiv j s i t m₁ m₂ → stateProj j i st₁ = stateProj j i st₂ →
    actProj j ((member j s).act m₁ ((family.world i).percept st₁)).1 =
      actProj j ((member j s).act m₂ ((family.world i).percept st₂)).1 ∧
    (t + 1 < actSteps splitHorizon includeTerminalAct →
      MemEquiv j s i (t + 1)
        ((member j s).act m₁ ((family.world i).percept st₁)).2
        ((member j s).act m₂ ((family.world i).percept st₂)).2)

def ChannelSplit.chanProj {I : Interface} {family : WorldClass I} {C : Constituents I}
    {Seed : Type} {inSupport : Seed → Prop}
    (split : ChannelSplit family C Seed inSupport) (i : family.Index)
    (tr : Nat → (family.world i).State × I.Act) :
    (j : Fin split.k) →
      (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
      (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j) :=
  fun j =>
    (fun t => split.stateProj j i (tr t.val).1,
     fun t => split.actProj j (tr t.val).2)

def ChannelSplit.constituentChanProj {I : Interface} {family : WorldClass I} {C : Constituents I}
    {Seed : Type} {inSupport : Seed → Prop}
    (split : ChannelSplit family C Seed inSupport) (i : family.Index) (s : Seed) :
    (j : Fin split.k) →
      (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
      (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j) :=
  fun j =>
    (fun t => split.stateProj j i
        (traceOf (family.world i) (split.member j s) (family.start i) t.val).1,
     fun t => split.actProj j
        (traceOf (family.world i) (split.member j s) (family.start i) t.val).2)

def DetFactorized {I : Interface} (family : WorldClass I) (C : Constituents I)
    (Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop) : Prop :=
  ∃ (split : ChannelSplit family C Unit (fun _ => True))
    (JointGoal : (i : family.Index) →
      ((j : Fin split.k) →
        (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
        (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j)) → Prop),
    (∀ i tr,
      ValidTraceWithinAct (family.world i) (family.start i) (split.AdmissibleAct i)
        split.splitHorizon split.includeTerminalAct tr →
      JointGoal i (split.chanProj i tr) → Goal i tr) ∧
    (∀ i, JointGoal i (split.constituentChanProj i ()))

def HighProbFactorized {I : Interface} (family : WorldClass I) (C : Constituents I)
    (Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop)
    (failBound : Rat) : Prop :=
  ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (split : ChannelSplit family C RivalSeed (fun s => s ∈ rivalDist.support))
    (JointGoal : (i : family.Index) →
      ((j : Fin split.k) →
        (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
        (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j)) → Prop),
    (∀ i tr,
      ValidTraceWithinAct (family.world i) (family.start i) (split.AdmissibleAct i)
        split.splitHorizon split.includeTerminalAct tr →
      JointGoal i (split.chanProj i tr) → Goal i tr) ∧
    (∀ i, rivalDist.failProb (fun s => ¬ JointGoal i (split.constituentChanProj i s)) ≤ failBound)

def RegretFactorized {I : Interface} (family : WorldClass I) (C : Constituents I)
    (regret : (i : family.Index) → (h : Nat) → (Nat → (family.world i).State × I.Act) → Rat)
    (minHorizon maxHorizon : Nat) (bound : Nat → Rat) : Prop :=
  ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (split : ChannelSplit family C RivalSeed (fun s => s ∈ rivalDist.support))
    (jointRegret : (i : family.Index) → (h : Nat) →
      ((j : Fin split.k) →
        (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
        (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j)) → Rat),
    (∀ i h tr, minHorizon ≤ h → h ≤ maxHorizon →
      ValidTraceWithinAct (family.world i) (family.start i) (split.AdmissibleAct i)
        split.splitHorizon split.includeTerminalAct tr →
      regret i h tr ≤ jointRegret i h (split.chanProj i tr)) ∧
    (∀ i h, minHorizon ≤ h → h ≤ maxHorizon →
      rivalDist.expect (fun s => jointRegret i h (split.constituentChanProj i s)) ≤ bound h)

def GoalWellFormed {I : Interface} (family : WorldClass I) (horizon : Nat)
    (Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop) : Prop :=
  (∀ i tr₁ tr₂, (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → Goal i tr₁ → Goal i tr₂) ∧
  (∀ (first second : family.Index) (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ tr : Nat → (family.world first).State × I.Act,
      Goal first tr → Goal second (hw ▸ tr))

def HighProbSliceMeets {I : Interface} {family : WorldClass I} {C : Constituents I}
    (slice : HighProbSlice I family C) : Prop :=
  ∀ i, slice.dist.failProb (fun s =>
    ¬ slice.Goal i (traceOf (family.world i) (slice.candidate.agent s) (family.start i))) ≤
      slice.failBound

def HighProbSliceBeatsRivals {I : Interface} (scope : Scope) (family : WorldClass I)
    (requirePerceiving : Bool) (C : Constituents I) (slice : HighProbSlice I family C) : Prop :=
  ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : RivalSeed → Agent I),
    (∀ s, s ∈ rivalDist.support →
      IsActiveRival scope family slice.envelope slice.cutoff slice.freezeWindow
        requirePerceiving slice.publicSolvers C slice.naiveWiring (rival s)) →
    ¬ (∀ i, rivalDist.failProb (fun s =>
      ¬ slice.Goal i (traceOf (family.world i) (rival s) (family.start i))) ≤ slice.failBound)

def HighProbSliceNonDecomposable {I : Interface} (family : WorldClass I)
    (C : Constituents I) (slice : HighProbSlice I family C) : Prop :=
  ¬ (∀ i : family.Index,
    ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (cover : RivalSeed → Agent I),
      (∀ s, s ∈ rivalDist.support → ∃ c : C.Id, cover s = C.agent c) ∧
      rivalDist.failProb (fun s =>
        ¬ slice.Goal i (traceOf (family.world i) (cover s) (family.start i))) ≤ slice.failBound)

def HighProbSliceJointNonInterfering {I : Interface} (family : WorldClass I)
    {C : Constituents I} (slice : HighProbSlice I family C) : Prop :=
  ∀ (π : Bijection I.Act) (σ : I.ObsRelabel) (i : family.Index),
    slice.dist.failProb (fun s =>
      ¬ slice.Goal i (jointTrace π σ (family.world i) (slice.candidate.agent s) (family.start i))) ≤
        slice.failBound

def OuterClosedLoop (w : Evaluation) : Prop :=
  ∀ (i : w.family.Index) (A : Agent w.iface) (s : (w.family.world i).State) (m : A.Memory),
    w.harnessStep i A s m = closedLoopStep (w.family.world i) A s m

def outerClosedLoop : Clause Evaluation :=
  ⟨"evaluation runs every agent through the outer closed loop with zero internal store-overwrite \
    hooks", OuterClosedLoop⟩

def cutoffBeforeHorizon : Clause Evaluation :=
  ⟨"every active regime slice has a strictly positive cutoff before its horizon", fun w =>
    match w.regime with
    | .deterministic task => 0 < task.cutoff ∧ task.cutoff < task.horizon
    | .highProb slice => 0 < slice.cutoff ∧ slice.cutoff < slice.horizon
    | .pacHighProb pac =>
      ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
        0 < (pac.slice δ hPos hLe).cutoff ∧
          (pac.slice δ hPos hLe).cutoff < (pac.slice δ hPos hLe).horizon
    | .expectedRegret task =>
      0 < task.cutoff ∧ task.cutoff < task.maxHorizon ∧ task.minHorizon ≤ task.maxHorizon⟩

def regimeWellFormed : Clause Evaluation :=
  ⟨"the declared regime has valid parameters, nonnegative regret where applicable, and \
    prefix-bounded world-consistent goals", fun w =>
    match w.regime with
    | .deterministic task =>
      Nonempty task.Seed ∧ GoalWellFormed w.family task.horizon task.Goal
    | .highProb slice =>
      0 < slice.failBound ∧ slice.failBound < 1 ∧
        GoalWellFormed w.family slice.horizon slice.Goal
    | .pacHighProb pac =>
      0 < pac.maxFailBound ∧ pac.maxFailBound < 1 ∧
        ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
          (pac.slice δ hPos hLe).failBound = δ ∧
            GoalWellFormed w.family (pac.slice δ hPos hLe).horizon (pac.slice δ hPos hLe).Goal
    | .expectedRegret task =>
      (∀ i h tr, 0 ≤ task.regret i h tr) ∧
      (∀ i h, task.minHorizon ≤ h → ∀ tr₁ tr₂, (∀ t, t ≤ h → tr₁ t = tr₂ t) →
        task.regret i h tr₁ = task.regret i h tr₂) ∧
      (∀ (first second : w.family.Index) (hw : w.family.world first = w.family.world second),
        hw ▸ w.family.start first = w.family.start second →
        ∀ (h : Nat) (tr : Nat → (w.family.world first).State × w.iface.Act),
          task.regret second h (hw ▸ tr) = task.regret first h tr)⟩

def candidateWithinEnvelope : Clause Evaluation :=
  ⟨"for every seed of the declared regime, the candidate fits within the contract's codec memory \
    envelope and per-step work bound", fun w =>
    match w.regime with
    | .deterministic task =>
      ∀ s, CodecWithin task.envelope (task.candidate.agent s) ∧
        ∀ m p, task.candidate.stepWork s m p ≤ task.envelope.maxWorkPerStep
    | .highProb slice =>
      ∀ s, CodecWithin slice.envelope (slice.candidate.agent s) ∧
        ∀ m p, slice.candidate.stepWork s m p ≤ slice.envelope.maxWorkPerStep
    | .pacHighProb pac =>
      ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
        let slice := pac.slice δ hPos hLe
        ∀ s, CodecWithin slice.envelope (slice.candidate.agent s) ∧
          ∀ m p, slice.candidate.stepWork s m p ≤ slice.envelope.maxWorkPerStep
    | .expectedRegret task =>
      ∀ s, CodecWithin task.envelope (task.candidate.agent s) ∧
        ∀ m p, task.candidate.stepWork s m p ≤ task.envelope.maxWorkPerStep⟩

def candidateMeetsTask : Clause Evaluation :=
  ⟨"the candidate meets the task across every world of the class in its declared regime", fun w =>
    match w.regime with
    | .deterministic task =>
      ∀ s i, task.Goal i (traceOf (w.family.world i) (task.candidate.agent s) (w.family.start i))
    | .highProb slice => HighProbSliceMeets slice
    | .pacHighProb pac =>
      ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
        HighProbSliceMeets (pac.slice δ hPos hLe)
    | .expectedRegret task =>
      ∀ i h, task.minHorizon ≤ h →
        task.dist.expect (fun s =>
          task.regret i h (traceOf (w.family.world i) (task.candidate.agent s) (w.family.start i))) ≤
            task.bound h⟩

def BeatsExternalRivals (w : Evaluation) : Prop :=
  match w.regime with
  | .deterministic task =>
    ∀ rival,
      IsActiveRival w.scope w.family task.envelope task.cutoff task.freezeWindow
        w.requirePerceiving task.publicSolvers w.constituents task.naiveWiring rival →
      ∃ i, ¬ task.Goal i (traceOf (w.family.world i) rival (w.family.start i))
  | .highProb slice =>
    HighProbSliceBeatsRivals w.scope w.family w.requirePerceiving w.constituents slice
  | .pacHighProb pac =>
    ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
      HighProbSliceBeatsRivals w.scope w.family w.requirePerceiving w.constituents
        (pac.slice δ hPos hLe)
  | .expectedRegret task =>
    ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : RivalSeed → Agent w.iface),
      (∀ s, s ∈ rivalDist.support →
        IsActiveRival w.scope w.family task.envelope task.cutoff task.freezeWindow
          w.requirePerceiving task.publicSolvers w.constituents task.naiveWiring (rival s)) →
      ¬ (∀ i h, task.minHorizon ≤ h → h ≤ task.maxHorizon →
        rivalDist.expect (fun s =>
          task.regret i h (traceOf (w.family.world i) (rival s) (w.family.start i))) ≤
            task.bound h)

def beatsExternalRivals : Clause Evaluation :=
  ⟨"every contract-owned external rival, and in stochastic regimes every cross-class union rival \
    mixture over arbitrary finite seed distributions, fails to meet the task", BeatsExternalRivals⟩

def compositionalBaselinesDistinct : Clause Evaluation :=
  ⟨"in compositional scope, the contract supplies at least two behaviorally distinct constituents \
    and an admissible extensional naive wiring genuinely depending on at least two behaviorally \
    distinct constituents", fun w =>
    w.scope = .compositional →
      match w.regime with
      | .deterministic task =>
        HasDistinctConstituents w.family task.horizon w.constituents ∧
          NaiveWiringCoversDistinct w.family task.horizon task.envelope task.naiveWiring
      | .highProb slice =>
        HasDistinctConstituents w.family slice.horizon w.constituents ∧
          NaiveWiringCoversDistinct w.family slice.horizon slice.envelope slice.naiveWiring
      | .pacHighProb pac =>
        ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
          let slice := pac.slice δ hPos hLe
          HasDistinctConstituents w.family slice.horizon w.constituents ∧
            NaiveWiringCoversDistinct w.family slice.horizon slice.envelope slice.naiveWiring
      | .expectedRegret task =>
        HasDistinctConstituents w.family task.maxHorizon w.constituents ∧
          NaiveWiringCoversDistinct w.family task.maxHorizon task.envelope task.naiveWiring⟩

def compositionalNonDecomposable : Clause Evaluation :=
  ⟨"in compositional scope, the task admits no per-world disjoint-union cover by constituents",
    fun w =>
    w.scope = .compositional →
      match w.regime with
      | .deterministic task =>
        ¬ ∃ cover : w.family.Index → w.constituents.Id,
          ∀ i, task.Goal i (traceOf (w.family.world i) (w.constituents.agent (cover i))
            (w.family.start i))
      | .highProb slice => HighProbSliceNonDecomposable w.family w.constituents slice
      | .pacHighProb pac =>
        ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
          HighProbSliceNonDecomposable w.family w.constituents (pac.slice δ hPos hLe)
      | .expectedRegret task =>
        ¬ (∀ i : w.family.Index,
          ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (cover : RivalSeed → Agent w.iface),
            (∀ s, s ∈ rivalDist.support → ∃ c : w.constituents.Id, cover s = w.constituents.agent c) ∧
            ∀ h, task.minHorizon ≤ h → h ≤ task.maxHorizon →
              rivalDist.expect (fun s =>
                task.regret i h (traceOf (w.family.world i) (cover s) (w.family.start i))) ≤
                  task.bound h)⟩

def compositionalNonFactorized : Clause Evaluation :=
  ⟨"in compositional scope, the task admits no reachable admissible-action parallel-channel \
    factorization over constituents", fun w =>
    w.scope = .compositional →
      match w.regime with
      | .deterministic task => ¬ DetFactorized w.family w.constituents task.Goal
      | .highProb slice => ¬ HighProbFactorized w.family w.constituents slice.Goal slice.failBound
      | .pacHighProb pac =>
        ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
          let slice := pac.slice δ hPos hLe
          ¬ HighProbFactorized w.family w.constituents slice.Goal slice.failBound
      | .expectedRegret task =>
        ¬ RegretFactorized w.family w.constituents task.regret task.minHorizon task.maxHorizon
          task.bound⟩

def jointNonInterference : Clause Evaluation :=
  ⟨"the candidate satisfies joint action-permutation and observation-relabeling non-interference \
    across the class", fun w =>
    match w.regime with
    | .deterministic task =>
      ∀ (π : Bijection w.iface.Act) (σ : w.iface.ObsRelabel) (s : task.Seed) (i : w.family.Index),
        task.Goal i (jointTrace π σ (w.family.world i) (task.candidate.agent s) (w.family.start i))
    | .highProb slice => HighProbSliceJointNonInterfering w.family slice
    | .pacHighProb pac =>
      ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
        HighProbSliceJointNonInterfering w.family (pac.slice δ hPos hLe)
    | .expectedRegret task =>
      ∀ (π : Bijection w.iface.Act) (σ : w.iface.ObsRelabel) (i : w.family.Index) (h : Nat),
        task.minHorizon ≤ h →
        task.dist.expect (fun s =>
          task.regret i h
            (jointTrace π σ (w.family.world i) (task.candidate.agent s) (w.family.start i))) ≤
              task.bound h⟩

abbrev EnvelopeAgent : Type 1 :=
  (I : Interface) × ResourceEnvelope × Agent I

abbrev EvalAgent : Type 1 :=
  (w : Evaluation) × Agent w.iface

def frame2 : IntentRecord Evaluation where
  shape := .value _
  dom := []
  props := [outerClosedLoop, cutoffBeforeHorizon, regimeWellFormed, candidateWithinEnvelope,
    candidateMeetsTask, beatsExternalRivals, compositionalBaselinesDistinct,
    compositionalNonDecomposable, compositionalNonFactorized, jointNonInterference]
  vocab := [
    ⟨"evaluation uses the outer closed loop", Evaluation, OuterClosedLoop⟩,
    ⟨"agent fits the contract codec memory envelope", EnvelopeAgent,
      fun c => CodecWithin c.2.1 c.2.2⟩,
    ⟨"agent is experience-free", EvalAgent, fun c => ExperienceFree c.2⟩,
    ⟨"agent is reactive", EvalAgent, fun c => Reactive c.2⟩,
    ⟨"agent runs as reward/signal-only on the class", EvalAgent,
      fun c => RunsAsRewardOnly c.1.family c.2⟩,
    ⟨"agent is an uncoupled constituent router", EvalAgent,
      fun c => IsUncoupledRouter c.1.constituents c.2⟩]

theorem frame2_meets {w : Evaluation} :
    frame2.Meets w ↔
      outerClosedLoop.holds w ∧ cutoffBeforeHorizon.holds w ∧ regimeWellFormed.holds w ∧
        candidateWithinEnvelope.holds w ∧ candidateMeetsTask.holds w ∧
          beatsExternalRivals.holds w ∧ compositionalBaselinesDistinct.holds w ∧
            compositionalNonDecomposable.holds w ∧ compositionalNonFactorized.holds w ∧
              jointNonInterference.holds w := by
  constructor
  · intro hm
    have h := hm.2
    exact ⟨h _ (by simp [frame2]), h _ (by simp [frame2]), h _ (by simp [frame2]),
      h _ (by simp [frame2]), h _ (by simp [frame2]), h _ (by simp [frame2]),
      h _ (by simp [frame2]), h _ (by simp [frame2]), h _ (by simp [frame2]),
      h _ (by simp [frame2])⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨(fun d hd => nomatch hd), fun p hp => ?_⟩
    simp only [frame2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10

end AcornVerif.Intent.Frame2
