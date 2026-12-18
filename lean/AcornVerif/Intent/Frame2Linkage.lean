module

public import AcornVerif.Intent.Frame2
public import AcornContractsVerif.Targets.TrackBRung

@[expose] public section

namespace AcornVerif.Intent.Frame2.Linkage

open Acorn Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.Intent.Frame2

def toActionPerm {p : PolyInterface} (π : AcornVerif.Intent.Frame2.Bijection (PolyAction p)) :
    ActionPerm p.maxActions.word.toNat where
  toFun := π.toFun
  invFun := π.invFun
  left_inv := π.leftInv
  right_inv := π.rightInv

def ofActionPerm {p : PolyInterface} (π : ActionPerm p.maxActions.word.toNat) :
    AcornVerif.Intent.Frame2.Bijection (PolyAction p) where
  toFun := π.toFun
  invFun := π.invFun
  leftInv := π.left_inv
  rightInv := π.right_inv

def ofPolyInterface (p : PolyInterface) : Interface where
  Obs := StructuredObs p.maxTokens p.maxScalars
  Mask := ActionMask p.maxActions
  Act := PolyAction p
  Reward := Binary32
  Signal := Vector Binary32 p.signalCount
  legal := PolyAction.Legal
  permuteMask π m := permuteActionMask (toActionPerm π) m
  permuteMaskId m := permuteActionMask_id m
  permuteMaskLegal π m a := permuteActionMask_legal_iff (iface := p) (toActionPerm π) m a
  ObsRelabel := PolyObsRelabel p
  idRelabel := PolyObsRelabel.id p
  invRelabel := PolyObsRelabel.symm
  relabelObs := relabelStructuredObs
  relabelSignal σ v := Vector.ofFn fun i => v[σ.signalPerm.invFun i]
  relabelObsId o := by
    have h := relabelPolyPercept_id (iface := p)
      ⟨o, ActionMask.all p.maxActions, Binary32.zero,
        Vector.replicate p.signalCount Binary32.zero⟩
    exact congrArg PolyPercept.obs h
  relabelObsLeft σ o := by
    have h := relabelPolyPercept_symm_left (iface := p) σ
      ⟨o, ActionMask.all p.maxActions, Binary32.zero,
        Vector.replicate p.signalCount Binary32.zero⟩
    exact congrArg PolyPercept.obs h
  relabelObsRight σ o := by
    have h := relabelPolyPercept_symm_right (iface := p) σ
      ⟨o, ActionMask.all p.maxActions, Binary32.zero,
        Vector.replicate p.signalCount Binary32.zero⟩
    exact congrArg PolyPercept.obs h
  relabelSignalId s := by
    apply Vector.ext
    intro i hi
    simp [PolyObsRelabel.id, ActionPerm.id]
  relabelSignalLeft σ s := by
    apply Vector.ext
    intro i hi
    simp [PolyObsRelabel.symm, ActionPerm.symm, σ.signalPerm.left_inv]
  relabelSignalRight σ s := by
    apply Vector.ext
    intro i hi
    simp [PolyObsRelabel.symm, ActionPerm.symm, σ.signalPerm.right_inv]

def ofPolyPercept {p : PolyInterface} (x : PolyPercept p) : Percept (ofPolyInterface p) where
  obs := x.obs
  available := x.available
  reward := x.reward
  signals := x.signals

def toPolyPercept {p : PolyInterface} (x : Percept (ofPolyInterface p)) : PolyPercept p where
  obs := x.obs
  available := x.available
  reward := x.reward
  signals := x.signals

theorem toPolyPercept_ofPolyPercept {p : PolyInterface} (x : PolyPercept p) :
    toPolyPercept (ofPolyPercept x) = x := by
  cases x
  rfl

theorem ofPolyPercept_toPolyPercept {p : PolyInterface} (x : Percept (ofPolyInterface p)) :
    ofPolyPercept (toPolyPercept x) = x := by
  cases x
  rfl

def ofPolyWorld {p : PolyInterface} (W : PolyWorld p) : World (ofPolyInterface p) where
  State := W.State
  percept s := ofPolyPercept (W.percept s)
  step := W.step

def toPolyWorld {p : PolyInterface} (W : World (ofPolyInterface p)) : PolyWorld p where
  State := W.State
  step := W.step
  percept s := toPolyPercept (W.percept s)

theorem toPolyWorld_ofPolyWorld {p : PolyInterface} (W : PolyWorld p) :
    toPolyWorld (ofPolyWorld W) = W := by
  cases W
  rfl

def ofPolyWorldClass {p : PolyInterface} (family : PolyWorldClass p) :
    WorldClass (ofPolyInterface p) where
  Index := family.Index
  world i := ofPolyWorld (family.world i)
  start := family.start

def ofPolyAgent {p : PolyInterface} (A : PolyAgent p) : Agent (ofPolyInterface p) where
  Memory := A.Memory
  initial := A.initial
  act m perc := A.act m (toPolyPercept perc)
  legal m perc := A.legal m (toPolyPercept perc)

def toPolyAgent {p : PolyInterface} (A : Agent (ofPolyInterface p)) : PolyAgent p where
  Memory := A.Memory
  initial := A.initial
  act m perc := A.act m (ofPolyPercept perc)
  legal m perc := A.legal m (ofPolyPercept perc)

theorem toPolyAgent_ofPolyAgent {p : PolyInterface} (A : PolyAgent p) :
    toPolyAgent (ofPolyAgent A) = A := by
  cases A
  rfl

theorem ofPolyAgent_toPolyAgent {p : PolyInterface} (A : Agent (ofPolyInterface p)) :
    ofPolyAgent (toPolyAgent A) = A := by
  cases A
  rfl

def ofFrame2Scope : Frame2Scope → Scope
  | .compositional => .compositional
  | .monolithicTrackB => .monolithicTrackB

theorem run_ofPolyWorld_eq_loop {p : PolyInterface} (W : PolyWorld p)
    (A : Agent (ofPolyInterface p)) (s₀ : W.State) :
    ∀ t, run (ofPolyWorld W) A s₀ t = PolyKernel.loop W (toPolyAgent A) s₀ t
  | 0 => rfl
  | t + 1 => by
    change closedLoopStep (ofPolyWorld W) A
      (run (ofPolyWorld W) A s₀ t).1 (run (ofPolyWorld W) A s₀ t).2 =
      PolyKernel.interact W (toPolyAgent A) (PolyKernel.loop W (toPolyAgent A) s₀ t)
    rw [run_ofPolyWorld_eq_loop W A s₀ t]
    rfl

theorem traceOf_ofPolyWorld_eq_polyTraceOf_at {p : PolyInterface} (W : PolyWorld p)
    (A : Agent (ofPolyInterface p)) (s₀ : W.State) (t : ℕ) :
    traceOf (ofPolyWorld W) A s₀ t = polyTraceOf W (toPolyAgent A) s₀ t := by
  simp only [traceOf, stateAt, actionAt, memoryAt, polyTraceOf, PolyKernel.stateAt,
    PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt, run_ofPolyWorld_eq_loop]
  rfl

theorem traceOf_ofPolyWorld_eq_polyTraceOf {p : PolyInterface} (W : PolyWorld p)
    (A : Agent (ofPolyInterface p)) (s₀ : W.State) :
    traceOf (ofPolyWorld W) A s₀ = polyTraceOf W (toPolyAgent A) s₀ :=
  funext fun t => traceOf_ofPolyWorld_eq_polyTraceOf_at W A s₀ t

theorem traceOf_ofPolyAgent_eq_polyTraceOf {p : PolyInterface} (W : PolyWorld p)
    (A : PolyAgent p) (s₀ : W.State) :
    traceOf (ofPolyWorld W) (ofPolyAgent A) s₀ = polyTraceOf W A s₀ := by
  rw [traceOf_ofPolyWorld_eq_polyTraceOf, toPolyAgent_ofPolyAgent]

theorem driven_eq_polyDriven {p : PolyInterface} (A : Agent (ofPolyInterface p))
    (ps : ℕ → PolyPercept p) :
    ∀ t, driven A (fun k => ofPolyPercept (ps k)) t = PolyKernel.driven (toPolyAgent A) ps t
  | 0 => rfl
  | t + 1 => by
    change (A.act (driven A (fun k => ofPolyPercept (ps k)) t) (ofPolyPercept (ps t))).2 =
      ((toPolyAgent A).act (PolyKernel.driven (toPolyAgent A) ps t) (ps t)).2
    rw [driven_eq_polyDriven A ps t]
    rfl

theorem response_eq_polyResponse {p : PolyInterface} (A : Agent (ofPolyInterface p))
    (ps : ℕ → PolyPercept p) (t : ℕ) :
    response A (fun k => ofPolyPercept (ps k)) t = PolyKernel.response (toPolyAgent A) ps t := by
  simp only [response, PolyKernel.response, driven_eq_polyDriven]
  rfl

theorem run_joint_eq_polyLoop {p : PolyInterface}
    (π : AcornVerif.Intent.Frame2.Bijection (PolyAction p)) (σ : PolyObsRelabel p)
    (W : PolyWorld p) (A : PolyAgent p) (s₀ : W.State) :
    ∀ t, run (permuteWorld π (relabelWorld σ (ofPolyWorld W))) (ofPolyAgent A) s₀ t =
      PolyKernel.loop (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ W)) A s₀ t
  | 0 => rfl
  | t + 1 => by
    change closedLoopStep (permuteWorld π (relabelWorld σ (ofPolyWorld W))) (ofPolyAgent A)
      (run (permuteWorld π (relabelWorld σ (ofPolyWorld W))) (ofPolyAgent A) s₀ t).1
      (run (permuteWorld π (relabelWorld σ (ofPolyWorld W))) (ofPolyAgent A) s₀ t).2 =
      PolyKernel.interact (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ W)) A
        (PolyKernel.loop (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ W)) A s₀ t)
    rw [run_joint_eq_polyLoop π σ W A s₀ t]
    rfl

theorem jointTrace_ofPolyWorld_eq {p : PolyInterface}
    (π : AcornVerif.Intent.Frame2.Bijection (PolyAction p)) (σ : PolyObsRelabel p)
    (W : PolyWorld p) (A : PolyAgent p) (s₀ : W.State) (t : ℕ) :
    jointTrace π σ (ofPolyWorld W) (ofPolyAgent A) s₀ t =
      (PolyKernel.stateAt
          (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ W)) A s₀ t,
       (toActionPerm π).invFun
         (PolyKernel.actionAt
           (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ W)) A s₀ t)) := by
  simp only [jointTrace, stateAt, actionAt, memoryAt, PolyKernel.stateAt, PolyKernel.actionAt,
    PolyKernel.memoryAt, PolyKernel.perceptAt, run_joint_eq_polyLoop]
  rfl

theorem codecWithin_iff_polyCodecWithin {p : PolyInterface} (env : ResourceEnvelope)
    (A : Agent (ofPolyInterface p)) :
    CodecWithin env A ↔
      PolyCodecWithin (toPolyAgent A) env.maxBytes env.maxEncodeWork env.maxDecodeWork
        env.maxMemoryBytes := by
  constructor
  · intro ⟨c, hB, hE, hD, hM, hBM⟩
    let fmt : Checkpoint.Format A.Memory :=
      { encode := c.encode
        decode := c.decode }
    have hExact : fmt.Exact := ⟨c.roundtrip, c.canonical⟩
    let codec : ExactCodec (toPolyAgent A).Memory Unit :=
      { format := fmt
        exact := hExact
        budget :=
          { maxBytes := c.maxBytes
            encodeWorkBound := c.encodeWork
            decodeWorkBound := c.decodeWork
            memoryBoundBytes := c.memoryBoundBytes }
        encodedBounded := c.bounded
        encodeCosted := fun m => CostedWith.pure (c.encode m)
        decodeCosted := fun bs => CostedWith.pure (c.decode bs)
        encodeMatches := fun m => CostedWith.pure_val (c.encode m)
        decodeMatches := fun bs => CostedWith.pure_val (c.decode bs)
        encodeWork := fun _ => 0
        decodeWork := fun _ => 0
        encodeWithin := fun κ m => CostedWith.pure_within (c.encode m) κ
        decodeWithin := fun κ bs => CostedWith.pure_within (c.decode bs) κ
        encodeUnitBound := Nat.zero_le _
        decodeUnitBound := Nat.zero_le _ }
    exact ⟨Unit, codec, hB, hE, hD, hM, hBM⟩
  · intro ⟨_, codec, hB, hE, hD, hM, hBM⟩
    let c : MemoryCodec A.Memory :=
      { encode := codec.format.encode
        decode := codec.format.decode
        maxBytes := codec.budget.maxBytes
        encodeWork := codec.budget.encodeWorkBound
        decodeWork := codec.budget.decodeWorkBound
        memoryBoundBytes := codec.budget.memoryBoundBytes
        roundtrip := codec.exact.lawful
        canonical := codec.exact.canonical
        bounded := codec.encodedBounded }
    exact ⟨c, hB, hE, hD, hM, hBM⟩

private theorem list_map_sum_eq_multiset_sum {α : Type} (l : List α) (f : α → ℚ) :
    (l.map f).sum = ((l : Multiset α).map f).sum := by
  rw [Multiset.map_coe, Multiset.sum_coe]

noncomputable def multisetRep {α : Type} (s : Multiset α) : List α :=
  Classical.choose (Quot.exists_rep s)

theorem multisetRep_coe {α : Type} (s : Multiset α) :
    (multisetRep s : Multiset α) = s :=
  Classical.choose_spec (Quot.exists_rep s)

noncomputable def ofFrame2SeedDist {Seed : Type} (d : AcornVerif.Frame2.SeedDist Seed) :
    AcornVerif.Intent.Frame2.SeedDist Seed where
  support := multisetRep d.support.val
  nodup := by
    have hEq := multisetRep_coe d.support.val
    have hNd : (multisetRep d.support.val : Multiset Seed).Nodup := hEq.symm ▸ d.support.nodup
    exact Multiset.coe_nodup.mp hNd
  weight := d.weight
  nonneg s hs := by
    have hEq := multisetRep_coe d.support.val
    have hMem : s ∈ d.support := by
      change s ∈ d.support.val
      rw [← hEq]
      exact Multiset.mem_coe.mpr hs
    exact d.nonneg s hMem
  sumOne := by
    have hEq := multisetRep_coe d.support.val
    rw [list_map_sum_eq_multiset_sum, hEq]
    exact d.sum_one

def toFrame2SeedDist {Seed : Type} (d : AcornVerif.Intent.Frame2.SeedDist Seed) :
    AcornVerif.Frame2.SeedDist Seed where
  support := ⟨↑d.support, Multiset.coe_nodup.mpr d.nodup⟩
  weight := d.weight
  nonneg s hs := d.nonneg s (Multiset.mem_coe.mp hs)
  sum_one := by
    change ((d.support : Multiset Seed).map d.weight).sum = 1
    rw [← list_map_sum_eq_multiset_sum]
    exact d.sumOne

theorem mem_toFrame2SeedDist_iff {Seed : Type} (d : AcornVerif.Intent.Frame2.SeedDist Seed)
    (s : Seed) : s ∈ (toFrame2SeedDist d).support ↔ s ∈ d.support :=
  Multiset.mem_coe

theorem mem_ofFrame2SeedDist_iff {Seed : Type} (d : AcornVerif.Frame2.SeedDist Seed)
    (s : Seed) : s ∈ (ofFrame2SeedDist d).support ↔ s ∈ d.support := by
  have h1 : s ∈ (multisetRep d.support.val : Multiset Seed) ↔ s ∈ d.support.val := by
    rw [multisetRep_coe]
  exact Multiset.mem_coe.symm.trans h1

theorem toFrame2SeedDist_expect {Seed : Type} (d : AcornVerif.Intent.Frame2.SeedDist Seed)
    (f : Seed → ℚ) :
    (toFrame2SeedDist d).expect f = d.expect f := by
  unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Intent.Frame2.SeedDist.expect
  change ((d.support : Multiset Seed).map fun s => d.weight s * f s).sum = _
  rw [← list_map_sum_eq_multiset_sum]

theorem ofFrame2SeedDist_expect {Seed : Type} (d : AcornVerif.Frame2.SeedDist Seed)
    (f : Seed → ℚ) :
    (ofFrame2SeedDist d).expect f = d.expect f := by
  unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Intent.Frame2.SeedDist.expect
  have hEq := multisetRep_coe d.support.val
  change ((multisetRep d.support.val).map fun s => d.weight s * f s).sum = _
  rw [list_map_sum_eq_multiset_sum, hEq]
  rfl

private theorem list_filter_sum_eq_ite_sum {α : Type} (l : List α) (P : α → Prop)
    [DecidablePred P] (w : α → ℚ) :
    ((l.filter (fun x => decide (P x))).map w).sum =
      (l.map fun x => if P x then w x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : P a <;> simp [h, ih]

theorem toFrame2SeedDist_failProb {Seed : Type} (d : AcornVerif.Intent.Frame2.SeedDist Seed)
    (Bad : Seed → Prop) :
    (toFrame2SeedDist d).failProb Bad = d.failProb Bad := by
  unfold AcornVerif.Frame2.SeedDist.failProb AcornVerif.Intent.Frame2.SeedDist.failProb
  let := Classical.propDecidable
  have hFilt : ((toFrame2SeedDist d).support.filter Bad).val =
      ((d.support.filter fun x => decide (Bad x)) : Multiset Seed) := by
    change Multiset.filter Bad (d.support : Multiset Seed) = _
    rw [Multiset.filter_coe]
  change (((toFrame2SeedDist d).support.filter Bad).val.map d.weight).sum = _
  rw [hFilt, ← list_map_sum_eq_multiset_sum, list_filter_sum_eq_ite_sum]

theorem ofFrame2SeedDist_failProb {Seed : Type} (d : AcornVerif.Frame2.SeedDist Seed)
    (Bad : Seed → Prop) :
    (ofFrame2SeedDist d).failProb Bad = d.failProb Bad := by
  unfold AcornVerif.Frame2.SeedDist.failProb AcornVerif.Intent.Frame2.SeedDist.failProb
  let := Classical.propDecidable
  have hEq := multisetRep_coe d.support.val
  change ((multisetRep d.support.val).map fun s => if Bad s then d.weight s else 0).sum = _
  rw [← list_filter_sum_eq_ite_sum, list_map_sum_eq_multiset_sum]
  change ((Multiset.filter Bad (multisetRep d.support.val : Multiset Seed)).map d.weight).sum = _
  rw [hEq]
  rfl

def ofPolyPublicSolvers {p : PolyInterface} {Within : PolyAgent p → Prop}
    (ps : PolyPublicSolverClass p Within) : PublicSolvers (ofPolyInterface p) where
  Params := ps.Params
  Admissible := ps.Admissible
  solver x := ofPolyAgent (ps.solver x)

def ofPolyConstituents {p : PolyInterface} (C : PolyUncomposedConstituents p) :
    Constituents (ofPolyInterface p) where
  Id := C.ConstituentId
  agent c := ofPolyAgent (C.agent c)

def ofPolyNaiveWiring {p : PolyInterface} {Within : PolyAgent p → Prop}
    {C : PolyUncomposedConstituents p} (W : PolySoundNaiveWiring p Within C) :
    NaiveWiring (ofPolyInterface p) (ofPolyConstituents C) where
  Params := W.Params
  Admissible := W.Admissible
  members := W.members
  wire x f := ofPolyAgent (W.wire x fun c hc => toPolyAgent (f c hc))

theorem ofPolyNaiveWiring_wired {p : PolyInterface} {Within : PolyAgent p → Prop}
    {C : PolyUncomposedConstituents p} (W : PolySoundNaiveWiring p Within C) (x : W.Params) :
    (ofPolyNaiveWiring W).wired x = ofPolyAgent (W.wired x) := by
  change ofPolyAgent (W.wire x fun c _ => toPolyAgent (ofPolyAgent (C.agent c))) =
    ofPolyAgent (W.wire x fun c _ => C.agent c)
  congr 2

theorem ofPolyNaiveWiring_subst {p : PolyInterface} {Within : PolyAgent p → Prop}
    {C : PolyUncomposedConstituents p} (W : PolySoundNaiveWiring p Within C) (x : W.Params)
    (c : C.ConstituentId) (alt : PolyAgent p) :
    (ofPolyNaiveWiring W).wire x
        (substConstituent ((ofPolyNaiveWiring W).members x) c (ofPolyAgent alt)) =
      ofPolyAgent (W.wire x (polySubstConstituent (W.members x) c alt)) := by
  change ofPolyAgent (W.wire x fun c' hc' =>
      toPolyAgent (substConstituent (C := ofPolyConstituents C) (W.members x) c
        (ofPolyAgent alt) c' hc')) =
    ofPolyAgent (W.wire x (polySubstConstituent (W.members x) c alt))
  congr 2
  funext c' hc'
  unfold substConstituent polySubstConstituent ofPolyConstituents
  by_cases hEq : c' = c
  · simp only [hEq, ite_true, toPolyAgent_ofPolyAgent]
  · simp only [hEq, ite_false, toPolyAgent_ofPolyAgent]

private theorem polyWorld_eq_of_ofPolyWorld_eq {p : PolyInterface} {W₁ W₂ : PolyWorld p}
    (hw : ofPolyWorld W₁ = ofPolyWorld W₂) : W₁ = W₂ := by
  rw [← toPolyWorld_ofPolyWorld W₁, ← toPolyWorld_ofPolyWorld W₂, hw]

private theorem eq_rec_ofPolyWorld {p : PolyInterface} {W₁ W₂ : PolyWorld p}
    (hw : ofPolyWorld W₁ = ofPolyWorld W₂) (hw' : W₁ = W₂)
    (F : Type → Type) (x : F W₁.State) :
    Eq.rec (motive := fun (W : World (ofPolyInterface p)) _ => F W.State) x hw =
      Eq.rec (motive := fun (W : PolyWorld p) _ => F W.State) x hw' := by
  subst hw'
  rfl

private theorem ofPolyWorld_goalWellFormed {p : PolyInterface} (family : PolyWorldClass p)
    (horizon : ℕ) (Goal : (i : family.Index) → (ℕ → (family.world i).State × PolyAction p) → Prop)
    (hWithin : ∀ i tr₁ tr₂, (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → Goal i tr₁ → Goal i tr₂)
    (hSame : ∀ (first second : family.Index) (hw : family.world first = family.world second),
      hw ▸ family.start first = family.start second →
      ∀ tr : ℕ → (family.world first).State × PolyAction p, Goal first tr → Goal second (hw ▸ tr)) :
    GoalWellFormed (ofPolyWorldClass family) horizon Goal := by
  refine ⟨hWithin, fun first second hw hs tr hG => ?_⟩
  have hw' : family.world first = family.world second := polyWorld_eq_of_ofPolyWorld_eq hw
  have hsEq := eq_rec_ofPolyWorld hw hw' (fun S => S) (family.start first)
  have hTrEq := eq_rec_ofPolyWorld hw hw' (fun S => ℕ → S × PolyAction p) tr
  have hs' : hw' ▸ family.start first = family.start second := hsEq.symm.trans hs
  have hRes := hSame first second hw' hs' tr hG
  exact hTrEq.symm ▸ hRes

private theorem freezeWindowAt_trace_eq {p : PolyInterface} (W : PolyWorld p) (s₀ : W.State)
    (cut winLen : ℕ) (rival : Agent (ofPolyInterface p))
    (postPolicy : rival.Memory → ℕ → (Fin winLen → Option (Percept (ofPolyInterface p))) →
      Percept (ofPolyInterface p) → (ofPolyInterface p).Act)
    (postLegal : ∀ m later win curr,
      (ofPolyInterface p).legal curr.available (postPolicy m later win curr)) :
    let post' : (toPolyAgent rival).Memory → ℕ → (Fin winLen → Option (PolyPercept p)) →
        PolyPercept p → PolyAction p :=
      fun m later win curr =>
        postPolicy m later (fun i => (win i).map ofPolyPercept) (ofPolyPercept curr)
    let postLegal' : ∀ m later win curr,
        PolyAction.Legal curr.available (post' m later win curr) :=
      fun m later win curr => by
        have hL := postLegal m later (fun i => (win i).map ofPolyPercept) (ofPolyPercept curr)
        exact hL
    polyTraceOf W (polyFreezeWindowAt cut winLen (toPolyAgent rival) post' postLegal') s₀ =
      traceOf (ofPolyWorld W) (freezeWindowAt cut winLen rival postPolicy postLegal) s₀ := by
  intro post' postLegal'
  let mapWin : (Fin winLen → Option (PolyPercept p)) →
      (Fin winLen → Option (Percept (ofPolyInterface p))) :=
    fun win i => (win i).map ofPolyPercept
  let A1 := polyFreezeWindowAt cut winLen (toPolyAgent rival) post' postLegal'
  let A2 := freezeWindowAt cut winLen rival postPolicy postLegal
  have hLoop : ∀ t,
      (PolyKernel.loop W A1 s₀ t).1 = (run (ofPolyWorld W) A2 s₀ t).1 ∧
      (PolyKernel.loop W A1 s₀ t).2.1 = (run (ofPolyWorld W) A2 s₀ t).2.1 ∧
      (PolyKernel.loop W A1 s₀ t).2.2.1 = (run (ofPolyWorld W) A2 s₀ t).2.2.1 ∧
      mapWin (PolyKernel.loop W A1 s₀ t).2.2.2 = (run (ofPolyWorld W) A2 s₀ t).2.2.2 := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, rfl, rfl, funext fun _ => rfl⟩
    | succ t ih =>
      obtain ⟨hS, hC, hM, hW⟩ := ih
      change (PolyKernel.interact W A1 (PolyKernel.loop W A1 s₀ t)).1 =
          (closedLoopStep (ofPolyWorld W) A2
            (run (ofPolyWorld W) A2 s₀ t).1 (run (ofPolyWorld W) A2 s₀ t).2).1 ∧
        (PolyKernel.interact W A1 (PolyKernel.loop W A1 s₀ t)).2.1 =
          (closedLoopStep (ofPolyWorld W) A2
            (run (ofPolyWorld W) A2 s₀ t).1 (run (ofPolyWorld W) A2 s₀ t).2).2.1 ∧
        (PolyKernel.interact W A1 (PolyKernel.loop W A1 s₀ t)).2.2.1 =
          (closedLoopStep (ofPolyWorld W) A2
            (run (ofPolyWorld W) A2 s₀ t).1 (run (ofPolyWorld W) A2 s₀ t).2).2.2.1 ∧
        mapWin (PolyKernel.interact W A1 (PolyKernel.loop W A1 s₀ t)).2.2.2 =
          (closedLoopStep (ofPolyWorld W) A2
            (run (ofPolyWorld W) A2 s₀ t).1 (run (ofPolyWorld W) A2 s₀ t).2).2.2.2
      dsimp only [PolyKernel.interact, closedLoopStep]
      rw [hS]
      have hPair1 : (PolyKernel.loop W A1 s₀ t).2 =
          ((PolyKernel.loop W A1 s₀ t).2.1, (PolyKernel.loop W A1 s₀ t).2.2.1,
            (PolyKernel.loop W A1 s₀ t).2.2.2) := rfl
      have hPair2 : (run (ofPolyWorld W) A2 s₀ t).2 =
          ((run (ofPolyWorld W) A2 s₀ t).2.1, (run (ofPolyWorld W) A2 s₀ t).2.2.1,
            (run (ofPolyWorld W) A2 s₀ t).2.2.2) := rfl
      rw [hPair1, hPair2, hC, hM, ← hW]
      dsimp only [A1, A2, polyFreezeWindowAt, freezeWindowAt, ofPolyWorld, toPolyAgent, post']
      split
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, rfl, rfl, funext fun ⟨iv, _⟩ => ?_⟩
        dsimp only [mapWin]
        cases iv with
        | zero => rfl
        | succ k =>
          dsimp only
          split <;> rfl
  funext t
  obtain ⟨hS, hC, hM, hW⟩ := hLoop t
  apply Prod.ext hS
  change (A1.act (PolyKernel.loop W A1 s₀ t).2 (W.percept (PolyKernel.loop W A1 s₀ t).1)).1 =
    (A2.act (run (ofPolyWorld W) A2 s₀ t).2
      ((ofPolyWorld W).percept (run (ofPolyWorld W) A2 s₀ t).1)).1
  rw [hS]
  have hPair1 : (PolyKernel.loop W A1 s₀ t).2 =
      ((PolyKernel.loop W A1 s₀ t).2.1, (PolyKernel.loop W A1 s₀ t).2.2.1,
        (PolyKernel.loop W A1 s₀ t).2.2.2) := rfl
  have hPair2 : (run (ofPolyWorld W) A2 s₀ t).2 =
      ((run (ofPolyWorld W) A2 s₀ t).2.1, (run (ofPolyWorld W) A2 s₀ t).2.2.1,
        (run (ofPolyWorld W) A2 s₀ t).2.2.2) := rfl
  rw [hPair1, hPair2, hC, hM, ← hW]
  dsimp only [A1, A2, polyFreezeWindowAt, freezeWindowAt, ofPolyWorld, toPolyAgent, post']
  split <;> rfl

private theorem uncoupledRouter_trace_eq {p : PolyInterface} (C : PolyUncomposedConstituents p)
    (A : Agent (ofPolyInterface p)) (hR : IsUncoupledRouter (ofPolyConstituents C) A) :
    ∃ B : PolyAgent p, IsPolyConstituentUncoupledRouter C B ∧
      ∀ (W : PolyWorld p) (s₀ : W.State), polyTraceOf W B s₀ = traceOf (ofPolyWorld W) A s₀ := by
  rcases hR with ⟨k, member, ActChan, actProj, stepGate, combine, combineLegal, rfl⟩
  let stepGate' : Fin k → ℕ → PolyPercept p → Bool :=
    fun j step perc => stepGate j step (ofPolyPercept perc)
  let combine' : ℕ → PolyPercept p → ((j : Fin k) → ActChan j) → PolyAction p :=
    fun step perc acts => combine step (ofPolyPercept perc) acts
  let combineLegal' : ∀ step perc acts, PolyAction.Legal perc.available (combine' step perc acts) :=
    fun step perc acts => combineLegal step (ofPolyPercept perc) acts
  let B := uncoupledConstituentRouterPolyK (fun j => C.agent (member j)) ActChan actProj stepGate'
    combine' combineLegal'
  let R := uncoupledRouterK (fun j => (ofPolyConstituents C).agent (member j))
    ActChan actProj stepGate combine combineLegal
  refine ⟨B, ⟨k, member, ActChan, actProj, stepGate', combine', combineLegal', rfl⟩, fun W s₀ => ?_⟩
  have hLoop : ∀ t, PolyKernel.loop W B s₀ t = run (ofPolyWorld W) R s₀ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change PolyKernel.interact W B (PolyKernel.loop W B s₀ t) =
        closedLoopStep (ofPolyWorld W) R (run (ofPolyWorld W) R s₀ t).1
          (run (ofPolyWorld W) R s₀ t).2
      rw [ih]
      rfl
  funext t
  simp only [polyTraceOf, traceOf, PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt,
    PolyKernel.perceptAt, stateAt, actionAt, memoryAt, hLoop]
  rfl

private theorem activeRival_to_poly_traceEq {p : PolyInterface} (scope : Frame2Scope)
    (family : PolyWorldClass p) (env : ResourceEnvelope) (cutoff freezeWindow : ℕ)
    (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass p
      (fun a => PolyCodecWithin a env.maxBytes env.maxEncodeWork env.maxDecodeWork
        env.maxMemoryBytes))
    (constituents : PolyUncomposedConstituents p)
    (naiveWiring : PolySoundNaiveWiring p
      (fun a => PolyCodecWithin a env.maxBytes env.maxEncodeWork env.maxDecodeWork
        env.maxMemoryBytes)
      constituents)
    (A : Agent (ofPolyInterface p))
    (hRiv : IsActiveRival (ofFrame2Scope scope) (ofPolyWorldClass family) env cutoff freezeWindow
      requirePerceiving (ofPolyPublicSolvers publicSolvers) (ofPolyConstituents constituents)
      (ofPolyNaiveWiring naiveWiring) A) :
    ∃ r : PolyAgent p,
      IsPolyActiveRival scope family
        (fun a => PolyCodecWithin a env.maxBytes env.maxEncodeWork env.maxDecodeWork
          env.maxMemoryBytes)
        cutoff freezeWindow requirePerceiving publicSolvers constituents naiveWiring r ∧
      ∀ i, polyTraceOf (family.world i) r (family.start i) =
        traceOf (ofPolyWorld (family.world i)) A (family.start i) := by
  have hScope : ofFrame2Scope scope = .compositional → scope = .compositional := by
    cases scope <;> simp [ofFrame2Scope]
  rcases hRiv with hFree | hReact | ⟨hPerc, hRew⟩ | hFroz | ⟨x, hAdm, rfl⟩ |
      ⟨hSc, c, rfl⟩ | ⟨hSc, x, hAdm, rfl⟩ | ⟨hSc, hRouter⟩
  · obtain ⟨adv, hAdv⟩ := hFree
    exact ⟨toPolyAgent A, Or.inl ⟨adv, fun m perc => hAdv m (ofPolyPercept perc)⟩,
      fun i => (traceOf_ofPolyWorld_eq_polyTraceOf (family.world i) A (family.start i)).symm⟩
  · obtain ⟨pol, hPol⟩ := hReact
    exact ⟨toPolyAgent A, Or.inr (Or.inl ⟨fun perc => pol (ofPolyPercept perc),
      fun m perc => hPol m (ofPolyPercept perc)⟩),
      fun i => (traceOf_ofPolyWorld_eq_polyTraceOf (family.world i) A (family.start i)).symm⟩
  · obtain ⟨shadow, hDriv, hTr⟩ := hRew
    refine ⟨toPolyAgent A, Or.inr (Or.inr (Or.inl ⟨hPerc, toPolyAgent shadow, ?_, ?_⟩)),
      fun i => (traceOf_ofPolyWorld_eq_polyTraceOf (family.world i) A (family.start i)).symm⟩
    · intro ps₁ ps₂ t hEq
      rw [← response_eq_polyResponse, ← response_eq_polyResponse]
      exact hDriv (fun k => ofPolyPercept (ps₁ k)) (fun k => ofPolyPercept (ps₂ k)) t hEq
    · intro i t
      have hT := hTr i t
      dsimp only [ofPolyWorldClass] at hT
      rw [traceOf_ofPolyWorld_eq_polyTraceOf, traceOf_ofPolyWorld_eq_polyTraceOf] at hT
      exact ⟨congrArg Prod.fst hT, congrArg Prod.snd hT⟩
  · obtain ⟨rival, hWithin, cut, hCut, winLen, hWin, postPolicy, postLegal, rfl⟩ := hFroz
    let post' : (toPolyAgent rival).Memory → ℕ → (Fin winLen → Option (PolyPercept p)) →
        PolyPercept p → PolyAction p :=
      fun m later win curr =>
        postPolicy m later (fun i => (win i).map ofPolyPercept) (ofPolyPercept curr)
    let postLegal' : ∀ m later win curr,
        PolyAction.Legal curr.available (post' m later win curr) :=
      fun m later win curr =>
        postLegal m later (fun i => (win i).map ofPolyPercept) (ofPolyPercept curr)
    refine ⟨polyFreezeWindowAt cut winLen (toPolyAgent rival) post' postLegal',
      Or.inr (Or.inr (Or.inr (Or.inl ⟨toPolyAgent rival,
        (codecWithin_iff_polyCodecWithin env rival).mp hWithin,
        cut, hCut, winLen, hWin, post', postLegal', rfl⟩))),
      fun i => freezeWindowAt_trace_eq (family.world i) (family.start i) cut winLen rival
        postPolicy postLegal⟩
  · exact ⟨publicSolvers.solver x,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hAdm, rfl⟩)))),
      fun i => (traceOf_ofPolyAgent_eq_polyTraceOf (family.world i) (publicSolvers.solver x)
        (family.start i)).symm⟩
  · exact ⟨constituents.agent c,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope hSc, c, rfl⟩))))),
      fun i => (traceOf_ofPolyAgent_eq_polyTraceOf (family.world i) (constituents.agent c)
        (family.start i)).symm⟩
  · let x' : naiveWiring.Params := x
    refine ⟨naiveWiring.wired x',
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope hSc, x', hAdm, rfl⟩)))))),
      fun i => ?_⟩
    change polyTraceOf (family.world i) (naiveWiring.wired x') (family.start i) =
      traceOf (ofPolyWorld (family.world i)) ((ofPolyNaiveWiring naiveWiring).wired x')
        (family.start i)
    rw [ofPolyNaiveWiring_wired, traceOf_ofPolyAgent_eq_polyTraceOf]
  · obtain ⟨B, hB, hTr⟩ := uncoupledRouter_trace_eq constituents A hRouter
    exact ⟨B, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope hSc, hB⟩)))))),
      fun i => hTr (family.world i) (family.start i)⟩

private theorem trace_ne_of_polyDiff {p : PolyInterface} (W : PolyWorld p) (s₀ : W.State)
    (A₁ A₂ : PolyAgent p) (t : ℕ)
    (hDiff : PolyKernel.stateAt W A₁ s₀ t ≠ PolyKernel.stateAt W A₂ s₀ t ∨
      PolyKernel.actionAt W A₁ s₀ t ≠ PolyKernel.actionAt W A₂ s₀ t) :
    traceOf (ofPolyWorld W) (ofPolyAgent A₁) s₀ t ≠
      traceOf (ofPolyWorld W) (ofPolyAgent A₂) s₀ t := by
  intro hEq
  have h1 := congrFun (traceOf_ofPolyAgent_eq_polyTraceOf W A₁ s₀) t
  have h2 := congrFun (traceOf_ofPolyAgent_eq_polyTraceOf W A₂ s₀) t
  rw [h1, h2] at hEq
  rcases hDiff with hS | hA
  · exact hS (congrArg Prod.fst hEq)
  · exact hA (congrArg Prod.snd hEq)

private theorem compositional_baselines_link {p : PolyInterface} (family : PolyWorldClass p)
    (horizon : ℕ) (env : ResourceEnvelope) (constituents : PolyUncomposedConstituents p)
    (naiveWiring : PolySoundNaiveWiring p
      (fun a => PolyCodecWithin a env.maxBytes env.maxEncodeWork env.maxDecodeWork
        env.maxMemoryBytes)
      constituents)
    (hDist : PolyHasDistinctConstituents family horizon constituents)
    (hCov : PolyNaiveWiringCoversDistinct family horizon naiveWiring) :
    HasDistinctConstituents (ofPolyWorldClass family) horizon (ofPolyConstituents constituents) ∧
    NaiveWiringCoversDistinct (ofPolyWorldClass family) horizon env
      (ofPolyNaiveWiring naiveWiring) := by
  constructor
  · obtain ⟨c₁, c₂, hNe, i, t, hLe, hDiff⟩ := hDist
    exact ⟨c₁, c₂, hNe, i, t, hLe,
      trace_ne_of_polyDiff (family.world i) (family.start i)
        (constituents.agent c₁) (constituents.agent c₂) t hDiff⟩
  · obtain ⟨x, hAdm, hExt, c₁, hc₁, c₂, hc₂, hNe, ⟨i, t, hLe, hDiff⟩, hDep1, hDep2⟩ := hCov
    refine ⟨x, hAdm, ?_, c₁, hc₁, c₂, hc₂, hNe,
      ⟨i, t, hLe, trace_ne_of_polyDiff (family.world i) (family.start i)
        (constituents.agent c₁) (constituents.agent c₂) t hDiff⟩, ?_, ?_⟩
    · intro f g hEq ps k
      have hRes := hExt (fun c hc => toPolyAgent (f c hc)) (fun c hc => toPolyAgent (g c hc))
        (fun c hc ps' k' => by
          rw [← response_eq_polyResponse, ← response_eq_polyResponse]
          exact hEq c hc (fun m => ofPolyPercept (ps' m)) k')
        (fun m => toPolyPercept (ps m)) k
      have hP : (fun m => ofPolyPercept (toPolyPercept (ps m))) = ps :=
        funext fun m => ofPolyPercept_toPolyPercept (ps m)
      have hL : response ((ofPolyNaiveWiring naiveWiring).wire x f) ps k =
          PolyKernel.response (naiveWiring.wire x fun c hc => toPolyAgent (f c hc))
            (fun m => toPolyPercept (ps m)) k := by
        have h1 := response_eq_polyResponse ((ofPolyNaiveWiring naiveWiring).wire x f)
          (fun m => toPolyPercept (ps m)) k
        rw [hP] at h1
        exact h1.trans (by
          change PolyKernel.response
            (toPolyAgent (ofPolyAgent
              (naiveWiring.wire x fun c hc => toPolyAgent (f c hc)))) _ k = _
          rw [toPolyAgent_ofPolyAgent])
      have hR : response ((ofPolyNaiveWiring naiveWiring).wire x g) ps k =
          PolyKernel.response (naiveWiring.wire x fun c hc => toPolyAgent (g c hc))
            (fun m => toPolyPercept (ps m)) k := by
        have h1 := response_eq_polyResponse ((ofPolyNaiveWiring naiveWiring).wire x g)
          (fun m => toPolyPercept (ps m)) k
        rw [hP] at h1
        exact h1.trans (by
          change PolyKernel.response
            (toPolyAgent (ofPolyAgent
              (naiveWiring.wire x fun c hc => toPolyAgent (g c hc)))) _ k = _
          rw [toPolyAgent_ofPolyAgent])
      exact hL.trans (hRes.trans hR.symm)
    · obtain ⟨alt, hWithin, i', t', hLe', hDiff'⟩ := hDep1
      refine ⟨ofPolyAgent alt,
        (codecWithin_iff_polyCodecWithin env (ofPolyAgent alt)).mpr
          (by rwa [toPolyAgent_ofPolyAgent]),
        i', t', hLe', ?_⟩
      change traceOf (ofPolyWorld (family.world i')) ((ofPolyNaiveWiring naiveWiring).wired x)
          (family.start i') t' ≠
        traceOf (ofPolyWorld (family.world i'))
          ((ofPolyNaiveWiring naiveWiring).wire x
            (substConstituent ((ofPolyNaiveWiring naiveWiring).members x) c₁ (ofPolyAgent alt)))
          (family.start i') t'
      rw [ofPolyNaiveWiring_wired, ofPolyNaiveWiring_subst]
      exact trace_ne_of_polyDiff (family.world i') (family.start i')
        (naiveWiring.wired x)
        (naiveWiring.wire x (polySubstConstituent (naiveWiring.members x) c₁ alt)) t' hDiff'
    · obtain ⟨alt, hWithin, i', t', hLe', hDiff'⟩ := hDep2
      refine ⟨ofPolyAgent alt,
        (codecWithin_iff_polyCodecWithin env (ofPolyAgent alt)).mpr
          (by rwa [toPolyAgent_ofPolyAgent]),
        i', t', hLe', ?_⟩
      change traceOf (ofPolyWorld (family.world i')) ((ofPolyNaiveWiring naiveWiring).wired x)
          (family.start i') t' ≠
        traceOf (ofPolyWorld (family.world i'))
          ((ofPolyNaiveWiring naiveWiring).wire x
            (substConstituent ((ofPolyNaiveWiring naiveWiring).members x) c₂ (ofPolyAgent alt)))
          (family.start i') t'
      rw [ofPolyNaiveWiring_wired, ofPolyNaiveWiring_subst]
      exact trace_ne_of_polyDiff (family.world i') (family.start i')
        (naiveWiring.wired x)
        (naiveWiring.wire x (polySubstConstituent (naiveWiring.members x) c₂ alt)) t' hDiff'

private theorem exactReachable_of_poly {p : PolyInterface} {W : PolyWorld p} {s₀ : W.State}
    {Allow : ℕ → W.State → PolyAction p → Prop} :
    ∀ {t : ℕ} {s : W.State},
      PolyExactReachableAct W s₀ Allow t s →
      ExactReachableAct (ofPolyWorld W) s₀ Allow t s
  | _, _, .zero => .zero
  | _, _, .succ earlier a hLeg hAdm =>
    .succ (exactReachable_of_poly earlier) a hLeg hAdm

private theorem validTrace_of_poly {p : PolyInterface} (W : PolyWorld p) (s₀ : W.State)
    (Allow : ℕ → W.State → PolyAction p → Prop) (horizon : ℕ) (includeTerminalAct : Bool)
    (tr : ℕ → W.State × PolyAction p)
    (h : PolyValidTraceWithinAct W s₀ Allow horizon includeTerminalAct tr) :
    ValidTraceWithinAct (ofPolyWorld W) s₀ Allow horizon includeTerminalAct tr :=
  h

private theorem stateAt_ofPolyWorld_eq {p : PolyInterface} (W : PolyWorld p)
    (A : Agent (ofPolyInterface p)) (s₀ : W.State) (t : ℕ) :
    stateAt (ofPolyWorld W) A s₀ t = PolyKernel.stateAt W (toPolyAgent A) s₀ t :=
  congrArg Prod.fst (run_ofPolyWorld_eq_loop W A s₀ t)

private theorem actionAt_ofPolyWorld_eq {p : PolyInterface} (W : PolyWorld p)
    (A : Agent (ofPolyInterface p)) (s₀ : W.State) (t : ℕ) :
    actionAt (ofPolyWorld W) A s₀ t = PolyKernel.actionAt W (toPolyAgent A) s₀ t := by
  simp only [actionAt, stateAt, memoryAt, PolyKernel.actionAt, PolyKernel.memoryAt,
    PolyKernel.perceptAt, run_ofPolyWorld_eq_loop]
  rfl

private theorem memEquiv_cast_init {I : Interface} {A B : Agent I} (h : A = B)
    (R : A.Memory → A.Memory → Prop) (h0 : R A.initial A.initial) :
    R (h.symm ▸ B.initial) (h.symm ▸ B.initial) := by
  subst h
  exact h0

private theorem memEquiv_cast_local {p : PolyInterface} {W : PolyWorld p}
    {A : Agent (ofPolyInterface p)} {B : PolyAgent p} (h : A = ofPolyAgent B)
    {ActChan : Type} (actProj : PolyAction p → ActChan)
    (R : A.Memory → A.Memory → Prop) (R' : A.Memory → A.Memory → Prop)
    (s₁ s₂ : W.State) (m₁ m₂ : B.Memory)
    (hStep : ∀ (n₁ n₂ : A.Memory), R n₁ n₂ →
      actProj (A.act n₁ ((ofPolyWorld W).percept s₁)).1 =
        actProj (A.act n₂ ((ofPolyWorld W).percept s₂)).1 ∧
      (∀ (cond : Prop), (cond → R' (A.act n₁ ((ofPolyWorld W).percept s₁)).2
        (A.act n₂ ((ofPolyWorld W).percept s₂)).2) →
        cond → R' (A.act n₁ ((ofPolyWorld W).percept s₁)).2
          (A.act n₂ ((ofPolyWorld W).percept s₂)).2))
    (hLoc : R (h.symm ▸ m₁) (h.symm ▸ m₂) →
      actProj (A.act (h.symm ▸ m₁) ((ofPolyWorld W).percept s₁)).1 =
        actProj (A.act (h.symm ▸ m₂) ((ofPolyWorld W).percept s₂)).1 ∧
      (∀ hNext : Prop,
        (hNext → R' (A.act (h.symm ▸ m₁) ((ofPolyWorld W).percept s₁)).2
          (A.act (h.symm ▸ m₂) ((ofPolyWorld W).percept s₂)).2) →
        hNext → R' (A.act (h.symm ▸ m₁) ((ofPolyWorld W).percept s₁)).2
          (A.act (h.symm ▸ m₂) ((ofPolyWorld W).percept s₂)).2))
    (hM : R (h.symm ▸ m₁) (h.symm ▸ m₂)) :
    actProj (B.act m₁ (W.percept s₁)).1 = actProj (B.act m₂ (W.percept s₂)).1 ∧
      (∀ (cond : Prop),
        (cond → R' (A.act (h.symm ▸ m₁) ((ofPolyWorld W).percept s₁)).2
          (A.act (h.symm ▸ m₂) ((ofPolyWorld W).percept s₂)).2) →
        cond → R' (h.symm ▸ (B.act m₁ (W.percept s₁)).2)
          (h.symm ▸ (B.act m₂ (W.percept s₂)).2)) := by
  subst h
  exact ⟨(hLoc hM).1, fun _ hf hc => hf hc⟩

def ofTrackBDeterministic {Seed : Type} [Nonempty Seed] {p : PolyInterface}
    (spec : TrackBRungSpec Seed p) (candidate : TrackBCandidate Seed p) : Evaluation where
  iface := ofPolyInterface p
  scope := ofFrame2Scope spec.scope
  family := ofPolyWorldClass spec.task.family
  requirePerceiving := spec.requirePerceiving
  constituents := ofPolyConstituents spec.constituents
  harnessStep i A s m := closedLoopStep ((ofPolyWorldClass spec.task.family).world i) A s m
  regime := .deterministic
    { Seed := Seed
      horizon := spec.task.horizon
      cutoff := spec.cutoff
      freezeWindow := spec.freezeWindow
      Goal := spec.task.Goal
      envelope :=
        { maxBytes := spec.maxBytes
          maxEncodeWork := spec.maxEncodeWork
          maxDecodeWork := spec.maxDecodeWork
          maxMemoryBytes := spec.maxMemoryBytes
          maxWorkPerStep := spec.maxWorkPerStep }
      publicSolvers := ofPolyPublicSolvers spec.publicSolvers
      naiveWiring := ofPolyNaiveWiring spec.naiveWiring
      candidate :=
        { agent := fun s => ofPolyAgent (candidate.seeded.agent s)
          stepWork := fun s _ _ => candidate.stepWork s (fun _ => 1) } }

theorem trackBRung_meets_frame2 {Seed : Type} [Nonempty Seed] {p : PolyInterface}
    {spec : TrackBRungSpec Seed p} {candidate : TrackBCandidate Seed p}
    (holds : TrackBRungStatement spec candidate) :
    frame2.Meets (ofTrackBDeterministic spec candidate) := by
  have hScope : ofFrame2Scope spec.scope = .compositional → spec.scope = .compositional := by
    cases spec.scope <;> simp [ofFrame2Scope]
  let env : ResourceEnvelope :=
    { maxBytes := spec.maxBytes
      maxEncodeWork := spec.maxEncodeWork
      maxDecodeWork := spec.maxDecodeWork
      maxMemoryBytes := spec.maxMemoryBytes
      maxWorkPerStep := spec.maxWorkPerStep }
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨spec.cutoffPos, spec.beforeHorizon⟩,
    ⟨inferInstance, ofPolyWorld_goalWellFormed spec.task.family spec.task.horizon spec.task.Goal
      spec.task.withinHorizon spec.task.sameWorld⟩,
    fun s => ⟨(codecWithin_iff_polyCodecWithin env (ofPolyAgent (candidate.seeded.agent s))).mpr
      (by rw [toPolyAgent_ofPolyAgent]; exact holds.candidate_polyCodecWithin s),
      fun _ _ => holds.stepWorkWithin s⟩,
    fun s i => by
      change spec.task.Goal i
        (traceOf (ofPolyWorld (spec.task.family.world i)) (ofPolyAgent (candidate.seeded.agent s))
          (spec.task.family.start i))
      rw [traceOf_ofPolyAgent_eq_polyTraceOf]
      exact holds.frame2.candidateMeets s i,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro rival hRiv
    obtain ⟨r, hPolyRiv, hTr⟩ := activeRival_to_poly_traceEq spec.scope spec.task.family env
      spec.cutoff spec.freezeWindow spec.requirePerceiving spec.publicSolvers spec.constituents
      spec.naiveWiring rival hRiv
    have hFail : PolyDeterministicFails spec.task r := by
      rcases hPolyRiv with hFree | hReact | ⟨hPerc, hRew⟩ |
          ⟨r0, hWithin, cut, hCut, w, hW, pp, pl, rfl⟩ | ⟨x, hAdm, rfl⟩ |
          ⟨hSc, c, rfl⟩ | ⟨hSc, x, hAdm, rfl⟩ | ⟨hSc, hRouter⟩
      · exact holds.frame2.beatsExperienceFree r hFree
      · exact holds.frame2.beatsReactive r hReact
      · exact holds.frame2.beatsRewardOnly hPerc r hRew
      · exact holds.frame2.beatsStopsLearning r0 hWithin cut hCut w hW pp pl
      · exact holds.frame2.beatsPublicSolver x hAdm
      · exact holds.frame2.constituentsFail hSc c
      · exact holds.frame2.naiveWiringFails hSc x hAdm
      · exact holds.frame2.beatsUncoupledRouter hSc r hRouter
    obtain ⟨i, hNot⟩ := hFail
    exact ⟨i, fun hG => hNot (by rw [hTr i]; exact hG)⟩
  · intro hSc
    exact compositional_baselines_link spec.task.family spec.task.horizon env spec.constituents
      spec.naiveWiring (holds.frame2.constituentsDistinct (hScope hSc))
      (holds.frame2.naiveWiringCovers (hScope hSc))
  · intro hSc ⟨cover, hCov⟩
    refine holds.frame2.nonDecomposable (hScope hSc) ⟨cover, fun i => ?_⟩
    have hi := hCov i
    change spec.task.Goal i
      (traceOf (ofPolyWorld (spec.task.family.world i))
        (ofPolyAgent (spec.constituents.agent (cover i))) (spec.task.family.start i)) at hi
    rwa [traceOf_ofPolyAgent_eq_polyTraceOf] at hi
  · intro hSc ⟨split, JointGoal, hSound, hJoint⟩
    let memId : Fin split.k → spec.constituents.ConstituentId :=
      fun j => Classical.choose (split.memberConstituent j () trivial)
    have hMemEq : ∀ j, split.member j () = ofPolyAgent (spec.constituents.agent (memId j)) :=
      fun j => Classical.choose_spec (split.memberConstituent j () trivial)
    have hToMem : ∀ j, toPolyAgent (split.member j ()) = spec.constituents.agent (memId j) := by
      intro j
      rw [hMemEq j, toPolyAgent_ofPolyAgent]
    let pSplit : PolyParallelChannelFactorization spec.task spec.constituents :=
      { k := split.k
        splitHorizon := split.splitHorizon
        includeTerminalAct := split.includeTerminalAct
        member := memId
        AdmissibleAct := split.AdmissibleAct
        ActChan := split.ActChan
        actProj := split.actProj
        combine := split.combine
        combineLegal := split.combineLegal
        StateChan := split.StateChan
        stateProj := split.stateProj
        stepChan := split.stepChan
        constituentAdmissible := fun j i t ht => by
          have h := split.constituentAdmissible j () trivial i t ht
          dsimp only [ofTrackBDeterministic, ofPolyWorldClass] at h
          rw [stateAt_ofPolyWorld_eq, actionAt_ofPolyWorld_eq, hToMem j] at h
          exact h
        jointRealizable := fun i t ht st hReach hSt => by
          have h := split.jointRealizable () trivial i t ht st
            (exactReachable_of_poly hReach) (fun j => by
              dsimp only [ofTrackBDeterministic, ofPolyWorldClass]
              rw [stateAt_ofPolyWorld_eq, hToMem j]
              exact hSt j)
          obtain ⟨a, hLeg, hAdm, hProj⟩ := h
          exact ⟨a, hLeg, hAdm, fun j => by
            have hj := hProj j
            dsimp only [ofTrackBDeterministic, ofPolyWorldClass] at hj
            rw [actionAt_ofPolyWorld_eq, hToMem j] at hj
            exact hj⟩
        combineAdmissible := fun i t ht st hReach acts hEx =>
          split.combineAdmissible i t ht st (exactReachable_of_poly hReach) acts hEx
        actProj_combine := fun i t ht st hReach acts hEx j =>
          split.actProjCombine i t ht st (exactReachable_of_poly hReach) acts hEx j
        nonInterfering := fun j i t ht st hReach a hLeg hAdm =>
          split.nonInterfering j i t ht st (exactReachable_of_poly hReach) a hLeg hAdm
        MemEquiv := fun j i t m₁ m₂ =>
          split.MemEquiv j () i t ((hMemEq j).symm ▸ m₁) ((hMemEq j).symm ▸ m₂)
        memEquiv_init := fun j i =>
          memEquiv_cast_init (hMemEq j) (split.MemEquiv j () i 0) (split.memEquivInit j () i)
        channelLocal := fun j i t ht m₁ m₂ st₁ st₂ hR1 hR2 hM hS => by
          have hLoc := split.channelLocal j () trivial i t ht
            ((hMemEq j).symm ▸ m₁) ((hMemEq j).symm ▸ m₂) st₁ st₂
            (exactReachable_of_poly hR1) (exactReachable_of_poly hR2) hM hS
          have hRes := memEquiv_cast_local (W := spec.task.family.world i) (hMemEq j)
            (split.actProj j) (split.MemEquiv j () i t) (split.MemEquiv j () i (t + 1))
            st₁ st₂ m₁ m₂
            (fun n₁ n₂ hn => ⟨(split.channelLocal j () trivial i t ht n₁ n₂ st₁ st₂
              (exactReachable_of_poly hR1) (exactReachable_of_poly hR2) hn hS).1,
              fun _ hf hc => hf hc⟩)
            (fun _ => ⟨hLoc.1, fun _ hf hc => hf hc⟩) hM
          exact ⟨hRes.1, fun hNext =>
            hRes.2 (t + 1 < AcornVerif.Intent.Frame2.actSteps split.splitHorizon
              split.includeTerminalAct) hLoc.2 hNext⟩
        JointGoal := JointGoal
        goalOfChannels := fun i tr hVal hJ =>
          hSound i tr (validTrace_of_poly _ _ _ _ _ _ hVal) hJ
        constituentsSolve := fun i => by
          have hJ := hJoint i
          have hEq : (fun j : Fin split.k =>
              (fun t : Fin (split.splitHorizon + 1) =>
                split.stateProj j i
                  (polyTraceOf (spec.task.family.world i) (spec.constituents.agent (memId j))
                    (spec.task.family.start i) t.val).1,
               fun t : Fin (AcornVerif.Frame2.actSteps split.splitHorizon
                   split.includeTerminalAct) =>
                split.actProj j
                  (polyTraceOf (spec.task.family.world i) (spec.constituents.agent (memId j))
                    (spec.task.family.start i) t.val).2)) =
            split.constituentChanProj i () := by
            funext j
            apply Prod.ext <;> funext t <;>
              (have hTr : polyTraceOf (spec.task.family.world i)
                  (spec.constituents.agent (memId j)) (spec.task.family.start i) t.val =
                  traceOf (ofPolyWorld (spec.task.family.world i)) (split.member j ())
                    (spec.task.family.start i) t.val := by
                rw [← hToMem j]
                exact (traceOf_ofPolyWorld_eq_polyTraceOf_at (spec.task.family.world i)
                  (split.member j ()) (spec.task.family.start i) t.val).symm;
               exact congrArg _ (congrArg _ hTr))
          exact hEq.symm ▸ hJ }
    exact holds.frame2.nonFactorized (hScope hSc) ⟨pSplit⟩
  · intro π σ s i
    have hJ := holds.jointRelabelInvariant i (toActionPerm π) σ s
    have hEq : jointTrace π σ (ofPolyWorld (spec.task.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (spec.task.family.start i) =
      fun t =>
        (PolyKernel.stateAt
            (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ (spec.task.family.world i)))
            (candidate.seeded.agent s) (spec.task.family.start i) t,
         (toActionPerm π).invFun (PolyKernel.actionAt
            (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ (spec.task.family.world i)))
            (candidate.seeded.agent s) (spec.task.family.start i) t)) :=
      funext fun t => jointTrace_ofPolyWorld_eq π σ (spec.task.family.world i)
        (candidate.seeded.agent s) (spec.task.family.start i) t
    change spec.task.Goal i
      (jointTrace π σ (ofPolyWorld (spec.task.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (spec.task.family.start i))
    rw [hEq]
    exact hJ

noncomputable def ofTrackBHighProbSlice {Seed : Type} {p : PolyInterface}
    (hspec : TrackBHighProbSpec Seed p) (candidate : TrackBCandidate Seed p) :
    HighProbSlice (ofPolyInterface p) (ofPolyWorldClass hspec.family)
      (ofPolyConstituents hspec.constituents) where
  Seed := Seed
  dist := ofFrame2SeedDist hspec.spec.dist
  horizon := hspec.spec.horizon
  cutoff := hspec.cutoff
  freezeWindow := hspec.freezeWindow
  failBound := hspec.spec.failBound
  Goal := hspec.spec.Goal
  envelope :=
    { maxBytes := hspec.maxBytes
      maxEncodeWork := hspec.maxEncodeWork
      maxDecodeWork := hspec.maxDecodeWork
      maxMemoryBytes := hspec.maxMemoryBytes
      maxWorkPerStep := hspec.maxWorkPerStep }
  publicSolvers := ofPolyPublicSolvers hspec.publicSolvers
  naiveWiring := ofPolyNaiveWiring hspec.naiveWiring
  candidate :=
    { agent := fun s => ofPolyAgent (candidate.seeded.agent s)
      stepWork := fun s _ _ => candidate.stepWork s (fun _ => 1) }

noncomputable def ofTrackBHighProb {Seed : Type} {p : PolyInterface}
    (hspec : TrackBHighProbSpec Seed p) (candidate : TrackBCandidate Seed p) : Evaluation where
  iface := ofPolyInterface p
  scope := ofFrame2Scope hspec.scope
  family := ofPolyWorldClass hspec.family
  requirePerceiving := hspec.requirePerceiving
  constituents := ofPolyConstituents hspec.constituents
  harnessStep i A s m := closedLoopStep ((ofPolyWorldClass hspec.family).world i) A s m
  regime := .highProb (ofTrackBHighProbSlice hspec candidate)

theorem trackBHighProb_meets_frame2 {Seed : Type} {p : PolyInterface}
    {hspec : TrackBHighProbSpec Seed p} {candidate : TrackBCandidate Seed p}
    (holds : TrackBHighProbStatement hspec candidate) :
    frame2.Meets (ofTrackBHighProb hspec candidate) := by
  have hScope : ofFrame2Scope hspec.scope = .compositional → hspec.scope = .compositional := by
    cases hspec.scope <;> simp [ofFrame2Scope]
  let env : ResourceEnvelope :=
    { maxBytes := hspec.maxBytes
      maxEncodeWork := hspec.maxEncodeWork
      maxDecodeWork := hspec.maxDecodeWork
      maxMemoryBytes := hspec.maxMemoryBytes
      maxWorkPerStep := hspec.maxWorkPerStep }
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨hspec.cutoffPos, hspec.beforeHorizon⟩,
    ⟨hspec.spec.failBoundPos, hspec.spec.failBoundLtOne,
      ofPolyWorld_goalWellFormed hspec.family hspec.spec.horizon hspec.spec.Goal
        hspec.spec.withinHorizon hspec.spec.sameWorld⟩,
    fun s => ⟨(codecWithin_iff_polyCodecWithin env (ofPolyAgent (candidate.seeded.agent s))).mpr
      (by
        rw [toPolyAgent_ofPolyAgent]
        exact ⟨candidate.costSite, candidate.codec s, holds.codecWithin s⟩),
      fun _ _ => holds.stepWorkWithin s⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change (ofFrame2SeedDist hspec.spec.dist).failProb (fun s =>
      ¬ hspec.spec.Goal i (traceOf (ofPolyWorld (hspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (hspec.family.start i))) ≤ hspec.spec.failBound
    rw [ofFrame2SeedDist_failProb]
    have hEq : (fun s => ¬ hspec.spec.Goal i (traceOf (ofPolyWorld (hspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (hspec.family.start i))) =
      (fun s => ¬ hspec.spec.Goal i (polyTraceOf (hspec.family.world i)
        (candidate.seeded.agent s) (hspec.family.start i))) :=
      funext fun s => by rw [traceOf_ofPolyAgent_eq_polyTraceOf]
    rw [hEq]
    exact holds.frame2.candidateMeets i
  · intro RivalSeed rivalDist rival hMix hMeets
    refine holds.frame2.beatsUnionRivalMixture_traceEq RivalSeed (toFrame2SeedDist rivalDist)
      ⟨fun s => toPolyAgent (rival s)⟩ (fun s hs => ?_) (fun i => ?_)
    · obtain ⟨r, hr, hTr⟩ := activeRival_to_poly_traceEq hspec.scope hspec.family env
        hspec.cutoff hspec.freezeWindow hspec.requirePerceiving hspec.publicSolvers
        hspec.constituents hspec.naiveWiring (rival s)
        (hMix s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs))
      exact ⟨r, hr, fun i => (hTr i).trans
        (traceOf_ofPolyWorld_eq_polyTraceOf (hspec.family.world i) (rival s)
          (hspec.family.start i))⟩
    · dsimp only [PolyHighProbSpec.withDist]
      rw [toFrame2SeedDist_failProb]
      have hEq : (fun s => ¬ hspec.spec.Goal i (polyTraceOf (hspec.family.world i)
          (toPolyAgent (rival s)) (hspec.family.start i))) =
        (fun s => ¬ hspec.spec.Goal i (traceOf (ofPolyWorld (hspec.family.world i))
          (rival s) (hspec.family.start i))) :=
        funext fun s => congrArg Not (congrArg (hspec.spec.Goal i)
          (traceOf_ofPolyWorld_eq_polyTraceOf (hspec.family.world i) (rival s)
            (hspec.family.start i)).symm)
      rw [hEq]
      exact hMeets i
  · intro hSc
    exact compositional_baselines_link hspec.family hspec.spec.horizon env hspec.constituents
      hspec.naiveWiring (holds.frame2.constituentsDistinct (hScope hSc))
      (holds.frame2.naiveWiringCovers (hScope hSc))
  · intro hSc hDecomp
    refine holds.frame2.nonDecomposable (hScope hSc) fun i => ?_
    obtain ⟨RivalSeed, rivalDist, cover, hConst, hLe⟩ := hDecomp i
    refine ⟨RivalSeed, toFrame2SeedDist rivalDist, ⟨fun s => toPolyAgent (cover s)⟩,
      fun s hs => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hConst s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs)
      refine ⟨c, ?_⟩
      change toPolyAgent (cover s) = hspec.constituents.agent c
      have hc' : cover s = ofPolyAgent (hspec.constituents.agent c) := hc
      rw [hc', toPolyAgent_ofPolyAgent]
    · rw [toFrame2SeedDist_failProb]
      have hEq : (fun s => ¬ hspec.spec.Goal i (polyTraceOf (hspec.family.world i)
          (toPolyAgent (cover s)) (hspec.family.start i))) =
        (fun s => ¬ hspec.spec.Goal i (traceOf (ofPolyWorld (hspec.family.world i))
          (cover s) (hspec.family.start i))) :=
        funext fun s => congrArg Not (congrArg (hspec.spec.Goal i)
          (traceOf_ofPolyWorld_eq_polyTraceOf (hspec.family.world i) (cover s)
            (hspec.family.start i)).symm)
      rw [hEq]
      exact hLe
  · intro hSc ⟨RivalSeed, rivalDist, split, JointGoal, hSound, hJoint⟩
    let pDist := toFrame2SeedDist rivalDist
    let pSplit : PolyHighProbParallelChannelFactorization (hspec.spec.withDist pDist)
        hspec.constituents :=
      { k := split.k
        splitHorizon := split.splitHorizon
        includeTerminalAct := split.includeTerminalAct
        member := fun j => ⟨fun s => toPolyAgent (split.member j s)⟩
        memberMix := fun j s hs => by
          obtain ⟨c, hc⟩ := split.memberConstituent j s
            ((mem_toFrame2SeedDist_iff rivalDist s).mp hs)
          refine ⟨c, ?_⟩
          change toPolyAgent (split.member j s) = hspec.constituents.agent c
          have hc' : split.member j s = ofPolyAgent (hspec.constituents.agent c) := hc
          rw [hc', toPolyAgent_ofPolyAgent]
        AdmissibleAct := split.AdmissibleAct
        ActChan := split.ActChan
        actProj := split.actProj
        combine := split.combine
        combineLegal := split.combineLegal
        StateChan := split.StateChan
        stateProj := split.stateProj
        stepChan := split.stepChan
        constituentAdmissible := fun j s hs i t ht => by
          have h := split.constituentAdmissible j s
            ((mem_toFrame2SeedDist_iff rivalDist s).mp hs) i t ht
          dsimp only [ofTrackBHighProb, ofPolyWorldClass] at h
          rwa [stateAt_ofPolyWorld_eq, actionAt_ofPolyWorld_eq] at h
        jointRealizable := fun s hs i t ht st hReach hSt => by
          have h := split.jointRealizable s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs)
            i t ht st (exactReachable_of_poly hReach) (fun j => by
              dsimp only [ofTrackBHighProb, ofPolyWorldClass]
              rw [stateAt_ofPolyWorld_eq]
              exact hSt j)
          obtain ⟨a, hLeg, hAdm, hProj⟩ := h
          exact ⟨a, hLeg, hAdm, fun j => by
            have hj := hProj j
            dsimp only [ofTrackBHighProb, ofPolyWorldClass] at hj
            rwa [actionAt_ofPolyWorld_eq] at hj⟩
        combineAdmissible := fun i t ht st hReach acts hEx =>
          split.combineAdmissible i t ht st (exactReachable_of_poly hReach) acts hEx
        actProj_combine := fun i t ht st hReach acts hEx j =>
          split.actProjCombine i t ht st (exactReachable_of_poly hReach) acts hEx j
        nonInterfering := fun j i t ht st hReach a hLeg hAdm =>
          split.nonInterfering j i t ht st (exactReachable_of_poly hReach) a hLeg hAdm
        MemEquiv := split.MemEquiv
        memEquiv_init := split.memEquivInit
        channelLocal := fun j s hs i t ht m₁ m₂ st₁ st₂ hR1 hR2 hM hS =>
          split.channelLocal j s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs) i t ht m₁ m₂ st₁ st₂
            (exactReachable_of_poly hR1) (exactReachable_of_poly hR2) hM hS
        JointGoal := JointGoal
        goalOfChannels := fun i tr hVal hJ =>
          hSound i tr (validTrace_of_poly _ _ _ _ _ _ hVal) hJ
        jointSmallFailure := fun i => by
          dsimp only [PolyHighProbSpec.withDist]
          rw [toFrame2SeedDist_failProb]
          have hEq : (fun s => ¬ JointGoal i (fun j =>
              (fun t : Fin (split.splitHorizon + 1) =>
                split.stateProj j i
                  (polyTraceOf (hspec.family.world i) (toPolyAgent (split.member j s))
                    (hspec.family.start i) t.val).1,
               fun t : Fin (AcornVerif.Frame2.actSteps split.splitHorizon
                   split.includeTerminalAct) =>
                split.actProj j
                  (polyTraceOf (hspec.family.world i) (toPolyAgent (split.member j s))
                    (hspec.family.start i) t.val).2))) =
            (fun s => ¬ JointGoal i (split.constituentChanProj i s)) := by
            funext s
            congr 1
            congr 1
            funext j
            apply Prod.ext <;> funext t <;>
              (dsimp only [ChannelSplit.constituentChanProj, ofTrackBHighProb, ofPolyWorldClass];
               rw [← traceOf_ofPolyWorld_eq_polyTraceOf_at])
          change rivalDist.failProb (fun s => ¬ JointGoal i (fun j =>
              (fun t : Fin (split.splitHorizon + 1) =>
                split.stateProj j i
                  (polyTraceOf (hspec.family.world i) (toPolyAgent (split.member j s))
                    (hspec.family.start i) t.val).1,
               fun t : Fin (AcornVerif.Frame2.actSteps split.splitHorizon
                   split.includeTerminalAct) =>
                split.actProj j
                  (polyTraceOf (hspec.family.world i) (toPolyAgent (split.member j s))
                    (hspec.family.start i) t.val).2))) ≤ hspec.spec.failBound
          rw [hEq]
          exact hJoint i }
    exact holds.frame2.nonFactorized (hScope hSc) RivalSeed pDist ⟨pSplit⟩
  · intro π σ i
    change (ofFrame2SeedDist hspec.spec.dist).failProb (fun s =>
      ¬ hspec.spec.Goal i (jointTrace π σ (ofPolyWorld (hspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (hspec.family.start i))) ≤ hspec.spec.failBound
    rw [ofFrame2SeedDist_failProb]
    have hEq : (fun s => ¬ hspec.spec.Goal i (jointTrace π σ (ofPolyWorld (hspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (hspec.family.start i))) =
      (fun s => ¬ hspec.spec.Goal i (fun t =>
        (PolyKernel.stateAt
            (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ (hspec.family.world i)))
            (candidate.seeded.agent s) (hspec.family.start i) t,
         (toActionPerm π).invFun (PolyKernel.actionAt
            (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ (hspec.family.world i)))
            (candidate.seeded.agent s) (hspec.family.start i) t)))) :=
      funext fun s => by
        congr 1
        congr 1
        funext t
        exact jointTrace_ofPolyWorld_eq π σ (hspec.family.world i) (candidate.seeded.agent s)
          (hspec.family.start i) t
    rw [hEq]
    exact holds.jointRelabelInvariant (toActionPerm π) σ i

noncomputable def ofTrackBPacHighProb {p : PolyInterface}
    (pspec : TrackBPacHighProbSpec p)
    (candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) p) : Evaluation where
  iface := ofPolyInterface p
  scope := ofFrame2Scope pspec.scope
  family := ofPolyWorldClass pspec.family
  requirePerceiving := pspec.requirePerceiving
  constituents := ofPolyConstituents pspec.constituents
  harnessStep i A s m := closedLoopStep ((ofPolyWorldClass pspec.family).world i) A s m
  regime := .pacHighProb
    { maxFailBound := pspec.maxFailBound
      slice := fun δ hPos hLe => ofTrackBHighProbSlice (pspec.atDelta δ hPos hLe) (candidate δ) }

theorem trackBPacHighProb_meets_frame2 {p : PolyInterface}
    {pspec : TrackBPacHighProbSpec p}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) p}
    (holds : TrackBPacHighProbStatement pspec candidate) :
    frame2.Meets (ofTrackBPacHighProb pspec candidate) := by
  have hAt : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound),
      frame2.Meets (ofTrackBHighProb (pspec.atDelta δ hPos hLe) (candidate δ)) :=
    fun δ hPos hLe => trackBHighProb_meets_frame2 (holds.atDelta δ hPos hLe)
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl,
    fun δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.1,
    ⟨pspec.maxFailBoundPos, pspec.maxFailBoundLtOne,
      fun δ hPos hLe => ⟨rfl, (frame2_meets.mp (hAt δ hPos hLe)).2.2.1.2.2⟩⟩,
    fun δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.2.2.1,
    fun δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.2.2.2.1,
    fun δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.2.2.2.2.1,
    fun hSc δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.2.2.2.2.2.1 hSc,
    fun hSc δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.2.2.2.2.2.2.1 hSc,
    fun hSc δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.2.2.2.2.2.2.2.1 hSc,
    fun δ hPos hLe => (frame2_meets.mp (hAt δ hPos hLe)).2.2.2.2.2.2.2.2.2⟩

noncomputable def ofTrackBExpectedRegret {Seed : Type} {p : PolyInterface}
    (rspec : TrackBExpectedRegretSpec Seed p) (candidate : TrackBCandidate Seed p) :
    Evaluation where
  iface := ofPolyInterface p
  scope := ofFrame2Scope rspec.scope
  family := ofPolyWorldClass rspec.family
  requirePerceiving := rspec.requirePerceiving
  constituents := ofPolyConstituents rspec.constituents
  harnessStep i A s m := closedLoopStep ((ofPolyWorldClass rspec.family).world i) A s m
  regime := .expectedRegret
    { Seed := Seed
      dist := ofFrame2SeedDist rspec.spec.dist
      minHorizon := rspec.spec.minHorizon
      maxHorizon := rspec.maxHorizon
      cutoff := rspec.cutoff
      freezeWindow := rspec.freezeWindow
      regret := rspec.spec.regret
      bound := rspec.spec.bound
      envelope :=
        { maxBytes := rspec.maxBytes
          maxEncodeWork := rspec.maxEncodeWork
          maxDecodeWork := rspec.maxDecodeWork
          maxMemoryBytes := rspec.maxMemoryBytes
          maxWorkPerStep := rspec.maxWorkPerStep }
      publicSolvers := ofPolyPublicSolvers rspec.publicSolvers
      naiveWiring := ofPolyNaiveWiring rspec.naiveWiring
      candidate :=
        { agent := fun s => ofPolyAgent (candidate.seeded.agent s)
          stepWork := fun s _ _ => candidate.stepWork s (fun _ => 1) } }

theorem trackBExpectedRegret_meets_frame2 {Seed : Type} {p : PolyInterface}
    {rspec : TrackBExpectedRegretSpec Seed p} {candidate : TrackBCandidate Seed p}
    (holds : TrackBExpectedRegretStatement rspec candidate) :
    frame2.Meets (ofTrackBExpectedRegret rspec candidate) := by
  have hScope : ofFrame2Scope rspec.scope = .compositional → rspec.scope = .compositional := by
    cases rspec.scope <;> simp [ofFrame2Scope]
  let env : ResourceEnvelope :=
    { maxBytes := rspec.maxBytes
      maxEncodeWork := rspec.maxEncodeWork
      maxDecodeWork := rspec.maxDecodeWork
      maxMemoryBytes := rspec.maxMemoryBytes
      maxWorkPerStep := rspec.maxWorkPerStep }
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl,
    ⟨rspec.cutoffPos, rspec.beforeHorizon, rspec.horizonActive⟩,
    ⟨rspec.spec.regretNonneg, rspec.spec.withinHorizon, fun first second hw hs h tr => by
      have hw' : rspec.family.world first = rspec.family.world second :=
        polyWorld_eq_of_ofPolyWorld_eq hw
      have hsEq := eq_rec_ofPolyWorld hw hw' (fun S => S) (rspec.family.start first)
      have hTrEq := eq_rec_ofPolyWorld hw hw' (fun S => ℕ → S × PolyAction p) tr
      have hs' : hw' ▸ rspec.family.start first = rspec.family.start second := hsEq.symm.trans hs
      have hRes := rspec.spec.sameWorld first second hw' hs' h tr
      exact hTrEq.symm ▸ hRes⟩,
    fun s => ⟨(codecWithin_iff_polyCodecWithin env (ofPolyAgent (candidate.seeded.agent s))).mpr
      (by
        rw [toPolyAgent_ofPolyAgent]
        exact ⟨candidate.costSite, candidate.codec s, holds.codecWithin s⟩),
      fun _ _ => holds.stepWorkWithin s⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h hMin
    change (ofFrame2SeedDist rspec.spec.dist).expect (fun s =>
      rspec.spec.regret i h (traceOf (ofPolyWorld (rspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (rspec.family.start i))) ≤ rspec.spec.bound h
    rw [ofFrame2SeedDist_expect]
    have hEq : (fun s => rspec.spec.regret i h (traceOf (ofPolyWorld (rspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (rspec.family.start i))) =
      (fun s => rspec.spec.regret i h (polyTraceOf (rspec.family.world i)
        (candidate.seeded.agent s) (rspec.family.start i))) :=
      funext fun s => by rw [traceOf_ofPolyAgent_eq_polyTraceOf]
    rw [hEq]
    exact holds.frame2.candidateMeets i h hMin
  · intro RivalSeed rivalDist rival hMix hMeets
    refine holds.frame2.beatsUnionRivalMixture_traceEq RivalSeed (toFrame2SeedDist rivalDist)
      ⟨fun s => toPolyAgent (rival s)⟩ (fun s hs => ?_) ?_
    · obtain ⟨r, hr, hTr⟩ := activeRival_to_poly_traceEq rspec.scope rspec.family env
        rspec.cutoff rspec.freezeWindow rspec.requirePerceiving rspec.publicSolvers
        rspec.constituents rspec.naiveWiring (rival s)
        (hMix s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs))
      exact ⟨r, hr, fun i => (hTr i).trans
        (traceOf_ofPolyWorld_eq_polyTraceOf (rspec.family.world i) (rival s)
          (rspec.family.start i))⟩
    · rw [polyMeetsExpectedRegret_upTo_iff]
      intro i h hMin hMax
      dsimp only [PolyExpectedRegretSpec.withDist]
      rw [toFrame2SeedDist_expect]
      have hEq : (fun s => rspec.spec.regret i h (polyTraceOf (rspec.family.world i)
          (toPolyAgent (rival s)) (rspec.family.start i))) =
        (fun s => rspec.spec.regret i h (traceOf (ofPolyWorld (rspec.family.world i))
          (rival s) (rspec.family.start i))) :=
        funext fun s => congrArg (rspec.spec.regret i h)
          (traceOf_ofPolyWorld_eq_polyTraceOf (rspec.family.world i) (rival s)
            (rspec.family.start i)).symm
      rw [hEq]
      exact hMeets i h hMin hMax
  · intro hSc
    exact compositional_baselines_link rspec.family rspec.maxHorizon env rspec.constituents
      rspec.naiveWiring (holds.frame2.constituentsDistinct (hScope hSc))
      (holds.frame2.naiveWiringCovers (hScope hSc))
  · intro hSc hDecomp
    refine holds.frame2.nonDecomposable (hScope hSc) fun i => ?_
    obtain ⟨RivalSeed, rivalDist, cover, hConst, hLe⟩ := hDecomp i
    refine ⟨RivalSeed, toFrame2SeedDist rivalDist, ⟨fun s => toPolyAgent (cover s)⟩,
      fun s hs => ?_, fun h hMin => ?_⟩
    · obtain ⟨c, hc⟩ := hConst s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs)
      refine ⟨c, ?_⟩
      change toPolyAgent (cover s) = rspec.constituents.agent c
      have hc' : cover s = ofPolyAgent (rspec.constituents.agent c) := hc
      rw [hc', toPolyAgent_ofPolyAgent]
    · dsimp only [PolyExpectedRegretSpec.upTo]
      by_cases hActive : rspec.spec.minHorizon ≤ h ∧ h ≤ rspec.maxHorizon
      · simp only [hActive, and_self, ite_true]
        rw [toFrame2SeedDist_expect]
        have hEq : (fun s => rspec.spec.regret i h (polyTraceOf (rspec.family.world i)
            (toPolyAgent (cover s)) (rspec.family.start i))) =
          (fun s => rspec.spec.regret i h (traceOf (ofPolyWorld (rspec.family.world i))
            (cover s) (rspec.family.start i))) :=
          funext fun s => congrArg (rspec.spec.regret i h)
            (traceOf_ofPolyWorld_eq_polyTraceOf (rspec.family.world i) (cover s)
              (rspec.family.start i)).symm
        rw [hEq]
        exact hLe h hMin hActive.2
      · simp only [hActive, ite_false, AcornVerif.Frame2.SeedDist.expect_const, le_rfl]
  · intro hSc ⟨RivalSeed, rivalDist, split, jointRegret, hSound, hJoint⟩
    let pDist := toFrame2SeedDist rivalDist
    let pSplit : PolyExpectedRegretParallelChannelFactorization (rspec.spec.withDist pDist)
        rspec.maxHorizon rspec.constituents :=
      { k := split.k
        splitHorizon := split.splitHorizon
        includeTerminalAct := split.includeTerminalAct
        member := fun j => ⟨fun s => toPolyAgent (split.member j s)⟩
        memberMix := fun j s hs => by
          obtain ⟨c, hc⟩ := split.memberConstituent j s
            ((mem_toFrame2SeedDist_iff rivalDist s).mp hs)
          refine ⟨c, ?_⟩
          change toPolyAgent (split.member j s) = rspec.constituents.agent c
          have hc' : split.member j s = ofPolyAgent (rspec.constituents.agent c) := hc
          rw [hc', toPolyAgent_ofPolyAgent]
        AdmissibleAct := split.AdmissibleAct
        ActChan := split.ActChan
        actProj := split.actProj
        combine := split.combine
        combineLegal := split.combineLegal
        StateChan := split.StateChan
        stateProj := split.stateProj
        stepChan := split.stepChan
        constituentAdmissible := fun j s hs i t ht => by
          have h := split.constituentAdmissible j s
            ((mem_toFrame2SeedDist_iff rivalDist s).mp hs) i t ht
          dsimp only [ofTrackBExpectedRegret, ofPolyWorldClass] at h
          rwa [stateAt_ofPolyWorld_eq, actionAt_ofPolyWorld_eq] at h
        jointRealizable := fun s hs i t ht st hReach hSt => by
          have h := split.jointRealizable s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs)
            i t ht st (exactReachable_of_poly hReach) (fun j => by
              dsimp only [ofTrackBExpectedRegret, ofPolyWorldClass]
              rw [stateAt_ofPolyWorld_eq]
              exact hSt j)
          obtain ⟨a, hLeg, hAdm, hProj⟩ := h
          exact ⟨a, hLeg, hAdm, fun j => by
            have hj := hProj j
            dsimp only [ofTrackBExpectedRegret, ofPolyWorldClass] at hj
            rwa [actionAt_ofPolyWorld_eq] at hj⟩
        combineAdmissible := fun i t ht st hReach acts hEx =>
          split.combineAdmissible i t ht st (exactReachable_of_poly hReach) acts hEx
        actProj_combine := fun i t ht st hReach acts hEx j =>
          split.actProjCombine i t ht st (exactReachable_of_poly hReach) acts hEx j
        nonInterfering := fun j i t ht st hReach a hLeg hAdm =>
          split.nonInterfering j i t ht st (exactReachable_of_poly hReach) a hLeg hAdm
        MemEquiv := split.MemEquiv
        memEquiv_init := split.memEquivInit
        channelLocal := fun j s hs i t ht m₁ m₂ st₁ st₂ hR1 hR2 hM hS =>
          split.channelLocal j s ((mem_toFrame2SeedDist_iff rivalDist s).mp hs) i t ht m₁ m₂ st₁ st₂
            (exactReachable_of_poly hR1) (exactReachable_of_poly hR2) hM hS
        jointRegret := jointRegret
        regretLeJoint := fun i h hMin hMax tr hVal =>
          hSound i h tr hMin hMax (validTrace_of_poly _ _ _ _ _ _ hVal)
        jointExpectBound := fun i h hMin hMax => by
          dsimp only [PolyExpectedRegretSpec.withDist]
          rw [toFrame2SeedDist_expect]
          have hEq : (fun s => jointRegret i h (fun j =>
              (fun t : Fin (split.splitHorizon + 1) =>
                split.stateProj j i
                  (polyTraceOf (rspec.family.world i) (toPolyAgent (split.member j s))
                    (rspec.family.start i) t.val).1,
               fun t : Fin (AcornVerif.Frame2.actSteps split.splitHorizon
                   split.includeTerminalAct) =>
                split.actProj j
                  (polyTraceOf (rspec.family.world i) (toPolyAgent (split.member j s))
                    (rspec.family.start i) t.val).2))) =
            (fun s => jointRegret i h (split.constituentChanProj i s)) := by
            funext s
            congr 1
            funext j
            apply Prod.ext <;> funext t <;>
              (dsimp only [ChannelSplit.constituentChanProj, ofTrackBExpectedRegret,
                ofPolyWorldClass];
               rw [← traceOf_ofPolyWorld_eq_polyTraceOf_at])
          change rivalDist.expect (fun s => jointRegret i h (fun j =>
              (fun t : Fin (split.splitHorizon + 1) =>
                split.stateProj j i
                  (polyTraceOf (rspec.family.world i) (toPolyAgent (split.member j s))
                    (rspec.family.start i) t.val).1,
               fun t : Fin (AcornVerif.Frame2.actSteps split.splitHorizon
                   split.includeTerminalAct) =>
                split.actProj j
                  (polyTraceOf (rspec.family.world i) (toPolyAgent (split.member j s))
                    (rspec.family.start i) t.val).2))) ≤ rspec.spec.bound h
          rw [hEq]
          exact hJoint i h hMin hMax }
    exact holds.frame2.nonFactorized (hScope hSc) RivalSeed pDist ⟨pSplit⟩
  · intro π σ i h hMin
    change (ofFrame2SeedDist rspec.spec.dist).expect (fun s =>
      rspec.spec.regret i h (jointTrace π σ (ofPolyWorld (rspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (rspec.family.start i))) ≤ rspec.spec.bound h
    rw [ofFrame2SeedDist_expect]
    have hEq : (fun s => rspec.spec.regret i h (jointTrace π σ (ofPolyWorld (rspec.family.world i))
        (ofPolyAgent (candidate.seeded.agent s)) (rspec.family.start i))) =
      (fun s => rspec.spec.regret i h (fun t =>
        (PolyKernel.stateAt
            (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ (rspec.family.world i)))
            (candidate.seeded.agent s) (rspec.family.start i) t,
         (toActionPerm π).invFun (PolyKernel.actionAt
            (permutePolyWorld (toActionPerm π) (relabelPolyWorld σ (rspec.family.world i)))
            (candidate.seeded.agent s) (rspec.family.start i) t)))) :=
      funext fun s => by
        congr 1
        funext t
        exact jointTrace_ofPolyWorld_eq π σ (rspec.family.world i) (candidate.seeded.agent s)
          (rspec.family.start i) t
    rw [hEq]
    exact holds.jointRelabelInvariant (toActionPerm π) σ i h hMin

end AcornVerif.Intent.Frame2.Linkage
