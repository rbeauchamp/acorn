module

public import AcornPrimitives.Sarsa

public section

namespace Acorn.Features

@[expose] def tieWindow : Binary32 := ⟨Acorn.Constants.tie1e6Bits⟩

structure PolicySnapshot (count : Word.Count) where
  values : Vector Binary32 count.word.toNat
  epsilon : SwiftTd.ExploreRate

variable {count : Word.Count}

@[expose] def firstAction (count : Word.Count) : Action count.word.toNat := ⟨0, count.positive⟩

def PolicySnapshot.bestCosted (snapshot : PolicySnapshot count) : Costed Binary32 := do
  let first ← Costed.op .read (snapshot.values.get (firstAction count))
  let skip := 1
  let values ← Costed.toList snapshot.values
  let rest ← Costed.drop skip values
  Costed.foldl (fun best value => Costed.op .compare (if best.Less value then value else best))
    first rest

theorem PolicySnapshot.bestCosted_within (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.bestCosted.Within κ
      (κ .read + (Library.toList.control (κ .visit) count.word.toNat +
        (Library.drop.control (κ .visit) 1 +
          Library.foldl.work (κ .visit) count.word.toNat (κ .compare)))) := by
  unfold PolicySnapshot.bestCosted
  refine Costed.bind_within (Costed.op_within _ _ κ) ?_
  refine Costed.bind_within (Costed.toList_within _ κ) ?_
  refine Costed.bind_within (Costed.drop_within _ _ κ) ?_
  refine (Costed.foldl_within fun _ _ _ => Costed.op_within _ _ κ).mono ?_
  exact Library.foldl.work_mono (by simp [Costed.drop_val, Costed.toList_val]) (Nat.le_refl _)

def PolicySnapshot.best (snapshot : PolicySnapshot count) : Binary32 :=
  snapshot.bestCosted.val

theorem PolicySnapshot.bestCosted_val (snapshot : PolicySnapshot count) :
    snapshot.bestCosted.val = snapshot.best := by
  rfl

theorem PolicySnapshot.best_def (snapshot : PolicySnapshot count) :
    snapshot.best = (snapshot.values.toList.drop 1).foldl
      (fun best value => if best.Less value then value else best)
      (snapshot.values.get (firstAction count)) := by
  simp only [PolicySnapshot.best, PolicySnapshot.bestCosted, Costed.bind_val, Costed.op_val,
    Costed.toList_val, Costed.drop_val, Costed.foldl_val]

def PolicySnapshot.candidatesCosted (snapshot : PolicySnapshot count) :
    Costed (List (Action count.word.toNat)) := do
  let top ← snapshot.bestCosted
  let threshold ← Costed.op .tieThreshold (top.sub tieWindow)
  let range ← Costed.finRange count.word.toNat
  Costed.filter (fun action => Costed.op .candidate
    (decide (threshold.LessOrEqual (snapshot.values.get action)))) range

theorem PolicySnapshot.candidatesCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    {bestBound : Nat} (bestFits : snapshot.bestCosted.Within κ bestBound) :
    snapshot.candidatesCosted.Within κ
      (bestBound + (κ .tieThreshold + (Library.finRange.control (κ .visit) count.word.toNat +
        Library.filter.work (κ .visit) count.word.toNat (κ .candidate)))) := by
  unfold PolicySnapshot.candidatesCosted
  refine Costed.bind_within bestFits ?_
  refine Costed.bind_within (Costed.op_within _ _ κ) ?_
  refine Costed.bind_within (Costed.finRange_within _ κ) ?_
  refine (Costed.filter_within fun _ _ => Costed.op_within _ _ κ).mono ?_
  simp [Costed.finRange_val]

def PolicySnapshot.candidates (snapshot : PolicySnapshot count) : List (Action count.word.toNat) :=
  snapshot.candidatesCosted.val

theorem PolicySnapshot.candidates_def (snapshot : PolicySnapshot count) :
    snapshot.candidates =
      let threshold := snapshot.best.sub tieWindow
      (List.finRange count.word.toNat).filter fun action =>
        decide (threshold.LessOrEqual (snapshot.values.get action)) := by
  simp only [PolicySnapshot.candidates, PolicySnapshot.candidatesCosted, Costed.bind_val,
    Costed.op_val, Costed.finRange_val, Costed.filter_val, PolicySnapshot.best]
  rfl

def reservoirCosted {actions : Nat} : List (Action actions) → UInt64 → Action actions →
    Rng.Xoshiro256 → Costed (Action actions × Rng.Xoshiro256)
  | [], _, pick, rng => Costed.op .visit (pick, rng)
  | action :: rest, seen, pick, rng =>
    let seen := seen + 1
    let draw := rng.nextBelow (Word.Count.ofWord seen)
    Costed.charge .visit <| Costed.charge .reservoirDraw <|
      reservoirCosted rest seen (if draw.1.val == 0 then action else pick) draw.2

theorem reservoirCosted_within {actions : Nat} (κ : Costs) (pending : List (Action actions))
    (seen : UInt64) (pick : Action actions) (rng : Rng.Xoshiro256) :
    (reservoirCosted pending seen pick rng).Within κ
      (pending.length * (κ .visit + κ .reservoirDraw) + κ .visit) := by
  induction pending generalizing seen pick rng with
  | nil => exact (Costed.op_within _ _ κ).mono (by omega)
  | cons action rest ih =>
    have restFits := ih (seen + 1)
      (if (rng.nextBelow (Word.Count.ofWord (seen + 1))).1.val == 0 then action else pick)
      (rng.nextBelow (Word.Count.ofWord (seen + 1))).2
    refine (Costed.charge_within (Costed.charge_within restFits)).mono ?_
    simp only [List.length_cons, Nat.succ_mul]
    omega

def reservoir {actions : Nat} (pending : List (Action actions)) (seen : UInt64)
    (pick : Action actions) (rng : Rng.Xoshiro256) : Action actions × Rng.Xoshiro256 :=
  (reservoirCosted pending seen pick rng).val

theorem reservoir_nil {actions : Nat} (seen : UInt64) (pick : Action actions)
    (rng : Rng.Xoshiro256) : reservoir [] seen pick rng = (pick, rng) := by
  simp only [reservoir, reservoirCosted, Costed.op_val]

theorem reservoir_cons {actions : Nat} (action : Action actions) (rest : List (Action actions))
    (seen : UInt64) (pick : Action actions) (rng : Rng.Xoshiro256) :
    reservoir (action :: rest) seen pick rng =
      let seen := seen + 1
      let draw := rng.nextBelow (Word.Count.ofWord seen)
      reservoir rest seen (if draw.1.val == 0 then action else pick) draw.2 := by
  simp only [reservoir, reservoirCosted, Costed.charge_val]

theorem reservoir_def {actions : Nat} (pending : List (Action actions)) (seen : UInt64)
    (pick : Action actions) (rng : Rng.Xoshiro256) :
    reservoir pending seen pick rng =
      match pending with
      | [] => (pick, rng)
      | action :: rest =>
        let seen := seen + 1
        let draw := rng.nextBelow (Word.Count.ofWord seen)
        reservoir rest seen (if draw.1.val == 0 then action else pick) draw.2 := by
  cases pending
  · exact reservoir_nil seen pick rng
  · exact reservoir_cons _ _ seen pick rng

theorem reservoir_support {actions : Nat} (pending : List (Action actions)) (seen : UInt64)
    (pick : Action actions) (rng : Rng.Xoshiro256) :
    (reservoir pending seen pick rng).1 = pick ∨ (reservoir pending seen pick rng).1 ∈ pending := by
  induction pending generalizing seen pick rng with
  | nil => exact Or.inl (congrArg Prod.fst (reservoir_nil seen pick rng))
  | cons action rest ih =>
    simp only [reservoir_cons]
    split
    · rcases ih (seen + 1) action (rng.nextBelow (Word.Count.ofWord (seen + 1))).2 with h | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
    · rcases ih (seen + 1) pick (rng.nextBelow (Word.Count.ofWord (seen + 1))).2 with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))

theorem first_reservoir_draw (rng : Rng.Xoshiro256) :
    (rng.nextBelow (Word.Count.ofWord 1)).1.val = 0 := by
  have bound := (rng.nextBelow (Word.Count.ofWord 1)).1.property
  have zero : (rng.nextBelow (Word.Count.ofWord 1)).1.val.toNat = 0 := by
    change (rng.nextBelow (Word.Count.ofWord 1)).1.val.toNat < 1 at bound
    omega
  exact UInt64.toNat_inj.mp zero

theorem reservoir_nonempty {actions : Nat} (action : Action actions)
    (rest : List (Action actions)) (pick : Action actions) (rng : Rng.Xoshiro256) :
    (reservoir (action :: rest) 0 pick rng).1 ∈ action :: rest := by
  rw [reservoir_cons]
  change (reservoir rest 1
    (if (rng.nextBelow (Word.Count.ofWord 1)).1.val == 0 then action else pick)
    (rng.nextBelow (Word.Count.ofWord 1)).2).1 ∈ action :: rest
  rw [first_reservoir_draw]
  simp only [beq_self_eq_true, ite_true]
  rcases reservoir_support rest 1 action (rng.nextBelow (Word.Count.ofWord 1)).2 with h | h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons.mpr (Or.inr h)

theorem reservoir_rng {actions : Nat} (pending : List (Action actions)) (seen : UInt64)
    (pick : Action actions) (rng : Rng.Xoshiro256) :
    (reservoir pending seen pick rng).2 = Rng.advance pending.length rng := by
  induction pending generalizing seen pick rng with
  | nil => exact congrArg Prod.snd (reservoir_nil seen pick rng)
  | cons action rest ih =>
    rw [reservoir_cons]
    dsimp only
    rw [ih _ _ _, Rng.nextBelow_transition]
    rfl

theorem PolicySnapshot.candidates_length (snapshot : PolicySnapshot count) :
    snapshot.candidates.length ≤ count.word.toNat := by
  have filtered := List.length_filter_le
    (fun action => decide ((snapshot.best.sub tieWindow).LessOrEqual (snapshot.values.get action)))
    (List.finRange count.word.toNat)
  simpa only [PolicySnapshot.candidates_def, List.length_finRange] using filtered

def PolicySnapshot.greedyCosted (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    Costed (Action count.word.toNat × Rng.Xoshiro256) := do
  let pending ← snapshot.candidatesCosted
  let chosen ← reservoirCosted pending 0 (firstAction count) rng
  let size ← Costed.length pending
  let spare ← Costed.range (count.word.toNat - size)
  Costed.foldl (fun drawn _ => Costed.op .reservoirDraw (drawn.1, (drawn.2.nextBelow count).2))
    chosen spare

theorem PolicySnapshot.greedyCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    (rng : Rng.Xoshiro256) {candBound : Nat}
    (candFits : snapshot.candidatesCosted.Within κ candBound) :
    (snapshot.greedyCosted rng).Within κ
      (candBound + ((count.word.toNat * (κ .visit + κ .reservoirDraw) + κ .visit) + κ .visit +
        Library.length.control (κ .visit) count.word.toNat +
        Library.range.control (κ .visit) count.word.toNat)) := by
  have fits : snapshot.candidatesCosted.val.length ≤ count.word.toNat := snapshot.candidates_length
  unfold PolicySnapshot.greedyCosted
  refine (Costed.bind_within candFits
    (Costed.bind_within (reservoirCosted_within κ _ 0 _ rng)
      (Costed.bind_within (Costed.length_within _ κ)
        (Costed.bind_within (Costed.range_within _ κ)
          (Costed.foldl_within fun _ _ _ => Costed.op_within _ _ κ))))).mono ?_
  simp only [Costed.length_val, Costed.range_val, List.length_range, Library.work, Library.control,
    Library.passes]
  generalize snapshot.candidatesCosted.val.length = taken at fits ⊢
  generalize count.word.toNat = size at fits ⊢
  obtain ⟨spare, rfl⟩ := Nat.exists_eq_add_of_le fits
  rw [Nat.add_sub_cancel_left]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

def PolicySnapshot.greedy (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    Action count.word.toNat × Rng.Xoshiro256 :=
  (snapshot.greedyCosted rng).val

theorem PolicySnapshot.greedyCosted_val (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.greedyCosted rng).val = snapshot.greedy rng := by
  rfl

theorem PolicySnapshot.greedy_def (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    snapshot.greedy rng =
      let chosen := reservoir snapshot.candidates 0 (firstAction count) rng
      (chosen.1, Rng.advance (count.word.toNat - snapshot.candidates.length) chosen.2) := by
  have spare : ∀ (items : List Nat) (drawn : Action count.word.toNat × Rng.Xoshiro256),
      items.foldl (fun drawn _ => (drawn.1, (drawn.2.nextBelow count).2)) drawn =
        (drawn.1, Rng.advance items.length drawn.2) := by
    intro items
    induction items with
    | nil => intro drawn; rfl
    | cons item rest ih =>
      intro drawn
      rw [List.foldl_cons, ih]
      rfl
  simp only [PolicySnapshot.greedy, PolicySnapshot.greedyCosted, Costed.bind_val,
    Costed.length_val, Costed.range_val, Costed.foldl_val, Costed.op_val,
    PolicySnapshot.candidates, reservoir]
  rw [spare, List.length_range]

theorem PolicySnapshot.greedy_action (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.greedy rng).1 = (reservoir snapshot.candidates 0 (firstAction count) rng).1 := by
  rw [PolicySnapshot.greedy_def]

theorem PolicySnapshot.greedy_rng (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.greedy rng).2 = Rng.advance count.word.toNat rng := by
  rw [PolicySnapshot.greedy_def]
  dsimp only
  rw [reservoir_rng, ← Rng.advance_add, Nat.add_sub_cancel' snapshot.candidates_length]

theorem PolicySnapshot.candidates_full (snapshot : PolicySnapshot count)
    (full : ∀ action, action ∈ snapshot.candidates) :
    snapshot.candidates = List.finRange count.word.toNat := by
  rw [PolicySnapshot.candidates_def] at full ⊢
  exact List.filter_eq_self.mpr fun action _ => (List.mem_filter.mp (full action)).2

theorem PolicySnapshot.greedy_full (snapshot : PolicySnapshot count)
    (full : ∀ action, action ∈ snapshot.candidates) (rng : Rng.Xoshiro256) :
    snapshot.greedy rng = reservoir snapshot.candidates 0 (firstAction count) rng := by
  rw [PolicySnapshot.greedy_def, snapshot.candidates_full full, List.length_finRange,
    Nat.sub_self]
  rfl

@[expose] def uniformAction (count : Word.Count) (rng : Rng.Xoshiro256) :
    Action count.word.toNat × Rng.Xoshiro256 :=
  let result := rng.nextBelow count
  (⟨result.1.val.toNat, result.1.property⟩, result.2)

theorem uniformAction_def (count : Word.Count) (rng : Rng.Xoshiro256) :
    uniformAction count rng =
      let result := rng.nextBelow count
      (⟨result.1.val.toNat, result.1.property⟩, result.2) := by
  rfl

def PolicySnapshot.probabilitiesCosted (snapshot : PolicySnapshot count) :
    Costed (Vector Binary32 count.word.toNat) := do
  let explore := snapshot.epsilon.value.div (Binary32.ofUInt64 count.word)
  let complement := Binary32.one.sub snapshot.epsilon.value
  let pending ← snapshot.candidatesCosted
  let size ← Costed.length pending
  let greedy := complement.div (Binary32.ofUInt64 size.toUInt64)
  let top ← snapshot.bestCosted
  let threshold := top.sub tieWindow
  Costed.charge .probabilitiesOpen <| Costed.mapVector (fun value => Costed.op .probability
    (explore.add (if threshold.LessOrEqual value then greedy else .zero))) snapshot.values

theorem PolicySnapshot.probabilitiesCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    {candBound bestBound : Nat}
    (candFits : snapshot.candidatesCosted.Within κ candBound)
    (bestFits : snapshot.bestCosted.Within κ bestBound) :
    snapshot.probabilitiesCosted.Within κ
      (candBound + Library.length.control (κ .visit) count.word.toNat + bestBound +
        κ .probabilitiesOpen +
        Library.vectorMap.work (κ .visit) count.word.toNat (κ .probability)) := by
  have size : Library.length.control (κ .visit) snapshot.candidatesCosted.val.length ≤
      Library.length.control (κ .visit) count.word.toNat :=
    Library.control_mono _ snapshot.candidates_length
  unfold PolicySnapshot.probabilitiesCosted
  refine (Costed.bind_within candFits
    (Costed.bind_within (Costed.length_within _ κ)
      (Costed.bind_within bestFits
        (Costed.charge_within
          (Costed.mapVector_within fun _ _ => Costed.op_within _ _ κ))))).mono ?_
  omega

def PolicySnapshot.probabilities (snapshot : PolicySnapshot count) : Vector Binary32 count.word.toNat :=
  snapshot.probabilitiesCosted.val

theorem PolicySnapshot.probabilitiesCosted_val (snapshot : PolicySnapshot count) :
    snapshot.probabilitiesCosted.val = snapshot.probabilities := by
  rfl

theorem PolicySnapshot.probabilities_def (snapshot : PolicySnapshot count) :
    snapshot.probabilities =
      let explore := snapshot.epsilon.value.div (Binary32.ofUInt64 count.word)
      let greedy := (Binary32.one.sub snapshot.epsilon.value).div
        (Binary32.ofUInt64 snapshot.candidates.length.toUInt64)
      let threshold := snapshot.best.sub tieWindow
      snapshot.values.map fun value => explore.add
        (if threshold.LessOrEqual value then greedy else .zero) := by
  simp only [PolicySnapshot.probabilities, PolicySnapshot.probabilitiesCosted, Costed.bind_val,
    Costed.length_val, Costed.charge_val, Costed.mapVector_val, Costed.op_val,
    PolicySnapshot.candidates, PolicySnapshot.best]
  rfl

theorem PolicySnapshot.best_less (snapshot : PolicySnapshot count) :
    snapshot.best = (snapshot.values.toList.drop 1).foldl
      (fun best value => if best.less value then value else best)
      (snapshot.values.get (firstAction count)) := by
  simp only [PolicySnapshot.best_def, Binary32.less_iff]

structure PolicyDecision (count : Word.Count) where
  private mk ::
  snapshot : PolicySnapshot count
  action : Action count.word.toNat
  explored : Bool

def PolicyDecision.stored (snapshot : PolicySnapshot count) (action : Action count.word.toNat)
    (explored : Bool) : PolicyDecision count := ⟨snapshot, action, explored⟩

theorem PolicyDecision.stored_snapshot (snapshot : PolicySnapshot count) (action : Action count.word.toNat)
    (explored : Bool) : (PolicyDecision.stored snapshot action explored).snapshot = snapshot := by
  rfl

theorem PolicyDecision.stored_action (snapshot : PolicySnapshot count) (action : Action count.word.toNat)
    (explored : Bool) : (PolicyDecision.stored snapshot action explored).action = action := by
  rfl

theorem PolicyDecision.stored_explored (snapshot : PolicySnapshot count) (action : Action count.word.toNat)
    (explored : Bool) : (PolicyDecision.stored snapshot action explored).explored = explored := by
  rfl

theorem PolicyDecision.stored_eta (decision : PolicyDecision count) :
    PolicyDecision.stored decision.snapshot decision.action decision.explored = decision := by rfl

def PolicySnapshot.drawCosted (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    Costed (PolicyDecision count × Rng.Xoshiro256) :=
  let branch := rng.nextF64
  let explored := branch.1.less (Conversion.widen snapshot.epsilon.value)
  Costed.charge .drawClose <| Costed.bind
    (if explored then Costed.op .uniform (uniformAction count branch.2)
      else snapshot.greedyCosted branch.2)
    fun chosen => Costed.pure (⟨snapshot, chosen.1, explored⟩, chosen.2)

theorem PolicySnapshot.drawCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    (rng : Rng.Xoshiro256) {bound : Nat}
    (greedy : ∀ rng', (snapshot.greedyCosted rng').Within κ bound) :
    (snapshot.drawCosted rng).Within κ (κ .drawClose + max (κ .uniform) bound) := by
  unfold PolicySnapshot.drawCosted
  dsimp only
  rw [← Costed.bind_eq]
  exact Costed.charge_within ((Costed.bind_within_all
    (Costed.within_ite (bound := max (κ .uniform) bound)
      ((Costed.op_within _ _ κ).mono (Nat.le_max_left _ _))
      ((greedy _).mono (Nat.le_max_right _ _)))
    fun _ => Costed.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _)))

def PolicySnapshot.draw (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    PolicyDecision count × Rng.Xoshiro256 :=
  (snapshot.drawCosted rng).val

theorem PolicySnapshot.draw_def (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    snapshot.draw rng =
      let branch := rng.nextF64
      let explored := branch.1.less (Conversion.widen snapshot.epsilon.value)
      let chosen := if explored then uniformAction count branch.2 else snapshot.greedy branch.2
      (PolicyDecision.stored snapshot chosen.1 explored, chosen.2) := by
  unfold PolicySnapshot.draw PolicySnapshot.drawCosted
  rw [Costed.charge_val, ← Costed.bind_eq, Costed.bind_val, Costed.pure_val]
  dsimp only
  cases rng.nextF64.1.less (Conversion.widen snapshot.epsilon.value) <;>
    simp only [↓reduceIte, Bool.false_eq_true, Costed.op_val, PolicySnapshot.greedy,
      PolicyDecision.stored]

def PolicyDecision.continuation (decision : PolicyDecision count) : Binary32 :=
  decision.snapshot.values.get decision.action

def PolicyDecision.probabilities (decision : PolicyDecision count) : Vector Binary32 count.word.toNat :=
  decision.snapshot.probabilities

theorem PolicyDecision.continuation_selected (decision : PolicyDecision count) :
    decision.continuation = decision.snapshot.values.get decision.action := by
  rfl

theorem PolicySnapshot.draw_snapshot (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.draw rng).1.snapshot = snapshot := by
  rw [PolicySnapshot.draw_def]
  rfl

theorem PolicySnapshot.draw_admitted (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.draw rng).1.action.val < count.word.toNat := (snapshot.draw rng).1.action.isLt

theorem PolicySnapshot.draw_rng (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.draw rng).2 =
      let branch := rng.nextF64
      if branch.1.less (Conversion.widen snapshot.epsilon.value) then
        (uniformAction count branch.2).2
      else Rng.advance count.word.toNat branch.2 := by
  rw [PolicySnapshot.draw_def]
  dsimp only
  split
  · rfl
  · exact PolicySnapshot.greedy_rng snapshot _

theorem PolicySnapshot.draw_rate (left right : PolicySnapshot count)
    (rate : left.epsilon = right.epsilon) (rng : Rng.Xoshiro256) :
    (left.draw rng).1.explored = (right.draw rng).1.explored ∧
      (left.draw rng).2 = (right.draw rng).2 := by
  refine ⟨?_, ?_⟩
  · rw [PolicySnapshot.draw_def, PolicySnapshot.draw_def, rate]
    simp only [PolicyDecision.stored_explored]
  · rw [PolicySnapshot.draw_rng, PolicySnapshot.draw_rng, rate]

theorem PolicySnapshot.draw_decision (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.draw rng).1 =
      let branch := rng.nextF64
      let explored := branch.1.less (Conversion.widen snapshot.epsilon.value)
      let chosen := if explored then uniformAction count branch.2
        else reservoir snapshot.candidates 0 (firstAction count) branch.2
      PolicyDecision.stored snapshot chosen.1 explored := by
  rw [PolicySnapshot.draw_def]
  dsimp only
  split
  · rfl
  · rw [PolicySnapshot.greedy_action]

theorem PolicySnapshot.draw_full (snapshot : PolicySnapshot count)
    (full : ∀ action, action ∈ snapshot.candidates) (rng : Rng.Xoshiro256) :
    snapshot.draw rng =
      let branch := rng.nextF64
      let explored := branch.1.less (Conversion.widen snapshot.epsilon.value)
      let chosen := if explored then uniformAction count branch.2
        else reservoir snapshot.candidates 0 (firstAction count) branch.2
      (PolicyDecision.stored snapshot chosen.1 explored, chosen.2) := by
  rw [PolicySnapshot.draw_def]
  dsimp only
  rw [PolicySnapshot.greedy_full snapshot full]

def Controller.policyStepCosted {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) :
    Costed (Controller config dimension count.word.toNat) :=
  Costed.charge .policyOpen <|
    controller.valuesStepCosted features decision.snapshot.values decision.action reward
      (Portable.pow config.rule.gamma duration) (Portable.pow controller.traceDecay duration)

theorem Controller.policyStepCosted_within {config : Acorn.Config} {dimension : Dimension}
    (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) {valBound : Nat}
    (valFits : (controller.valuesStepCosted features decision.snapshot.values decision.action reward
      (Portable.pow config.rule.gamma duration) (Portable.pow controller.traceDecay duration)).Within
      κ valBound) :
    (controller.policyStepCosted features decision reward duration).Within κ
      (κ .policyOpen + valBound) :=
  Costed.charge_within valFits

def Controller.policyStep {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) : Controller config dimension count.word.toNat :=
  (controller.policyStepCosted features decision reward duration).val

theorem Controller.policyStep_def {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) :
    controller.policyStep features decision reward duration =
      controller.valuesStep features decision.snapshot.values decision.action reward
        (Portable.pow config.rule.gamma duration) (Portable.pow controller.traceDecay duration) := by
  simp only [Controller.policyStep, Controller.policyStepCosted, Costed.charge_val,
    Controller.valuesStepCosted_val]

def Controller.snapshotCosted {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    Costed (PolicySnapshot count) := do
  let values ← controller.predictAllCosted features
  Costed.op .snapshot ⟨values, epsilon⟩

theorem Controller.snapshotCosted_within {config : Acorn.Config} {dimension : Dimension}
    (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) {predBound : Nat}
    (predFits : (controller.predictAllCosted features).Within κ predBound) :
    (controller.snapshotCosted features epsilon).Within κ (predBound + κ .snapshot) :=
  Costed.bind_within predFits (Costed.op_within _ _ κ)

def Controller.snapshot {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) : PolicySnapshot count :=
  (controller.snapshotCosted features epsilon).val

theorem Controller.snapshotCosted_val {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    (controller.snapshotCosted features epsilon).val = controller.snapshot features epsilon := by
  rfl

theorem Controller.snapshot_def {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    controller.snapshot features epsilon = ⟨controller.predictAll features, epsilon⟩ := by
  simp only [Controller.snapshot, Controller.snapshotCosted, Costed.bind_val, Costed.op_val,
    Controller.predictAllCosted_val]

def Controller.exploreRateCosted {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) : Costed SwiftTd.ExploreRate := do
  let initial := (Binary32.zero, 0)
  let rows ← Costed.toList controller.learners
  let totals ← Costed.foldl (fun (sum, count) learner => do
    let contribution ← learner.state.normalizedStepSizeSumCosted
    Costed.op .rateTerm (sum.add contribution.1, count + contribution.2)) initial rows
  Costed.op .rateClose (SwiftTd.ExploreRate.project <| if totals.2 == 0 then
    (controller.learners.get (firstAction count)).state.initialNormalizedStepSize config
  else totals.1.div (Binary32.ofUInt64 totals.2.toUInt64))

theorem Controller.exploreRateCosted_within {config : Acorn.Config} {dimension : Dimension}
    (κ : Costs) (controller : Controller config dimension count.word.toNat) {normBound : Nat}
    (normFits : ∀ learner : Managed config dimension,
      learner.state.normalizedStepSizeSumCosted.Within κ normBound) :
    controller.exploreRateCosted.Within κ
      (Library.toList.control (κ .visit) count.word.toNat +
        Library.foldl.work (κ .visit) count.word.toNat (normBound + κ .rateTerm) +
        κ .rateClose) := by
  unfold Controller.exploreRateCosted
  refine Costed.Within.mono
    (a := Library.toList.control (κ .visit) count.word.toNat +
      (Library.foldl.work (κ .visit) count.word.toNat (normBound + κ .rateTerm) +
        κ .rateClose)) ?_ (by omega)
  refine Costed.bind_within (Costed.toList_within _ κ) ?_
  refine Costed.bind_within ((Costed.foldl_within
    (bound := normBound + κ .rateTerm) fun acc learner _ => ?_).mono ?_)
    (Costed.op_within _ _ κ)
  · obtain ⟨_, _⟩ := acc
    exact Costed.bind_within (normFits learner) (Costed.op_within _ _ κ)
  · simp [Costed.toList_val]

def Controller.exploreRate {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) : SwiftTd.ExploreRate :=
  controller.exploreRateCosted.val

theorem Controller.exploreRateCosted_val {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) :
    controller.exploreRateCosted.val = controller.exploreRate := by
  rfl

theorem Controller.exploreRate_def {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) :
    controller.exploreRate =
      let totals := controller.learners.toList.foldl (fun (sum, count) learner =>
        let contribution := learner.state.normalizedStepSizeSum
        (sum.add contribution.1, count + contribution.2)) (Binary32.zero, 0)
      SwiftTd.ExploreRate.project <| if totals.2 == 0 then
        (controller.learners.get (firstAction count)).state.initialNormalizedStepSize config
      else totals.1.div (Binary32.ofUInt64 totals.2.toUInt64) := by
  simp only [Controller.exploreRate, Controller.exploreRateCosted, Costed.bind_val,
    Costed.toList_val, Costed.foldl_val, Costed.op_val, NumericState.normalizedStepSizeSumCosted_val]

def PolicySnapshot.expectedCosted (snapshot : PolicySnapshot count) : Costed Binary32 := do
  let first ← Costed.op .read (snapshot.values.get (firstAction count))
  let values ← Costed.toList snapshot.values
  let lower ← Costed.foldl (fun lo v => Costed.op .compare (if v.less lo then v else lo))
    first values
  let upper ← snapshot.bestCosted
  let threshold ← Costed.op .tieThreshold (upper.sub tieWindow)
  let totals ← Costed.foldl (fun (all, tied, n) v => Costed.op .expectedTerm
    (all.add (Conversion.widen v),
      if threshold.lessOrEqual v then tied.add (Conversion.widen v) else tied,
      if threshold.lessOrEqual v then n + 1 else n))
    (Binary64.ofUInt64 0, Binary64.ofUInt64 0, 0) values
  let eps := Conversion.widen snapshot.epsilon.value
  let value := ((Binary64.ofUInt64 1).sub eps).mul
    (totals.2.1.div (Binary64.ofUInt64 totals.2.2.toUInt64))
  let value := value.add (eps.mul (totals.1.div (Binary64.ofUInt64 count.word)))
  Costed.op .expectedClose ((Conversion.narrow value).saturate lower upper)

theorem PolicySnapshot.expectedCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    {bestBound : Nat} (bestFits : snapshot.bestCosted.Within κ bestBound) :
    snapshot.expectedCosted.Within κ
      (κ .read + (Library.toList.control (κ .visit) count.word.toNat +
        (Library.foldl.work (κ .visit) count.word.toNat (κ .compare) +
          (bestBound + (κ .tieThreshold +
            (Library.foldl.work (κ .visit) count.word.toNat (κ .expectedTerm) +
              κ .expectedClose)))))) := by
  unfold PolicySnapshot.expectedCosted
  refine Costed.bind_within (Costed.op_within _ _ κ) ?_
  refine Costed.bind_within (Costed.toList_within _ κ) ?_
  refine Costed.bind_within ((Costed.foldl_within fun _ _ _ => Costed.op_within _ _ κ).mono ?_) ?_
  · simp [Costed.toList_val]
  refine Costed.bind_within bestFits ?_
  refine Costed.bind_within (Costed.op_within _ _ κ) ?_
  refine Costed.bind_within
    ((Costed.foldl_within (bound := κ .expectedTerm) fun acc _ _ => ?_).mono ?_) ?_
  · obtain ⟨_, _, _⟩ := acc
    exact Costed.op_within _ _ κ
  · simp [Costed.toList_val]
  · exact Costed.op_within _ _ κ

@[expose] def PolicySnapshot.expected (snapshot : PolicySnapshot count) : Binary32 :=
  snapshot.expectedCosted.val

theorem PolicySnapshot.expectedCosted_val (snapshot : PolicySnapshot count) :
    snapshot.expectedCosted.val = snapshot.expected := by
  rfl

theorem PolicySnapshot.expected_def (snapshot : PolicySnapshot count) :
    snapshot.expected =
      let first := snapshot.values.get (firstAction count)
      let lower := snapshot.values.toList.foldl (fun lo v => if v.less lo then v else lo) first
      let upper := snapshot.best
      let threshold := upper.sub tieWindow
      let totals := snapshot.values.toList.foldl (fun (all, tied, n) v =>
        (all.add (Conversion.widen v),
          if threshold.lessOrEqual v then tied.add (Conversion.widen v) else tied,
          if threshold.lessOrEqual v then n + 1 else n))
        (Binary64.ofUInt64 0, Binary64.ofUInt64 0, 0)
      let eps := Conversion.widen snapshot.epsilon.value
      let value := ((Binary64.ofUInt64 1).sub eps).mul
        (totals.2.1.div (Binary64.ofUInt64 totals.2.2.toUInt64))
      let value := value.add (eps.mul (totals.1.div (Binary64.ofUInt64 count.word)))
      (Conversion.narrow value).saturate lower upper := by
  simp only [PolicySnapshot.expected, PolicySnapshot.expectedCosted, Costed.bind_val,
    Costed.op_val, Costed.toList_val, Costed.foldl_val, PolicySnapshot.best]
  rfl

def PolicySnapshot.consistentCosted (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) : Costed Bool := do
  let masses ← snapshot.probabilitiesCosted
  Costed.vectorEq masses behaviour

theorem PolicySnapshot.consistentCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) {probBound : Nat}
    (probFits : snapshot.probabilitiesCosted.Within κ probBound) :
    (snapshot.consistentCosted behaviour).Within κ
      (probBound + Library.vectorEq.control (κ .visit + κ .compare) count.word.toNat) :=
  Costed.bind_within probFits (Costed.vectorEq_within _ behaviour κ)

def PolicySnapshot.consistent (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) : Bool :=
  (snapshot.consistentCosted behaviour).val

theorem PolicySnapshot.consistentCosted_val (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) :
    (snapshot.consistentCosted behaviour).val = snapshot.consistent behaviour := by
  rfl

theorem PolicySnapshot.consistent_def (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) :
    snapshot.consistent behaviour = decide (snapshot.probabilities = behaviour) := by
  simp only [PolicySnapshot.consistent, PolicySnapshot.consistentCosted, Costed.bind_val,
    Costed.vectorEq_val, PolicySnapshot.probabilities]
  rfl

theorem PolicySnapshot.consistent_iff (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) :
    snapshot.consistent behaviour = true ↔ snapshot.probabilities = behaviour := by
  simp [PolicySnapshot.consistent_def]

theorem PolicySnapshot.consistent_mass (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) (action : Action count.word.toNat)
    (consistent : snapshot.consistent behaviour = true) :
    snapshot.probabilities.get action = behaviour.get action := by
  rw [(snapshot.consistent_iff behaviour).mp consistent]

theorem PolicyDecision.consistent_own (decision : PolicyDecision count) :
    decision.snapshot.consistent decision.probabilities = true :=
  (decision.snapshot.consistent_iff _).mpr rfl

def PolicySnapshot.massCosted (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) : Costed SwiftTd.ExploreRate := do
  let masses ← snapshot.probabilitiesCosted
  Costed.op .probability (SwiftTd.ExploreRate.project (masses.get action))

theorem PolicySnapshot.massCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) {probBound : Nat}
    (probFits : snapshot.probabilitiesCosted.Within κ probBound) :
    (snapshot.massCosted action).Within κ (probBound + κ .probability) :=
  Costed.bind_within probFits (Costed.op_within _ _ κ)

def PolicySnapshot.mass (snapshot : PolicySnapshot count) (action : Action count.word.toNat) :
    SwiftTd.ExploreRate :=
  (snapshot.massCosted action).val

theorem PolicySnapshot.mass_def (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) :
    snapshot.mass action = SwiftTd.ExploreRate.project (snapshot.probabilities.get action) := by
  simp only [PolicySnapshot.mass, PolicySnapshot.massCosted, Costed.bind_val, Costed.op_val,
    PolicySnapshot.probabilities]

def Controller.backupErrorCosted {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) (snapshot : PolicySnapshot count)
    (reward : Binary32) : Costed Binary32 := do
  let gamma := config.rule.gamma
  let expected ← snapshot.expectedCosted
  Costed.op .learnerError ((reward.add (gamma.mul expected)).sub controller.vOld)

theorem Controller.backupErrorCosted_within {config : Acorn.Config} {dimension : Dimension}
    (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (snapshot : PolicySnapshot count) (reward : Binary32) {expBound : Nat}
    (expFits : snapshot.expectedCosted.Within κ expBound) :
    (controller.backupErrorCosted snapshot reward).Within κ (expBound + κ .learnerError) :=
  Costed.bind_within expFits (Costed.op_within _ _ κ)

def Controller.backupError {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) (snapshot : PolicySnapshot count)
    (reward : Binary32) : Binary32 :=
  (controller.backupErrorCosted snapshot reward).val

theorem Controller.backupErrorCosted_val {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) (snapshot : PolicySnapshot count)
    (reward : Binary32) :
    (controller.backupErrorCosted snapshot reward).val =
      controller.backupError snapshot reward := by
  rfl

theorem Controller.backupError_def {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat) (snapshot : PolicySnapshot count)
    (reward : Binary32) :
    controller.backupError snapshot reward =
      (reward.add (config.rule.gamma.mul snapshot.expected)).sub controller.vOld := by
  simp only [Controller.backupError, Controller.backupErrorCosted, Costed.bind_val, Costed.op_val,
    PolicySnapshot.expected]

def Controller.backupStepCosted {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) (reward : Binary32) :
    Costed (Controller config dimension count.word.toNat) := do
  let lag := snapshot.values.get action
  let delta ← controller.backupErrorCosted snapshot reward
  let decay := controller.traceDecay
  let mass ← snapshot.massCosted action
  controller.creditStepCosted features action lag delta (decay.mul mass.value)

theorem Controller.backupStepCosted_within {config : Acorn.Config} {dimension : Dimension}
    (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) (reward : Binary32) {errBound massBound creditBound : Nat}
    (errFits : (controller.backupErrorCosted snapshot reward).Within κ errBound)
    (massFits : (snapshot.massCosted action).Within κ massBound)
    (creditFits : ∀ d dec,
      (controller.creditStepCosted features action (snapshot.values.get action) d dec).Within κ
        creditBound) :
    (controller.backupStepCosted features snapshot action reward).Within κ
      (errBound + (massBound + creditBound)) :=
  Costed.bind_within errFits (Costed.bind_within massFits (creditFits _ _))

def Controller.backupStep {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) (reward : Binary32) :
    Controller config dimension count.word.toNat :=
  (controller.backupStepCosted features snapshot action reward).val

theorem Controller.backupStepCosted_val {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) (reward : Binary32) :
    (controller.backupStepCosted features snapshot action reward).val =
      controller.backupStep features snapshot action reward := by
  rfl

theorem Controller.backupStep_def {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) (reward : Binary32) :
    controller.backupStep features snapshot action reward =
      controller.creditStep features action (snapshot.values.get action)
        (controller.backupError snapshot reward)
        (controller.traceDecay.mul (snapshot.mass action).value) := by
  simp only [Controller.backupStep, Controller.backupStepCosted, Costed.bind_val,
    Controller.creditStepCosted_val, Controller.backupError, PolicySnapshot.mass]

theorem PolicySnapshot.mass_bounded (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) :
    SwiftTd.exploreRange.Contains (snapshot.mass action).value := (snapshot.mass action).legal

theorem Controller.backupStep_lag {config : Acorn.Config} {dimension : Dimension}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) (reward : Binary32) :
    (controller.backupStep features snapshot action reward).vOld = snapshot.values.get action := by
  rw [Controller.backupStep_def, Controller.creditStep_eq]

end Acorn.Features
