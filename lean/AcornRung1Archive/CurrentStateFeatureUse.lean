module

public import AcornRung1Archive.CurrentLearnerStep
public import AcornRung1Archive.CurrentOnePlace
public import AcornRung1Archive.Targets.LearnedStateAcorn

@[expose] public section

namespace AcornVerif.CurrentStateFeatureUse
open Acorn Acorn.Features Acorn.Handcrafted
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds
open AcornVerif.CurrentControl AcornVerif.CurrentCreditHorizon AcornVerif.CurrentExplorer
open AcornVerif.CurrentFirstChoice AcornVerif.CurrentFirstCredit AcornVerif.CurrentFrameSize
open AcornVerif.CurrentFrameSlots AcornVerif.CurrentGridWorld AcornVerif.CurrentLearnerStep
open AcornVerif.CurrentOnePlace AcornVerif.CurrentPreReward AcornVerif.CurrentTraceCounts
open AcornVerif.CurrentConcealedTargetRung AcornVerif.CurrentConcealedTargetRungChoice
open SwiftTd (ActiveSet)

section Lists

private theorem nodup_subset_length {α : Type} :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, ys, hnd, hsub => by
    classical
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ ys := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ rest, x ∈ ys.erase a := fun x hx =>
      have hne : x ≠ a := fun heq => ha (heq ▸ hx)
      (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := nodup_subset_length rest (ys.erase a) hrest hsub'
    have hlen : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hmem]
      have hpos : 0 < ys.length := List.length_pos_of_mem hmem
      omega
    simp only [List.length_cons]
    omega

private theorem range'_zero_succ (n : ℕ) :
    List.range' 0 (n + 1) = List.range' 0 n ++ [n] := by
  have h : ∀ s k, List.range' s (k + 1) = List.range' s k ++ [s + k] := by
    intro s k
    induction k generalizing s with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [List.range'_succ]
      rw [ih (s + 1), ← List.cons_append, ← List.range'_succ]
      have hAdd : s + 1 + k = s + (k + 1) := by omega
      rw [hAdd]
  simpa using h 0 n

private theorem countP_split {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP p = xs.countP (fun x => p x && q x) + xs.countP (fun x => p x && !q x) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem countP_le_of_subset {α : Type} (xs ys : List α)
    (hnd : xs.Nodup) (p : α → Bool) (hsub : ∀ x ∈ xs, p x = true → x ∈ ys) :
    xs.countP p ≤ ys.length := by
  rw [List.countP_eq_length_filter]
  exact nodup_subset_length (xs.filter p) ys (hnd.filter p) fun x hx =>
    hsub x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2

private theorem shared_le_of_cover {dimension : Dimension}
    (extNext extLaid baseNext baseLaid : ActiveSet dimension) (extra : List (FeatIdx dimension))
    (hNext : ∀ s ∈ extNext.indices, s ∈ baseNext.indices ∨ s ∈ extra)
    (hLaid : ∀ s ∈ extLaid.indices, s ∈ baseLaid.indices ∨ s ∈ extra) :
    shared extNext extLaid ≤ shared baseNext baseLaid + extra.length := by
  unfold shared
  rw [countP_split extNext.indices (fun s => decide (s ∈ extLaid.indices))
      (fun s => decide (s ∈ extra))]
  have h1 : extNext.indices.countP
      (fun s => decide (s ∈ extLaid.indices) && decide (s ∈ extra)) ≤ extra.length :=
    countP_le_of_subset extNext.indices extra extNext.nodup _ fun s _ h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
  have h2 : extNext.indices.countP
      (fun s => decide (s ∈ extLaid.indices) && !decide (s ∈ extra)) ≤
      (baseNext.indices.filter (fun s => decide (s ∈ baseLaid.indices))).length :=
    countP_le_of_subset extNext.indices _ extNext.nodup _ fun s hs h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at h
      have hBN : s ∈ baseNext.indices := (hNext s hs).resolve_right h.2
      have hBL : s ∈ baseLaid.indices := (hLaid s h.1).resolve_right h.2
      exact List.mem_filter.mpr ⟨hBN, decide_eq_true hBL⟩
  rw [← List.countP_eq_length_filter] at h2
  omega

private theorem shared_ge_of_subset {dimension : Dimension}
    (baseNext baseLaid extNext extLaid : ActiveSet dimension)
    (hNext : ∀ s ∈ baseNext.indices, s ∈ extNext.indices)
    (hLaid : ∀ s ∈ baseLaid.indices, s ∈ extLaid.indices) :
    shared baseNext baseLaid ≤ shared extNext extLaid := by
  unfold shared
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact nodup_subset_length _ _ (baseNext.nodup.filter _) fun s hs => by
    obtain ⟨hBN, hBL⟩ := List.mem_filter.mp hs
    exact List.mem_filter.mpr ⟨hNext s hBN, decide_eq_true (hLaid s (of_decide_eq_true hBL))⟩

end Lists

section SlotStep

def insertOpt {dimension : Dimension} (active : ActiveSet dimension)
    (extra : Option (FeatIdx dimension)) : ActiveSet dimension :=
  match extra with
  | none => active
  | some slot => Features.insert active slot

theorem insertOpt_none {dimension : Dimension} (active : ActiveSet dimension) :
    insertOpt active none = active := rfl

theorem mem_insertOpt {dimension : Dimension} (active : ActiveSet dimension)
    (extra : Option (FeatIdx dimension)) (query : FeatIdx dimension) :
    query ∈ (insertOpt active extra).indices ↔
      query ∈ active.indices ∨ extra = some query := by
  cases extra with
  | none => simp [insertOpt]
  | some slot =>
    simp only [insertOpt, mem_insert, Option.some.injEq]
    constructor
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.symm

theorem insertOpt_length {dimension : Dimension} (active : ActiveSet dimension)
    (extra : Option (FeatIdx dimension)) :
    (insertOpt active extra).indices.length ≤ active.indices.length + 1 := by
  cases extra with
  | none => exact Nat.le_succ _
  | some slot => exact insert_length active slot

theorem shared_insertOpt_fixed_le {dimension : Dimension} (f1 f2 : ActiveSet dimension)
    (fixed : FeatIdx dimension) (e1 e2 : Option (FeatIdx dimension))
    (h1 : e1 = none ∨ e1 = some fixed) (h2 : e2 = none ∨ e2 = some fixed) :
    shared (insertOpt f1 e1) (insertOpt f2 e2) ≤ shared f1 f2 + 1 := by
  have hle := shared_le_of_cover (insertOpt f1 e1) (insertOpt f2 e2) f1 f2 [fixed]
    (fun s hs => by
      rcases (mem_insertOpt f1 e1 s).mp hs with hIn | hEq
      · exact Or.inl hIn
      · rcases h1 with rfl | rfl
        · cases hEq
        · exact Or.inr (List.mem_singleton.mpr (Option.some.inj hEq).symm))
    (fun s hs => by
      rcases (mem_insertOpt f2 e2 s).mp hs with hIn | hEq
      · exact Or.inl hIn
      · rcases h2 with rfl | rfl
        · cases hEq
        · exact Or.inr (List.mem_singleton.mpr (Option.some.inj hEq).symm))
  simpa using hle

theorem shared_insertOpt_any_le {dimension : Dimension} (f1 f2 : ActiveSet dimension)
    (e1 e2 : Option (FeatIdx dimension)) :
    shared (insertOpt f1 e1) (insertOpt f2 e2) ≤ shared f1 f2 + 2 := by
  let extra : List (FeatIdx dimension) := e1.toList ++ e2.toList
  have hlen : extra.length ≤ 2 := by
    cases e1 <;> cases e2 <;> simp [extra]
  have hle := shared_le_of_cover (insertOpt f1 e1) (insertOpt f2 e2) f1 f2 extra
    (fun s hs => by
      rcases (mem_insertOpt f1 e1 s).mp hs with hIn | hEq
      · exact Or.inl hIn
      · subst hEq; exact Or.inr (by simp [extra]))
    (fun s hs => by
      rcases (mem_insertOpt f2 e2 s).mp hs with hIn | hEq
      · exact Or.inl hIn
      · subst hEq; exact Or.inr (by simp [extra]))
  omega

theorem shared_insertOpt_ge {dimension : Dimension} (f1 f2 : ActiveSet dimension)
    (e1 e2 : Option (FeatIdx dimension)) :
    shared f1 f2 ≤ shared (insertOpt f1 e1) (insertOpt f2 e2) :=
  shared_ge_of_subset f1 f2 (insertOpt f1 e1) (insertOpt f2 e2)
    (fun s hs => (mem_insertOpt f1 e1 s).mpr (Or.inl hs))
    (fun s hs => (mem_insertOpt f2 e2 s).mpr (Or.inl hs))

theorem shared_insert_fresh_both {dimension : Dimension} (f1 f2 : ActiveSet dimension)
    (slot : FeatIdx dimension) (h1 : slot ∉ f1.indices) :
    shared (Features.insert f1 slot) (Features.insert f2 slot) = shared f1 f2 + 1 := by
  unfold shared
  have hIns : (Features.insert f1 slot).indices = f1.indices ++ [slot] := by
    simp [insert_order, h1]
  rw [hIns, List.countP_append]
  have hLeft : f1.indices.countP (fun s => decide (s ∈ (Features.insert f2 slot).indices)) =
      f1.indices.countP (fun s => decide (s ∈ f2.indices)) := by
    apply List.countP_congr
    intro s hs
    have hne : s ≠ slot := fun heq => h1 (heq ▸ hs)
    simp [mem_insert, hne]
  have hRight : [slot].countP (fun s => decide (s ∈ (Features.insert f2 slot).indices)) = 1 := by
    simp [mem_insert]
  rw [hLeft, hRight]

theorem shared_insert_fresh_left {dimension : Dimension} (f1 f2 : ActiveSet dimension)
    (slot : FeatIdx dimension) (h1 : slot ∉ f1.indices) (h2 : slot ∉ f2.indices) :
    shared (Features.insert f1 slot) f2 = shared f1 f2 := by
  unfold shared
  have hIns : (Features.insert f1 slot).indices = f1.indices ++ [slot] := by
    simp [insert_order, h1]
  rw [hIns, List.countP_append]
  simp [h2]

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

def actWithSlot (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (extra : Option (FeatIdx dimension)) :
    Agent interface profile config criterion dimension planning ×
      TemporalDecision interface.actions :=
  let prepared := state.advanceClock
  let frame := (prepared.frameCosted percept.frame).val
  let active := insertOpt frame.active extra
  let result := prepared.control.alignedStep prepared.aligned planning active percept.frame
    percept.reward percept.frame.achieved
  let next : Agent interface profile config criterion dimension planning :=
    ⟨result.1.1, result.2.2, prepared.control.step_episodes result.1.1 prepared.episodes planning
      active percept.frame percept.reward percept.frame.achieved result.1.2 result.2.1⟩
  (next.retire frame.units, result.1.2)

theorem actWithSlot_none (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    actWithSlot state percept none = state.act percept := rfl

def augmentedAgent (init : Agent interface profile config criterion dimension planning)
    {M : Type} (coldM : M)
    (extra : Agent interface profile config criterion dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M) :
    Kernel.Agent interface where
  Memory := Agent interface profile config criterion dimension planning × M
  initial := (init, coldM)
  act := fun state percept =>
    let stepExtra := extra state.1 state.2 percept
    let acted := actWithSlot state.1 percept stepExtra.1
    (acted.2.action, (acted.1, stepExtra.2))

theorem augmentedAgent_none_loop
    (init : Agent interface profile config criterion dimension planning)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    let noneAug := augmentedAgent init () (fun _ _ _ => (none, ()))
    Kernel.stateAt world noneAug start time =
        Kernel.stateAt world (executedAgent init) start time ∧
      (Kernel.memoryAt world noneAug start time).1 =
        Kernel.memoryAt world (executedAgent init) start time ∧
      Kernel.actionAt world noneAug start time =
        Kernel.actionAt world (executedAgent init) start time := by
  let noneAug := augmentedAgent init () (fun _ _ _ => (none, ()))
  have hLoop : ∀ t, Kernel.stateAt world noneAug start t =
      Kernel.stateAt world (executedAgent init) start t ∧
      (Kernel.memoryAt world noneAug start t).1 =
        Kernel.memoryAt world (executedAgent init) start t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      have hPercept : Kernel.perceptAt world noneAug start t =
          Kernel.perceptAt world (executedAgent init) start t :=
        congrArg world.percept ih.1
      have hAct : Kernel.actionAt world noneAug start t =
          Kernel.actionAt world (executedAgent init) start t := by
        change (actWithSlot (Kernel.memoryAt world noneAug start t).1
          (Kernel.perceptAt world noneAug start t) none).2.action =
          ((Kernel.memoryAt world (executedAgent init) start t).act
            (Kernel.perceptAt world (executedAgent init) start t)).2.action
        rw [actWithSlot_none, ih.2, hPercept]
      refine ⟨?_, ?_⟩
      · change world.step (Kernel.stateAt world noneAug start t)
            (Kernel.actionAt world noneAug start t) =
          world.step (Kernel.stateAt world (executedAgent init) start t)
            (Kernel.actionAt world (executedAgent init) start t)
        rw [ih.1, hAct]
      · change (actWithSlot (Kernel.memoryAt world noneAug start t).1
            (Kernel.perceptAt world noneAug start t) none).1 =
          ((Kernel.memoryAt world (executedAgent init) start t).act
            (Kernel.perceptAt world (executedAgent init) start t)).1
        rw [actWithSlot_none, ih.2, hPercept]
  refine ⟨(hLoop time).1, (hLoop time).2, ?_⟩
  have hPercept : Kernel.perceptAt world noneAug start time =
      Kernel.perceptAt world (executedAgent init) start time :=
    congrArg world.percept (hLoop time).1
  change (actWithSlot (Kernel.memoryAt world noneAug start time).1
    (Kernel.perceptAt world noneAug start time) none).2.action =
    ((Kernel.memoryAt world (executedAgent init) start time).act
      (Kernel.perceptAt world (executedAgent init) start time)).2.action
  rw [actWithSlot_none, (hLoop time).2, hPercept]

def wordAugmentedAgent
    (init : Agent Grid.interface profile config criterion dimension planning)
    {M : Type} (coldM : M)
    (extraWord : Agent Grid.interface profile config criterion dimension planning → M →
      Percept Grid.interface → Option SensorWord × M) :
    Kernel.Agent Grid.interface where
  Memory := Agent Grid.interface profile config criterion dimension planning × M
  initial := (init, coldM)
  act := fun state percept =>
    let stepExtra := extraWord state.1 state.2 percept
    let extended := AcornVerif.LearnedState.Acorn.extend percept stepExtra.1.toList
    let acted := state.1.act extended
    (acted.2.action, (acted.1, stepExtra.2))

end SlotStep

section StepDynamics

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

def ExactZeroDemons {dimension : Dimension} :
    ∀ {discounts : List Discount}, DemonBank dimension discounts → Prop
  | [], .nil => True
  | _ :: _, .cons learner tail => ExactZeroCalm learner.state ∧ ExactZeroDemons tail

def ZeroCumulants : ∀ {discounts : List Discount}, Cumulants discounts → Prop
  | [], .nil => True
  | _ :: _, .cons _ value tail => value = .zero ∧ ZeroCumulants tail

theorem exactZeroDemons_initial (dimension : Dimension) :
    ∀ discounts : List Discount, ExactZeroDemons (DemonBank.initial dimension discounts)
  | [] => by rw [DemonBank.initial_nil]; trivial
  | _ :: rest => by
    rw [DemonBank.initial_cons]
    exact ⟨by rw [Managed.initial_state]; exact exactZeroCalm_initial,
      exactZeroDemons_initial dimension rest⟩

private theorem agent_initial_exactZeroDemons {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection} :
    ExactZeroDemons (Handcrafted.Agent.initial interface profile config criterion dimension
      planning).control.runtime.lifecycle.consumers.demons := by
  simp only [Handcrafted.Agent.initial, TemporalControl.initial, Ensemble.initial_def]
  exact exactZeroDemons_initial dimension interface.layout

private theorem initCtrlQuiet {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection} :
    CtrlQuiet .discounted
      (controlOf (Handcrafted.Agent.initial interface profile config .discounted dimension
        planning)) [] := by
  simp only [controlOf, Handcrafted.Agent.initial, TemporalControl.initial, Ensemble.initial_def]
  exact ctrlQuiet_initial

theorem exactZeroDemons_step_predictions {dimension : Dimension}
    (features : ActiveSet dimension) :
    ∀ {discounts : List Discount} (bank : DemonBank dimension discounts)
      (rewards : Cumulants discounts),
      ExactZeroDemons bank →
      (bank.step features rewards).predictions = PredictionCache.initial discounts
  | [], .nil, .nil, _ => by
    rw [DemonBank.step_def, PredictionCache.initial_nil]
  | discount :: rest, .cons learner tail, .cons origin value others, hEz => by
    rw [DemonBank.step_cons_predictions, NumericState.step_def]
    have hPred : learner.state.linearPrediction features = .zero := by
      rw [NumericState.linearPrediction_eq_sumFrom]
      apply sumFrom_zeros
      intro w hw
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw
      exact hEz.1.exactWeights idx
    change PredictionCache.cons
      (Prediction.project discount (learner.state.linearPrediction features))
      (tail.step features others).predictions = _
    rw [hPred, exactZeroDemons_step_predictions features tail others hEz.2,
      PredictionCache.initial_cons]

theorem exactZeroDemons_step {dimension : Dimension}
    (features : ActiveSet dimension) :
    ∀ {discounts : List Discount} (bank : DemonBank dimension discounts)
      (rewards : Cumulants discounts),
      ExactZeroDemons bank → ZeroCumulants rewards →
      ExactZeroDemons (bank.step features rewards).bank
  | [], .nil, .nil, _, _ => by
    rw [DemonBank.step_def]
    trivial
  | _ :: _, .cons learner tail, .cons origin value others, hEz, hZero => by
    rw [DemonBank.step_def]
    dsimp only
    exact ⟨exactZeroCalm_step learner.state hEz.1 features (hZero.1 ▸ Inert32.zero),
      exactZeroDemons_step features tail others hEz.2 hZero.2⟩

theorem rewardSignal_zero : rewardSignal .zero = .zero := by decide

theorem zeroCumulants_signalValues (frame : Frame interface) (hSig : ZeroCumulants frame.signals) :
    ZeroCumulants (signalValues frame .zero) :=
  ⟨rewardSignal_zero, hSig⟩

private def actWithSlotLearned
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (extra : Option (FeatIdx dimension)) :
    Agent interface profile config criterion dimension planning :=
  let prepared := state.advanceClock
  let active := insertOpt (prepared.frame percept.frame).active extra
  let sel := prepared.control.alignedSelect prepared.aligned planning active percept.frame
    percept.reward percept.frame.achieved
  ⟨sel.1.1.learn active percept.frame percept.reward percept.frame.achieved sel.1.2,
    TemporalControl.learn_aligned _
      (prepared.control.select_aligned sel.1.1 prepared.aligned planning active percept.frame
        percept.reward percept.frame.achieved sel.1.2 sel.2)
      active percept.frame percept.reward percept.frame.achieved sel.1.2,
    prepared.control.learn_episodes sel.1.1 sel.1.1 prepared.episodes
      (modelOperations criterion dimension) (planningBoundary planning) active percept.frame
      percept.reward percept.frame.achieved sel.1.2 sel.2 rfl rfl⟩

private theorem actWithSlot_selected
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (extra : Option (FeatIdx dimension)) :
    let prepared := state.advanceClock
    let frame := prepared.frame percept.frame
    let active := insertOpt frame.active extra
    let sel := prepared.control.alignedSelect prepared.aligned planning active percept.frame
      percept.reward percept.frame.achieved
    actWithSlot state percept extra =
      ((actWithSlotLearned state percept extra).retire frame.units, sel.1.2) := by
  dsimp only
  let prepared := state.advanceClock
  let frame := prepared.frame percept.frame
  let active := insertOpt frame.active extra
  let sel := prepared.control.alignedSelect prepared.aligned planning active percept.frame
    percept.reward percept.frame.achieved
  have stepped := prepared.control.step_selected planning active percept.frame percept.reward
    percept.frame.achieved sel.1.1 sel.1.2 sel.2
  let result := prepared.control.alignedStep prepared.aligned planning active percept.frame
    percept.reward percept.frame.achieved
  have same := Option.some.inj (result.2.1.symm.trans stepped)
  have hCtrl := congrArg Prod.fst same
  have hDec := congrArg Prod.snd same
  refine Prod.ext ?_ hDec
  exact Agent.retire_control
    (Agent.mk result.1.1 result.2.2 (prepared.control.step_episodes result.1.1
      prepared.episodes planning active percept.frame percept.reward percept.frame.achieved
      result.1.2 result.2.1))
    (actWithSlotLearned state percept extra) hCtrl frame.units

private theorem actWithSlotLearned_rep
    (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false)
    (percept : Percept interface) (extra : Option (FeatIdx dimension)) :
    (actWithSlotLearned state percept extra).control.runtime.lifecycle.representation =
      state.advanceClock.control.runtime.lifecycle.representation := by
  unfold actWithSlotLearned
  dsimp only
  let active := insertOpt (state.advanceClock.frame percept.frame).active extra
  let sel := state.advanceClock.control.alignedSelect state.advanceClock.aligned planning active
    percept.frame percept.reward percept.frame.achieved
  rw [learn_representation]
  exact select_representation state.advanceClock.control sel.1.1 primitive _ _ active
    percept.frame.declared percept.reward percept.frame.achieved sel.1.2 sel.2

private theorem actWithSlotLearned_clock_le
    (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false)
    (percept : Percept interface) (extra : Option (FeatIdx dimension))
    (young : state.clock.toNat < config.tester.maturity) :
    (actWithSlotLearned state percept extra).clock.toNat ≤ config.tester.maturity := by
  change (actWithSlotLearned state percept
    extra).control.runtime.lifecycle.representation.progress.clock.toNat ≤ config.tester.maturity
  rw [actWithSlotLearned_rep state primitive percept extra]
  change state.control.runtime.lifecycle.advance.progress.clock.toNat ≤ config.tester.maturity
  rw [Lifecycle.advance_progress, (Progress.advance_fields _).2.2, advanceClock_exact]
  exact Nat.le_trans (Nat.min_le_left _ _) young

theorem actWithSlot_draws (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) (declared : profile.rate = .declared)
    (percept : Percept interface) (extra : Option (FeatIdx dimension)) :
    let active := insertOpt (state.advanceClock.frame percept.frame).active extra
    (actWithSlot state percept extra).2.action = ((explorerOf state.control).stepOver
        ((controlOf state).snapshot active declaredRate)).1 ∧
      explorerOf (actWithSlot state percept extra).1.control = ((explorerOf state.control).stepOver
        ((controlOf state).snapshot active declaredRate)).2 := by
  dsimp only
  rw [actWithSlot_selected]
  dsimp only
  let active := insertOpt (state.advanceClock.frame percept.frame).active extra
  let sel := state.advanceClock.control.alignedSelect state.advanceClock.aligned planning active
    percept.frame percept.reward percept.frame.achieved
  have hDraws := select_draws state.advanceClock.control sel.1.1 primitive declared _ _ active
    percept.frame.declared percept.reward percept.frame.achieved sel.1.2 sel.2
  simp only [Agent.advanceClock, Lifecycle.advance_consumers] at hDraws
  refine ⟨hDraws.1, ?_⟩
  have hPhase : ((actWithSlotLearned state percept extra).retire
      (state.advanceClock.frame percept.frame).units).control.runtime.references.phase =
      sel.1.1.runtime.references.phase :=
    (retire_phase (actWithSlotLearned state percept extra) _).trans
      (learn_phase sel.1.1 active percept.frame percept.reward percept.frame.achieved sel.1.2)
  have hRng : ((actWithSlotLearned state percept extra).retire
      (state.advanceClock.frame percept.frame).units).control.runtime.references.rng =
      sel.1.1.runtime.references.rng :=
    (Agent.retire_rng (actWithSlotLearned state percept extra) _).trans
      (TemporalControl.learn_rng sel.1.1 active percept.frame percept.reward
        percept.frame.achieved sel.1.2)
  change Explorer.mk _ _ = _
  rw [hPhase, hRng]
  exact hDraws.2

theorem actWithSlot_explores (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) (declared : profile.rate = .declared)
    (still : Still (controlOf state))
    (percept : Percept interface) (extra : Option (FeatIdx dimension)) :
    (actWithSlot state percept extra).2.action = (explorerOf state.control).step.1 ∧
      explorerOf (actWithSlot state percept extra).1.control =
        (explorerOf state.control).step.2 := by
  have hDraws := actWithSlot_draws state primitive declared percept extra
  dsimp only at hDraws
  rw [(explorerOf state.control).stepOver_congr
    ((controlOf state).snapshot (insertOpt (state.advanceClock.frame percept.frame).active extra)
      declaredRate)
    (restingPolicy interface.actions) (by rw [Controller.snapshot_def]; rfl)
    (settled_candidates _ (still.snapshot _ declaredRate))] at hDraws
  exact hDraws

theorem actWithSlot_quiet (state : Agent interface profile config criterion dimension planning)
    (quiet : Quiet state.control) (percept : Percept interface) (extra : Option (FeatIdx dimension))
    (hr : Inert32 percept.reward) :
    Quiet (actWithSlot state percept extra).1.control := by
  rw [actWithSlot_selected]
  dsimp only
  let active := insertOpt (state.advanceClock.frame percept.frame).active extra
  let sel := state.advanceClock.control.alignedSelect state.advanceClock.aligned planning active
    percept.frame percept.reward percept.frame.achieved
  have hSel := quiet.advanceClock.selectWithOperations modelOperations_quiet planning active
    percept.frame.declared hr percept.frame.achieved sel.2
  have hLearn : Quiet (actWithSlotLearned state percept extra).control :=
    hSel.1.learn active percept.frame hr percept.frame.achieved hSel.2
  exact Quiet.retire (agent := actWithSlotLearned state percept extra) hLearn
    (state.advanceClock.frame percept.frame).units

theorem actWithSlot_clock (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) (percept : Percept interface)
    (extra : Option (FeatIdx dimension)) :
    (actWithSlot state percept extra).1.clock = advanceClock state.clock := by
  rw [actWithSlot_selected]
  dsimp only
  rw [retire_clock]
  change (actWithSlotLearned state percept
    extra).control.runtime.lifecycle.representation.progress.clock = _
  rw [actWithSlotLearned_rep state primitive percept extra]
  change state.control.runtime.lifecycle.advance.progress.clock = _
  rw [Lifecycle.advance_progress, (Progress.advance_fields _).2.2]
  rfl

theorem actWithSlot_young_bank (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) (percept : Percept interface)
    (extra : Option (FeatIdx dimension)) (young : state.clock.toNat < config.tester.maturity) :
    (actWithSlot state percept extra).1.control.runtime.lifecycle.representation.bank =
      state.control.runtime.lifecycle.representation.bank := by
  rw [actWithSlot_selected]
  dsimp only
  have hRep := actWithSlotLearned_rep state primitive percept extra
  have hClock := actWithSlotLearned_clock_le state primitive percept extra young
  unfold Agent.retire
  split
  · exact (congrArg (·.bank) hRep).trans (Lifecycle.advance_bank _)
  · rw [FeatureRuntime.retire_representation]
    exact (idle_test_bank _ _ _ (young_ineligible _ _ hClock)).trans
      ((congrArg (·.bank) hRep).trans (Lifecycle.advance_bank _))

theorem actWithSlot_young_control
    (state : Agent interface profile config .discounted dimension planning)
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (percept : Percept interface) (extra : Option (FeatIdx dimension))
    (young : state.clock.toNat < config.tester.maturity) :
    controlOf (actWithSlot state percept extra).1 =
      ((controlOf state).step (insertOpt (state.advanceClock.frame percept.frame).active extra)
        (actWithSlot state percept extra).2.action percept.reward).1 := by
  have hLearn := primitive_learns primitive
  rw [actWithSlot_selected]
  dsimp only
  let active := insertOpt (state.advanceClock.frame percept.frame).active extra
  let sel := state.advanceClock.control.alignedSelect state.advanceClock.aligned planning active
    percept.frame percept.reward percept.frame.achieved
  have hClock := actWithSlotLearned_clock_le state primitive percept extra young
  rw [young_retire (actWithSlotLearned state percept extra) _ hClock]
  change (sel.1.1.learn active percept.frame percept.reward percept.frame.achieved
    sel.1.2).runtime.lifecycle.consumers.control = _
  unfold TemporalControl.learn
  dsimp only
  rw [finish_control perStep, closeSpan_control, followOptions_control]
  have hKeeps := (TemporalControl.select_keeps state.advanceClock.control _ _ _ _ _ _ _ _ sel.2).1
  rw [hKeeps]
  simp only [hLearn, ↓reduceIte, controlOf, Agent.advanceClock, Lifecycle.advance_consumers,
    Criterion.center_discounted]
  rfl

private theorem finish_demons (learning : profile.mode ≠ .frozen)
    (state : TemporalControl interface profile config criterion dimension)
    (features : ActiveSet dimension) (obs : Frame interface) (reward : Binary32)
    (decision : TemporalDecision interface.actions) :
    (state.finish features obs reward decision).runtime.lifecycle.consumers.demons =
      (state.runtime.lifecycle.consumers.demons.step features
        (signalValues obs reward)).bank := by
  simp [TemporalControl.finish_eq, TemporalControl.predictionView,
    PredictionControl.advanceWith, TemporalControl.recordEpisodes, learning]

private theorem young_retire_demons
    (agent : Agent interface profile config criterion dimension planning)
    (active : Vector Bool config.units.count)
    (young : agent.clock.toNat ≤ config.tester.maturity) :
    (agent.retire active).control.runtime.lifecycle.consumers.demons =
      agent.control.runtime.lifecycle.consumers.demons := by
  unfold Agent.retire
  split
  · rfl
  · have idle := idle_test agent.control.runtime.lifecycle
      agent.control.runtime.references.phase.free active (young_ineligible _ _ young)
    rw [FeatureRuntime.retire_consumers, idle.1, idle.2, Ensemble.releaseAll_nil]

theorem actWithSlot_young_demons
    (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) (percept : Percept interface)
    (extra : Option (FeatIdx dimension)) (young : state.clock.toNat < config.tester.maturity) :
    let active := insertOpt (state.advanceClock.frame percept.frame).active extra
    (actWithSlot state percept extra).1.control.runtime.references.demonPredictions =
        (state.control.runtime.lifecycle.consumers.demons.step active
          (signalValues percept.frame percept.reward)).predictions ∧
      (actWithSlot state percept extra).1.control.runtime.lifecycle.consumers.demons =
        (state.control.runtime.lifecycle.consumers.demons.step active
          (signalValues percept.frame percept.reward)).bank := by
  dsimp only
  have hLearn := primitive_learns primitive
  rw [actWithSlot_selected]
  dsimp only
  let active := insertOpt (state.advanceClock.frame percept.frame).active extra
  let sel := state.advanceClock.control.alignedSelect state.advanceClock.aligned planning active
    percept.frame percept.reward percept.frame.achieved
  have hClock := actWithSlotLearned_clock_le state primitive percept extra young
  have hKeeps := (TemporalControl.select_keeps state.advanceClock.control _ _ _ _ _ _ _ _ sel.2).2
  constructor
  · rw [retire_predictions (actWithSlotLearned state percept extra)]
    change (sel.1.1.learn active percept.frame percept.reward percept.frame.achieved
      sel.1.2).runtime.references.demonPredictions = _
    unfold TemporalControl.learn
    dsimp only
    rw [finish_predictions hLearn, closeSpan_demons, followOptions_demons, hKeeps]
    simp only [Agent.advanceClock, Lifecycle.advance_consumers]
    rfl
  · rw [young_retire_demons (actWithSlotLearned state percept extra) _ hClock]
    change (sel.1.1.learn active percept.frame percept.reward percept.frame.achieved
      sel.1.2).runtime.lifecycle.consumers.demons = _
    unfold TemporalControl.learn
    dsimp only
    rw [finish_demons hLearn, closeSpan_demons, followOptions_demons, hKeeps]
    simp only [Agent.advanceClock, Lifecycle.advance_consumers]
    rfl

private theorem laidAt_features_eq
    (init : Agent interface profile config criterion dimension planning)
    (world : Kernel.World interface) (start : world.State) (t : ℕ) :
    (laidAt init world start t).features =
      ((Kernel.memoryAt world (executedAgent init) start t).advanceClock.frame
        (Kernel.perceptAt world (executedAgent init) start t).frame).active :=
  choose_frame (Kernel.memoryAt world (executedAgent init) start t) .learnThenAct
    (Kernel.perceptAt world (executedAgent init) start t)

end StepDynamics

section AugLoop

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {dimension : Dimension} {planning : PlanningSelection} {M : Type}

def augAgentAt (init : Agent interface profile config .discounted dimension planning)
    (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    Agent interface profile config .discounted dimension planning :=
  (Kernel.memoryAt world (augmentedAgent init coldM extra) start time).1

def augExtraAt (init : Agent interface profile config .discounted dimension planning)
    (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    Option (FeatIdx dimension) :=
  (extra (Kernel.memoryAt world (augmentedAgent init coldM extra) start time).1
    (Kernel.memoryAt world (augmentedAgent init coldM extra) start time).2
    (Kernel.perceptAt world (augmentedAgent init coldM extra) start time)).1

def augBaseFrameAt (init : Agent interface profile config .discounted dimension planning)
    (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    ActiveSet dimension :=
  ((augAgentAt init coldM extra world start time).advanceClock.frame
    (Kernel.perceptAt world (augmentedAgent init coldM extra) start time).frame).active

def augActiveAt (init : Agent interface profile config .discounted dimension planning)
    (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    ActiveSet dimension :=
  insertOpt (augBaseFrameAt init coldM extra world start time)
    (augExtraAt init coldM extra world start time)

def augLaidAt (init : Agent interface profile config .discounted dimension planning)
    (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    Laid dimension interface.actions.word.toNat :=
  ⟨augActiveAt init coldM extra world start time,
    Kernel.actionAt world (augmentedAgent init coldM extra) start time⟩

theorem aug_step_eq (init : Agent interface profile config .discounted dimension planning)
    (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    augAgentAt init coldM extra world start (time + 1) =
        (actWithSlot (augAgentAt init coldM extra world start time)
          (Kernel.perceptAt world (augmentedAgent init coldM extra) start time)
          (augExtraAt init coldM extra world start time)).1 ∧
      Kernel.actionAt world (augmentedAgent init coldM extra) start time =
        (actWithSlot (augAgentAt init coldM extra world start time)
          (Kernel.perceptAt world (augmentedAgent init coldM extra) start time)
          (augExtraAt init coldM extra world start time)).2.action :=
  ⟨rfl, rfl⟩

theorem aug_loop_clock (primitive : profile.usesHierarchy = false)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    (augAgentAt init coldM extra world start time).clock.toNat ≤ init.clock.toNat + time := by
  induction time with
  | zero => exact le_rfl
  | succ time ih =>
    rw [(aug_step_eq init coldM extra world start time).1, actWithSlot_clock _ primitive,
      advanceClock_exact]
    exact Nat.le_trans (Nat.min_le_left _ _) (by omega)

theorem aug_quiet_prefix (primitive : profile.usesHierarchy = false)
    (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (world : Kernel.World interface) (start : world.State)
    (time : ℕ)
    (unpaid : ∀ earlier, earlier < time →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward.isZero = true) :
    Kernel.stateAt world (augmentedAgent init coldM extra) start time =
        Kernel.stateAt world (executedAgent init) start time ∧
      Quiet (augAgentAt init coldM extra world start time).control ∧
      explorerOf (augAgentAt init coldM extra world start time).control =
        (explorerOf init.control).after time ∧
      Kernel.actionAt world (augmentedAgent init coldM extra) start time =
        (explorerOf init.control).actionAt time := by
  have hBase := quiet_actions primitive declared init quiet world start
  have hRec : ∀ t ≤ time,
      Kernel.stateAt world (augmentedAgent init coldM extra) start t =
        Kernel.stateAt world (executedAgent init) start t ∧
      Quiet (augAgentAt init coldM extra world start t).control ∧
      explorerOf (augAgentAt init coldM extra world start t).control =
        (explorerOf init.control).after t := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, quiet, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hSt, hQ, hExp⟩ := ih (by omega)
      have hPercept : Kernel.perceptAt world (augmentedAgent init coldM extra) start t =
          Kernel.perceptAt world (executedAgent init) start t :=
        congrArg world.percept hSt
      have hActExp := actWithSlot_explores (augAgentAt init coldM extra world start t) primitive
        declared hQ.control (Kernel.perceptAt world (augmentedAgent init coldM extra) start t)
        (augExtraAt init coldM extra world start t)
      have hBaseAct := (hBase t (fun e he => unpaid e (by omega))).2.2
      have hSameAct : Kernel.actionAt world (augmentedAgent init coldM extra) start t =
          Kernel.actionAt world (executedAgent init) start t := by
        rw [(aug_step_eq init coldM extra world start t).2, hActExp.1, hExp, hBaseAct]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · change world.step (Kernel.stateAt world (augmentedAgent init coldM extra) start t)
            (Kernel.actionAt world (augmentedAgent init coldM extra) start t) =
          world.step (Kernel.stateAt world (executedAgent init) start t)
            (Kernel.actionAt world (executedAgent init) start t)
        rw [hSt, hSameAct]
      · rw [(aug_step_eq init coldM extra world start t).1]
        exact actWithSlot_quiet _ hQ _ _ (Inert32.ofZero (hPercept ▸ unpaid t (by omega)))
      · rw [(aug_step_eq init coldM extra world start t).1, hActExp.2, hExp]
        rfl
  obtain ⟨hSt, hQ, hExp⟩ := hRec time le_rfl
  have hActExp := actWithSlot_explores (augAgentAt init coldM extra world start time) primitive
    declared hQ.control (Kernel.perceptAt world (augmentedAgent init coldM extra) start time)
    (augExtraAt init coldM extra world start time)
  refine ⟨hSt, hQ, hExp, ?_⟩
  rw [(aug_step_eq init coldM extra world start time).2, hActExp.1, hExp]
  rfl

theorem aug_zero_demons_prefix (primitive : profile.usesHierarchy = false)
    (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control)
    (hDem0 : ExactZeroDemons init.control.runtime.lifecycle.consumers.demons)
    (hPred0 : init.control.runtime.references.demonPredictions =
      PredictionCache.initial interface.layout)
    (world : Kernel.World interface) (start : world.State) (time : ℕ)
    (young : init.clock.toNat + time ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < time →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero ∧
        ZeroCumulants (Kernel.perceptAt world (executedAgent init) start earlier).frame.signals) :
    ExactZeroDemons (augAgentAt init coldM extra world start
      time).control.runtime.lifecycle.consumers.demons ∧
      (augAgentAt init coldM extra world start time).control.runtime.references.demonPredictions =
        PredictionCache.initial interface.layout ∧
      (augAgentAt init coldM extra world start time).control.runtime.lifecycle.representation.bank =
        init.control.runtime.lifecycle.representation.bank := by
  induction time with
  | zero => exact ⟨hDem0, hPred0, rfl⟩
  | succ time ih =>
    obtain ⟨hDem, hPred, hBank⟩ := ih (by omega) (fun e he => silent e (by omega))
    have hClock := aug_loop_clock primitive init coldM extra world start time
    have hSt := (aug_quiet_prefix primitive declared init coldM extra quiet world start time
      (fun e he => by rw [(silent e (by omega)).1]; decide)).1
    have hPercept : Kernel.perceptAt world (augmentedAgent init coldM extra) start time =
        Kernel.perceptAt world (executedAgent init) start time :=
      congrArg world.percept hSt
    have hD := actWithSlot_young_demons (augAgentAt init coldM extra world start time) primitive
      (Kernel.perceptAt world (augmentedAgent init coldM extra) start time)
      (augExtraAt init coldM extra world start time) (by omega)
    have hB := actWithSlot_young_bank (augAgentAt init coldM extra world start time) primitive
      (Kernel.perceptAt world (augmentedAgent init coldM extra) start time)
      (augExtraAt init coldM extra world start time) (by omega)
    rw [(aug_step_eq init coldM extra world start time).1]
    refine ⟨?_, ?_, hB.trans hBank⟩
    · rw [hD.2, hPercept, (silent time (by omega)).1]
      exact exactZeroDemons_step _ _ _ hDem
        (zeroCumulants_signalValues _ (silent time (by omega)).2)
    · rw [hD.1]
      exact exactZeroDemons_step_predictions _ _ _ hDem

theorem aug_same_base_frames (primitive : profile.usesHierarchy = false)
    (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control)
    (hDem0 : ExactZeroDemons init.control.runtime.lifecycle.consumers.demons)
    (hPred0 : init.control.runtime.references.demonPredictions =
      PredictionCache.initial interface.layout)
    (world : Kernel.World interface) (start : world.State) (paid : ℕ)
    (young : init.clock.toNat + paid < config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero ∧
        ZeroCumulants (Kernel.perceptAt world (executedAgent init) start earlier).frame.signals) :
    ∀ t ≤ paid + 1,
      augBaseFrameAt init coldM extra world start t =
        (laidAt init world start t).features := by
  have hBaseEq : ∀ t ≤ paid + 1,
      (Kernel.memoryAt world (executedAgent init) start
        t).control.runtime.references.demonPredictions =
        PredictionCache.initial interface.layout ∧
      (Kernel.memoryAt world (executedAgent init) start
        t).control.runtime.lifecycle.representation.bank =
        init.control.runtime.lifecycle.representation.bank := by
    let noneAug := augmentedAgent init () (fun _ _ _ => (none, ()))
    have hDemNone : ∀ t ≤ paid,
        ExactZeroDemons (augAgentAt init () (fun _ _ _ =>
          (none, ())) world start t).control.runtime.lifecycle.consumers.demons ∧
        (augAgentAt init () (fun _ _ _ =>
          (none, ())) world start t).control.runtime.references.demonPredictions =
          PredictionCache.initial interface.layout ∧
        (augAgentAt init () (fun _ _ _ =>
          (none, ())) world start t).control.runtime.lifecycle.representation.bank =
          init.control.runtime.lifecycle.representation.bank := fun t ht =>
      aug_zero_demons_prefix primitive declared init () (fun _ _ _ => (none, ())) quiet hDem0 hPred0
        world start t (by omega) (fun e he => silent e (by omega))
    intro t ht
    have hSameMem := (augmentedAgent_none_loop init world start t).2.1
    rw [← hSameMem]
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · have h := hDemNone t (by omega)
      exact ⟨h.2.1, h.2.2⟩
    · have hPaid := hDemNone paid le_rfl
      have hClock := aug_loop_clock primitive init () (fun _ _ _ => (none, ())) world start paid
      have hD := actWithSlot_young_demons
        (augAgentAt init () (fun _ _ _ => (none, ())) world start paid) primitive
        (Kernel.perceptAt world noneAug start paid) none (by omega)
      have hB := actWithSlot_young_bank
        (augAgentAt init () (fun _ _ _ => (none, ())) world start paid) primitive
        (Kernel.perceptAt world noneAug start paid) none (by omega)
      have hStep := (aug_step_eq init () (fun _ _ _ => (none, ())) world start paid).1
      change (augAgentAt init () (fun _ _ _ =>
        (none, ())) world start (paid + 1)).control.runtime.references.demonPredictions = _ ∧
        (augAgentAt init () (fun _ _ _ =>
          (none, ())) world start (paid + 1)).control.runtime.lifecycle.representation.bank = _
      rw [hStep]
      exact ⟨hD.1.trans (exactZeroDemons_step_predictions _ _ _ hPaid.1), hB.trans hPaid.2.2⟩
  have hAugEq : ∀ t ≤ paid + 1,
      Kernel.stateAt world (augmentedAgent init coldM extra) start t =
        Kernel.stateAt world (executedAgent init) start t ∧
      (augAgentAt init coldM extra world start t).control.runtime.references.demonPredictions =
        PredictionCache.initial interface.layout ∧
      (augAgentAt init coldM extra world start t).control.runtime.lifecycle.representation.bank =
        init.control.runtime.lifecycle.representation.bank := by
    intro t ht
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · have hP := aug_quiet_prefix primitive declared init coldM extra quiet world start t
        (fun e he => by rw [(silent e (by omega)).1]; decide)
      have hD := aug_zero_demons_prefix primitive declared init coldM extra quiet hDem0 hPred0
        world start t (by omega) (fun e he => silent e (by omega))
      exact ⟨hP.1, hD.2.1, hD.2.2⟩
    · have hP := aug_quiet_prefix primitive declared init coldM extra quiet world start paid
        (fun e he => by rw [(silent e (by omega)).1]; decide)
      have hD := aug_zero_demons_prefix primitive declared init coldM extra quiet hDem0 hPred0
        world start paid (by omega) (fun e he => silent e (by omega))
      have hBaseAct := (quiet_actions primitive declared init quiet world start paid
        (fun e he => by rw [(silent e (by omega)).1]; decide)).2.2
      have hStNext : Kernel.stateAt world (augmentedAgent init coldM extra) start (paid + 1) =
          Kernel.stateAt world (executedAgent init) start (paid + 1) := by
        change world.step (Kernel.stateAt world (augmentedAgent init coldM extra) start paid)
            (Kernel.actionAt world (augmentedAgent init coldM extra) start paid) =
          world.step (Kernel.stateAt world (executedAgent init) start paid)
            (Kernel.actionAt world (executedAgent init) start paid)
        rw [hP.1, hP.2.2.2, hBaseAct]
      have hClock := aug_loop_clock primitive init coldM extra world start paid
      have hStep := (aug_step_eq init coldM extra world start paid).1
      have hD' := actWithSlot_young_demons (augAgentAt init coldM extra world start paid) primitive
        (Kernel.perceptAt world (augmentedAgent init coldM extra) start paid)
        (augExtraAt init coldM extra world start paid) (by omega)
      have hB' := actWithSlot_young_bank (augAgentAt init coldM extra world start paid) primitive
        (Kernel.perceptAt world (augmentedAgent init coldM extra) start paid)
        (augExtraAt init coldM extra world start paid) (by omega)
      rw [hStep]
      exact ⟨hStNext, hD'.1.trans (exactZeroDemons_step_predictions _ _ _ hD.1),
        hB'.trans hD.2.2⟩
  intro t ht
  obtain ⟨hSt, hAPred, hABank⟩ := hAugEq t ht
  obtain ⟨hBPred, hBBank⟩ := hBaseEq t ht
  have hPercept : Kernel.perceptAt world (augmentedAgent init coldM extra) start t =
      Kernel.perceptAt world (executedAgent init) start t :=
    congrArg world.percept hSt
  unfold augBaseFrameAt
  rw [laidAt_features_eq]
  have hEq := choose_features_congr
    (augAgentAt init coldM extra world start t)
    (Kernel.memoryAt world (executedAgent init) start t)
    .learnThenAct .learnThenAct
    (Kernel.perceptAt world (augmentedAgent init coldM extra) start t)
    (Kernel.perceptAt world (executedAgent init) start t)
    (congrArg (fun p => p.frame.words) hPercept)
    (congrArg (fun p => p.frame.symbols) hPercept)
    (hABank.trans hBBank.symm)
    (hAPred.trans hBPred.symm)
  exact (choose_frame _ _ _).symm.trans (hEq.trans (choose_frame _ _ _))

theorem aug_loop_quiet (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World interface) (start : world.State) (time : ℕ)
    (young : init.clock.toNat + time ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < time →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < time →
      (augActiveAt init coldM extra world start earlier).indices.length ≤ 1999) :
    CtrlQuiet .discounted (controlOf (augAgentAt init coldM extra world start time))
      ((List.range' 0 time).map (augLaidAt init coldM extra world start)) := by
  induction time with
  | zero => exact ctrl
  | succ time ih =>
    have hPrev := ih (by omega) (fun e he => silent e (by omega)) (fun e he => fits e (by omega))
    have hClock := aug_loop_clock primitive init coldM extra world start time
    have hSt := (aug_quiet_prefix primitive declared init coldM extra quiet world start time
      (fun e he => by rw [silent e (by omega)]; decide)).1
    have hPercept : Kernel.perceptAt world (augmentedAgent init coldM extra) start time =
        Kernel.perceptAt world (executedAgent init) start time :=
      congrArg world.percept hSt
    have hRew : (Kernel.perceptAt world (augmentedAgent init coldM extra) start time).reward =
        .zero := by
      rw [hPercept, silent time (by omega)]
    have hCtrlStep := actWithSlot_young_control (augAgentAt init coldM extra world start time)
      primitive perStep (Kernel.perceptAt world (augmentedAgent init coldM extra) start time)
      (augExtraAt init coldM extra world start time) (by omega)
    rw [(aug_step_eq init coldM extra world start time).1, hCtrlStep,
      ← (aug_step_eq init coldM extra world start time).2, hRew,
      range'_zero_succ, List.map_append, List.map_singleton]
    exact ctrlQuiet_step hPrev (augActiveAt init coldM extra world start time)
      (Kernel.actionAt world (augmentedAgent init coldM extra) start time)
      (by decide : Binary32.zero.isZero = true) (fits time (by omega))

theorem aug_loop_paid (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (world : Kernel.World interface) (start : world.State)
    (paid : ℕ) (young : init.clock.toNat + paid < config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent init) start paid).reward = .one) :
    controlOf (augAgentAt init coldM extra world start (paid + 1)) =
      ((controlOf (augAgentAt init coldM extra world start paid)).step
        (augActiveAt init coldM extra world start paid)
        (Kernel.actionAt world (augmentedAgent init coldM extra) start paid) .one).1 := by
  have hClock := aug_loop_clock primitive init coldM extra world start paid
  have hSt := (aug_quiet_prefix primitive declared init coldM extra quiet world start paid
    (fun e he => by rw [silent e (by omega)]; decide)).1
  have hPercept : Kernel.perceptAt world (augmentedAgent init coldM extra) start paid =
      Kernel.perceptAt world (executedAgent init) start paid :=
    congrArg world.percept hSt
  have hRew : (Kernel.perceptAt world (augmentedAgent init coldM extra) start paid).reward =
      .one := by
    rw [hPercept, pays]
  have hCtrlStep := actWithSlot_young_control (augAgentAt init coldM extra world start paid)
    primitive perStep (Kernel.perceptAt world (augmentedAgent init coldM extra) start paid)
    (augExtraAt init coldM extra world start paid) (by omega)
  rw [(aug_step_eq init coldM extra world start paid).1, hCtrlStep,
    ← (aug_step_eq init coldM extra world start paid).2, hRew]
  rfl

theorem aug_first_reward_weights (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World interface) (start : world.State) (paid : ℕ)
    (young : init.clock.toNat + paid < config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent init) start paid).reward = .one)
    (fits : ∀ earlier, earlier < paid →
      (augActiveAt init coldM extra world start earlier).indices.length ≤ 1999)
    (row : Action interface.actions.word.toNat) (slot : FeatIdx dimension) :
    numerical32 (((controlOf (augAgentAt init coldM extra world start (paid + 1))).learners.get
        row).state.weights.get slot).value =
      numerical32 (((controlOf (augAgentAt init coldM extra world start paid)).learners.get
        row).state.transient.z.get slot).value := by
  have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra quiet ctrl world start
    paid (by omega) silent fits
  rw [aug_loop_paid primitive perStep declared init coldM extra quiet world start paid young silent
    pays]
  exact reward_writes_traces hCtrl _ _ row slot

theorem aug_first_choice (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World interface) (start : world.State) (paid : ℕ)
    (young : init.clock.toNat + paid < config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent init) start paid).reward = .one)
    (fits : ∀ earlier, earlier < paid →
      (augActiveAt init coldM extra world start earlier).indices.length ≤ 1999)
    (fitsNext : (augActiveAt init coldM extra world start (paid + 1)).indices.length ≤ 1999) :
    Kernel.actionAt world (augmentedAgent init coldM extra) start (paid + 1) =
      (((explorerOf init.control).after (paid + 1)).stepOver
        (tracePolicy (controlOf (augAgentAt init coldM extra world start paid))
          (augActiveAt init coldM extra world start (paid + 1)) declaredRate)).1 := by
  have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra quiet ctrl world start
    paid (by omega) silent fits
  obtain ⟨-, hQ, hExp, -⟩ := aug_quiet_prefix primitive declared init coldM extra quiet world start
    paid (fun e he => by rw [silent e (by omega)]; decide)
  have hStepExp := actWithSlot_explores (augAgentAt init coldM extra world start paid) primitive
    declared hQ.control (Kernel.perceptAt world (augmentedAgent init coldM extra) start paid)
    (augExtraAt init coldM extra world start paid)
  have hExpNext : explorerOf (augAgentAt init coldM extra world start (paid + 1)).control =
      (explorerOf init.control).after (paid + 1) := by
    rw [(aug_step_eq init coldM extra world start paid).1, hStepExp.2, hExp]
    rfl
  have hDraws := actWithSlot_draws (augAgentAt init coldM extra world start (paid + 1)) primitive
    declared (Kernel.perceptAt world (augmentedAgent init coldM extra) start (paid + 1))
    (augExtraAt init coldM extra world start (paid + 1))
  have hCand := reward_candidates hCtrl (augActiveAt init coldM extra world start paid)
    (Kernel.actionAt world (augmentedAgent init coldM extra) start paid)
    (augActiveAt init coldM extra world start (paid + 1)) fitsNext declaredRate
  rw [← aug_loop_paid primitive perStep declared init coldM extra quiet world start paid young
    silent
    pays] at hCand
  rw [(aug_step_eq init coldM extra world start (paid + 1)).2, hDraws.1, hExpNext]
  exact congrArg Prod.fst
    (Explorer.stepOver_congr _ _ _ (by rw [Controller.snapshot_def]; rfl) hCand)

theorem aug_loop_fresh (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World interface) (start : world.State) (laid : ℕ) :
    ∀ gap : ℕ, gap ≤ 80 →
      init.clock.toNat + (laid + 1 + gap) ≤ config.tester.maturity →
      (∀ earlier, earlier < laid + 1 + gap →
        (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero) →
      (∀ earlier, earlier < laid + 1 + gap →
        (augActiveAt init coldM extra world start earlier).indices.length ≤ 1999) →
      (∀ other, other < laid + 1 + gap → other ≠ laid →
        laid ≤ other + creditReach .discounted →
        (explorerOf init.control).actionAt other ≠ (explorerOf init.control).actionAt laid) →
      Fresh .discounted
        (controlOf (augAgentAt init coldM extra world start (laid + 1 + gap)))
        ((explorerOf init.control).actionAt laid)
        (augActiveAt init coldM extra world start laid) gap := by
  intro gap
  induction gap with
  | zero =>
    intro _ young silent fits once
    have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra quiet ctrl world start
      laid (by omega) (fun e he => silent e (by omega)) (fun e he => fits e (by omega))
    have hClock := aug_loop_clock primitive init coldM extra world start laid
    have hSt := (aug_quiet_prefix primitive declared init coldM extra quiet world start laid
      (fun e he => by rw [silent e (by omega)]; decide)).1
    have hActLaid := (aug_quiet_prefix primitive declared init coldM extra quiet world start laid
      (fun e he => by rw [silent e (by omega)]; decide)).2.2.2
    have hPercept : Kernel.perceptAt world (augmentedAgent init coldM extra) start laid =
        Kernel.perceptAt world (executedAgent init) start laid :=
      congrArg world.percept hSt
    have hRew : (Kernel.perceptAt world (augmentedAgent init coldM extra) start laid).reward =
        .zero := by
      rw [hPercept, silent laid (by omega)]
    have hStep := actWithSlot_young_control (augAgentAt init coldM extra world start laid)
      primitive perStep (Kernel.perceptAt world (augmentedAgent init coldM extra) start laid)
      (augExtraAt init coldM extra world start laid) (by omega)
    rw [Nat.add_zero, (aug_step_eq init coldM extra world start laid).1, hStep,
      ← (aug_step_eq init coldM extra world start laid).2, hRew, hActLaid]
    refine fresh_laid hCtrl (augActiveAt init coldM extra world start laid) _ (fits laid (by omega))
      fun slot => ?_
    refine (ctrlQuiet_dormant hCtrl _ slot ?_).1
    intro step member lays
    rw [List.length_map, List.length_range'] at member
    obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp member
    rw [List.length_drop, List.length_map, List.length_range'] at bound
    rw [List.getElem_drop, List.getElem_map, List.getElem_range'] at same
    have hPos : 0 + 1 * (laid - creditReach .discounted + index) =
        laid - creditReach .discounted + index := by omega
    rw [hPos] at same
    subst same
    have hActOther := (aug_quiet_prefix primitive declared init coldM extra quiet world start
      (laid - creditReach .discounted + index)
      (fun e he => by rw [silent e (by omega)]; decide)).2.2.2
    exact once (laid - creditReach .discounted + index) (by omega) (by omega) (by omega)
      (hActOther.symm.trans lays.1)
  | succ gap ih =>
    intro near young silent fits once
    have hPrev := ih (by omega) (by omega) (fun e he => silent e (by omega))
      (fun e he => fits e (by omega)) (fun o ho hne hreach => once o (by omega) hne hreach)
    have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra quiet ctrl world start
      (laid + 1 + gap) (by omega) (fun e he => silent e (by omega)) (fun e he => fits e (by omega))
    have hClock := aug_loop_clock primitive init coldM extra world start (laid + 1 + gap)
    have hPref := aug_quiet_prefix primitive declared init coldM extra quiet world start
      (laid + 1 + gap) (fun e he => by rw [silent e (by omega)]; decide)
    have hPercept : Kernel.perceptAt world (augmentedAgent init coldM extra) start (laid + 1 +
      gap) =
        Kernel.perceptAt world (executedAgent init) start (laid + 1 + gap) :=
      congrArg world.percept hPref.1
    have hStep := actWithSlot_young_control
      (augAgentAt init coldM extra world start (laid + 1 + gap))
      primitive perStep
      (Kernel.perceptAt world (augmentedAgent init coldM extra) start (laid + 1 + gap))
      (augExtraAt init coldM extra world start (laid + 1 + gap)) (by omega)
    change Fresh .discounted
      (controlOf (augAgentAt init coldM extra world start (laid + 1 + gap + 1))) _ _ (gap + 1)
    rw [(aug_step_eq init coldM extra world start (laid + 1 + gap)).1, hStep,
      ← (aug_step_eq init coldM extra world start (laid + 1 + gap)).2, hPercept,
      silent (laid + 1 + gap) (by omega), hPref.2.2.2]
    exact fresh_after hCtrl _ _ _ _ gap hPrev
      (once (laid + 1 + gap) (by omega) (by omega) (by omega))
      (freshChain_above .discounted (gap + 1) near)

theorem aug_loop_totals (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : init.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (augActiveAt init coldM extra world start earlier).indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (explorerOf init.control).actionAt one ≠ (explorerOf init.control).actionAt two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999) :
    (∀ earlier age, earlier + age = last →
      numerical32 (traceTotal (controlOf (augAgentAt init coldM extra world start (last + 1)))
          frame ((explorerOf init.control).actionAt earlier)) =
        numerical32 (repeatSum (freshChain .discounted age)
          (shared frame (augActiveAt init coldM extra world start earlier)))) ∧
      ∀ action, (∀ earlier, earlier < last + 1 →
          (explorerOf init.control).actionAt earlier ≠ action) →
        (traceTotal (controlOf (augAgentAt init coldM extra world start (last + 1)))
          frame action).isZero = true := by
  have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra quiet ctrl world start
    (last + 1) young silent fits
  refine ⟨fun earlier age hSum => ?_, fun action hUntaken => ?_⟩
  · subst hSum
    have hFresh := aug_loop_fresh primitive perStep declared init coldM extra quiet ctrl world start
      earlier age (by omega) (by omega) (fun o ho => silent o (by omega))
      (fun o ho => fits o (by omega))
      (fun o ho hne _ => distinct o earlier (by omega) (by omega) hne)
    rw [show earlier + 1 + age = earlier + age + 1 by omega] at hFresh
    exact fresh_total hCtrl _ _ age hFresh frame fitsFrame
  · refine unlaid_total hCtrl frame action fun held _ => ?_
    intro step member lays
    rw [List.length_map, List.length_range'] at member
    obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp member
    rw [List.length_drop, List.length_map, List.length_range'] at bound
    rw [List.getElem_drop, List.getElem_map, List.getElem_range'] at same
    have hPos : 0 + 1 * (last + 1 - creditReach .discounted + index) =
        last + 1 - creditReach .discounted + index := by omega
    rw [hPos] at same
    subst same
    have hAct := (aug_quiet_prefix primitive declared init coldM extra quiet world start
      (last + 1 - creditReach .discounted + index)
      (fun e he => by rw [silent e (by omega)]; decide)).2.2.2
    exact hUntaken _ (by omega) (hAct.symm.trans lays.1)

theorem aug_leading_candidate (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent interface profile config .discounted dimension planning) (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : init.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (augActiveAt init coldM extra world start earlier).indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (explorerOf init.control).actionAt one ≠ (explorerOf init.control).actionAt two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999)
    (taken : ℕ) (early : taken ≤ last)
    (alone : Leads (freshChain .discounted (last - taken))
      (shared frame (augActiveAt init coldM extra world start taken)) .zero 0)
    (margin : ∀ other, other ≤ last → other ≠ taken →
      Leads (freshChain .discounted (last - taken))
        (shared frame (augActiveAt init coldM extra world start taken))
        (freshChain .discounted (last - other))
        (shared frame (augActiveAt init coldM extra world start other)))
    (epsilon : SwiftTd.ExploreRate) :
    (tracePolicy (controlOf (augAgentAt init coldM extra world start (last + 1))) frame
        epsilon).candidates = [(explorerOf init.control).actionAt taken] ∧
      ∀ rng, ((tracePolicy (controlOf (augAgentAt init coldM extra world start (last + 1))) frame
        epsilon).greedy rng).1 = (explorerOf init.control).actionAt taken := by
  have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra quiet ctrl world start
    (last + 1) young silent fits
  obtain ⟨hTotals, hUntaken⟩ := aug_loop_totals primitive perStep declared init coldM extra quiet
    ctrl world start last near young silent fits distinct frame fitsFrame
  have word := fresh_word .discounted
  have counted : ∀ laid : ActiveSet dimension, shared frame laid ≤ 1999 :=
    fun laid => Nat.le_trans (shared_le frame laid) fitsFrame
  refine margin_candidate _ _ (freshChain .discounted (last - taken))
    (shared frame (augActiveAt init coldM extra world start taken)) (word _).1 (word _).2.1
    (word _).2.2 (counted _) (fun action => ?_) ?_ fun action other => ?_
  · rw [tracePolicy_value]
    exact (traces_sum_small hCtrl action frame.indices fitsFrame).1.1
  · rw [tracePolicy_value]
    exact hTotals taken (last - taken) (by omega)
  · rw [tracePolicy_value]
    by_cases hOnce : ∃ earlier, earlier < last + 1 ∧
        (explorerOf init.control).actionAt earlier = action
    · obtain ⟨earlier, before, rfl⟩ := hOnce
      have apart : earlier ≠ taken := fun same => other (by rw [same])
      exact ⟨freshChain .discounted (last - earlier),
        shared frame (augActiveAt init coldM extra world start earlier), (word _).1, (word _).2.1,
        (word _).2.2, counted _, le_of_eq (hTotals earlier (last - earlier) (by omega)),
        margin earlier (by omega) apart⟩
    · refine ⟨.zero, 0, by decide, le_of_eq zero_value.symm, ?_, Nat.zero_le _, ?_, alone⟩
      · rw [zero_value]
        positivity
      · rw [zero_reads (hUntaken action fun earlier before same => hOnce ⟨earlier, before, same⟩),
          repeatSum_zero, zero_value]

end AugLoop

section WordLoop

variable {profile : FeatureProfile} {config : Features.Config} {dimension : Dimension}
  {planning : PlanningSelection} {M : Type}

def wordAgentAt (init : Agent Grid.interface profile config .discounted dimension planning)
    (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ) :
    Agent Grid.interface profile config .discounted dimension planning :=
  (Kernel.memoryAt world (wordAugmentedAgent init coldM extraWord) start time).1

def wordExtraAt (init : Agent Grid.interface profile config .discounted dimension planning)
    (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ) :
    Option SensorWord :=
  (extraWord (Kernel.memoryAt world (wordAugmentedAgent init coldM extraWord) start time).1
    (Kernel.memoryAt world (wordAugmentedAgent init coldM extraWord) start time).2
    (Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start time)).1

def wordPerceptAt (init : Agent Grid.interface profile config .discounted dimension planning)
    (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ) :
    Percept Grid.interface :=
  AcornVerif.LearnedState.Acorn.extend
    (Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start time)
    (wordExtraAt init coldM extraWord world start time).toList

def wordActiveAt (init : Agent Grid.interface profile config .discounted dimension planning)
    (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ) :
    ActiveSet dimension :=
  ((wordAgentAt init coldM extraWord world start time).advanceClock.frame
    (wordPerceptAt init coldM extraWord world start time).frame).active

def wordLaidAt (init : Agent Grid.interface profile config .discounted dimension planning)
    (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ) :
    Laid dimension Grid.interface.actions.word.toNat :=
  ⟨wordActiveAt init coldM extraWord world start time,
    Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start time⟩

theorem extend_preserves_meta (percept : Percept Grid.interface) (words : List SensorWord) :
    (AcornVerif.LearnedState.Acorn.extend percept words).reward = percept.reward ∧
      (AcornVerif.LearnedState.Acorn.extend percept words).frame.symbols = percept.frame.symbols ∧
      (AcornVerif.LearnedState.Acorn.extend percept words).frame.signals = percept.frame.signals :=
        by
  unfold AcornVerif.LearnedState.Acorn.extend
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem word_step_eq (init : Agent Grid.interface profile config .discounted dimension planning)
    (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ) :
    wordAgentAt init coldM extraWord world start (time + 1) =
        ((wordAgentAt init coldM extraWord world start time).act
          (wordPerceptAt init coldM extraWord world start time)).1 ∧
      Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start time =
        ((wordAgentAt init coldM extraWord world start time).act
          (wordPerceptAt init coldM extraWord world start time)).2.action :=
  ⟨rfl, rfl⟩

theorem word_loop_clock (primitive : profile.usesHierarchy = false)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ) :
    (wordAgentAt init coldM extraWord world start time).clock.toNat ≤ init.clock.toNat + time := by
  induction time with
  | zero => exact le_rfl
  | succ time ih =>
    rw [(word_step_eq init coldM extraWord world start time).1, ← actWithSlot_none,
      actWithSlot_clock _ primitive, advanceClock_exact]
    exact Nat.le_trans (Nat.min_le_left _ _) (by omega)

theorem word_quiet_prefix (primitive : profile.usesHierarchy = false)
    (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control) (world : Kernel.World Grid.interface) (start : world.State)
    (time : ℕ)
    (unpaid : ∀ earlier, earlier < time →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward.isZero = true) :
    Kernel.stateAt world (wordAugmentedAgent init coldM extraWord) start time =
        Kernel.stateAt world (executedAgent init) start time ∧
      Quiet (wordAgentAt init coldM extraWord world start time).control ∧
      explorerOf (wordAgentAt init coldM extraWord world start time).control =
        (explorerOf init.control).after time ∧
      Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start time =
        (explorerOf init.control).actionAt time := by
  have hBase := quiet_actions primitive declared init quiet world start
  have hRec : ∀ t ≤ time,
      Kernel.stateAt world (wordAugmentedAgent init coldM extraWord) start t =
        Kernel.stateAt world (executedAgent init) start t ∧
      Quiet (wordAgentAt init coldM extraWord world start t).control ∧
      explorerOf (wordAgentAt init coldM extraWord world start t).control =
        (explorerOf init.control).after t := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, quiet, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hSt, hQ, hExp⟩ := ih (by omega)
      have hPercept : Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start t =
          Kernel.perceptAt world (executedAgent init) start t :=
        congrArg world.percept hSt
      have hActExp := act_explores (wordAgentAt init coldM extraWord world start t) primitive
        declared hQ.control (wordPerceptAt init coldM extraWord world start t)
      have hBaseAct := (hBase t (fun e he => unpaid e (by omega))).2.2
      have hSameAct : Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start t =
          Kernel.actionAt world (executedAgent init) start t := by
        rw [(word_step_eq init coldM extraWord world start t).2, hActExp.1, hExp, hBaseAct]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · change world.step (Kernel.stateAt world (wordAugmentedAgent init coldM extraWord) start t)
            (Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start t) =
          world.step (Kernel.stateAt world (executedAgent init) start t)
            (Kernel.actionAt world (executedAgent init) start t)
        rw [hSt, hSameAct]
      · rw [(word_step_eq init coldM extraWord world start t).1]
        have hRew : (wordPerceptAt init coldM extraWord world start t).reward.isZero = true := by
          unfold wordPerceptAt
          rw [(extend_preserves_meta _ _).1, hPercept]
          exact unpaid t (by omega)
        exact act_quiet _ hQ _ hRew
      · rw [(word_step_eq init coldM extraWord world start t).1, hActExp.2, hExp]
        rfl
  obtain ⟨hSt, hQ, hExp⟩ := hRec time le_rfl
  have hActExp := act_explores (wordAgentAt init coldM extraWord world start time) primitive
    declared hQ.control (wordPerceptAt init coldM extraWord world start time)
  refine ⟨hSt, hQ, hExp, ?_⟩
  rw [(word_step_eq init coldM extraWord world start time).2, hActExp.1, hExp]
  rfl

theorem word_zero_demons_prefix (primitive : profile.usesHierarchy = false)
    (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control)
    (hDem0 : ExactZeroDemons init.control.runtime.lifecycle.consumers.demons)
    (hPred0 : init.control.runtime.references.demonPredictions =
      PredictionCache.initial Grid.interface.layout)
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ)
    (young : init.clock.toNat + time ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < time →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero ∧
        ZeroCumulants (Kernel.perceptAt world (executedAgent init) start earlier).frame.signals) :
    ExactZeroDemons (wordAgentAt init coldM extraWord world start
      time).control.runtime.lifecycle.consumers.demons ∧
      (wordAgentAt init coldM extraWord world start
        time).control.runtime.references.demonPredictions =
        PredictionCache.initial Grid.interface.layout ∧
      (wordAgentAt init coldM extraWord world start
        time).control.runtime.lifecycle.representation.bank =
        init.control.runtime.lifecycle.representation.bank := by
  induction time with
  | zero => exact ⟨hDem0, hPred0, rfl⟩
  | succ time ih =>
    obtain ⟨hDem, hPred, hBank⟩ := ih (by omega) (fun e he => silent e (by omega))
    have hClock := word_loop_clock primitive init coldM extraWord world start time
    have hSt := (word_quiet_prefix primitive declared init coldM extraWord quiet world start time
      (fun e he => by rw [(silent e (by omega)).1]; decide)).1
    have hPercept : Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start time =
        Kernel.perceptAt world (executedAgent init) start time :=
      congrArg world.percept hSt
    have hMeta := extend_preserves_meta
      (Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start time)
      (wordExtraAt init coldM extraWord world start time).toList
    have hD := actWithSlot_young_demons (wordAgentAt init coldM extraWord world start time)
      primitive (wordPerceptAt init coldM extraWord world start time) none (by omega)
    have hB := actWithSlot_young_bank (wordAgentAt init coldM extraWord world start time)
      primitive (wordPerceptAt init coldM extraWord world start time) none (by omega)
    rw [(word_step_eq init coldM extraWord world start time).1, ← actWithSlot_none]
    refine ⟨?_, ?_, hB.trans hBank⟩
    · rw [hD.2]
      have hRew : (wordPerceptAt init coldM extraWord world start time).reward = .zero :=
        hMeta.1.trans (hPercept ▸ (silent time (by omega)).1)
      have hSig : ZeroCumulants (wordPerceptAt init coldM extraWord world start
        time).frame.signals :=
        hMeta.2.2.symm ▸ (hPercept ▸ (silent time (by omega)).2)
      rw [hRew]
      exact exactZeroDemons_step _ _ _ hDem (zeroCumulants_signalValues _ hSig)
    · rw [hD.1]
      exact exactZeroDemons_step_predictions _ _ _ hDem

theorem word_loop_quiet (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ)
    (young : init.clock.toNat + time ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < time →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < time →
      (wordActiveAt init coldM extraWord world start earlier).indices.length ≤ 1999) :
    CtrlQuiet .discounted (controlOf (wordAgentAt init coldM extraWord world start time))
      ((List.range' 0 time).map (wordLaidAt init coldM extraWord world start)) := by
  induction time with
  | zero => exact ctrl
  | succ time ih =>
    have hPrev := ih (by omega) (fun e he => silent e (by omega)) (fun e he => fits e (by omega))
    have hClock := word_loop_clock primitive init coldM extraWord world start time
    have hSt := (word_quiet_prefix primitive declared init coldM extraWord quiet world start time
      (fun e he => by rw [silent e (by omega)]; decide)).1
    have hPercept : Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start time =
        Kernel.perceptAt world (executedAgent init) start time :=
      congrArg world.percept hSt
    have hRew : (wordPerceptAt init coldM extraWord world start time).reward = .zero :=
      (extend_preserves_meta _ _).1.trans (hPercept ▸ silent time (by omega))
    have hCtrlStep := actWithSlot_young_control (wordAgentAt init coldM extraWord world start time)
      primitive perStep (wordPerceptAt init coldM extraWord world start time) none (by omega)
    rw [(word_step_eq init coldM extraWord world start time).1, ← actWithSlot_none, hCtrlStep,
      actWithSlot_none, ← (word_step_eq init coldM extraWord world start time).2, hRew,
      range'_zero_succ, List.map_append, List.map_singleton]
    exact ctrlQuiet_step hPrev (wordActiveAt init coldM extraWord world start time)
      (Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start time)
      (by decide : Binary32.zero.isZero = true) (fits time (by omega))

theorem word_loop_paid (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control) (world : Kernel.World Grid.interface) (start : world.State)
    (paid : ℕ) (young : init.clock.toNat + paid < config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent init) start paid).reward = .one) :
    controlOf (wordAgentAt init coldM extraWord world start (paid + 1)) =
      ((controlOf (wordAgentAt init coldM extraWord world start paid)).step
        (wordActiveAt init coldM extraWord world start paid)
        (Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start paid) .one).1 := by
  have hClock := word_loop_clock primitive init coldM extraWord world start paid
  have hSt := (word_quiet_prefix primitive declared init coldM extraWord quiet world start paid
    (fun e he => by rw [silent e (by omega)]; decide)).1
  have hPercept : Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start paid =
      Kernel.perceptAt world (executedAgent init) start paid :=
    congrArg world.percept hSt
  have hRew : (wordPerceptAt init coldM extraWord world start paid).reward = .one :=
    (extend_preserves_meta _ _).1.trans (hPercept ▸ pays)
  have hCtrlStep := actWithSlot_young_control (wordAgentAt init coldM extraWord world start paid)
    primitive perStep (wordPerceptAt init coldM extraWord world start paid) none (by omega)
  rw [(word_step_eq init coldM extraWord world start paid).1, ← actWithSlot_none, hCtrlStep,
    actWithSlot_none, ← (word_step_eq init coldM extraWord world start paid).2, hRew]
  rfl

theorem word_first_choice (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World Grid.interface) (start : world.State) (paid : ℕ)
    (young : init.clock.toNat + paid < config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (pays : (Kernel.perceptAt world (executedAgent init) start paid).reward = .one)
    (fits : ∀ earlier, earlier < paid →
      (wordActiveAt init coldM extraWord world start earlier).indices.length ≤ 1999)
    (fitsNext : (wordActiveAt init coldM extraWord world start (paid + 1)).indices.length ≤ 1999) :
    Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start (paid + 1) =
      (((explorerOf init.control).after (paid + 1)).stepOver
        (tracePolicy (controlOf (wordAgentAt init coldM extraWord world start paid))
          (wordActiveAt init coldM extraWord world start (paid + 1)) declaredRate)).1 := by
  have hCtrl := word_loop_quiet primitive perStep declared init coldM extraWord quiet ctrl world
    start paid (by omega) silent fits
  obtain ⟨-, hQ, hExp, -⟩ := word_quiet_prefix primitive declared init coldM extraWord quiet world
    start paid (fun e he => by rw [silent e (by omega)]; decide)
  have hStepExp := act_explores (wordAgentAt init coldM extraWord world start paid) primitive
    declared hQ.control (wordPerceptAt init coldM extraWord world start paid)
  have hExpNext : explorerOf (wordAgentAt init coldM extraWord world start (paid + 1)).control =
      (explorerOf init.control).after (paid + 1) := by
    rw [(word_step_eq init coldM extraWord world start paid).1, hStepExp.2, hExp]
    rfl
  have hDraws := act_draws (wordAgentAt init coldM extraWord world start (paid + 1)) primitive
    declared (wordPerceptAt init coldM extraWord world start (paid + 1))
  rw [choose_frame] at hDraws
  have hCand := reward_candidates hCtrl (wordActiveAt init coldM extraWord world start paid)
    (Kernel.actionAt world (wordAugmentedAgent init coldM extraWord) start paid)
    (wordActiveAt init coldM extraWord world start (paid + 1)) fitsNext declaredRate
  rw [← word_loop_paid primitive perStep declared init coldM extraWord quiet world start paid young
    silent pays] at hCand
  rw [(word_step_eq init coldM extraWord world start (paid + 1)).2, hDraws.1, hExpNext]
  exact congrArg Prod.fst
    (Explorer.stepOver_congr _ _ _ (by rw [Controller.snapshot_def]; rfl) hCand)

theorem word_loop_fresh (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World Grid.interface) (start : world.State) (laid : ℕ) :
    ∀ gap : ℕ, gap ≤ 80 →
      init.clock.toNat + (laid + 1 + gap) ≤ config.tester.maturity →
      (∀ earlier, earlier < laid + 1 + gap →
        (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero) →
      (∀ earlier, earlier < laid + 1 + gap →
        (wordActiveAt init coldM extraWord world start earlier).indices.length ≤ 1999) →
      (∀ other, other < laid + 1 + gap → other ≠ laid →
        laid ≤ other + creditReach .discounted →
        (explorerOf init.control).actionAt other ≠ (explorerOf init.control).actionAt laid) →
      Fresh .discounted
        (controlOf (wordAgentAt init coldM extraWord world start (laid + 1 + gap)))
        ((explorerOf init.control).actionAt laid)
        (wordActiveAt init coldM extraWord world start laid) gap := by
  intro gap
  induction gap with
  | zero =>
    intro _ young silent fits once
    have hCtrl := word_loop_quiet primitive perStep declared init coldM extraWord quiet ctrl world
      start laid (by omega) (fun e he => silent e (by omega)) (fun e he => fits e (by omega))
    have hClock := word_loop_clock primitive init coldM extraWord world start laid
    have hPref := word_quiet_prefix primitive declared init coldM extraWord quiet world start laid
      (fun e he => by rw [silent e (by omega)]; decide)
    have hPercept : Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start laid =
        Kernel.perceptAt world (executedAgent init) start laid :=
      congrArg world.percept hPref.1
    have hRew : (wordPerceptAt init coldM extraWord world start laid).reward = .zero :=
      (extend_preserves_meta _ _).1.trans (hPercept ▸ silent laid (by omega))
    have hStep := actWithSlot_young_control (wordAgentAt init coldM extraWord world start laid)
      primitive perStep (wordPerceptAt init coldM extraWord world start laid) none (by omega)
    rw [Nat.add_zero, (word_step_eq init coldM extraWord world start laid).1, ← actWithSlot_none,
      hStep, actWithSlot_none, ← (word_step_eq init coldM extraWord world start laid).2, hRew,
      hPref.2.2.2]
    refine fresh_laid hCtrl (wordActiveAt init coldM extraWord world start laid) _
      (fits laid (by omega)) fun slot => ?_
    refine (ctrlQuiet_dormant hCtrl _ slot ?_).1
    intro step member lays
    rw [List.length_map, List.length_range'] at member
    obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp member
    rw [List.length_drop, List.length_map, List.length_range'] at bound
    rw [List.getElem_drop, List.getElem_map, List.getElem_range'] at same
    have hPos : 0 + 1 * (laid - creditReach .discounted + index) =
        laid - creditReach .discounted + index := by omega
    rw [hPos] at same
    subst same
    have hActOther := (word_quiet_prefix primitive declared init coldM extraWord quiet world start
      (laid - creditReach .discounted + index)
      (fun e he => by rw [silent e (by omega)]; decide)).2.2.2
    exact once (laid - creditReach .discounted + index) (by omega) (by omega) (by omega)
      (hActOther.symm.trans lays.1)
  | succ gap ih =>
    intro near young silent fits once
    have hPrev := ih (by omega) (by omega) (fun e he => silent e (by omega))
      (fun e he => fits e (by omega)) (fun o ho hne hreach => once o (by omega) hne hreach)
    have hCtrl := word_loop_quiet primitive perStep declared init coldM extraWord quiet ctrl world
      start (laid + 1 + gap) (by omega) (fun e he => silent e (by omega))
      (fun e he => fits e (by omega))
    have hClock := word_loop_clock primitive init coldM extraWord world start (laid + 1 + gap)
    have hPref := word_quiet_prefix primitive declared init coldM extraWord quiet world start
      (laid + 1 + gap) (fun e he => by rw [silent e (by omega)]; decide)
    have hPercept : Kernel.perceptAt world (wordAugmentedAgent init coldM extraWord) start
        (laid + 1 + gap) =
        Kernel.perceptAt world (executedAgent init) start (laid + 1 + gap) :=
      congrArg world.percept hPref.1
    have hRew : (wordPerceptAt init coldM extraWord world start (laid + 1 + gap)).reward = .zero :=
      (extend_preserves_meta _ _).1.trans (hPercept ▸ silent (laid + 1 + gap) (by omega))
    have hStep := actWithSlot_young_control
      (wordAgentAt init coldM extraWord world start (laid + 1 + gap))
      primitive perStep (wordPerceptAt init coldM extraWord world start (laid + 1 + gap)) none
      (by omega)
    change Fresh .discounted
      (controlOf (wordAgentAt init coldM extraWord world start (laid + 1 + gap + 1))) _ _ (gap + 1)
    rw [(word_step_eq init coldM extraWord world start (laid + 1 + gap)).1, ← actWithSlot_none,
      hStep, actWithSlot_none, ← (word_step_eq init coldM extraWord world start (laid + 1 + gap)).2,
      hRew, hPref.2.2.2]
    exact fresh_after hCtrl _ _ _ _ gap hPrev
      (once (laid + 1 + gap) (by omega) (by omega) (by omega))
      (freshChain_above .discounted (gap + 1) near)

theorem word_loop_totals (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World Grid.interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : init.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (wordActiveAt init coldM extraWord world start earlier).indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (explorerOf init.control).actionAt one ≠ (explorerOf init.control).actionAt two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999) :
    (∀ earlier age, earlier + age = last →
      numerical32 (traceTotal (controlOf (wordAgentAt init coldM extraWord world start (last + 1)))
          frame ((explorerOf init.control).actionAt earlier)) =
        numerical32 (repeatSum (freshChain .discounted age)
          (shared frame (wordActiveAt init coldM extraWord world start earlier)))) ∧
      ∀ action, (∀ earlier, earlier < last + 1 →
          (explorerOf init.control).actionAt earlier ≠ action) →
        (traceTotal (controlOf (wordAgentAt init coldM extraWord world start (last + 1)))
          frame action).isZero = true := by
  have hCtrl := word_loop_quiet primitive perStep declared init coldM extraWord quiet ctrl world
    start (last + 1) young silent fits
  refine ⟨fun earlier age hSum => ?_, fun action hUntaken => ?_⟩
  · subst hSum
    have hFresh := word_loop_fresh primitive perStep declared init coldM extraWord quiet ctrl world
      start earlier age (by omega) (by omega) (fun o ho => silent o (by omega))
      (fun o ho => fits o (by omega))
      (fun o ho hne _ => distinct o earlier (by omega) (by omega) hne)
    rw [show earlier + 1 + age = earlier + age + 1 by omega] at hFresh
    exact fresh_total hCtrl _ _ age hFresh frame fitsFrame
  · refine unlaid_total hCtrl frame action fun held _ => ?_
    intro step member lays
    rw [List.length_map, List.length_range'] at member
    obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp member
    rw [List.length_drop, List.length_map, List.length_range'] at bound
    rw [List.getElem_drop, List.getElem_map, List.getElem_range'] at same
    have hPos : 0 + 1 * (last + 1 - creditReach .discounted + index) =
        last + 1 - creditReach .discounted + index := by omega
    rw [hPos] at same
    subst same
    have hAct := (word_quiet_prefix primitive declared init coldM extraWord quiet world start
      (last + 1 - creditReach .discounted + index)
      (fun e he => by rw [silent e (by omega)]; decide)).2.2.2
    exact hUntaken _ (by omega) (hAct.symm.trans lays.1)

theorem word_leading_candidate (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (init : Agent Grid.interface profile config .discounted dimension planning) (coldM : M)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (quiet : Quiet init.control) (ctrl : CtrlQuiet .discounted (controlOf init) [])
    (world : Kernel.World Grid.interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : init.clock.toNat + (last + 1) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent init) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < last + 1 →
      (wordActiveAt init coldM extraWord world start earlier).indices.length ≤ 1999)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (explorerOf init.control).actionAt one ≠ (explorerOf init.control).actionAt two)
    (frame : ActiveSet dimension) (fitsFrame : frame.indices.length ≤ 1999)
    (taken : ℕ) (early : taken ≤ last)
    (alone : Leads (freshChain .discounted (last - taken))
      (shared frame (wordActiveAt init coldM extraWord world start taken)) .zero 0)
    (margin : ∀ other, other ≤ last → other ≠ taken →
      Leads (freshChain .discounted (last - taken))
        (shared frame (wordActiveAt init coldM extraWord world start taken))
        (freshChain .discounted (last - other))
        (shared frame (wordActiveAt init coldM extraWord world start other)))
    (epsilon : SwiftTd.ExploreRate) :
    (tracePolicy (controlOf (wordAgentAt init coldM extraWord world start (last + 1))) frame
        epsilon).candidates = [(explorerOf init.control).actionAt taken] ∧
      ∀ rng, ((tracePolicy (controlOf (wordAgentAt init coldM extraWord world start (last + 1)))
        frame epsilon).greedy rng).1 = (explorerOf init.control).actionAt taken := by
  have hCtrl := word_loop_quiet primitive perStep declared init coldM extraWord quiet ctrl world
    start (last + 1) young silent fits
  obtain ⟨hTotals, hUntaken⟩ := word_loop_totals primitive perStep declared init coldM extraWord
    quiet ctrl world start last near young silent fits distinct frame fitsFrame
  have word := fresh_word .discounted
  have counted : ∀ laid : ActiveSet dimension, shared frame laid ≤ 1999 :=
    fun laid => Nat.le_trans (shared_le frame laid) fitsFrame
  refine margin_candidate _ _ (freshChain .discounted (last - taken))
    (shared frame (wordActiveAt init coldM extraWord world start taken)) (word _).1 (word _).2.1
    (word _).2.2 (counted _) (fun action => ?_) ?_ fun action other => ?_
  · rw [tracePolicy_value]
    exact (traces_sum_small hCtrl action frame.indices fitsFrame).1.1
  · rw [tracePolicy_value]
    exact hTotals taken (last - taken) (by omega)
  · rw [tracePolicy_value]
    by_cases hOnce : ∃ earlier, earlier < last + 1 ∧
        (explorerOf init.control).actionAt earlier = action
    · obtain ⟨earlier, before, rfl⟩ := hOnce
      have apart : earlier ≠ taken := fun same => other (by rw [same])
      exact ⟨freshChain .discounted (last - earlier),
        shared frame (wordActiveAt init coldM extraWord world start earlier), (word _).1,
        (word _).2.1, (word _).2.2, counted _,
        le_of_eq (hTotals earlier (last - earlier) (by omega)), margin earlier (by omega) apart⟩
    · refine ⟨.zero, 0, by decide, le_of_eq zero_value.symm, ?_, Nat.zero_le _, ?_, alone⟩
      · rw [zero_value]
        positivity
      · rw [zero_reads (hUntaken action fun earlier before same => hOnce ⟨earlier, before, same⟩),
          repeatSum_zero, zero_value]

end WordLoop

section Obstruction

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {dimension : Dimension} {planning : PlanningSelection} {M : Type}

theorem single_slot_obstruction (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (coldM : M) (fixedSlot : FeatIdx dimension)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (oneSlot : ∀ ag mem percept,
      (extra ag mem percept).1 = none ∨ (extra ag mem percept).1 = some fixedSlot)
    (world : Kernel.World interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : last + 1 < config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent
        (Agent.initial interface profile config .discounted dimension planning)) start
        earlier).reward = .zero ∧
        ZeroCumulants (Kernel.perceptAt world (executedAgent
          (Agent.initial interface profile config .discounted dimension planning)) start
          earlier).frame.signals)
    (pays : (Kernel.perceptAt world (executedAgent
      (Agent.initial interface profile config .discounted dimension planning)) start
      (last + 1)).reward = .one)
    (fitsBase : ∀ earlier, earlier ≤ last + 2 →
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        earlier).features.indices.length ≤ 1998)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (Explorer.cold interface.actions config.seed).actionAt one ≠
        (Explorer.cold interface.actions config.seed).actionAt two)
    (shares : 1 ≤ shared
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        (last + 2)).features
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        last).features)
    (margin : ∀ earlier, earlier < last →
      223 * (shared
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          (last + 2)).features
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          earlier).features + 1) <
      250 * shared
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          (last + 2)).features
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          last).features) :
    let init := Agent.initial interface profile config .discounted dimension planning
    let base := executedAgent init
    let aug := augmentedAgent init coldM extra
    (∀ t ≤ last + 2, Kernel.actionAt world aug start t = Kernel.actionAt world base start t) ∧
      ((controlOf (augAgentAt init coldM extra world start (last + 2))).snapshot
        (augActiveAt init coldM extra world start (last + 2)) declaredRate).candidates =
          [(Explorer.cold interface.actions config.seed).actionAt last] ∧
      ((controlOf (Kernel.memoryAt world base start (last + 2))).snapshot
        (laidAt init world start (last + 2)).features declaredRate).candidates =
          [(Explorer.cold interface.actions config.seed).actionAt last] := by
  dsimp only
  set init := Agent.initial interface profile config .discounted dimension planning
  let base := executedAgent init
  let aug := augmentedAgent init coldM extra
  have hClock0 : init.clock.toNat = 0 := rfl
  have hExp0 : explorerOf init.control = Explorer.cold interface.actions config.seed := rfl
  have hSilentRew : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world base start earlier).reward = .zero :=
    fun e he => (silent e he).1
  have hBaseFrames : ∀ t ≤ last + 2,
      augBaseFrameAt init coldM extra world start t = (laidAt init world start t).features :=
    aug_same_base_frames primitive declared init coldM extra Quiet.initial
      agent_initial_exactZeroDemons rfl world start (last + 1)
      (by rw [hClock0]; omega) silent
  have hFitsAug : ∀ t ≤ last + 2,
      (augActiveAt init coldM extra world start t).indices.length ≤ 1999 := fun t ht => by
    unfold augActiveAt
    have h1 := insertOpt_length (augBaseFrameAt init coldM extra world start t)
      (augExtraAt init coldM extra world start t)
    rw [hBaseFrames t ht] at h1 ⊢
    have h2 := fitsBase t ht
    omega
  have hFitsBase1999 : ∀ t ≤ last + 2, (laidAt init world start t).features.indices.length ≤ 1999 :=
    fun t ht => Nat.le_trans (fitsBase t ht) (by omega)
  have hBaseQuiet := fun t (ht : t < last + 1) =>
    cold_actions (profile := profile) (config := config) (dimension := dimension)
      primitive declared planning world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)
  have hBaseDistinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world base start one ≠ Kernel.actionAt world base start two :=
    fun one two h1 h2 hne => by
      rw [hBaseQuiet one h1, hBaseQuiet two h2]
      exact distinct one two h1 h2 hne
  have hBaseCand : (tracePolicy (controlOf (Kernel.memoryAt world base start (last + 1)))
      (laidAt init world start (last + 2)).features declaredRate).candidates =
        [(Explorer.cold interface.actions config.seed).actionAt last] := by
    have hRec := (recent_candidate primitive perStep init Quiet.initial initCtrlQuiet world
      start last near (by rw [hClock0]; omega) hSilentRew
      (fun e he => hFitsBase1999 e (by omega)) hBaseDistinct
      (laidAt init world start (last + 2)).features (hFitsBase1999 (last + 2) le_rfl)
      shares (fun e he => by have hm := margin e he; omega) declaredRate).1
    rw [hBaseQuiet last (by omega)] at hRec
    exact hRec
  have hAugShares : 1 ≤ shared (augActiveAt init coldM extra world start (last + 2))
      (augActiveAt init coldM extra world start last) := by
    unfold augActiveAt
    have hGe := shared_insertOpt_ge
      (augBaseFrameAt init coldM extra world start (last + 2))
      (augBaseFrameAt init coldM extra world start last)
      (augExtraAt init coldM extra world start (last + 2))
      (augExtraAt init coldM extra world start last)
    rw [hBaseFrames (last + 2) le_rfl, hBaseFrames last (by omega)] at hGe ⊢
    omega
  have hAugCand : (tracePolicy (controlOf (augAgentAt init coldM extra world start (last + 1)))
      (augActiveAt init coldM extra world start (last + 2)) declaredRate).candidates =
        [(Explorer.cold interface.actions config.seed).actionAt last] := by
    have hLead := (aug_leading_candidate primitive perStep declared init coldM extra Quiet.initial
      initCtrlQuiet world start last near (by rw [hClock0]; omega) hSilentRew
      (fun e he => hFitsAug e (by omega)) (by rw [hExp0]; exact distinct)
      (augActiveAt init coldM extra world start (last + 2)) (hFitsAug (last + 2) le_rfl)
      last le_rfl
      (by rw [Nat.sub_self]; exact own_alone 0 _ (by omega) hAugShares)
      (fun other hle hne => by
        rw [Nat.sub_self]
        refine recent_leads _ _ (last - other) (by omega) hAugShares ?_
        have hGe := shared_insertOpt_ge
          (augBaseFrameAt init coldM extra world start (last + 2))
          (augBaseFrameAt init coldM extra world start last)
          (augExtraAt init coldM extra world start (last + 2))
          (augExtraAt init coldM extra world start last)
        have hLe := shared_insertOpt_fixed_le
          (augBaseFrameAt init coldM extra world start (last + 2))
          (augBaseFrameAt init coldM extra world start other) fixedSlot
          (augExtraAt init coldM extra world start (last + 2))
          (augExtraAt init coldM extra world start other)
          (oneSlot _ _ _) (oneSlot _ _ _)
        unfold augActiveAt
        rw [hBaseFrames (last + 2) le_rfl, hBaseFrames last (by omega)] at hGe
        rw [hBaseFrames (last + 2) le_rfl, hBaseFrames other (by omega)] at hLe
        rw [hBaseFrames (last + 2) le_rfl, hBaseFrames last (by omega),
          hBaseFrames other (by omega)]
        have hm := margin other (by omega)
        omega)
      declaredRate).1
    rw [hExp0] at hLead
    exact hLead
  have hBaseSnap : ((controlOf (Kernel.memoryAt world base start (last + 2))).snapshot
      (laidAt init world start (last + 2)).features declaredRate).candidates =
        [(Explorer.cold interface.actions config.seed).actionAt last] := by
    have hPaid := paid_candidates primitive perStep init Quiet.initial initCtrlQuiet world
      start (last + 1) (by rw [hClock0]; omega) hSilentRew pays
      (fun e he => hFitsBase1999 e (by omega))
      (laidAt init world start (last + 2)).features (hFitsBase1999 (last + 2) le_rfl) declaredRate
    exact hPaid.trans hBaseCand
  have hAugSnap : ((controlOf (augAgentAt init coldM extra world start (last + 2))).snapshot
      (augActiveAt init coldM extra world start (last + 2)) declaredRate).candidates =
        [(Explorer.cold interface.actions config.seed).actionAt last] := by
    have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew
      (fun e he => hFitsAug e (by omega))
    have hCand := reward_candidates hCtrl (augActiveAt init coldM extra world start (last + 1))
      (Kernel.actionAt world aug start (last + 1))
      (augActiveAt init coldM extra world start (last + 2)) (hFitsAug (last + 2) le_rfl)
      declaredRate
    rw [← aug_loop_paid primitive perStep declared init coldM extra Quiet.initial world start
      (last + 1) (by rw [hClock0]; omega) hSilentRew pays] at hCand
    exact hCand.trans hAugCand
  refine ⟨fun t ht => ?_, hAugSnap, hBaseSnap⟩
  rcases Nat.lt_or_eq_of_le ht with hlt | rfl
  · have hAugAct :=
      (aug_quiet_prefix primitive declared init coldM extra Quiet.initial world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)).2.2.2
    have hBaseAct := cold_actions (profile := profile) (config := config) (dimension := dimension)
      primitive declared planning world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)
    exact hAugAct.trans hBaseAct.symm
  · have hAugChoice := aug_first_choice primitive perStep declared init coldM extra Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew pays
      (fun e he => hFitsAug e (by omega)) (hFitsAug (last + 2) le_rfl)
    have hBaseChoice := first_choice primitive perStep declared init [] Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew pays
      (fun e he => hFitsBase1999 e (by omega)) (hFitsBase1999 (last + 2) le_rfl)
    rw [hAugChoice, hBaseChoice]
    exact congrArg Prod.fst (Explorer.stepOver_congr _ _ _ rfl (hAugCand.trans hBaseCand.symm))

theorem single_slot_obstruction_nested (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (coldM : M) (fixedSlot : FeatIdx dimension)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (oneSlot : ∀ ag mem percept,
      (extra ag mem percept).1 = none ∨ (extra ag mem percept).1 = some fixedSlot)
    (world : Kernel.World interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : last + 1 < config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent
        (Agent.initial interface profile config .discounted dimension planning)) start
        earlier).reward = .zero ∧
        ZeroCumulants (Kernel.perceptAt world (executedAgent
          (Agent.initial interface profile config .discounted dimension planning)) start
          earlier).frame.signals)
    (pays : (Kernel.perceptAt world (executedAgent
      (Agent.initial interface profile config .discounted dimension planning)) start
      (last + 1)).reward = .one)
    (fitsBase : ∀ earlier, earlier ≤ last + 2 →
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        earlier).features.indices.length ≤ 1998)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (Explorer.cold interface.actions config.seed).actionAt one ≠
        (Explorer.cold interface.actions config.seed).actionAt two)
    (atLeastNine : 9 ≤ shared
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        (last + 2)).features
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        last).features)
    (most : ∀ earlier, earlier < last →
      shared
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          (last + 2)).features
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          earlier).features ≤
      shared
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          (last + 2)).features
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          last).features) :
    let init := Agent.initial interface profile config .discounted dimension planning
    let base := executedAgent init
    let aug := augmentedAgent init coldM extra
    (∀ t ≤ last + 2, Kernel.actionAt world aug start t = Kernel.actionAt world base start t) ∧
      ((controlOf (augAgentAt init coldM extra world start (last + 2))).snapshot
        (augActiveAt init coldM extra world start (last + 2)) declaredRate).candidates =
          [(Explorer.cold interface.actions config.seed).actionAt last] ∧
      ((controlOf (Kernel.memoryAt world base start (last + 2))).snapshot
        (laidAt init world start (last + 2)).features declaredRate).candidates =
          [(Explorer.cold interface.actions config.seed).actionAt last] :=
  single_slot_obstruction primitive perStep declared coldM fixedSlot extra oneSlot world start last
    near young silent pays fitsBase distinct (by omega)
    (fun earlier he => by have h := most earlier he; omega)

theorem varying_slot_obstruction_nested (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (coldM : M)
    (extra : Agent interface profile config .discounted dimension planning → M →
      Percept interface → Option (FeatIdx dimension) × M)
    (world : Kernel.World interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : last + 1 < config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent
        (Agent.initial interface profile config .discounted dimension planning)) start
        earlier).reward = .zero ∧
        ZeroCumulants (Kernel.perceptAt world (executedAgent
          (Agent.initial interface profile config .discounted dimension planning)) start
          earlier).frame.signals)
    (pays : (Kernel.perceptAt world (executedAgent
      (Agent.initial interface profile config .discounted dimension planning)) start
      (last + 1)).reward = .one)
    (fitsBase : ∀ earlier, earlier ≤ last + 2 →
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        earlier).features.indices.length ≤ 1998)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (Explorer.cold interface.actions config.seed).actionAt one ≠
        (Explorer.cold interface.actions config.seed).actionAt two)
    (atLeastSeventeen : 17 ≤ shared
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        (last + 2)).features
      (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
        last).features)
    (most : ∀ earlier, earlier < last →
      shared
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          (last + 2)).features
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          earlier).features ≤
      shared
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          (last + 2)).features
        (laidAt (Agent.initial interface profile config .discounted dimension planning) world start
          last).features) :
    let init := Agent.initial interface profile config .discounted dimension planning
    let base := executedAgent init
    let aug := augmentedAgent init coldM extra
    (∀ t ≤ last + 2, Kernel.actionAt world aug start t = Kernel.actionAt world base start t) ∧
      ((controlOf (augAgentAt init coldM extra world start (last + 2))).snapshot
        (augActiveAt init coldM extra world start (last + 2)) declaredRate).candidates =
          [(Explorer.cold interface.actions config.seed).actionAt last] := by
  dsimp only
  set init := Agent.initial interface profile config .discounted dimension planning
  let base := executedAgent init
  let aug := augmentedAgent init coldM extra
  have hClock0 : init.clock.toNat = 0 := rfl
  have hExp0 : explorerOf init.control = Explorer.cold interface.actions config.seed := rfl
  have hSilentRew : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world base start earlier).reward = .zero :=
    fun e he => (silent e he).1
  have hBaseFrames : ∀ t ≤ last + 2,
      augBaseFrameAt init coldM extra world start t = (laidAt init world start t).features :=
    aug_same_base_frames primitive declared init coldM extra Quiet.initial
      agent_initial_exactZeroDemons rfl world start (last + 1)
      (by rw [hClock0]; omega) silent
  have hFitsAug : ∀ t ≤ last + 2,
      (augActiveAt init coldM extra world start t).indices.length ≤ 1999 := fun t ht => by
    unfold augActiveAt
    have h1 := insertOpt_length (augBaseFrameAt init coldM extra world start t)
      (augExtraAt init coldM extra world start t)
    rw [hBaseFrames t ht] at h1 ⊢
    have h2 := fitsBase t ht
    omega
  have hFitsBase1999 : ∀ t ≤ last + 2, (laidAt init world start t).features.indices.length ≤ 1999 :=
    fun t ht => Nat.le_trans (fitsBase t ht) (by omega)
  have hBaseQuiet := fun t (ht : t < last + 1) =>
    cold_actions (profile := profile) (config := config) (dimension := dimension)
      primitive declared planning world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)
  have hBaseDistinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world base start one ≠ Kernel.actionAt world base start two :=
    fun one two h1 h2 hne => by
      rw [hBaseQuiet one h1, hBaseQuiet two h2]
      exact distinct one two h1 h2 hne
  have hBaseCand : (tracePolicy (controlOf (Kernel.memoryAt world base start (last + 1)))
      (laidAt init world start (last + 2)).features declaredRate).candidates =
        [(Explorer.cold interface.actions config.seed).actionAt last] := by
    have hRec := (recent_candidate primitive perStep init Quiet.initial initCtrlQuiet world
      start last near (by rw [hClock0]; omega) hSilentRew
      (fun e he => hFitsBase1999 e (by omega)) hBaseDistinct
      (laidAt init world start (last + 2)).features (hFitsBase1999 (last + 2) le_rfl)
      (by omega) (fun e he => by have hm := most e he; omega) declaredRate).1
    rw [hBaseQuiet last (by omega)] at hRec
    exact hRec
  have hAugShares : 1 ≤ shared (augActiveAt init coldM extra world start (last + 2))
      (augActiveAt init coldM extra world start last) := by
    unfold augActiveAt
    have hGe := shared_insertOpt_ge
      (augBaseFrameAt init coldM extra world start (last + 2))
      (augBaseFrameAt init coldM extra world start last)
      (augExtraAt init coldM extra world start (last + 2))
      (augExtraAt init coldM extra world start last)
    rw [hBaseFrames (last + 2) le_rfl, hBaseFrames last (by omega)] at hGe ⊢
    omega
  have hAugCand : (tracePolicy (controlOf (augAgentAt init coldM extra world start (last + 1)))
      (augActiveAt init coldM extra world start (last + 2)) declaredRate).candidates =
        [(Explorer.cold interface.actions config.seed).actionAt last] := by
    have hLead := (aug_leading_candidate primitive perStep declared init coldM extra Quiet.initial
      initCtrlQuiet world start last near (by rw [hClock0]; omega) hSilentRew
      (fun e he => hFitsAug e (by omega)) (by rw [hExp0]; exact distinct)
      (augActiveAt init coldM extra world start (last + 2)) (hFitsAug (last + 2) le_rfl)
      last le_rfl
      (by rw [Nat.sub_self]; exact own_alone 0 _ (by omega) hAugShares)
      (fun other hle hne => by
        rw [Nat.sub_self]
        refine recent_leads _ _ (last - other) (by omega) hAugShares ?_
        have hGe := shared_insertOpt_ge
          (augBaseFrameAt init coldM extra world start (last + 2))
          (augBaseFrameAt init coldM extra world start last)
          (augExtraAt init coldM extra world start (last + 2))
          (augExtraAt init coldM extra world start last)
        have hLe := shared_insertOpt_any_le
          (augBaseFrameAt init coldM extra world start (last + 2))
          (augBaseFrameAt init coldM extra world start other)
          (augExtraAt init coldM extra world start (last + 2))
          (augExtraAt init coldM extra world start other)
        unfold augActiveAt
        rw [hBaseFrames (last + 2) le_rfl, hBaseFrames last (by omega)] at hGe
        rw [hBaseFrames (last + 2) le_rfl, hBaseFrames other (by omega)] at hLe
        rw [hBaseFrames (last + 2) le_rfl, hBaseFrames last (by omega),
          hBaseFrames other (by omega)]
        have hm := most other (by omega)
        omega)
      declaredRate).1
    rw [hExp0] at hLead
    exact hLead
  have hAugSnap : ((controlOf (augAgentAt init coldM extra world start (last + 2))).snapshot
      (augActiveAt init coldM extra world start (last + 2)) declaredRate).candidates =
        [(Explorer.cold interface.actions config.seed).actionAt last] := by
    have hCtrl := aug_loop_quiet primitive perStep declared init coldM extra Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew
      (fun e he => hFitsAug e (by omega))
    have hCand := reward_candidates hCtrl (augActiveAt init coldM extra world start (last + 1))
      (Kernel.actionAt world aug start (last + 1))
      (augActiveAt init coldM extra world start (last + 2)) (hFitsAug (last + 2) le_rfl)
      declaredRate
    rw [← aug_loop_paid primitive perStep declared init coldM extra Quiet.initial world start
      (last + 1) (by rw [hClock0]; omega) hSilentRew pays] at hCand
    exact hCand.trans hAugCand
  refine ⟨fun t ht => ?_, hAugSnap⟩
  rcases Nat.lt_or_eq_of_le ht with hlt | rfl
  · have hAugAct :=
      (aug_quiet_prefix primitive declared init coldM extra Quiet.initial world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)).2.2.2
    have hBaseAct := cold_actions (profile := profile) (config := config) (dimension := dimension)
      primitive declared planning world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)
    exact hAugAct.trans hBaseAct.symm
  · have hAugChoice := aug_first_choice primitive perStep declared init coldM extra Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew pays
      (fun e he => hFitsAug e (by omega)) (hFitsAug (last + 2) le_rfl)
    have hBaseChoice := first_choice primitive perStep declared init [] Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew pays
      (fun e he => hFitsBase1999 e (by omega)) (hFitsBase1999 (last + 2) le_rfl)
    rw [hAugChoice, hBaseChoice]
    exact congrArg Prod.fst (Explorer.stepOver_congr _ _ _ rfl (hAugCand.trans hBaseCand.symm))

private theorem extend_encode_bounds
    (bank : Bank Host.patchShape config) (percept : Percept Grid.interface)
    (extraW : Option SensorWord) (preds : List Binary32) :
    let baseF := encode dimension bank
      (percept.frame.words ++ feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
      percept.frame.symbols
    let extP := AcornVerif.LearnedState.Acorn.extend percept extraW.toList
    let extF := encode dimension bank
      (extP.frame.words ++ feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
      extP.frame.symbols
    (∀ s ∈ baseF.indices, s ∈ extF.indices) ∧
      (∀ s ∈ extF.indices, s ∈ baseF.indices ∨
        s ∈ tiledFeatures dimension config extraW.toList) ∧
      extF.indices.length ≤ baseF.indices.length + config.tilings.toNat * extraW.toList.length := by
  dsimp only
  unfold AcornVerif.LearnedState.Acorn.extend
  split
  · rename_i hFits
    dsimp only
    have hSub : ∀ s ∈ (encode dimension bank
        (percept.frame.words ++ feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
        percept.frame.symbols).indices,
        s ∈ (encode dimension bank
          ((percept.frame.words ++ extraW.toList) ++
            feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
          percept.frame.symbols).indices := by
      intro s hs
      rw [encode_membership] at hs ⊢
      rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hs ⊢
      rcases List.mem_append.mp hs with hT | hI
      · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨w, ?_, rfl⟩⟩)
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact List.mem_append_left _ (List.mem_append_left _ hw1)
        · exact List.mem_append_right _ hw2
      · exact List.mem_append_right _ hI
    have hCov : ∀ s ∈ (encode dimension bank
        ((percept.frame.words ++ extraW.toList) ++
          feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
        percept.frame.symbols).indices,
        s ∈ (encode dimension bank
          (percept.frame.words ++
            feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
          percept.frame.symbols).indices ∨
          s ∈ tiledFeatures dimension config extraW.toList := by
      intro s hs
      rw [encode_membership] at hs
      rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hs
      rcases List.mem_append.mp hs with hT | hI
      · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        rcases List.mem_append.mp hw with hw12 | hw3
        · rcases List.mem_append.mp hw12 with hw1 | hw2
          · left
            rw [encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
            exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht,
              List.mem_map.mpr ⟨w, List.mem_append_left _ hw1, rfl⟩⟩)
          · right
            rw [tiledFeatures_def]
            exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨w, hw2, rfl⟩⟩
        · left
          rw [encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht,
            List.mem_map.mpr ⟨w, List.mem_append_right _ hw3, rfl⟩⟩)
      · left
        rw [encode_membership, rawEncode_def, rawEncodeWith_def]
        exact List.mem_append_right _ hI
    have hLen : (encode dimension bank
        ((percept.frame.words ++ extraW.toList) ++
          feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
        percept.frame.symbols).indices.length ≤
        (encode dimension bank
          (percept.frame.words ++
            feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
          percept.frame.symbols).indices.length + config.tilings.toNat * extraW.toList.length := by
      have hTlen : (tiledFeatures dimension config extraW.toList).length =
          config.tilings.toNat * extraW.toList.length := by
        rw [tiledFeatures_def, tiled_length, List.length_range]
      have hTot := nodup_subset_length
        (encode dimension bank
          ((percept.frame.words ++ extraW.toList) ++
            feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
          percept.frame.symbols).indices
        ((encode dimension bank
          (percept.frame.words ++
            feedbackWords Grid.interface.feedback Grid.interface.layout preds 0)
          percept.frame.symbols).indices ++ tiledFeatures dimension config extraW.toList)
        (encode _ _ _ _).nodup fun s hs => by
          rcases hCov s hs with hB | hE
          · exact List.mem_append_left _ hB
          · exact List.mem_append_right _ hE
      rw [List.length_append, hTlen] at hTot
      exact hTot
    exact ⟨hSub, hCov, hLen⟩
  · exact ⟨fun _ h => h, fun _ h => Or.inl h, Nat.le_add_right _ _⟩

private theorem action_eq_of_tracePolicy {cfg : Acorn.Config} {dim : Dimension}
    {actions : Word.Count} {a1 a2 : Features.Action actions.word.toNat}
    (e : Explorer actions) (c1 c2 : Features.Controller cfg dim actions.word.toNat)
    (f1 f2 : ActiveSet dim) (rate : SwiftTd.ExploreRate)
    (h1 : a1 = (e.stepOver (tracePolicy c1 f1 rate)).1)
    (h2 : a2 = (e.stepOver (tracePolicy c2 f2 rate)).1)
    (hC : (tracePolicy c1 f1 rate).candidates = (tracePolicy c2 f2 rate).candidates) :
    a1 = a2 := by
  rw [h1, h2]
  exact congrArg Prod.fst (Explorer.stepOver_congr e _ _ rfl hC)

theorem single_word_obstruction_nested (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (eightTilings : config.tilings.toNat = 8)
    (coldM : M) (fixedWord : SensorWord)
    (extraWord : Agent Grid.interface profile config .discounted dimension planning → M →
      Percept Grid.interface → Option SensorWord × M)
    (oneWord : ∀ ag mem percept,
      (extraWord ag mem percept).1 = none ∨ (extraWord ag mem percept).1 = some fixedWord)
    (world : Kernel.World Grid.interface) (start : world.State) (last : ℕ) (near : last ≤ 80)
    (young : last + 1 < config.tester.maturity)
    (silent : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world (executedAgent
        (Agent.initial Grid.interface profile config .discounted dimension planning)) start
        earlier).reward = .zero ∧
        ZeroCumulants (Kernel.perceptAt world (executedAgent
          (Agent.initial Grid.interface profile config .discounted dimension planning)) start
          earlier).frame.signals)
    (pays : (Kernel.perceptAt world (executedAgent
      (Agent.initial Grid.interface profile config .discounted dimension planning)) start
      (last + 1)).reward = .one)
    (fitsBase : ∀ earlier, earlier ≤ last + 2 →
      (laidAt (Agent.initial Grid.interface profile config .discounted dimension planning) world
        start
        earlier).features.indices.length ≤ 1991)
    (distinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      (Explorer.cold Grid.interface.actions config.seed).actionAt one ≠
        (Explorer.cold Grid.interface.actions config.seed).actionAt two)
    (atLeast67 : 67 ≤ shared
      (laidAt (Agent.initial Grid.interface profile config .discounted dimension planning) world
        start
        (last + 2)).features
      (laidAt (Agent.initial Grid.interface profile config .discounted dimension planning) world
        start
        last).features)
    (most : ∀ earlier, earlier < last →
      shared
        (laidAt (Agent.initial Grid.interface profile config .discounted dimension planning) world
          start
          (last + 2)).features
        (laidAt (Agent.initial Grid.interface profile config .discounted dimension planning) world
          start
          earlier).features ≤
      shared
        (laidAt (Agent.initial Grid.interface profile config .discounted dimension planning) world
          start
          (last + 2)).features
        (laidAt (Agent.initial Grid.interface profile config .discounted dimension planning) world
          start
          last).features) :
    let init := Agent.initial Grid.interface profile config .discounted dimension planning
    let base := executedAgent init
    let aug := wordAugmentedAgent init coldM extraWord
    (∀ t ≤ last + 2, Kernel.actionAt world aug start t = Kernel.actionAt world base start t) ∧
      ((controlOf (wordAgentAt init coldM extraWord world start (last + 2))).snapshot
        (wordActiveAt init coldM extraWord world start (last + 2)) declaredRate).candidates =
          [(Explorer.cold Grid.interface.actions config.seed).actionAt last] := by
  dsimp only
  set init := Agent.initial Grid.interface profile config .discounted dimension planning
  let base := executedAgent init
  let aug := wordAugmentedAgent init coldM extraWord
  have hClock0 : init.clock.toNat = 0 := rfl
  have hExp0 : explorerOf init.control = Explorer.cold Grid.interface.actions config.seed := rfl
  have hSilentRew : ∀ earlier, earlier < last + 1 →
      (Kernel.perceptAt world base start earlier).reward = .zero :=
    fun e he => (silent e he).1
  have hBaseQuiet := fun t (ht : t < last + 1) =>
    cold_actions (profile := profile) (config := config) (dimension := dimension)
      primitive declared planning world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)
  have hBaseDem : ∀ t ≤ last + 2,
      (Kernel.memoryAt world base start t).control.runtime.references.demonPredictions =
        PredictionCache.initial Grid.interface.layout ∧
      (Kernel.memoryAt world base start t).control.runtime.lifecycle.representation.bank =
        init.control.runtime.lifecycle.representation.bank := by
    have hNone := fun t (ht : t ≤ last + 1) =>
      aug_zero_demons_prefix primitive declared init () (fun _ _ _ => (none, ())) Quiet.initial
        agent_initial_exactZeroDemons rfl world start t
        (by rw [hClock0]; omega) (fun e he => silent e (by omega))
    intro t ht
    rw [← (augmentedAgent_none_loop init world start t).2.1]
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · exact ⟨(hNone t (by omega)).2.1, (hNone t (by omega)).2.2⟩
    · have hPaid := hNone (last + 1) le_rfl
      have hClock := aug_loop_clock primitive init () (fun _ _ _ => (none, ())) world start
        (last + 1)
      have hD := actWithSlot_young_demons
        (augAgentAt init () (fun _ _ _ => (none, ())) world start (last + 1)) primitive
        (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) start (last + 1))
        none (by rw [hClock0] at hClock; omega)
      have hB := actWithSlot_young_bank
        (augAgentAt init () (fun _ _ _ => (none, ())) world start (last + 1)) primitive
        (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) start (last + 1))
        none (by rw [hClock0] at hClock; omega)
      change (augAgentAt init () (fun _ _ _ =>
        (none, ())) world start (last + 2)).control.runtime.references.demonPredictions = _ ∧
        (augAgentAt init () (fun _ _ _ =>
          (none, ())) world start (last + 2)).control.runtime.lifecycle.representation.bank = _
      rw [(aug_step_eq init () (fun _ _ _ => (none, ())) world start (last + 1)).1]
      exact ⟨hD.1.trans (exactZeroDemons_step_predictions _ _ _ hPaid.1), hB.trans hPaid.2.2⟩
  have hWordRel : ∀ t ≤ last + 2,
      (∀ s ∈ (laidAt init world start t).features.indices,
        s ∈ (wordActiveAt init coldM extraWord world start t).indices) ∧
      (∀ s ∈ (wordActiveAt init coldM extraWord world start t).indices,
        s ∈ (laidAt init world start t).features.indices ∨
          s ∈ tiledFeatures dimension config [fixedWord]) ∧
      (wordActiveAt init coldM extraWord world start t).indices.length ≤ 1999 := by
    have hAugDem : ∀ t ≤ last + 2,
        Kernel.stateAt world aug start t = Kernel.stateAt world base start t ∧
        (wordAgentAt init coldM extraWord world start
          t).control.runtime.references.demonPredictions =
          PredictionCache.initial Grid.interface.layout ∧
        (wordAgentAt init coldM extraWord world start
          t).control.runtime.lifecycle.representation.bank =
          init.control.runtime.lifecycle.representation.bank := by
      intro t ht
      rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · have hP := word_quiet_prefix primitive declared init coldM extraWord Quiet.initial world
          start t (fun e he => by rw [hSilentRew e (by omega)]; decide)
        have hD := word_zero_demons_prefix primitive declared init coldM extraWord Quiet.initial
          agent_initial_exactZeroDemons rfl world start t
          (by rw [hClock0]; omega) (fun e he => silent e (by omega))
        exact ⟨hP.1, hD.2.1, hD.2.2⟩
      · have hP := word_quiet_prefix primitive declared init coldM extraWord Quiet.initial world
          start (last + 1) (fun e he => by rw [hSilentRew e (by omega)]; decide)
        have hD := word_zero_demons_prefix primitive declared init coldM extraWord Quiet.initial
          agent_initial_exactZeroDemons rfl world start (last + 1)
          (by rw [hClock0]; omega) (fun e he => silent e (by omega))
        have hBaseAct := (quiet_actions primitive declared init Quiet.initial world start (last + 1)
          (fun e he => by rw [hSilentRew e (by omega)]; decide)).2.2
        have hStNext : Kernel.stateAt world aug start (last + 2) =
            Kernel.stateAt world base start (last + 2) := by
          change world.step (Kernel.stateAt world aug start (last + 1))
              (Kernel.actionAt world aug start (last + 1)) =
            world.step (Kernel.stateAt world base start (last + 1))
              (Kernel.actionAt world base start (last + 1))
          rw [hP.1, hP.2.2.2, hBaseAct]
        have hClock := word_loop_clock primitive init coldM extraWord world start (last + 1)
        have hD' := actWithSlot_young_demons
          (wordAgentAt init coldM extraWord world start (last + 1)) primitive
          (wordPerceptAt init coldM extraWord world start (last + 1)) none
          (by rw [hClock0] at hClock; omega)
        have hB' := actWithSlot_young_bank
          (wordAgentAt init coldM extraWord world start (last + 1)) primitive
          (wordPerceptAt init coldM extraWord world start (last + 1)) none
          (by rw [hClock0] at hClock; omega)
        rw [(word_step_eq init coldM extraWord world start (last + 1)).1, ← actWithSlot_none]
        exact ⟨hStNext, hD'.1.trans (exactZeroDemons_step_predictions _ _ _ hD.1),
          hB'.trans hD.2.2⟩
    intro t ht
    obtain ⟨hSt, hAPred, hABank⟩ := hAugDem t ht
    obtain ⟨hBPred, hBBank⟩ := hBaseDem t ht
    have hPercept : Kernel.perceptAt world aug start t = Kernel.perceptAt world base start t :=
      congrArg world.percept hSt
    have hBaseEq : (laidAt init world start t).features =
        encode dimension init.control.runtime.lifecycle.representation.bank
          ((Kernel.perceptAt world base start t).frame.words ++
            feedbackWords Grid.interface.feedback Grid.interface.layout
              (PredictionCache.initial Grid.interface.layout).words 0)
          (Kernel.perceptAt world base start t).frame.symbols := by
      rw [laidAt_features_eq, ((Kernel.memoryAt world base start t).advanceClock.frame _).fresh,
        Agent.words_def]
      simp only [Agent.advanceClock, Lifecycle.advance_bank]
      change encode dimension
        (Kernel.memoryAt world base start t).control.runtime.lifecycle.representation.bank
        ((Kernel.perceptAt world base start t).frame.words ++
          feedbackWords Grid.interface.feedback Grid.interface.layout
            (Kernel.memoryAt world base start t).control.runtime.references.demonPredictions.words
              0)
        (Kernel.perceptAt world base start t).frame.symbols = _
      rw [hBBank, hBPred]
    have hExtEq : wordActiveAt init coldM extraWord world start t =
        encode dimension init.control.runtime.lifecycle.representation.bank
          ((AcornVerif.LearnedState.Acorn.extend (Kernel.perceptAt world base start t)
              (wordExtraAt init coldM extraWord world start t).toList).frame.words ++
            feedbackWords Grid.interface.feedback Grid.interface.layout
              (PredictionCache.initial Grid.interface.layout).words 0)
          (AcornVerif.LearnedState.Acorn.extend (Kernel.perceptAt world base start t)
            (wordExtraAt init coldM extraWord world start t).toList).frame.symbols := by
      unfold wordActiveAt wordPerceptAt
      rw [((wordAgentAt init coldM extraWord world start t).advanceClock.frame _).fresh,
        Agent.words_def]
      simp only [Agent.advanceClock, Lifecycle.advance_bank]
      change encode dimension
        (wordAgentAt init coldM extraWord world start
          t).control.runtime.lifecycle.representation.bank
        ((AcornVerif.LearnedState.Acorn.extend (Kernel.perceptAt world aug start t)
            (wordExtraAt init coldM extraWord world start t).toList).frame.words ++
          feedbackWords Grid.interface.feedback Grid.interface.layout
            (wordAgentAt init coldM extraWord world start
              t).control.runtime.references.demonPredictions.words 0)
        (AcornVerif.LearnedState.Acorn.extend (Kernel.perceptAt world aug start t)
          (wordExtraAt init coldM extraWord world start t).toList).frame.symbols = _
      rw [hABank, hAPred, hPercept]
    have hBds := extend_encode_bounds (dimension := dimension)
      init.control.runtime.lifecycle.representation.bank
      (Kernel.perceptAt world base start t)
      (wordExtraAt init coldM extraWord world start t)
      (PredictionCache.initial Grid.interface.layout).words
    rw [hBaseEq, hExtEq]
    refine ⟨hBds.1, fun s hs => ?_, ?_⟩
    · rcases hBds.2.1 s hs with hIn | hEx
      · exact Or.inl hIn
      · right
        rcases oneWord _ _ _ with hNone | hSome
        · rw [show wordExtraAt init coldM extraWord world start t = none from hNone] at hEx
          simp [tiledFeatures_def] at hEx
        · rw [show wordExtraAt init coldM extraWord world start t =
            some fixedWord from hSome] at hEx
          exact hEx
    · have hLen1 : (wordExtraAt init coldM extraWord world start t).toList.length ≤ 1 := by
        cases wordExtraAt init coldM extraWord world start t <;> simp
      have hFitT := fitsBase t ht
      rw [hBaseEq] at hFitT
      have hLen := hBds.2.2
      rw [eightTilings] at hLen
      omega
  have hBaseDistinct : ∀ one two, one < last + 1 → two < last + 1 → one ≠ two →
      Kernel.actionAt world base start one ≠ Kernel.actionAt world base start two :=
    fun one two h1 h2 hne => by
      rw [hBaseQuiet one h1, hBaseQuiet two h2]
      exact distinct one two h1 h2 hne
  have hFitsBase1999 : ∀ t ≤ last + 2, (laidAt init world start t).features.indices.length ≤ 1999 :=
    fun t ht => Nat.le_trans (fitsBase t ht) (by omega)
  have hBaseCand : (tracePolicy (controlOf (Kernel.memoryAt world base start (last + 1)))
      (laidAt init world start (last + 2)).features declaredRate).candidates =
        [(Explorer.cold Grid.interface.actions config.seed).actionAt last] := by
    have hRec := (recent_candidate primitive perStep init Quiet.initial initCtrlQuiet world
      start last near (by rw [hClock0]; omega) hSilentRew
      (fun e he => hFitsBase1999 e (by omega)) hBaseDistinct
      (laidAt init world start (last + 2)).features (hFitsBase1999 (last + 2) le_rfl)
      (by omega) (fun e he => by have hm := most e he; omega) declaredRate).1
    rw [hBaseQuiet last (by omega)] at hRec
    exact hRec
  have hTlen : (tiledFeatures dimension config [fixedWord]).length = 8 := by
    rw [tiledFeatures_def, tiled_length, List.length_range, eightTilings]
    simp
  have hWordShares : 1 ≤ shared (wordActiveAt init coldM extraWord world start (last + 2))
      (wordActiveAt init coldM extraWord world start last) := by
    have hGe := shared_ge_of_subset _ _ _ _ (hWordRel (last + 2) le_rfl).1
      (hWordRel last (by omega)).1
    omega
  have hWordCand : (tracePolicy (controlOf (wordAgentAt init coldM extraWord world start (last +
    1)))
      (wordActiveAt init coldM extraWord world start (last + 2)) declaredRate).candidates =
        [(Explorer.cold Grid.interface.actions config.seed).actionAt last] := by
    have hLead := (word_leading_candidate primitive perStep declared init coldM extraWord
      Quiet.initial initCtrlQuiet world start last near (by rw [hClock0]; omega) hSilentRew
      (fun e he => (hWordRel e (by omega)).2.2) (by rw [hExp0]; exact distinct)
      (wordActiveAt init coldM extraWord world start (last + 2)) (hWordRel (last + 2) le_rfl).2.2
      last le_rfl
      (by rw [Nat.sub_self]; exact own_alone 0 _ (by omega) hWordShares)
      (fun other hle hne => by
        rw [Nat.sub_self]
        refine recent_leads _ _ (last - other) (by omega) hWordShares ?_
        have hGe := shared_ge_of_subset _ _ _ _ (hWordRel (last + 2) le_rfl).1
          (hWordRel last (by omega)).1
        have hLe := shared_le_of_cover _ _ _ _ (tiledFeatures dimension config [fixedWord])
          (hWordRel (last + 2) le_rfl).2.1 (hWordRel other (by omega)).2.1
        rw [hTlen] at hLe
        have hm := most other (by omega)
        omega)
      declaredRate).1
    rw [hExp0] at hLead
    exact hLead
  have hWordSnap : ((controlOf (wordAgentAt init coldM extraWord world start (last + 2))).snapshot
      (wordActiveAt init coldM extraWord world start (last + 2)) declaredRate).candidates =
        [(Explorer.cold Grid.interface.actions config.seed).actionAt last] := by
    have hCtrl := word_loop_quiet primitive perStep declared init coldM extraWord Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew
      (fun e he => (hWordRel e (by omega)).2.2)
    have hCand := reward_candidates hCtrl (wordActiveAt init coldM extraWord world start (last + 1))
      (Kernel.actionAt world aug start (last + 1))
      (wordActiveAt init coldM extraWord world start (last + 2)) (hWordRel (last + 2) le_rfl).2.2
      declaredRate
    rw [← word_loop_paid primitive perStep declared init coldM extraWord Quiet.initial world start
      (last + 1) (by rw [hClock0]; omega) hSilentRew pays] at hCand
    exact hCand.trans hWordCand
  refine ⟨fun t ht => ?_, hWordSnap⟩
  rcases Nat.lt_or_eq_of_le ht with hlt | rfl
  · have hWAct := (word_quiet_prefix primitive declared init coldM extraWord Quiet.initial world
      start t (fun e he => by rw [hSilentRew e (by omega)]; decide)).2.2.2
    rw [hExp0] at hWAct
    have hBaseAct := cold_actions (profile := profile) (config := config) (dimension := dimension)
      primitive declared planning world start t
      (fun e he => by rw [hSilentRew e (by omega)]; decide)
    exact hWAct.trans hBaseAct.symm
  · have hWChoice := word_first_choice primitive perStep declared init coldM extraWord Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew pays
      (fun e he => (hWordRel e (by omega)).2.2) (hWordRel (last + 2) le_rfl).2.2
    have hBaseChoice := first_choice primitive perStep declared init [] Quiet.initial
      initCtrlQuiet world start (last + 1) (by rw [hClock0]; omega) hSilentRew pays
      (fun e he => hFitsBase1999 e (by omega)) (hFitsBase1999 (last + 2) le_rfl)
    exact action_eq_of_tracePolicy _ _ _ _ _ _ hWChoice hBaseChoice
      (hWordCand.trans hBaseCand.symm)

end Obstruction

section RungPool

def rungSlotNat (tiling : ℕ) (word : SensorWord) : ℕ :=
  ((Rng.hash3 ((1 : UInt64) ^^^ tiling.toUInt64) word.channel word.value).toUInt32 &&&
    (16383 : ℕ).toUInt32).toNat

def rungUnitNat (unit : ℕ) : ℕ :=
  ((Rng.hash3 ((1 : UInt64) ^^^ 0x1D) 0x1D unit.toUInt64).toUInt32 &&&
    (16383 : ℕ).toUInt32).toNat

def fbWord (pos bucket : ℕ) : SensorWord :=
  ⟨0x50 + pos.toUInt64, bucket.toUInt64⟩

def initialFeedbackWords : List SensorWord :=
  feedbackWords Grid.interface.feedback Grid.interface.layout
    (PredictionCache.initial Grid.interface.layout).words 0

def allFeedbackWords : List SensorWord :=
  (List.range 11).flatMap fun i => (List.range 9).map fun b => fbWord i b

def allFeedbackSlotNats : List ℕ :=
  (List.range 8).flatMap fun t => allFeedbackWords.map (rungSlotNat t)

def allUnitSlotNats : List ℕ :=
  (List.range 512).map rungUnitNat

def mergeNatsAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeNatsAux fuel xs (y :: ys)
    else y :: mergeNatsAux fuel (x :: xs) ys

def mergeNats (xs ys : List ℕ) : List ℕ :=
  mergeNatsAux (xs.length + ys.length) xs ys

def mergeSortNatsAux : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let half := xs.length / 2
    mergeNats (mergeSortNatsAux fuel (xs.take half)) (mergeSortNatsAux fuel (xs.drop half))

def mergeSortNats (xs : List ℕ) : List ℕ :=
  mergeSortNatsAux xs.length xs

def dedupSorted : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

def strictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && strictlySorted (y :: rest)

def sortedMem (target : ℕ) : List ℕ → Bool
  | [] => false
  | x :: rest =>
    if target < x then false else if target == x then true else sortedMem target rest

def sortedDisjointAux : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | _ + 1, _, [] => true
  | fuel + 1, x :: xs, y :: ys =>
    if x < y then sortedDisjointAux fuel xs (y :: ys)
    else if y < x then sortedDisjointAux fuel (x :: xs) ys
    else false

def sortedDisjoint (xs ys : List ℕ) : Bool :=
  sortedDisjointAux (xs.length + ys.length + 1) xs ys

def forbiddenSorted : List ℕ :=
  dedupSorted (mergeSortNats (allFeedbackSlotNats ++ allUnitSlotNats))

def wordSlotNats (word : SensorWord) : List ℕ :=
  (List.range 8).map fun t => rungSlotNat t word

def posAllSlots (pos : ℕ) : List ℕ :=
  dedupSorted (mergeSortNats ((List.range 9).flatMap fun b => wordSlotNats (fbWord pos b)))

def freshIn (used : List ℕ) (w : SensorWord) : List ℕ :=
  (dedupSorted (mergeSortNats (wordSlotNats w))).filter fun s => !sortedMem s used

def posMinFresh (used : List ℕ) (pos : ℕ) : ℕ :=
  ((List.range 9).map fun b => (freshIn used (fbWord pos b)).length).foldl min 8

def feedbackBoundStep : ℕ → List ℕ × ℕ × Bool
  | 0 => ([], 0, true)
  | n + 1 =>
    let prev := feedbackBoundStep n
    let nextUsed := dedupSorted (mergeNats prev.1 (posAllSlots n))
    (nextUsed, prev.2.1 + posMinFresh prev.1 n, prev.2.2 && strictlySorted nextUsed)

def selectedPoolIndices : List ℕ :=
  [0, 2, 10, 13, 14, 17, 19, 20, 21, 22, 28, 29, 30, 31, 32, 34, 35, 37, 40, 43, 44, 45, 50, 52,
   55, 56, 60, 61, 62, 65, 68, 71, 74, 75, 77, 79, 80, 81, 82, 84, 89, 90, 100, 103, 104, 108, 111,
   115, 121, 122, 123, 124, 126, 127, 131, 138, 142, 143, 144, 145, 149, 152, 154, 157, 159, 165]

def selectedPool : List SensorWord :=
  selectedPoolIndices.map fun i => ⟨0x60, i.toUInt64⟩

def extraSlotNat : ℕ := 0

private def mask64 : ℕ := 18446744073709551616

private def mix64Nat (w : ℕ) : ℕ :=
  let w0 := (w + 0x9e3779b97f4a7c15) % mask64
  let f := ((w0 ^^^ (w0 >>> 30)) * 0xbf58476d1ce4e5b9) % mask64
  let s := ((f ^^^ (f >>> 27)) * 0x94d049bb133111eb) % mask64
  s ^^^ (s >>> 31)

private theorem mix64_toNat (w : UInt64) : (Rng.mix64 w).toNat = mix64Nat w.toNat := by
  unfold Rng.mix64 Rng.mixFinal Rng.increment mix64Nat mask64
  simp only [UInt64.toNat_add, UInt64.toNat_xor, UInt64.toNat_shiftRight, UInt64.toNat_mul,
    UInt64.toNat_ofNat]

private theorem rotateLeft_17_toNat (c : ℕ) (hc : c < 2 ^ 47) :
    (Rng.rotateLeft c.toUInt64 17).toNat = c <<< 17 := by
  unfold Rng.rotateLeft
  have h1 : c.toUInt64.toNat = c := by
    change c % 2 ^ 64 = c
    exact Nat.mod_eq_of_lt (by omega)
  have hL : ((17 : UInt64) &&& 63).toNat = 17 := by decide
  have hR : (((64 : UInt64) - 17) &&& 63).toNat = 47 := by decide
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, h1, hL, hR]
  have hShiftR : c >>> 47 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hc
  have hShiftL : (c <<< 17) % 2 ^ 64 = c <<< 17 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  change ((c <<< 17) % 2 ^ 64) ||| (c >>> 47) = c <<< 17
  rw [hShiftL, hShiftR, Nat.or_zero]

private theorem hash_mask_16383 (x : UInt64) :
    (x.toUInt32 &&& (16383 : ℕ).toUInt32).toNat = x.toNat &&& 16383 := by
  simp only [UInt32.toNat_and, UInt64.toNat_toUInt32]
  change (x.toNat % 2 ^ 32) &&& (2 ^ 14 - 1) = x.toNat &&& (2 ^ 14 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem rungSlotNat_eq_nat (tiling : ℕ) (channel : UInt64) (val : ℕ)
    (ht : tiling < 2 ^ 64) (hv : val < 2 ^ 47) :
    rungSlotNat tiling ⟨channel, val.toUInt64⟩ =
      mix64Nat (mix64Nat (mix64Nat ((1 ^^^ tiling) ^^^ 0x9e3779b97f4a7c15) ^^^
        channel.toNat) ^^^ (val <<< 17)) &&& 16383 := by
  unfold rungSlotNat Rng.hash3
  rw [hash_mask_16383, mix64_toNat, UInt64.toNat_xor, mix64_toNat, UInt64.toNat_xor,
    mix64_toNat, UInt64.toNat_xor, UInt64.toNat_xor, rotateLeft_17_toNat val hv]
  have htEq : tiling.toUInt64.toNat = tiling := by
    change tiling % 2 ^ 64 = tiling
    exact Nat.mod_eq_of_lt ht
  rw [htEq]
  rfl

private def rungSlotFast (tiling ch val : ℕ) : ℕ :=
  mix64Nat (mix64Nat (mix64Nat ((1 ^^^ tiling) ^^^ 0x9e3779b97f4a7c15) ^^^ ch) ^^^
    (val <<< 17)) &&& 16383

private def rungUnitFast (unit : ℕ) : ℕ :=
  mix64Nat (mix64Nat (mix64Nat ((1 ^^^ 0x1D) ^^^ 0x9e3779b97f4a7c15) ^^^ 0x1D) ^^^
    (unit <<< 17)) &&& 16383

private theorem rungUnitNat_eq_fast (unit : ℕ) (hu : unit < 2 ^ 47) :
    rungUnitNat unit = rungUnitFast unit := by
  unfold rungUnitNat Rng.hash3 rungUnitFast
  rw [hash_mask_16383, mix64_toNat, UInt64.toNat_xor, mix64_toNat, UInt64.toNat_xor,
    mix64_toNat, UInt64.toNat_xor, rotateLeft_17_toNat unit hu]
  rfl

private theorem testBit_one_shiftLeft (s i : ℕ) : (1 <<< s).testBit i = decide (s = i) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private def buildMask : ℕ → List ℕ → Option ℕ
  | acc, [] => some acc
  | acc, s :: rest =>
    if acc.testBit s then none
    else buildMask (acc ||| (1 <<< s)) rest

private theorem buildMask_spec :
    ∀ (acc : ℕ) (xs : List ℕ) (final : ℕ), buildMask acc xs = some final →
      xs.Nodup ∧ (∀ a ∈ xs, acc.testBit a = false) ∧
        (∀ a, final.testBit a = (acc.testBit a || decide (a ∈ xs)))
  | acc, [], final, h => by
    simp only [buildMask, Option.some.injEq] at h
    subst h
    exact ⟨List.nodup_nil, fun _ ha => (by cases ha), fun a => by simp⟩
  | acc, s :: rest, final, h => by
    simp only [buildMask] at h
    cases hBit : acc.testBit s
    · rw [hBit] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hNd, hFresh, hBits⟩ := buildMask_spec (acc ||| (1 <<< s)) rest final h
      refine ⟨List.nodup_cons.mpr ⟨fun hs => ?_, hNd⟩, fun a ha => ?_, fun a => ?_⟩
      · have hFalse := hFresh s hs
        rw [Nat.testBit_or, testBit_one_shiftLeft] at hFalse
        simp at hFalse
      · rcases List.mem_cons.mp ha with rfl | hTail
        · exact hBit
        · have hFalse := hFresh a hTail
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at hFalse
          exact hFalse.1
      · rw [hBits a, Nat.testBit_or, testBit_one_shiftLeft]
        by_cases ha : a = s
        · subst ha
          simp
        · have hne : (s = a) = False := propext ⟨fun heq => ha heq.symm, False.elim⟩
          simp [ha, hne]
    · rw [hBit] at h
      simp at h

private def addMask : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, s :: rest => addMask (acc ||| (1 <<< s)) rest

private theorem addMask_testBit :
    ∀ (acc : ℕ) (xs : List ℕ) (a : ℕ),
      (addMask acc xs).testBit a = (acc.testBit a || decide (a ∈ xs))
  | acc, [], a => by simp [addMask]
  | acc, s :: rest, a => by
    simp only [addMask, addMask_testBit, Nat.testBit_or, testBit_one_shiftLeft]
    by_cases ha : a = s
    · subst ha
      simp
    · have hne : (s = a) = False := propext ⟨fun heq => ha heq.symm, False.elim⟩
      simp [ha, hne]

private def countFreshMask : ℕ → List ℕ → ℕ
  | _, [] => 0
  | seen, s :: rest =>
    if seen.testBit s then countFreshMask seen rest
    else 1 + countFreshMask (seen ||| (1 <<< s)) rest

private theorem countFreshMask_spec :
    ∀ (seen : ℕ) (xs : List ℕ),
      ∃ fresh : List ℕ, fresh.Nodup ∧ (∀ a ∈ fresh, a ∈ xs ∧ seen.testBit a = false) ∧
        fresh.length = countFreshMask seen xs
  | _, [] => ⟨[], List.nodup_nil, fun _ ha => (by cases ha), rfl⟩
  | seen, s :: rest => by
    simp only [countFreshMask]
    cases hBit : seen.testBit s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨fresh, hNd, hMem, hLen⟩ := countFreshMask_spec (seen ||| (1 <<< s)) rest
      refine ⟨s :: fresh, List.nodup_cons.mpr ⟨fun hs => ?_, hNd⟩, fun a ha => ?_, ?_⟩
      · have hF := (hMem s hs).2
        rw [Nat.testBit_or, testBit_one_shiftLeft] at hF
        simp at hF
      · rcases List.mem_cons.mp ha with rfl | hTail
        · exact ⟨List.mem_cons_self, hBit⟩
        · have hF := (hMem a hTail).2
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at hF
          exact ⟨List.mem_cons_of_mem _ (hMem a hTail).1, hF.1⟩
      · simp [hLen]; omega
    · simp only [↓reduceIte]
      obtain ⟨fresh, hNd, hMem, hLen⟩ := countFreshMask_spec seen rest
      exact ⟨fresh, hNd, fun a ha => ⟨List.mem_cons_of_mem _ (hMem a ha).1, (hMem a ha).2⟩, hLen⟩

private theorem foldl_min_le_init (xs : List ℕ) : ∀ init : ℕ, xs.foldl min init ≤ init := by
  induction xs with
  | nil => intro init; exact le_rfl
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (min init a)) (Nat.min_le_left init a)

private theorem foldl_min_le (xs : List ℕ) : ∀ (init : ℕ) (a : ℕ), a ∈ xs → xs.foldl min init ≤ a :=
  by
  induction xs with
  | nil => intro _ _ ha; cases ha
  | cons x rest ih =>
    intro init a ha
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init rest (min init a)) (Nat.min_le_right init a)
    · exact ih (min init x) a hmem

private def poolSlotsFast : List ℕ :=
  extraSlotNat :: selectedPoolIndices.flatMap fun i =>
    (List.range 8).map fun t => rungSlotFast t 0x60 i

private theorem poolSlotsFast_eq :
    poolSlotsFast = extraSlotNat :: selectedPool.flatMap wordSlotNats := by
  unfold poolSlotsFast selectedPool wordSlotNats
  apply congrArg (extraSlotNat :: ·)
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  have hiLt : i < 2 ^ 47 := by
    have hAll : selectedPoolIndices.all (fun x => decide (x < 2 ^ 47)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hAll i hi)
  refine List.map_congr_left fun t ht => ?_
  have htLt : t < 2 ^ 64 := by
    have := List.mem_range.mp ht
    omega
  exact (rungSlotNat_eq_nat t 0x60 i htLt hiLt).symm

private def fbWordSlotsFast (pos b : ℕ) : List ℕ :=
  (List.range 8).map fun t => rungSlotFast t (0x50 + pos) b

private theorem fbWordSlotsFast_eq (pos b : ℕ) (hpos : pos < 11) (hb : b < 9) :
    fbWordSlotsFast pos b = wordSlotNats (fbWord pos b) := by
  unfold fbWordSlotsFast wordSlotNats fbWord
  refine List.map_congr_left fun t ht => ?_
  have htLt : t < 2 ^ 64 := by
    have := List.mem_range.mp ht
    omega
  have hCh : (0x50 + pos.toUInt64).toNat = 0x50 + pos := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    change (80 + pos % 2 ^ 64) % 2 ^ 64 = 80 + pos
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hEq := rungSlotNat_eq_nat t (0x50 + pos.toUInt64) b htLt (by omega)
  rw [hCh] at hEq
  exact hEq.symm

private def poolDisjointFastCheck : Bool :=
  match buildMask 0 poolSlotsFast with
  | none => false
  | some mask =>
    (List.range 8).all (fun t =>
      (List.range 11).all fun pos =>
        (List.range 9).all fun b => !mask.testBit (rungSlotFast t (0x50 + pos) b)) &&
    (List.range 512).all fun u => !mask.testBit (rungUnitFast u)

private def fbBoundMaskStep : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let prev := fbBoundMaskStep n
    let buckets := (List.range 9).map fun b => fbWordSlotsFast n b
    let minFresh := (buckets.map (countFreshMask prev.1)).foldl min 8
    let nextMask := buckets.foldl addMask prev.1
    (nextMask, prev.2 + minFresh)

private theorem pool_basic_facts :
    selectedPool.length = 66 ∧
      selectedPool.all (fun w => !Grid.interface.reserved w.channel) = true ∧
      extraSlotNat < 16384 := by
  decide

private theorem pool_disjoint_fast_ok : poolDisjointFastCheck = true := by
  decide +kernel

private theorem fbBoundMask_ge_67 : 67 ≤ (fbBoundMaskStep 11).2 := by
  decide +kernel

private theorem feedbackWords_spec (base : UInt64) :
    ∀ (discounts : List Discount) (values : List Binary32) (idx : ℕ),
      values.length = discounts.length →
      (feedbackWords base discounts values idx).length = discounts.length ∧
      (∀ w ∈ feedbackWords base discounts values idx,
        ∃ j < discounts.length, ∃ b < 9, w = ⟨base + (idx + j).toUInt64, b.toUInt64⟩) ∧
      (∀ j < discounts.length,
        ∃ b < 9, ⟨base + (idx + j).toUInt64, b.toUInt64⟩ ∈
          feedbackWords base discounts values idx)
  | [], [], _, _ => by
    rw [feedbackWords_nil]
    exact ⟨rfl, fun _ h => (by cases h), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | d :: ds, v :: vs, idx, h => by
    have hLen : vs.length = ds.length := by simpa using h
    obtain ⟨ihLen, ihMem, ihHas⟩ := feedbackWords_spec base ds vs (idx + 1) hLen
    rw [feedbackWords_cons_cons]
    have hbLt : (predictionBucket v d.horizon).val < 9 := (predictionBucket v d.horizon).isLt
    refine ⟨by simp [ihLen], fun w hw => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hTail
      · exact ⟨0, Nat.zero_lt_succ _, (predictionBucket v d.horizon).val, hbLt, by simp⟩
      · obtain ⟨j, hj, b, hb, rfl⟩ := ihMem w hTail
        exact ⟨j + 1, Nat.succ_lt_succ hj, b, hb, by
          have hAdd : idx + 1 + j = idx + (j + 1) := by omega
          rw [hAdd]⟩
    · cases j with
      | zero =>
        exact ⟨(predictionBucket v d.horizon).val, hbLt, by simp⟩
      | succ j =>
        obtain ⟨b, hb, hIn⟩ := ihHas j (Nat.lt_of_succ_lt_succ hj)
        refine ⟨b, hb, List.mem_cons_of_mem _ ?_⟩
        have hAdd : idx + (j + 1) = idx + 1 + j := by omega
        rw [hAdd]
        exact hIn

theorem initialFeedbackWords_length : initialFeedbackWords.length = 11 := by
  unfold initialFeedbackWords
  have hL : (PredictionCache.initial Grid.interface.layout).words.length =
      Grid.interface.layout.length :=
    PredictionCache.length (PredictionCache.initial Grid.interface.layout)
  have h11 : Grid.interface.layout.length = 11 := by decide
  rw [(feedbackWords_spec Grid.interface.feedback Grid.interface.layout _ 0 hL).1, h11]

theorem initialFeedbackWords_mem (w : SensorWord) (hw : w ∈ initialFeedbackWords) :
    w ∈ allFeedbackWords := by
  have hL : (PredictionCache.initial Grid.interface.layout).words.length =
      Grid.interface.layout.length :=
    PredictionCache.length (PredictionCache.initial Grid.interface.layout)
  obtain ⟨j, hj, b, hb, rfl⟩ :=
    (feedbackWords_spec Grid.interface.feedback Grid.interface.layout _ 0 hL).2.1 w hw
  have h11 : Grid.interface.layout.length = 11 := by decide
  rw [h11] at hj
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨b, List.mem_range.mpr hb,
    ?_⟩⟩
  simp [fbWord]

theorem initialFeedbackWords_has_pos (pos : ℕ) (hpos : pos < 11) :
    ∃ b < 9, fbWord pos b ∈ initialFeedbackWords := by
  have hL : (PredictionCache.initial Grid.interface.layout).words.length =
      Grid.interface.layout.length :=
    PredictionCache.length (PredictionCache.initial Grid.interface.layout)
  have h11 : Grid.interface.layout.length = 11 := by decide
  obtain ⟨b, hb, hIn⟩ :=
    (feedbackWords_spec Grid.interface.feedback Grid.interface.layout _ 0 hL).2.2 pos
      (by rw [h11]; exact hpos)
  refine ⟨b, hb, ?_⟩
  have hEq : fbWord pos b = ⟨Grid.interface.feedback + (0 + pos).toUInt64, b.toUInt64⟩ := by
    simp [fbWord]
  rw [hEq]
  exact hIn

theorem initial_feedback_words_eq :
    feedbackWords Grid.interface.feedback Grid.interface.layout
      (PredictionCache.initial Grid.interface.layout).words 0 = initialFeedbackWords := rfl

theorem rung_slot_val (planning : PlanningSelection) (tiling : ℕ) (word : SensorWord) :
    (FeatIdx.fromHash (rungConstruction planning).dimension
      (Rng.hash3 ((rungConstruction planning).config.seed ^^^ tiling.toUInt64)
        word.channel word.value)).val = rungSlotNat tiling word := by
  cases planning <;> rfl

theorem rung_unit_val (planning : PlanningSelection)
    (unit : Fin (rungConstruction planning).config.units.count) :
    (unitFeature (rungConstruction planning).dimension (rungConstruction planning).config
      unit).val =
      rungUnitNat unit.val := by
  cases planning <;> rfl

private theorem foldl_addMask_testBit :
    ∀ (xss : List (List ℕ)) (acc a : ℕ),
      (xss.foldl addMask acc).testBit a =
        (acc.testBit a || decide (∃ xs ∈ xss, a ∈ xs))
  | [], acc, a => by simp
  | xs :: rest, acc, a => by
    simp only [List.foldl_cons, foldl_addMask_testBit, addMask_testBit]
    by_cases h1 : acc.testBit a = true
    · simp [h1]
    · have h1f : acc.testBit a = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_or]
      by_cases h2 : a ∈ xs
      · simp [h2]
      · simp [h2]

private theorem feedbackBound_covers (buckets : ℕ → ℕ) (hb : ∀ i < 11, buckets i < 9) :
    ∀ n ≤ 11,
      let chosen := (List.range n).flatMap fun i => wordSlotNats (fbWord i (buckets i))
      (∀ s ∈ chosen, (fbBoundMaskStep n).1.testBit s = true) ∧
      ∃ sub : List ℕ, sub.Nodup ∧ (∀ s ∈ sub, s ∈ chosen) ∧
        (fbBoundMaskStep n).2 ≤ sub.length := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ hs => (by cases hs), ⟨[], List.nodup_nil, fun _ h => (by cases h), le_rfl⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨hCovPrev, subPrev, hNdPrev, hSubPrev, hLenPrev⟩ := ih (by omega)
    dsimp only at hCovPrev hSubPrev ⊢
    have hRange : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    have hChosenSplit :
        (List.range (n + 1)).flatMap (fun i => wordSlotNats (fbWord i (buckets i))) =
        (List.range n).flatMap (fun i => wordSlotNats (fbWord i (buckets i))) ++
          wordSlotNats (fbWord n (buckets n)) := by
      rw [hRange, List.flatMap_append, List.flatMap_singleton]
    have hBn : buckets n < 9 := hb n (by omega)
    have hFastEq : fbWordSlotsFast n (buckets n) = wordSlotNats (fbWord n (buckets n)) :=
      fbWordSlotsFast_eq n (buckets n) (by omega) hBn
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hChosenSplit] at hs
      change (((List.range 9).map fun b => fbWordSlotsFast n b).foldl addMask
        (fbBoundMaskStep n).1).testBit s = true
      rw [foldl_addMask_testBit]
      rcases List.mem_append.mp hs with hOld | hNew
      · rw [hCovPrev s hOld]
        rfl
      · rw [Bool.or_eq_true, decide_eq_true_eq]
        right
        exact ⟨fbWordSlotsFast n (buckets n),
          List.mem_map.mpr ⟨buckets n, List.mem_range.mpr hBn, rfl⟩,
          hFastEq ▸ hNew⟩
    · obtain ⟨newSlots, hNewNd, hNewMem, hNewLen⟩ :=
        countFreshMask_spec (fbBoundMaskStep n).1 (fbWordSlotsFast n (buckets n))
      have hNewDisj : ∀ s ∈ newSlots, s ∉ subPrev := fun s hs hIn => by
        have hFalse : (fbBoundMaskStep n).1.testBit s = false := (hNewMem s hs).2
        have hTrue : (fbBoundMaskStep n).1.testBit s = true := hCovPrev s (hSubPrev s hIn)
        rw [hTrue] at hFalse
        cases hFalse
      have hAppNd : (subPrev ++ newSlots).Nodup :=
        List.nodup_append.mpr ⟨hNdPrev, hNewNd, fun a ha b hb heq => hNewDisj b hb (heq ▸ ha)⟩
      have hMinLe :
          (((List.range 9).map fun b => fbWordSlotsFast n b).map
            (countFreshMask (fbBoundMaskStep n).1)).foldl min 8 ≤ newSlots.length := by
        rw [hNewLen]
        exact foldl_min_le _ 8 _
          (List.mem_map.mpr ⟨fbWordSlotsFast n (buckets n),
            List.mem_map.mpr ⟨buckets n, List.mem_range.mpr hBn, rfl⟩, rfl⟩)
      refine ⟨subPrev ++ newSlots, hAppNd, fun s hs => ?_, ?_⟩
      · rw [hChosenSplit]
        rcases List.mem_append.mp hs with hOld | hNew
        · exact List.mem_append_left _ (hSubPrev s hOld)
        · exact List.mem_append_right _ (hFastEq ▸ (hNewMem s hNew).1)
      · rw [List.length_append]
        change (fbBoundMaskStep n).2 +
          (((List.range 9).map fun b => fbWordSlotsFast n b).map
            (countFreshMask (fbBoundMaskStep n).1)).foldl min 8 ≤ _
        omega

theorem rung_feedback_slots_ge_67 (planning : PlanningSelection)
    (bank : Bank Host.patchShape (rungConstruction planning).config)
    (words : List SensorWord) (patch : Patch Host.patchShape) :
    67 ≤ (encode (rungConstruction planning).dimension bank
      (words ++ initialFeedbackWords) patch).indices.length := by
  classical
  let enc := encode (rungConstruction planning).dimension bank
    (words ++ initialFeedbackWords) patch
  let buckets : ℕ → ℕ := fun i =>
    if h : i < 11 then Classical.choose (initialFeedbackWords_has_pos i h) else 0
  have hbLt : ∀ i < 11, buckets i < 9 := fun i hi => by
    simp only [buckets, hi, ↓reduceDIte]
    exact (Classical.choose_spec (initialFeedbackWords_has_pos i hi)).1
  have hbMem : ∀ i < 11, fbWord i (buckets i) ∈ initialFeedbackWords := fun i hi => by
    simp only [buckets, hi, ↓reduceDIte]
    exact (Classical.choose_spec (initialFeedbackWords_has_pos i hi)).2
  obtain ⟨-, sub, hNd, hSubChosen, hLen67⟩ := feedbackBound_covers buckets hbLt 11 le_rfl
  have hSubEnc : ∀ s ∈ sub, s ∈ enc.indices.map Fin.val := by
    intro s hs
    obtain ⟨i, hi, hInW⟩ := List.mem_flatMap.mp (hSubChosen s hs)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hInW
    refine List.mem_map.mpr ⟨FeatIdx.fromHash (rungConstruction planning).dimension
      (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
        (fbWord i (buckets i)).channel (fbWord i (buckets i)).value),
      ?_, rung_slot_val planning t (fbWord i (buckets i))⟩
    rw [encode_membership]
    rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
    have hTilings : (rungConstruction planning).config.tilings.toNat = 8 := by
      cases planning <;> rfl
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, by rw [hTilings]; exact ht,
      List.mem_map.mpr ⟨fbWord i (buckets i),
        List.mem_append_right _ (hbMem i (List.mem_range.mp hi)), rfl⟩⟩)
  have hLe := nodup_subset_length sub (enc.indices.map Fin.val) hNd hSubEnc
  rw [List.length_map] at hLe
  exact Nat.le_trans fbBoundMask_ge_67 (Nat.le_trans hLen67 hLe)

private theorem rung_explorer_initial (planning : PlanningSelection) :
    explorerOf (Agent.initial Grid.interface (rungConstruction planning).profile
      (rungConstruction planning).config .discounted (rungConstruction planning).dimension
      planning).control = rungExplorer := by
  cases planning <;> rfl

theorem rung_lock_single_slot_obstruction (planning : PlanningSelection)
    {M : Type} (coldM : M) (fixedSlot : FeatIdx (rungConstruction planning).dimension)
    (extra : Agent Grid.interface (rungConstruction planning).profile
      (rungConstruction planning).config .discounted (rungConstruction planning).dimension
      planning → M → Percept Grid.interface →
      Option (FeatIdx (rungConstruction planning).dimension) × M)
    (oneSlot : ∀ ag mem percept,
      (extra ag mem percept).1 = none ∨ (extra ag mem percept).1 = some fixedSlot)
    (shown later paid : Percept Grid.interface)
    (silent : shown.reward = .zero) (still : later.reward = .zero) (pays : paid.reward = .one)
    (zeroShown : ZeroCumulants shown.frame.signals)
    (zeroLater : ZeroCumulants later.frame.signals)
    (smallShown : shown.frame.words.length ≤ 173)
    (smallLater : later.frame.words.length ≤ 173)
    (smallPaid : paid.frame.words.length ≤ 173)
    (nested : ∀ word ∈ shown.frame.words, word ∈ later.frame.words)
    (symbols : shown.frame.symbols = later.frame.symbols) :
    let init := (rungConstruction planning).initial.agent
    let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
    let base := executedAgent init
    let aug := augmentedAgent init coldM extra
    (∀ t ≤ 3, Kernel.actionAt world aug Lock.start t = Kernel.actionAt world base Lock.start t) ∧
      Kernel.actionAt world aug Lock.start 3 = rungExplorer.actionAt 1 := by
  dsimp only
  rw [AgentConstruction.initial_agent]
  let init := Agent.initial Grid.interface (rungConstruction planning).profile
    (rungConstruction planning).config .discounted (rungConstruction planning).dimension planning
  let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
  let base := executedAgent init
  let aug := augmentedAgent init coldM extra
  obtain ⟨shows, next, ended, back⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 0 rfl
  obtain ⟨showsNext, -, -, -⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 3 back
  have opens : Kernel.actionAt world base Lock.start 0 = rungExplorer.actionAt 0 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 0
      (fun e he => absurd he (Nat.not_lt_zero e))
  have turns : Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 1
      (fun e he => by
        obtain rfl : e = 0 := by omega
        rw [shows, silent]; decide)
  have paidAt : Kernel.perceptAt world base Lock.start 2 = paid := by
    change world.percept (Kernel.stateAt world base Lock.start 2) = paid
    rw [ended]
    change world.percept (Lock.done (decide (Kernel.actionAt world base Lock.start 0 =
        rungExplorer.actionAt 0) &&
      decide (Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1))) = paid
    rw [opens, turns, decide_eq_true rfl, decide_eq_true rfl]
    rfl
  have hSmall : ∀ t, (laidAt init world Lock.start t).features.indices.length ≤ 1991 := fun t => by
    refine Nat.le_trans (choose_slots _ .learnThenAct _) ?_
    have hW : (Kernel.perceptAt world base Lock.start t).frame.words.length ≤ 173 := by
      change (world.percept (Kernel.stateAt world base Lock.start t)).frame.words.length ≤ 173
      rcases lock_percept (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
        (Kernel.stateAt world base Lock.start t) with h | h | h
      · rw [h]; exact smallShown
      · rw [h]; exact smallLater
      · rw [h]; exact smallPaid
    change Acorn.FeatureConstants.defaultTilings.toUInt64.toNat *
      ((Kernel.perceptAt world base Lock.start t).frame.words.length + Grid.interface.layout.length)
        +
      Acorn.FeatureConstants.defaultImprintUnits ≤ 1991
    have h8 : Acorn.FeatureConstants.defaultTilings.toUInt64.toNat = 8 := by decide
    have h11 : Grid.interface.layout.length = 11 := by decide
    have h512 : Acorn.FeatureConstants.defaultImprintUnits = 512 := by decide
    rw [h8, h11, h512]
    omega
  have hSil : ∀ e < 2, (Kernel.perceptAt world base Lock.start e).reward = .zero ∧
      ZeroCumulants (Kernel.perceptAt world base Lock.start e).frame.signals := fun e he => by
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · rw [shows]; exact ⟨silent, zeroShown⟩
    · rw [next]; exact ⟨still, zeroLater⟩
  have hBank01 : init.control.runtime.lifecycle.representation.bank =
      (Kernel.memoryAt world base Lock.start 1).control.runtime.lifecycle.representation.bank := by
    rw [loop_step init world Lock.start 0]
    exact (young_bank rfl _ _ (by change 0 < 1000; decide)).symm
  have hPred01 : init.control.runtime.references.demonPredictions =
      (Kernel.memoryAt world base Lock.start 1).control.runtime.references.demonPredictions := by
    rw [loop_step init world Lock.start 0]
    exact (cold_step_predictions (primitive_learns rfl) .learnThenAct _).symm
  have hDemBase3 :
      (Kernel.memoryAt world base Lock.start 3).control.runtime.references.demonPredictions =
        PredictionCache.initial Grid.interface.layout ∧
      (Kernel.memoryAt world base Lock.start 3).control.runtime.lifecycle.representation.bank =
        init.control.runtime.lifecycle.representation.bank := by
    have hNone2 := aug_zero_demons_prefix (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init ()
      (fun _ _ _ => (none, ())) Quiet.initial
      agent_initial_exactZeroDemons rfl world Lock.start 2
      (by change 0 + 2 ≤ 1000; decide) hSil
    have hClock := aug_loop_clock (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl init ()
      (fun _ _ _ => (none, ())) world Lock.start 2
    have hD := actWithSlot_young_demons
      (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
      (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
      none (by
        change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
        change _ ≤ 0 + 2 at hClock
        omega)
    have hB := actWithSlot_young_bank
      (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
      (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
      none (by
        change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
        change _ ≤ 0 + 2 at hClock
        omega)
    rw [← (augmentedAgent_none_loop init world Lock.start 3).2.1]
    change (augAgentAt init () (fun _ _ _ =>
      (none, ())) world Lock.start 3).control.runtime.references.demonPredictions = _ ∧
      (augAgentAt init () (fun _ _ _ =>
        (none, ())) world Lock.start 3).control.runtime.lifecycle.representation.bank = _
    rw [(aug_step_eq init () (fun _ _ _ => (none, ())) world Lock.start 2).1]
    exact ⟨hD.1.trans (exactZeroDemons_step_predictions _ _ _ hNone2.1), hB.trans hNone2.2.2⟩
  have hSub01 : ∀ s ∈ (laidAt init world Lock.start 0).features.indices,
      s ∈ (laidAt init world Lock.start 1).features.indices := fun s hs =>
    choose_nested init (Kernel.memoryAt world base Lock.start 1) .learnThenAct .learnThenAct _ _
      (by rw [shows, next]; exact nested) (by rw [shows, next]; exact symbols)
      hBank01 hPred01 s hs
  have hEq30 : (laidAt init world Lock.start 3).features =
    (laidAt init world Lock.start 0).features :=
    choose_features_congr (Kernel.memoryAt world base Lock.start 3) init .learnThenAct .learnThenAct
      _ _ (by rw [showsNext, shows]) (by rw [showsNext, shows]) hDemBase3.2 hDemBase3.1
  have hShared67 : 67 ≤ shared (laidAt init world Lock.start 3).features
      (laidAt init world Lock.start 1).features := by
    have hSub31 : ∀ s ∈ (laidAt init world Lock.start 3).features.indices,
        s ∈ (laidAt init world Lock.start 1).features.indices := fun s hs =>
      hSub01 s (hEq30 ▸ hs)
    have hEqLen : shared (laidAt init world Lock.start 3).features
        (laidAt init world Lock.start 1).features =
        (laidAt init world Lock.start 3).features.indices.length :=
      List.countP_eq_length.mpr fun s hs => decide_eq_true (hSub31 s hs)
    rw [hEqLen, hEq30, laidAt_features_eq init world Lock.start 0,
      ((Kernel.memoryAt world base Lock.start 0).advanceClock.frame _).fresh, Agent.words_def]
    simp only [Agent.advanceClock, Lifecycle.advance_bank]
    change 67 ≤ (encode (rungConstruction planning).dimension
      init.control.runtime.lifecycle.representation.bank
      ((Kernel.perceptAt world base Lock.start 0).frame.words ++
        feedbackWords Grid.interface.feedback Grid.interface.layout
          (PredictionCache.initial Grid.interface.layout).words 0) _).indices.length
    rw [initial_feedback_words_eq]
    exact rung_feedback_slots_ge_67 planning _ _ _
  have hMost : ∀ earlier < 1,
      shared (laidAt init world Lock.start 3).features
        (laidAt init world Lock.start earlier).features ≤
      shared (laidAt init world Lock.start 3).features
        (laidAt init world Lock.start 1).features := by
    intro earlier he
    obtain rfl : earlier = 0 := by omega
    exact List.countP_mono_left fun s _ hs => decide_eq_true (hSub01 s (of_decide_eq_true hs))
  have hObs := single_slot_obstruction_nested (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl coldM fixedSlot extra oneSlot
    world Lock.start 1 (by omega) (by change 1 + 1 < 1000; decide) hSil
    (by rw [paidAt]; exact pays) (fun e _ => Nat.le_trans (hSmall e) (by omega))
    (fun o1 o2 h1 h2 hne => rung_early_distinct o1 o2 (by omega) (by omega) hne)
    (Nat.le_trans (by decide : 9 ≤ 67) hShared67) hMost
  have hCalm := rung_calm 3 (by omega) (by omega)
  have hBase3 : Kernel.actionAt world base Lock.start 3 = rungExplorer.actionAt 1 := by
    have hLast := first_choice_last (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init Quiet.initial
      initCtrlQuiet world Lock.start 1 (by omega) (by change 0 + (1 + 1) < 1000; decide)
      (fun e he => (hSil e he).1) (by rw [paidAt]; exact pays)
      (fun e _ => Nat.le_trans (hSmall e) (by omega)) (Nat.le_trans (hSmall 3) (by omega))
      (fun o1 o2 h1 h2 hne => by
        have hA1 : Kernel.actionAt world base Lock.start o1 = rungExplorer.actionAt o1 :=
          cold_actions (profile := (rungConstruction planning).profile)
            (config := (rungConstruction planning).config)
            (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start
            o1 (fun e he => by rw [(hSil e (by omega)).1]; decide)
        have hA2 : Kernel.actionAt world base Lock.start o2 = rungExplorer.actionAt o2 :=
          cold_actions (profile := (rungConstruction planning).profile)
            (config := (rungConstruction planning).config)
            (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start
            o2 (fun e he => by rw [(hSil e (by omega)).1]; decide)
        rw [hA1, hA2]
        exact rung_early_distinct o1 o2 (by omega) (by omega) hne)
      (Nat.lt_of_lt_of_le (by decide : 0 < 67) hShared67) hMost
      (by rw [rung_explorer_initial planning]; exact hCalm.1)
      (by rw [rung_explorer_initial planning]; exact hCalm.2)
    exact hLast.trans turns
  exact ⟨hObs.1, (hObs.1 3 le_rfl).trans hBase3⟩

theorem rung_lock_single_word_obstruction (planning : PlanningSelection)
    {M : Type} (coldM : M) (fixedWord : SensorWord)
    (extraWord : Agent Grid.interface (rungConstruction planning).profile
      (rungConstruction planning).config .discounted (rungConstruction planning).dimension
      planning → M → Percept Grid.interface → Option SensorWord × M)
    (oneWord : ∀ ag mem percept,
      (extraWord ag mem percept).1 = none ∨ (extraWord ag mem percept).1 = some fixedWord)
    (shown later paid : Percept Grid.interface)
    (silent : shown.reward = .zero) (still : later.reward = .zero) (pays : paid.reward = .one)
    (zeroShown : ZeroCumulants shown.frame.signals)
    (zeroLater : ZeroCumulants later.frame.signals)
    (smallShown : shown.frame.words.length ≤ 173)
    (smallLater : later.frame.words.length ≤ 173)
    (smallPaid : paid.frame.words.length ≤ 173)
    (nested : ∀ word ∈ shown.frame.words, word ∈ later.frame.words)
    (symbols : shown.frame.symbols = later.frame.symbols) :
    let init := (rungConstruction planning).initial.agent
    let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
    let base := executedAgent init
    let aug := wordAugmentedAgent init coldM extraWord
    (∀ t ≤ 3, Kernel.actionAt world aug Lock.start t = Kernel.actionAt world base Lock.start t) ∧
      Kernel.actionAt world aug Lock.start 3 = rungExplorer.actionAt 1 := by
  dsimp only
  rw [AgentConstruction.initial_agent]
  let init := Agent.initial Grid.interface (rungConstruction planning).profile
    (rungConstruction planning).config .discounted (rungConstruction planning).dimension planning
  let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
  let base := executedAgent init
  let aug := wordAugmentedAgent init coldM extraWord
  obtain ⟨shows, next, ended, back⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 0 rfl
  obtain ⟨showsNext, -, -, -⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 3 back
  have opens : Kernel.actionAt world base Lock.start 0 = rungExplorer.actionAt 0 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 0
      (fun e he => absurd he (Nat.not_lt_zero e))
  have turns : Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 1
      (fun e he => by
        obtain rfl : e = 0 := by omega
        rw [shows, silent]; decide)
  have paidAt : Kernel.perceptAt world base Lock.start 2 = paid := by
    change world.percept (Kernel.stateAt world base Lock.start 2) = paid
    rw [ended]
    change world.percept (Lock.done (decide (Kernel.actionAt world base Lock.start 0 =
        rungExplorer.actionAt 0) &&
      decide (Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1))) = paid
    rw [opens, turns, decide_eq_true rfl, decide_eq_true rfl]
    rfl
  have hSmall : ∀ t, (laidAt init world Lock.start t).features.indices.length ≤ 1991 := fun t => by
    refine Nat.le_trans (choose_slots _ .learnThenAct _) ?_
    have hW : (Kernel.perceptAt world base Lock.start t).frame.words.length ≤ 173 := by
      change (world.percept (Kernel.stateAt world base Lock.start t)).frame.words.length ≤ 173
      rcases lock_percept (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
        (Kernel.stateAt world base Lock.start t) with h | h | h
      · rw [h]; exact smallShown
      · rw [h]; exact smallLater
      · rw [h]; exact smallPaid
    change Acorn.FeatureConstants.defaultTilings.toUInt64.toNat *
      ((Kernel.perceptAt world base Lock.start t).frame.words.length + Grid.interface.layout.length)
        +
      Acorn.FeatureConstants.defaultImprintUnits ≤ 1991
    have h8 : Acorn.FeatureConstants.defaultTilings.toUInt64.toNat = 8 := by decide
    have h11 : Grid.interface.layout.length = 11 := by decide
    have h512 : Acorn.FeatureConstants.defaultImprintUnits = 512 := by decide
    rw [h8, h11, h512]
    omega
  have hSil : ∀ e < 2, (Kernel.perceptAt world base Lock.start e).reward = .zero ∧
      ZeroCumulants (Kernel.perceptAt world base Lock.start e).frame.signals := fun e he => by
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · rw [shows]; exact ⟨silent, zeroShown⟩
    · rw [next]; exact ⟨still, zeroLater⟩
  have hBank01 : init.control.runtime.lifecycle.representation.bank =
      (Kernel.memoryAt world base Lock.start 1).control.runtime.lifecycle.representation.bank := by
    rw [loop_step init world Lock.start 0]
    exact (young_bank rfl _ _ (by change 0 < 1000; decide)).symm
  have hPred01 : init.control.runtime.references.demonPredictions =
      (Kernel.memoryAt world base Lock.start 1).control.runtime.references.demonPredictions := by
    rw [loop_step init world Lock.start 0]
    exact (cold_step_predictions (primitive_learns rfl) .learnThenAct _).symm
  have hDemBase3 :
      (Kernel.memoryAt world base Lock.start 3).control.runtime.references.demonPredictions =
        PredictionCache.initial Grid.interface.layout ∧
      (Kernel.memoryAt world base Lock.start 3).control.runtime.lifecycle.representation.bank =
        init.control.runtime.lifecycle.representation.bank := by
    have hNone2 := aug_zero_demons_prefix (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init ()
      (fun _ _ _ => (none, ())) Quiet.initial
      agent_initial_exactZeroDemons rfl world Lock.start 2
      (by change 0 + 2 ≤ 1000; decide) hSil
    have hClock := aug_loop_clock (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl init ()
      (fun _ _ _ => (none, ())) world Lock.start 2
    have hD := actWithSlot_young_demons
      (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
      (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
      none (by
        change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
        change _ ≤ 0 + 2 at hClock
        omega)
    have hB := actWithSlot_young_bank
      (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
      (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
      none (by
        change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
        change _ ≤ 0 + 2 at hClock
        omega)
    rw [← (augmentedAgent_none_loop init world Lock.start 3).2.1]
    change (augAgentAt init () (fun _ _ _ =>
      (none, ())) world Lock.start 3).control.runtime.references.demonPredictions = _ ∧
      (augAgentAt init () (fun _ _ _ =>
        (none, ())) world Lock.start 3).control.runtime.lifecycle.representation.bank = _
    rw [(aug_step_eq init () (fun _ _ _ => (none, ())) world Lock.start 2).1]
    exact ⟨hD.1.trans (exactZeroDemons_step_predictions _ _ _ hNone2.1), hB.trans hNone2.2.2⟩
  have hSub01 : ∀ s ∈ (laidAt init world Lock.start 0).features.indices,
      s ∈ (laidAt init world Lock.start 1).features.indices := fun s hs =>
    choose_nested init (Kernel.memoryAt world base Lock.start 1) .learnThenAct .learnThenAct _ _
      (by rw [shows, next]; exact nested) (by rw [shows, next]; exact symbols)
      hBank01 hPred01 s hs
  have hEq30 : (laidAt init world Lock.start 3).features =
    (laidAt init world Lock.start 0).features :=
    choose_features_congr (Kernel.memoryAt world base Lock.start 3) init .learnThenAct .learnThenAct
      _ _ (by rw [showsNext, shows]) (by rw [showsNext, shows]) hDemBase3.2 hDemBase3.1
  have hShared67 : 67 ≤ shared (laidAt init world Lock.start 3).features
      (laidAt init world Lock.start 1).features := by
    have hSub31 : ∀ s ∈ (laidAt init world Lock.start 3).features.indices,
        s ∈ (laidAt init world Lock.start 1).features.indices := fun s hs =>
      hSub01 s (hEq30 ▸ hs)
    have hEqLen : shared (laidAt init world Lock.start 3).features
        (laidAt init world Lock.start 1).features =
        (laidAt init world Lock.start 3).features.indices.length :=
      List.countP_eq_length.mpr fun s hs => decide_eq_true (hSub31 s hs)
    rw [hEqLen, hEq30, laidAt_features_eq init world Lock.start 0,
      ((Kernel.memoryAt world base Lock.start 0).advanceClock.frame _).fresh, Agent.words_def]
    simp only [Agent.advanceClock, Lifecycle.advance_bank]
    change 67 ≤ (encode (rungConstruction planning).dimension
      init.control.runtime.lifecycle.representation.bank
      ((Kernel.perceptAt world base Lock.start 0).frame.words ++
        feedbackWords Grid.interface.feedback Grid.interface.layout
          (PredictionCache.initial Grid.interface.layout).words 0) _).indices.length
    rw [initial_feedback_words_eq]
    exact rung_feedback_slots_ge_67 planning _ _ _
  have hMost : ∀ earlier < 1,
      shared (laidAt init world Lock.start 3).features
        (laidAt init world Lock.start earlier).features ≤
      shared (laidAt init world Lock.start 3).features
        (laidAt init world Lock.start 1).features := by
    intro earlier he
    obtain rfl : earlier = 0 := by omega
    exact List.countP_mono_left fun s _ hs => decide_eq_true (hSub01 s (of_decide_eq_true hs))
  have hObs := single_word_obstruction_nested (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl (by cases planning <;> rfl)
    coldM fixedWord extraWord oneWord world Lock.start 1 (by omega) (by change 1 + 1 < 1000; decide)
    hSil (by rw [paidAt]; exact pays) (fun e _ => hSmall e)
    (fun o1 o2 h1 h2 hne => rung_early_distinct o1 o2 (by omega) (by omega) hne)
    hShared67 hMost
  have hCalm := rung_calm 3 (by omega) (by omega)
  have hBase3 : Kernel.actionAt world base Lock.start 3 = rungExplorer.actionAt 1 := by
    have hLast := first_choice_last (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init Quiet.initial
      initCtrlQuiet world Lock.start 1 (by omega) (by change 0 + (1 + 1) < 1000; decide)
      (fun e he => (hSil e he).1) (by rw [paidAt]; exact pays)
      (fun e _ => Nat.le_trans (hSmall e) (by omega)) (Nat.le_trans (hSmall 3) (by omega))
      (fun o1 o2 h1 h2 hne => by
        have hA1 : Kernel.actionAt world base Lock.start o1 = rungExplorer.actionAt o1 :=
          cold_actions (profile := (rungConstruction planning).profile)
            (config := (rungConstruction planning).config)
            (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start
            o1 (fun e he => by rw [(hSil e (by omega)).1]; decide)
        have hA2 : Kernel.actionAt world base Lock.start o2 = rungExplorer.actionAt o2 :=
          cold_actions (profile := (rungConstruction planning).profile)
            (config := (rungConstruction planning).config)
            (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start
            o2 (fun e he => by rw [(hSil e (by omega)).1]; decide)
        rw [hA1, hA2]
        exact rung_early_distinct o1 o2 (by omega) (by omega) hne)
      (Nat.lt_of_lt_of_le (by decide : 0 < 67) hShared67) hMost
      (by rw [rung_explorer_initial planning]; exact hCalm.1)
      (by rw [rung_explorer_initial planning]; exact hCalm.2)
    exact hLast.trans turns
  exact ⟨hObs.1, (hObs.1 3 le_rfl).trans hBase3⟩

end RungPool

section Refutation

private def checkBalance (k p q : ℕ) : Bool :=
  decide (p ≤ q ∧ q ≤ 65 ∧
    (k + 8 * q) * 391898848 + 8828861 < (k + 8 * p) * 439772032 ∧
    (k + 8 * p) * 439837568 + 8861629 < (k + 8 * q + 1) * 391833312)

private def tryBalance (k p : ℕ) : Option (ℕ × ℕ) :=
  let c1 := k + 8 * p
  let maxC0 := (c1 * 439772032 - 8828862) / 391898848
  let q := (maxC0 - k) / 8
  if checkBalance k p q then some (p, q) else none

private def findBalance (k : ℕ) : ℕ × ℕ :=
  let rem := ((k * 47873184 - 8828862) / 391898848) % 8
  let p0 := (8 - rem) % 8
  let candidates := [p0, p0 + 1, p0 + 8, p0 + 9, p0 + 16, p0 + 17, p0 + 24]
  (candidates.findSome? (tryBalance k)).getD (0, 0)

private theorem balance_all_valid :
    (List.range 601).all (fun k =>
      if k = 0 then true else
      let pq := findBalance k
      checkBalance k pq.1 pq.2) = true := by
  decide +kernel

private theorem balance_exists (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 600) :
    ∃ p q : ℕ, p ≤ q ∧ q ≤ 65 ∧
      (k + 8 * q) * 391898848 + 8828861 < (k + 8 * p) * 439772032 ∧
      (k + 8 * p) * 439837568 + 8861629 < (k + 8 * q + 1) * 391833312 := by
  have hAll := List.all_eq_true.mp balance_all_valid k (List.mem_range.mpr (by omega))
  have hNz : k ≠ 0 := by omega
  simp only [hNz, ↓reduceIte] at hAll
  unfold checkBalance at hAll
  simp only [decide_eq_true_eq] at hAll
  exact ⟨(findBalance k).1, (findBalance k).2, hAll⟩

private theorem leads_base_of_nat {c0 c1 : ℕ}
    (h : c0 * 391898848 + 8828861 < c1 * 439772032) :
    Leads stepWord c1 (freshChain .discounted 1) c0 := by
  have hQ : (c0 : ℚ) * 391898848 + 8828861 < (c1 : ℚ) * 439772032 := by exact_mod_cast h
  have e28 : (2 : ℚ) ^ (-28 : Int) = 1 / 268435456 := by norm_num
  have e38 : (2 : ℚ) ^ (-38 : Int) = 1 / 274877906944 := by norm_num
  have e43 : (2 : ℚ) ^ (-43 : Int) = 1 / 8796093022208 := by norm_num
  unfold Leads
  rw [step_value, fresh_one_value, tie_value, e28, e38, e43]
  linarith

private theorem leads_aug_of_nat {c0 c1 d : ℕ} (hd : 1 ≤ d)
    (h : c1 * 439837568 + 8861629 < (c0 + 1) * 391833312) :
    Leads (freshChain .discounted 1) (c0 + d) stepWord c1 := by
  have hQ : (c1 : ℚ) * 439837568 + 8861629 < ((c0 : ℚ) + 1) * 391833312 := by exact_mod_cast h
  have hdQ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hCast : ((c0 + d : ℕ) : ℚ) = (c0 : ℚ) + (d : ℚ) := Nat.cast_add c0 d
  have e28 : (2 : ℚ) ^ (-28 : Int) = 1 / 268435456 := by norm_num
  have e38 : (2 : ℚ) ^ (-38 : Int) = 1 / 274877906944 := by norm_num
  have e43 : (2 : ℚ) ^ (-43 : Int) = 1 / 8796093022208 := by norm_num
  unfold Leads
  rw [step_value, fresh_one_value, tie_value, e28, e38, e43, hCast]
  linarith

private def zeroSignals : ∀ discounts : List Discount, Cumulants discounts
  | [] => .nil
  | _ :: rest => .cons none .zero (zeroSignals rest)

private theorem zeroSignals_zero : ∀ discounts : List Discount,
    ZeroCumulants (zeroSignals discounts)
  | [] => trivial
  | _ :: rest => ⟨rfl, zeroSignals_zero rest⟩

private def makePercept (words : List SensorWord) (bounded : words.length ≤ Grid.interface.words)
    (clear : ∀ w ∈ words, Grid.interface.reserved w.channel = false)
    (symbols : Patch Host.patchShape) (reward : Binary32) : Percept Grid.interface :=
  ⟨⟨words, bounded, clear, symbols, zeroSignals Grid.interface.signals,
    Vector.replicate _ false, false⟩, reward⟩

def rungExtraSlot (planning : PlanningSelection) : FeatIdx (rungConstruction planning).dimension :=
  ⟨extraSlotNat, by
    change extraSlotNat < Acorn.FeatureConstants.defaultWeightSpace
    change extraSlotNat < 16384
    exact pool_basic_facts.2.2⟩

def rungExtraWord : SensorWord :=
  selectedPool.getD 65 ⟨0x60, 0⟩

private theorem selectedPool_word_clear (w : SensorWord) (hw : w ∈ selectedPool) :
    Grid.interface.reserved w.channel = false := by
  have hAll := List.all_eq_true.mp pool_basic_facts.2.1 w hw
  simpa using hAll

private theorem pool_mask_spec :
    ∃ mask : ℕ, buildMask 0 poolSlotsFast = some mask ∧
      (∀ t < 8, ∀ pos < 11, ∀ b < 9, mask.testBit (rungSlotFast t (0x50 + pos) b) = false) ∧
      (∀ u < 512, mask.testBit (rungUnitFast u) = false) := by
  have hOk := pool_disjoint_fast_ok
  unfold poolDisjointFastCheck at hOk
  cases hM : buildMask 0 poolSlotsFast with
  | none =>
    rw [hM] at hOk
    cases hOk
  | some mask =>
    rw [hM] at hOk
    simp only [Bool.and_eq_true] at hOk
    refine ⟨mask, rfl, fun t ht pos hpos b hb => ?_, fun u hu => ?_⟩
    · have h1 := List.all_eq_true.mp hOk.1 t (List.mem_range.mpr ht)
      have h2 := List.all_eq_true.mp h1 pos (List.mem_range.mpr hpos)
      have h3 := List.all_eq_true.mp h2 b (List.mem_range.mpr hb)
      simpa using h3
    · have h1 := List.all_eq_true.mp hOk.2 u (List.mem_range.mpr hu)
      simpa using h1

private theorem pool_slots_nodup :
    (extraSlotNat :: selectedPool.flatMap wordSlotNats).Nodup := by
  obtain ⟨mask, hM, -, -⟩ := pool_mask_spec
  rw [← poolSlotsFast_eq]
  exact (buildMask_spec 0 poolSlotsFast mask hM).1

private theorem pool_slots_disjoint_forbidden (s : ℕ)
    (hs : s ∈ extraSlotNat :: selectedPool.flatMap wordSlotNats) :
    s ∉ allFeedbackSlotNats ∧ s ∉ allUnitSlotNats := by
  obtain ⟨mask, hM, hFb, hUn⟩ := pool_mask_spec
  have hBits := (buildMask_spec 0 poolSlotsFast mask hM).2.2 s
  rw [Nat.zero_testBit, Bool.false_or, poolSlotsFast_eq, decide_eq_true hs] at hBits
  constructor
  · intro hIn
    unfold allFeedbackSlotNats allFeedbackWords at hIn
    obtain ⟨t, ht, hIn1⟩ := List.mem_flatMap.mp hIn
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hIn1
    obtain ⟨pos, hpos, hIn2⟩ := List.mem_flatMap.mp hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hIn2
    have htLt := List.mem_range.mp ht
    have hSlotEq : rungSlotNat t (fbWord pos b) = rungSlotFast t (0x50 + pos) b := by
      have hCh : (0x50 + pos.toUInt64).toNat = 0x50 + pos := by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
        change (80 + pos % 2 ^ 64) % 2 ^ 64 = 80 + pos
        have hposLt := List.mem_range.mp hpos
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hR := rungSlotNat_eq_nat t (0x50 + pos.toUInt64) b (by omega)
        (by have := List.mem_range.mp hb; omega)
      rw [hCh] at hR
      exact hR
    have hF := hFb t htLt pos (List.mem_range.mp hpos) b (List.mem_range.mp hb)
    rw [hSlotEq] at hBits
    rw [hBits] at hF
    cases hF
  · intro hIn
    unfold allUnitSlotNats at hIn
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hIn
    have huLt := List.mem_range.mp hu
    have hF := hUn u huLt
    rw [rungUnitNat_eq_fast u (by omega)] at hBits
    rw [hBits] at hF
    cases hF

private theorem word_slots_map_val (planning : PlanningSelection) (xs : List ℕ)
    (w : SensorWord) :
    (xs.map fun t =>
      FeatIdx.fromHash (rungConstruction planning).dimension
        (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
          w.channel w.value)).map Fin.val = xs.map fun t => rungSlotNat t w := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply]
  exact rung_slot_val planning t w

private theorem encode_take_length (planning : PlanningSelection)
    (bank : Bank Host.patchShape (rungConstruction planning).config)
    (patch : Patch Host.patchShape) (n : ℕ) (hn : n ≤ 66) :
    (encode (rungConstruction planning).dimension bank
        (selectedPool.take n ++ initialFeedbackWords) patch).indices.length =
      (encode (rungConstruction planning).dimension bank
        initialFeedbackWords patch).indices.length + 8 * n ∧
    rungExtraSlot planning ∉ (encode (rungConstruction planning).dimension bank
      (selectedPool.take n ++ initialFeedbackWords) patch).indices := by
  have hTilings : (rungConstruction planning).config.tilings.toNat = 8 := by
    cases planning <;> rfl
  have hUnits : (rungConstruction planning).config.units.count = 512 := by
    cases planning <;> rfl
  let baseF := encode (rungConstruction planning).dimension bank initialFeedbackWords patch
  let extF := encode (rungConstruction planning).dimension bank
    (selectedPool.take n ++ initialFeedbackWords) patch
  let poolSlots : List (FeatIdx (rungConstruction planning).dimension) :=
    (selectedPool.take n).flatMap fun w => (List.range 8).map fun t =>
      FeatIdx.fromHash (rungConstruction planning).dimension
        (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64) w.channel w.value)
  have hPoolVals : poolSlots.map Fin.val = (selectedPool.take n).flatMap wordSlotNats := by
    unfold poolSlots
    rw [List.map_flatMap]
    exact List.flatMap_congr fun w _ => word_slots_map_val planning (List.range 8) w
  have hTakeSub : ∀ s ∈ (selectedPool.take n).flatMap wordSlotNats,
      s ∈ selectedPool.flatMap wordSlotNats := by
    intro s hs
    obtain ⟨w, hw, hws⟩ := List.mem_flatMap.mp hs
    exact List.mem_flatMap.mpr ⟨w, List.mem_of_mem_take hw, hws⟩
  have hPoolSublist : ((selectedPool.take n).flatMap wordSlotNats).Sublist
      (selectedPool.flatMap wordSlotNats) := by
    conv_rhs => rw [← List.take_append_drop n selectedPool, List.flatMap_append]
    exact List.sublist_append_left _ _
  have hPoolValNd : (poolSlots.map Fin.val).Nodup := by
    rw [hPoolVals]
    exact (List.nodup_cons.mp pool_slots_nodup).2.sublist hPoolSublist
  have hPoolNd : poolSlots.Nodup := List.Nodup.of_map Fin.val hPoolValNd
  have hPoolLen : poolSlots.length = 8 * n := by
    have hLenMap : poolSlots.length = (poolSlots.map Fin.val).length := (List.length_map _).symm
    rw [hLenMap, hPoolVals]
    have hFlat : ∀ ws : List SensorWord, (ws.flatMap wordSlotNats).length = 8 * ws.length := by
      intro ws
      induction ws with
      | nil => simp
      | cons w rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have h8 : (wordSlotNats w).length = 8 := by simp [wordSlotNats]
        omega
    rw [hFlat, List.length_take, pool_basic_facts.1]
    omega
  have hBaseForb : ∀ x ∈ baseF.indices,
      x.val ∈ allFeedbackSlotNats ∨ x.val ∈ allUnitSlotNats := by
    intro x hx
    rw [encode_membership] at hx
    rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def, imprintFeatures_def] at hx
    rcases List.mem_append.mp hx with hT | hI
    · left
      obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      rw [hTilings] at ht
      rw [rung_slot_val planning t w]
      exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨w, initialFeedbackWords_mem w hw, rfl⟩⟩
    · right
      obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hI
      split at hu
      · obtain rfl := Option.some.inj hu
        rw [rung_unit_val planning u]
        exact List.mem_map.mpr ⟨u.val, List.mem_range.mpr (by rw [← hUnits]; exact u.isLt), rfl⟩
      · cases hu
  have hDisj : ∀ x ∈ poolSlots, x ∉ baseF.indices := by
    intro x hx hIn
    have hxVal : x.val ∈ selectedPool.flatMap wordSlotNats :=
      hTakeSub x.val (hPoolVals ▸ List.mem_map_of_mem hx)
    have hNF := pool_slots_disjoint_forbidden x.val (List.mem_cons_of_mem _ hxVal)
    rcases hBaseForb x hIn with hFb | hUn
    · exact hNF.1 hFb
    · exact hNF.2 hUn
  have hMemExt : ∀ x, x ∈ extF.indices ↔ x ∈ poolSlots ∨ x ∈ baseF.indices := by
    intro x
    constructor
    · intro hx
      rw [encode_membership] at hx
      rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hx
      rcases List.mem_append.mp hx with hT | hI
      · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        rw [hTilings] at ht
        rcases List.mem_append.mp hw with hTake | hFb
        · left
          exact List.mem_flatMap.mpr ⟨w, hTake, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
        · right
          rw [encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, by rw [hTilings]; exact ht,
            List.mem_map.mpr ⟨w, hFb, rfl⟩⟩)
      · right
        rw [encode_membership, rawEncode_def, rawEncodeWith_def]
        exact List.mem_append_right _ hI
    · rintro (hP | hB)
      · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp hP
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        rw [encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, by rw [hTilings]; exact ht,
          List.mem_map.mpr ⟨w, List.mem_append_left _ hw, rfl⟩⟩)
      · rw [encode_membership] at hB ⊢
        rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hB ⊢
        rcases List.mem_append.mp hB with hT | hI
        · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht,
            List.mem_map.mpr ⟨w, List.mem_append_right _ hw, rfl⟩⟩)
        · exact List.mem_append_right _ hI
  have hUnionNd : (poolSlots ++ baseF.indices).Nodup :=
    List.nodup_append.mpr ⟨hPoolNd, baseF.nodup, fun a ha b hb heq => hDisj a ha (heq ▸ hb)⟩
  have hLe1 := nodup_subset_length extF.indices (poolSlots ++ baseF.indices) extF.nodup fun x hx =>
    List.mem_append.mpr ((hMemExt x).mp hx)
  have hLe2 := nodup_subset_length (poolSlots ++ baseF.indices) extF.indices hUnionNd fun x hx =>
    (hMemExt x).mpr (List.mem_append.mp hx)
  rw [List.length_append, hPoolLen] at hLe1 hLe2
  refine ⟨by change extF.indices.length = baseF.indices.length + 8 * n; omega, ?_⟩
  intro hIn
  rcases (hMemExt _).mp hIn with hP | hB
  · have hVal : extraSlotNat ∈ selectedPool.flatMap wordSlotNats :=
      hTakeSub extraSlotNat (hPoolVals ▸ List.mem_map.mpr ⟨rungExtraSlot planning, hP, rfl⟩)
    exact (List.nodup_cons.mp pool_slots_nodup).1 hVal
  · have hNF := pool_slots_disjoint_forbidden extraSlotNat List.mem_cons_self
    rcases hBaseForb (rungExtraSlot planning) hB with hFb | hUn
    · exact hNF.1 hFb
    · exact hNF.2 hUn

private theorem take_prefix_sub (p q : ℕ) (hpq : p ≤ q) :
    ∀ w ∈ selectedPool.take p, w ∈ selectedPool.take q := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  rw [List.length_take] at hi
  rw [List.getElem_take]
  exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩

private theorem extraWord_slots_fresh (planning : PlanningSelection)
    (bank : Bank Host.patchShape (rungConstruction planning).config)
    (patch : Patch Host.patchShape) (q : ℕ) (hq : q ≤ 65) :
    let baseQ := encode (rungConstruction planning).dimension bank
      (selectedPool.take q ++ initialFeedbackWords) patch
    let extQ := encode (rungConstruction planning).dimension bank
      ((selectedPool.take q ++ [rungExtraWord]) ++ initialFeedbackWords) patch
    extQ.indices.length = baseQ.indices.length + 8 ∧
      (∀ s ∈ baseQ.indices, s ∈ extQ.indices) ∧
      (∀ t < 8,
        FeatIdx.fromHash (rungConstruction planning).dimension
          (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
            rungExtraWord.channel rungExtraWord.value) ∈ extQ.indices ∧
        FeatIdx.fromHash (rungConstruction planning).dimension
          (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
            rungExtraWord.channel rungExtraWord.value) ∉ baseQ.indices) := by
  have hTilings : (rungConstruction planning).config.tilings.toNat = 8 := by
    cases planning <;> rfl
  have hUnits : (rungConstruction planning).config.units.count = 512 := by
    cases planning <;> rfl
  have hExtraEq : selectedPool[65]'(by rw [pool_basic_facts.1]; omega) = rungExtraWord := by
    unfold rungExtraWord
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pool_basic_facts.1]; omega)]
    rfl
  let baseQ := encode (rungConstruction planning).dimension bank
    (selectedPool.take q ++ initialFeedbackWords) patch
  let extQ := encode (rungConstruction planning).dimension bank
    ((selectedPool.take q ++ [rungExtraWord]) ++ initialFeedbackWords) patch
  let extraSlots : List (FeatIdx (rungConstruction planning).dimension) :=
    (List.range 8).map fun t =>
      FeatIdx.fromHash (rungConstruction planning).dimension
        (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
          rungExtraWord.channel rungExtraWord.value)
  have hExtraVals : extraSlots.map Fin.val = wordSlotNats rungExtraWord :=
    word_slots_map_val planning (List.range 8) rungExtraWord
  have hPoolSplit : selectedPool = selectedPool.take 65 ++ [rungExtraWord] := by
    have hDrop : selectedPool.drop 65 = [rungExtraWord] := by
      have hLen : selectedPool.length = 66 := pool_basic_facts.1
      rw [← hExtraEq]
      cases h : selectedPool.drop 65 with
      | nil =>
        have hlen := congrArg List.length h
        rw [List.length_drop, hLen] at hlen
        simp at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          have h0 : (selectedPool.drop 65)[0]'(by rw [h]; simp) = a := by simp [h]
          simp only [List.getElem_drop, Nat.add_zero] at h0
          rw [h0]
        | cons b bs =>
          have hlen := congrArg List.length h
          rw [List.length_drop, hLen] at hlen
          simp at hlen
    conv_lhs => rw [← List.take_append_drop 65 selectedPool, hDrop]
  have hFlatSplit : selectedPool.flatMap wordSlotNats =
      (selectedPool.take 65).flatMap wordSlotNats ++ wordSlotNats rungExtraWord := by
    conv_lhs => rw [hPoolSplit]
    simp [List.flatMap_append]
  have hNdBoth := List.nodup_append.mp (hFlatSplit ▸ (List.nodup_cons.mp pool_slots_nodup).2)
  have hExtraNd : extraSlots.Nodup :=
    List.Nodup.of_map Fin.val (hExtraVals ▸ hNdBoth.2.1)
  have hExtraLen : extraSlots.length = 8 := by simp [extraSlots]
  have hDisjQ : ∀ x ∈ extraSlots, x ∉ baseQ.indices := by
    intro x hx hIn
    have hxVal : x.val ∈ wordSlotNats rungExtraWord :=
      hExtraVals ▸ List.mem_map_of_mem hx
    have hNotForb := pool_slots_disjoint_forbidden x.val
      (List.mem_cons_of_mem _ (hFlatSplit ▸ List.mem_append_right _ hxVal))
    rw [encode_membership] at hIn
    rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def, imprintFeatures_def] at hIn
    rcases List.mem_append.mp hIn with hT | hI
    · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
      obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hm
      rw [hTilings] at ht
      have hValEq : x.val = rungSlotNat t w := by
        rw [← hEq, rung_slot_val planning t w]
      rcases List.mem_append.mp hw with hTakeQ | hFb
      · have hIn65 : x.val ∈ (selectedPool.take 65).flatMap wordSlotNats :=
          List.mem_flatMap.mpr ⟨w, take_prefix_sub q 65 hq w hTakeQ,
            by rw [hValEq]; exact List.mem_map.mpr ⟨t, ht, rfl⟩⟩
        exact hNdBoth.2.2 x.val hIn65 x.val hxVal rfl
      · exact hNotForb.1 (by rw [hValEq]; exact List.mem_flatMap.mpr ⟨t, ht,
          List.mem_map.mpr ⟨w, initialFeedbackWords_mem w hFb, rfl⟩⟩)
    · obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hI
      split at hu
      · have hValEq : x.val = rungUnitNat u.val := by
          rw [← Option.some.inj hu, rung_unit_val planning u]
        exact hNotForb.2 (by
          rw [hValEq]
          exact List.mem_map.mpr
            ⟨u.val, List.mem_range.mpr (by rw [← hUnits]; exact u.isLt), rfl⟩)
      · cases hu
  have hMemExt : ∀ x, x ∈ extQ.indices ↔ x ∈ extraSlots ∨ x ∈ baseQ.indices := by
    intro x
    constructor
    · intro hx
      rw [encode_membership] at hx
      rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hx
      rcases List.mem_append.mp hx with hT | hI
      · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        rw [hTilings] at ht
        rcases List.mem_append.mp hw with hw12 | hw3
        · rcases List.mem_append.mp hw12 with hw1 | hw2
          · right
            rw [encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
            exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, by rw [hTilings]; exact ht,
              List.mem_map.mpr ⟨w, List.mem_append_left _ hw1, rfl⟩⟩)
          · left
            obtain rfl := List.mem_singleton.mp hw2
            exact List.mem_map.mpr ⟨t, ht, rfl⟩
        · right
          rw [encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, by rw [hTilings]; exact ht,
            List.mem_map.mpr ⟨w, List.mem_append_right _ hw3, rfl⟩⟩)
      · right
        rw [encode_membership, rawEncode_def, rawEncodeWith_def]
        exact List.mem_append_right _ hI
    · rintro (hE | hB)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hE
        rw [encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, by rw [hTilings]; exact ht,
          List.mem_map.mpr ⟨rungExtraWord,
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), rfl⟩⟩)
      · rw [encode_membership] at hB ⊢
        rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hB ⊢
        rcases List.mem_append.mp hB with hT | hI
        · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht,
            List.mem_map.mpr ⟨w, ?_, rfl⟩⟩)
          rcases List.mem_append.mp hw with hw1 | hw2
          · exact List.mem_append_left _ (List.mem_append_left _ hw1)
          · exact List.mem_append_right _ hw2
        · exact List.mem_append_right _ hI
  have hUnionNd : (extraSlots ++ baseQ.indices).Nodup :=
    List.nodup_append.mpr ⟨hExtraNd, baseQ.nodup, fun a ha b hb heq => hDisjQ a ha (heq ▸ hb)⟩
  have hLe1 := nodup_subset_length extQ.indices (extraSlots ++ baseQ.indices) extQ.nodup fun x hx =>
    List.mem_append.mpr ((hMemExt x).mp hx)
  have hLe2 := nodup_subset_length (extraSlots ++ baseQ.indices) extQ.indices hUnionNd fun x hx =>
    (hMemExt x).mpr (List.mem_append.mp hx)
  rw [List.length_append, hExtraLen] at hLe1 hLe2
  refine ⟨by change extQ.indices.length = baseQ.indices.length + 8; omega,
    fun s hs => (hMemExt s).mpr (Or.inr hs), fun t ht => ?_⟩
  have hMemE : FeatIdx.fromHash (rungConstruction planning).dimension
      (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
        rungExtraWord.channel rungExtraWord.value) ∈ extraSlots :=
    List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  exact ⟨(hMemExt _).mpr (Or.inl hMemE), hDisjQ _ hMemE⟩

def rewardPulseSlot {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (slot : FeatIdx dimension) :
    Agent interface profile config criterion dimension planning → Bool → Percept interface →
      Option (FeatIdx dimension) × Bool :=
  fun _ active percept => (if active then some slot else none, !percept.reward.isZero)

def rewardPulseWord {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (word : SensorWord) :
    Agent Grid.interface profile config criterion dimension planning → Bool →
      Percept Grid.interface → Option SensorWord × Bool :=
  fun _ active percept => (if active then some word else none, !percept.reward.isZero)

private theorem isZero_of_numerical32_zero (w : Binary32) (hFin : w.Finite)
    (hZero : numerical32 w = 0) : w.isZero = true := by
  have h0 : w.key ≤ Binary32.zero.key :=
    (numerical32_order w Binary32.zero hFin (by decide)).mp (le_of_eq (hZero.trans zero_value.symm))
  have h1 : Binary32.zero.key ≤ w.key :=
    (numerical32_order Binary32.zero w (by decide) hFin).mp (le_of_eq (zero_value.trans hZero.symm))
  have hZk : Binary32.zero.key = 0 := by decide
  have hKey : w.key = 0 := by omega
  rw [Binary32.isZero_eq_key, hKey]
  decide

theorem single_slot_refutation (planning : PlanningSelection) (symbols : Patch Host.patchShape) :
    let init := (rungConstruction planning).initial.agent
    let base := executedAgent init
    let extraSlot := rungExtraSlot planning
    let aug := augmentedAgent init true (rewardPulseSlot extraSlot)
    ∃ shown later paid : Percept Grid.interface,
      shown.reward = .zero ∧ later.reward = .zero ∧ paid.reward = .one ∧
      shown.frame.symbols = symbols ∧ later.frame.symbols = symbols ∧
      shown.frame.words.length ≤ 65 ∧ later.frame.words.length ≤ 65 ∧
      let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
      (∀ t ≤ 2, Kernel.actionAt world aug Lock.start t = Kernel.actionAt world base Lock.start t) ∧
      Kernel.perceptAt world base Lock.start 2 = paid ∧
      Kernel.perceptAt world aug Lock.start 2 = paid ∧
      Kernel.actionAt world base Lock.start 3 = rungExplorer.actionAt 1 ∧
      Kernel.actionAt world aug Lock.start 3 = rungExplorer.actionAt 0 ∧
      Kernel.actionAt world aug Lock.start 3 ≠ Kernel.actionAt world base Lock.start 3 ∧
      Kernel.actionAt world aug Lock.start 3 ≠ rungExplorer.actionAt 3 ∧
      (∀ t ≤ 3, extraSlot ∉ (laidAt init world Lock.start t).features.indices) ∧
      numerical32 (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start
          3)).learners.get (rungExplorer.actionAt 0)).state.weights.get extraSlot).value =
        numerical32 (freshChain .discounted 1) ∧
      numerical32 tieWindow <
        numerical32 (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start
          3)).learners.get (rungExplorer.actionAt 0)).state.weights.get extraSlot).value ∧
      (∀ row, row ≠ rungExplorer.actionAt 0 →
        (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start
          3)).learners.get row).state.weights.get extraSlot).value.isZero = true) ∧
      ((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start 3)).snapshot
        (laidAt init world Lock.start 3).features declaredRate).candidates =
          [rungExplorer.actionAt 1] ∧
      ((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start 3)).snapshot
        (Features.insert (laidAt init world Lock.start 3).features extraSlot)
        declaredRate).candidates = [rungExplorer.actionAt 0] := by
  dsimp only
  rw [AgentConstruction.initial_agent]
  let init := Agent.initial Grid.interface (rungConstruction planning).profile
    (rungConstruction planning).config .discounted (rungConstruction planning).dimension planning
  let base := executedAgent init
  let extraSlot := rungExtraSlot planning
  let aug := augmentedAgent init true (rewardPulseSlot extraSlot)
  let bank0 := init.control.runtime.lifecycle.representation.bank
  let k :=
    (encode (rungConstruction planning).dimension bank0 initialFeedbackWords symbols).indices.length
  have hkGe : 67 ≤ k := by
    simpa [k] using rung_feedback_slots_ge_67 planning bank0 [] symbols
  have hkLe : k ≤ 600 := by
    have hLen :=
      encode_length (rungConstruction planning).dimension bank0 initialFeedbackWords symbols
    have hT : (rungConstruction planning).config.tilings.toNat = 8 := by cases planning <;> rfl
    have hU : (rungConstruction planning).config.units.count = 512 := by cases planning <;> rfl
    have hW : initialFeedbackWords.length = 11 := initialFeedbackWords_length
    rw [hT, hU, hW] at hLen
    exact Nat.le_trans hLen (by decide)
  obtain ⟨p, q, hpq, hq65, hBaseIneq, hAugIneq⟩ := balance_exists k (by omega) hkLe
  have hWordsLe : ∀ n ≤ 65, (selectedPool.take n).length ≤ Grid.interface.words := fun n hn => by
    have hLen : (selectedPool.take n).length = n := by
      rw [List.length_take, pool_basic_facts.1]; omega
    rw [hLen]
    change n ≤ Grid.wordBound + Grid.seatWords
    have hBd : 65 ≤ Grid.wordBound + Grid.seatWords := by decide
    omega
  have hWordsClear : ∀ n, ∀ w ∈ selectedPool.take n, Grid.interface.reserved w.channel = false :=
    fun n w hw => selectedPool_word_clear w (List.mem_of_mem_take hw)
  let shown := makePercept (selectedPool.take q) (hWordsLe q hq65) (hWordsClear q) symbols .zero
  let later := makePercept (selectedPool.take p) (hWordsLe p (by omega)) (hWordsClear p) symbols
    .zero
  let paid := makePercept (selectedPool.take p) (hWordsLe p (by omega)) (hWordsClear p) symbols .one
  have hShownLen : shown.frame.words.length ≤ 65 := by
    change (selectedPool.take q).length ≤ 65
    rw [List.length_take, pool_basic_facts.1]; omega
  have hLaterLen : later.frame.words.length ≤ 65 := by
    change (selectedPool.take p).length ≤ 65
    rw [List.length_take, pool_basic_facts.1]; omega
  refine ⟨shown, later, paid, rfl, rfl, rfl, rfl, rfl, hShownLen, hLaterLen, ?_⟩
  let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
  obtain ⟨shows, next, ended, back⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 0 rfl
  obtain ⟨showsNext, -, -, -⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 3 back
  have opens : Kernel.actionAt world base Lock.start 0 = rungExplorer.actionAt 0 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 0
      (fun e he => absurd he (Nat.not_lt_zero e))
  have turns : Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 1
      (fun e he => by
        obtain rfl : e = 0 := by omega
        rw [shows]
        change Binary32.zero.isZero = true
        decide)
  have paidAt : Kernel.perceptAt world base Lock.start 2 = paid := by
    change world.percept (Kernel.stateAt world base Lock.start 2) = paid
    rw [ended]
    change world.percept (Lock.done (decide (Kernel.actionAt world base Lock.start 0 =
        rungExplorer.actionAt 0) &&
      decide (Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1))) = paid
    rw [opens, turns, decide_eq_true rfl, decide_eq_true rfl]
    rfl
  have hSil : ∀ e < 2, (Kernel.perceptAt world base Lock.start e).reward = .zero ∧
      ZeroCumulants (Kernel.perceptAt world base Lock.start e).frame.signals := fun e he => by
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · rw [shows]; exact ⟨rfl, zeroSignals_zero _⟩
    · rw [next]; exact ⟨rfl, zeroSignals_zero _⟩
  have hSameAct012 : ∀ t ≤ 2,
      Kernel.actionAt world aug Lock.start t = Kernel.actionAt world base Lock.start t :=
        fun t ht => by
    have hA := (aug_quiet_prefix (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial world Lock.start t
      (fun e he => by rw [(hSil e (by omega)).1]; decide)).2.2.2
    have hB := cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start t
      (fun e he => by rw [(hSil e (by omega)).1]; decide)
    exact hA.trans hB.symm
  have hAugPercept : ∀ t ≤ 2,
      Kernel.perceptAt world aug Lock.start t = Kernel.perceptAt world base Lock.start t :=
        fun t ht =>
    congrArg world.percept (aug_quiet_prefix (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial world Lock.start t
      (fun e he => by rw [(hSil e (by omega)).1]; decide)).1
  have hPaidAug : Kernel.perceptAt world aug Lock.start 2 = paid :=
    (hAugPercept 2 le_rfl).trans paidAt
  have hMemBool :
      (Kernel.memoryAt world aug Lock.start 0).2 = true ∧
      (Kernel.memoryAt world aug Lock.start 1).2 = false ∧
      (Kernel.memoryAt world aug Lock.start 2).2 = false ∧
      (Kernel.memoryAt world aug Lock.start 3).2 = true := by
    have h0 : (Kernel.memoryAt world aug Lock.start 0).2 = true := rfl
    have h1 : (Kernel.memoryAt world aug Lock.start 1).2 = false := by
      change (!(Kernel.perceptAt world aug Lock.start 0).reward.isZero) = false
      rw [hAugPercept 0 (by omega), shows]
      change (!Binary32.zero.isZero) = false
      decide
    have h2 : (Kernel.memoryAt world aug Lock.start 2).2 = false := by
      change (!(Kernel.perceptAt world aug Lock.start 1).reward.isZero) = false
      rw [hAugPercept 1 (by omega), next]
      change (!Binary32.zero.isZero) = false
      decide
    have h3 : (Kernel.memoryAt world aug Lock.start 3).2 = true := by
      change (!(Kernel.perceptAt world aug Lock.start 2).reward.isZero) = true
      rw [hPaidAug]
      change (!Binary32.one.isZero) = true
      decide
    exact ⟨h0, h1, h2, h3⟩
  have hExtraAt :
      augExtraAt init true (rewardPulseSlot extraSlot) world Lock.start 0 = some extraSlot ∧
      augExtraAt init true (rewardPulseSlot extraSlot) world Lock.start 1 = none ∧
      augExtraAt init true (rewardPulseSlot extraSlot) world Lock.start 2 = none ∧
      augExtraAt init true (rewardPulseSlot extraSlot) world Lock.start 3 = some extraSlot := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold augExtraAt; rw [hMemBool.1]; rfl
    · unfold augExtraAt; rw [hMemBool.2.1]; rfl
    · unfold augExtraAt; rw [hMemBool.2.2.1]; rfl
    · unfold augExtraAt; rw [hMemBool.2.2.2]; rfl
  have hBaseFrames : ∀ t ≤ 3,
      augBaseFrameAt init true (rewardPulseSlot extraSlot) world Lock.start t =
        (laidAt init world Lock.start t).features :=
    aug_same_base_frames (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial
      agent_initial_exactZeroDemons rfl world Lock.start 2
      (by change 0 + 2 < 1000; decide) hSil
  have hBaseDem : ∀ t ≤ 3,
      (Kernel.memoryAt world base Lock.start t).control.runtime.references.demonPredictions =
        PredictionCache.initial Grid.interface.layout ∧
      (Kernel.memoryAt world base Lock.start t).control.runtime.lifecycle.representation.bank =
        bank0 := by
    have hNone := fun t (ht : t ≤ 2) =>
      aug_zero_demons_prefix (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl rfl init ()
        (fun _ _ _ => (none, ())) Quiet.initial
        agent_initial_exactZeroDemons rfl world Lock.start t
        (by change 0 + t ≤ 1000; omega) (fun e he => hSil e (by omega))
    intro t ht
    rw [← (augmentedAgent_none_loop init world Lock.start t).2.1]
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · exact ⟨(hNone t (by omega)).2.1, (hNone t (by omega)).2.2⟩
    · have hPaid := hNone 2 le_rfl
      have hClock := aug_loop_clock (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl init ()
        (fun _ _ _ => (none, ())) world Lock.start 2
      have hD := actWithSlot_young_demons
        (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
        (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
        none (by
          change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
          change _ ≤ 0 + 2 at hClock
          omega)
      have hB := actWithSlot_young_bank
        (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
        (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
        none (by
          change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
          change _ ≤ 0 + 2 at hClock
          omega)
      change (augAgentAt init () (fun _ _ _ =>
        (none, ())) world Lock.start 3).control.runtime.references.demonPredictions = _ ∧
        (augAgentAt init () (fun _ _ _ =>
          (none, ())) world Lock.start 3).control.runtime.lifecycle.representation.bank = _
      rw [(aug_step_eq init () (fun _ _ _ => (none, ())) world Lock.start 2).1]
      exact ⟨hD.1.trans (exactZeroDemons_step_predictions _ _ _ hPaid.1), hB.trans hPaid.2.2⟩
  let encQ := encode (rungConstruction planning).dimension bank0
    (selectedPool.take q ++ initialFeedbackWords) symbols
  let encP := encode (rungConstruction planning).dimension bank0
    (selectedPool.take p ++ initialFeedbackWords) symbols
  have hLaidEq :
      (laidAt init world Lock.start 0).features = encQ ∧
      (laidAt init world Lock.start 1).features = encP ∧
      (laidAt init world Lock.start 2).features = encP ∧
      (laidAt init world Lock.start 3).features = encQ := by
    have hGen : ∀ t ≤ 3,
        (laidAt init world Lock.start t).features =
          encode (rungConstruction planning).dimension bank0
            ((Kernel.perceptAt world base Lock.start t).frame.words ++ initialFeedbackWords)
            (Kernel.perceptAt world base Lock.start t).frame.symbols := fun t ht => by
      rw [laidAt_features_eq init world Lock.start t,
        ((Kernel.memoryAt world base Lock.start t).advanceClock.frame _).fresh, Agent.words_def]
      simp only [Agent.advanceClock, Lifecycle.advance_bank]
      change encode (rungConstruction planning).dimension
        (Kernel.memoryAt world base Lock.start t).control.runtime.lifecycle.representation.bank
        ((Kernel.perceptAt world base Lock.start t).frame.words ++
          feedbackWords Grid.interface.feedback Grid.interface.layout
            (Kernel.memoryAt world base Lock.start
              t).control.runtime.references.demonPredictions.words 0)
        (Kernel.perceptAt world base Lock.start t).frame.symbols = _
      rw [(hBaseDem t ht).2, (hBaseDem t ht).1, initial_feedback_words_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hGen 0 (by omega), shows]; rfl
    · rw [hGen 1 (by omega), next]; rfl
    · rw [hGen 2 (by omega), paidAt]; rfl
    · rw [hGen 3 (by omega), showsNext]; rfl
  have hEncQLen := encode_take_length planning bank0 symbols q (by omega)
  have hEncPLen := encode_take_length planning bank0 symbols p (by omega)
  have hSubPQ : ∀ s ∈ encP.indices, s ∈ encQ.indices := by
    intro s hs
    rw [encode_membership] at hs ⊢
    rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hs ⊢
    rcases List.mem_append.mp hs with hT | hI
    · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨w, ?_, rfl⟩⟩)
      rcases List.mem_append.mp hw with hTake | hFb
      · exact List.mem_append_left _ (take_prefix_sub p q hpq w hTake)
      · exact List.mem_append_right _ hFb
    · exact List.mem_append_right _ hI
  have hSharedQP : shared encQ encP = k + 8 * p := by
    have hLe1 : shared encQ encP ≤ encP.indices.length := by
      unfold shared
      rw [List.countP_eq_length_filter]
      exact nodup_subset_length _ _ (encQ.nodup.filter _) fun s hs =>
        of_decide_eq_true (List.mem_filter.mp hs).2
    have hLe2 : encP.indices.length ≤ shared encQ encP := by
      unfold shared
      rw [List.countP_eq_length_filter]
      exact nodup_subset_length _ _ encP.nodup fun s hs =>
        List.mem_filter.mpr ⟨hSubPQ s hs, decide_eq_true hs⟩
    have hPLen : encP.indices.length = k + 8 * p := hEncPLen.1
    omega
  have hSharedQQ : shared encQ encQ = k + 8 * q := by
    rw [shared_self]
    exact hEncQLen.1
  have hFreshSlot : ∀ t ≤ 3, extraSlot ∉ (laidAt init world Lock.start t).features.indices := by
    intro t ht
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · rw [hLaidEq.1]; exact hEncQLen.2
    · rw [hLaidEq.2.1]; exact hEncPLen.2
    · rw [hLaidEq.2.2.1]; exact hEncPLen.2
    · rw [hLaidEq.2.2.2]; exact hEncQLen.2
  have hFitsBase : ∀ t ≤ 3,
      (laidAt init world Lock.start t).features.indices.length ≤ 1998 := by
    have hQLen : encQ.indices.length = k + 8 * q := hEncQLen.1
    have hPLen : encP.indices.length = k + 8 * p := hEncPLen.1
    intro t ht
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · rw [hLaidEq.1]; omega
    · rw [hLaidEq.2.1]; omega
    · rw [hLaidEq.2.2.1]; omega
    · rw [hLaidEq.2.2.2]; omega
  have hFitsAug : ∀ t ≤ 3,
      (augActiveAt init true (rewardPulseSlot extraSlot) world Lock.start t).indices.length ≤
        1999 := fun t ht => by
    unfold augActiveAt
    have h1 := insertOpt_length
      (augBaseFrameAt init true (rewardPulseSlot extraSlot) world Lock.start t)
      (augExtraAt init true (rewardPulseSlot extraSlot) world Lock.start t)
    rw [hBaseFrames t ht] at h1 ⊢
    have h2 := hFitsBase t ht
    omega
  have hAugActEq :
      augActiveAt init true (rewardPulseSlot extraSlot) world Lock.start 0 =
        Features.insert encQ extraSlot ∧
      augActiveAt init true (rewardPulseSlot extraSlot) world Lock.start 1 = encP ∧
      augActiveAt init true (rewardPulseSlot extraSlot) world Lock.start 3 =
        Features.insert encQ extraSlot := by
    refine ⟨?_, ?_, ?_⟩
    · unfold augActiveAt; rw [hBaseFrames 0 (by omega), hExtraAt.1, hLaidEq.1]; rfl
    · unfold augActiveAt; rw [hBaseFrames 1 (by omega), hExtraAt.2.1, hLaidEq.2.1]; rfl
    · unfold augActiveAt; rw [hBaseFrames 3 (by omega), hExtraAt.2.2.2, hLaidEq.2.2.2]; rfl
  have hDistinct : ∀ o1 o2, o1 < 2 → o2 < 2 → o1 ≠ o2 →
      rungExplorer.actionAt o1 ≠ rungExplorer.actionAt o2 :=
    fun o1 o2 h1 h2 hne => rung_early_distinct o1 o2 (by omega) (by omega) hne
  have hBaseDistinct : ∀ o1 o2, o1 < 2 → o2 < 2 → o1 ≠ o2 →
      Kernel.actionAt world base Lock.start o1 ≠ Kernel.actionAt world base Lock.start o2 := by
    intro o1 o2 h1 h2 hne
    have hA1 : Kernel.actionAt world base Lock.start o1 = rungExplorer.actionAt o1 :=
      cold_actions (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start o1
        (fun e he => by rw [(hSil e (by omega)).1]; decide)
    have hA2 : Kernel.actionAt world base Lock.start o2 = rungExplorer.actionAt o2 :=
      cold_actions (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start o2
        (fun e he => by rw [(hSil e (by omega)).1]; decide)
    rw [hA1, hA2]
    exact hDistinct o1 o2 h1 h2 hne
  have hCalm := rung_calm 3 (by omega) (by omega)
  have hBase3 : Kernel.actionAt world base Lock.start 3 = rungExplorer.actionAt 1 := by
    have hCh := first_choice_leading (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init Quiet.initial
      initCtrlQuiet world Lock.start 1 (by omega) (by change 0 + 2 < 1000; decide)
      (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)
      (fun e he => Nat.le_trans (hFitsBase e (by omega)) (by omega))
      (Nat.le_trans (hFitsBase 3 le_rfl) (by omega)) hBaseDistinct 1 le_rfl
      (by
        rw [Nat.sub_self, hLaidEq.2.2.2, hLaidEq.2.1, hSharedQP]
        exact own_alone 0 (k + 8 * p) (by omega) (by omega))
      (fun other hle hne => by
        obtain rfl : other = 0 := by omega
        rw [Nat.sub_self, show 1 - 0 = 1 by decide, hLaidEq.2.2.2, hLaidEq.2.1, hLaidEq.1,
          hSharedQP, hSharedQQ]
        exact leads_base_of_nat hBaseIneq)
      (by rw [rung_explorer_initial planning]; exact hCalm.1)
      (by rw [rung_explorer_initial planning]; exact hCalm.2)
    exact hCh.trans turns
  have hAugCand3 :
      (tracePolicy (controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start 2))
        (Features.insert encQ extraSlot) declaredRate).candidates = [rungExplorer.actionAt 0] := by
    have hLead := (aug_leading_candidate (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 1 (by omega)
      (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
      (fun e he => hFitsAug e (by omega))
      (by rw [rung_explorer_initial planning]; exact hDistinct)
      (Features.insert encQ extraSlot) (by rw [← hAugActEq.2.2]; exact hFitsAug 3 le_rfl)
      0 (by omega)
      (by
        rw [show 1 - 0 = 1 by decide, hAugActEq.1,
          shared_insert_fresh_both encQ encQ extraSlot hEncQLen.2, hSharedQQ]
        exact own_alone 1 (k + 8 * q + 1) (by omega) (by omega))
      (fun other hle hne => by
        obtain rfl : other = 1 := by omega
        rw [show 1 - 0 = 1 by decide, Nat.sub_self, hAugActEq.1, hAugActEq.2.1,
          shared_insert_fresh_both encQ encQ extraSlot hEncQLen.2,
          shared_insert_fresh_left encQ encP extraSlot hEncQLen.2 hEncPLen.2,
          hSharedQQ, hSharedQP]
        exact leads_aug_of_nat (d := 1) le_rfl hAugIneq)
      declaredRate).1
    rw [rung_explorer_initial planning] at hLead
    exact hLead
  have hAug3 : Kernel.actionAt world aug Lock.start 3 = rungExplorer.actionAt 0 := by
    have hCh := aug_first_choice (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)
      (fun e he => hFitsAug e (by omega)) (hFitsAug 3 le_rfl)
    rw [rung_explorer_initial planning, hAugActEq.2.2] at hCh
    let pol := tracePolicy
      (controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start 2))
      (Features.insert encQ extraSlot) declaredRate
    have hGr := Explorer.stepOver_greedy (rungExplorer.after 3) pol hCalm.1 hCalm.2
    rw [hCh]
    change ((rungExplorer.after 3).stepOver pol).1 = _
    rw [hGr]
    have hSup := greedy_support pol
      (beginExploration Grid.interface.actions pol.epsilon (rungExplorer.after 3).rng).2
    rw [hAugCand3] at hSup
    simpa using hSup
  have hCtrl2 := aug_loop_quiet (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
    (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 2
    (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
    (fun e he => hFitsAug e (by omega))
  have hFresh0 := aug_loop_fresh (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
    (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 0 1 (by omega)
    (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
    (fun e he => hFitsAug e (by omega))
    (fun o ho hne _ => by
      rw [rung_explorer_initial planning]
      exact hDistinct o 0 (by omega) (by omega) hne)
  rw [rung_explorer_initial planning] at hFresh0
  have hFresh1 := aug_loop_fresh (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
    (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 1 0 (by omega)
    (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
    (fun e he => hFitsAug e (by omega))
    (fun o ho hne _ => by
      rw [rung_explorer_initial planning]
      exact hDistinct o 1 (by omega) (by omega) hne)
  rw [rung_explorer_initial planning] at hFresh1
  have hWeight0 : numerical32 (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world
      Lock.start 3)).learners.get (rungExplorer.actionAt 0)).state.weights.get extraSlot).value =
      numerical32 (freshChain .discounted 1) := by
    have hW := aug_first_reward_weights (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)
      (fun e he => hFitsAug e (by omega)) (rungExplorer.actionAt 0) extraSlot
    have hMem0 : extraSlot ∈ (augActiveAt init true (rewardPulseSlot extraSlot) world Lock.start
        0).indices := by
      rw [hAugActEq.1, mem_insert]
      exact Or.inr rfl
    have hZ := (hFresh0.1 extraSlot hMem0).2
    rw [slotOf_z] at hZ
    exact hW.trans (congrArg numerical32 hZ)
  have hAboveTie : numerical32 tieWindow <
      numerical32 (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start
        3)).learners.get (rungExplorer.actionAt 0)).state.weights.get extraSlot).value := by
    rw [hWeight0, fresh_one_value, tie_value]
    norm_num
  have hOtherZero : ∀ row, row ≠ rungExplorer.actionAt 0 →
      (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start
        3)).learners.get row).state.weights.get extraSlot).value.isZero = true := by
    intro row hne
    have hW := aug_first_reward_weights (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)
      (fun e he => hFitsAug e (by omega)) row extraSlot
    have hNotElig : extraSlot ∉ ((controlOf (augAgentAt init true (rewardPulseSlot extraSlot)
        world Lock.start 2)).learners.get row).state.transient.eligible := by
      by_cases h1 : row = rungExplorer.actionAt 1
      · subst h1
        exact hFresh1.2 extraSlot (by rw [hAugActEq.2.1]; exact hEncPLen.2)
      · refine (ctrlQuiet_dormant hCtrl2 row extraSlot ?_).1
        intro step member lays
        rw [List.length_map, List.length_range'] at member
        obtain ⟨idx, bound, same⟩ := List.mem_iff_getElem.mp member
        rw [List.length_drop, List.length_map, List.length_range'] at bound
        rw [List.getElem_drop, List.getElem_map, List.getElem_range'] at same
        have hPos : 0 + 1 * (2 - creditReach .discounted + idx) = idx := by
          change 0 + 1 * (2 - 119 + idx) = idx; omega
        rw [hPos] at same
        subst same
        have hIdxLt : idx < 2 := by change idx < 2 - (2 - 119) at bound; omega
        have hAct := (aug_quiet_prefix (profile := (rungConstruction planning).profile)
          (config := (rungConstruction planning).config)
          (dimension := (rungConstruction planning).dimension) rfl rfl init true
          (rewardPulseSlot extraSlot) Quiet.initial world Lock.start idx
          (fun e he => by rw [(hSil e (by omega)).1]; decide)).2.2.2
        have hRowEq : rungExplorer.actionAt idx = row := hAct.symm.trans lays.1
        obtain rfl | rfl : idx = 0 ∨ idx = 1 := by omega
        · exact hne hRowEq.symm
        · exact h1 hRowEq.symm
    have hZ0 : (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start
        2)).learners.get row).state.transient.z.get extraSlot).value = .zero :=
      CurrentLearner.registers_zero_trace _ extraSlot (row_supported _ row extraSlot hNotElig)
    rw [hZ0, zero_value] at hW
    have hFin := (CurrentPrediction.weight_numerical_bound
      ((rungConstruction planning).criterion.config .control).rule
      (((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start
        3)).learners.get row).state.weights.get extraSlot)).1
    exact isZero_of_numerical32_zero _ hFin hW
  have hSnapWithout :
      ((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start 3)).snapshot
        (laidAt init world Lock.start 3).features declaredRate).candidates =
          [rungExplorer.actionAt 1] := by
    have hCand := reward_candidates hCtrl2
      (augActiveAt init true (rewardPulseSlot extraSlot) world Lock.start 2)
      (Kernel.actionAt world aug Lock.start 2) (laidAt init world Lock.start 3).features
      (Nat.le_trans (hFitsBase 3 le_rfl) (by omega)) declaredRate
    rw [← aug_loop_paid (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)] at hCand
    rw [hCand, hLaidEq.2.2.2]
    have hLead := (aug_leading_candidate (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial initCtrlQuiet world Lock.start 1 (by omega)
      (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
      (fun e he => hFitsAug e (by omega))
      (by rw [rung_explorer_initial planning]; exact hDistinct) encQ
      (Nat.le_trans (hLaidEq.2.2.2 ▸ hFitsBase 3 le_rfl) (by omega)) 1 le_rfl
      (by
        rw [Nat.sub_self, hAugActEq.2.1, hSharedQP]
        exact own_alone 0 (k + 8 * p) (by omega) (by omega))
      (fun other hle hne => by
        obtain rfl : other = 0 := by omega
        rw [Nat.sub_self, show 1 - 0 = 1 by decide, hAugActEq.2.1, hAugActEq.1, hSharedQP]
        have hSh : shared encQ (Features.insert encQ extraSlot) = k + 8 * q := by
          unfold shared
          have hEq : encQ.indices.countP
              (fun s => decide (s ∈ (Features.insert encQ extraSlot).indices)) =
              encQ.indices.countP (fun s => decide (s ∈ encQ.indices)) := by
            apply List.countP_congr
            intro s hs
            have hne' : s ≠ extraSlot := fun heq => hEncQLen.2 (by subst heq; exact hs)
            simp [mem_insert, hne']
          rw [hEq]
          exact hSharedQQ
        rw [hSh]
        exact leads_base_of_nat hBaseIneq)
      declaredRate).1
    rw [rung_explorer_initial planning] at hLead
    exact hLead
  have hSnapWith :
      ((controlOf (augAgentAt init true (rewardPulseSlot extraSlot) world Lock.start 3)).snapshot
        (Features.insert (laidAt init world Lock.start 3).features extraSlot)
        declaredRate).candidates = [rungExplorer.actionAt 0] := by
    have hCand := reward_candidates hCtrl2
      (augActiveAt init true (rewardPulseSlot extraSlot) world Lock.start 2)
      (Kernel.actionAt world aug Lock.start 2)
      (Features.insert (laidAt init world Lock.start 3).features extraSlot)
      (by rw [hLaidEq.2.2.2, ← hAugActEq.2.2]; exact hFitsAug 3 le_rfl) declaredRate
    rw [← aug_loop_paid (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseSlot extraSlot) Quiet.initial world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)] at hCand
    rw [hCand, hLaidEq.2.2.2]
    exact hAugCand3
  have hNe3 : rungExplorer.actionAt 0 ≠ rungExplorer.actionAt 3 := by
    intro hSame
    have hC0 := CurrentConcealedTargetRungFirstVisit.first_actions 0 (by omega)
    have hC3 := CurrentConcealedTargetRungFirstVisit.first_actions 3 (by omega)
    rw [hSame] at hC0
    have hEq := hC0.symm.trans hC3
    revert hEq
    decide
  refine ⟨hSameAct012, paidAt, hPaidAug, hBase3, hAug3, ?_, ?_, hFreshSlot, hWeight0, hAboveTie,
    hOtherZero, hSnapWithout, hSnapWith⟩
  · change Kernel.actionAt world aug Lock.start 3 ≠ Kernel.actionAt world base Lock.start 3
    rw [hAug3, hBase3]
    exact hDistinct 0 1 (by omega) (by omega) (by omega)
  · change Kernel.actionAt world aug Lock.start 3 ≠ rungExplorer.actionAt 3
    rw [hAug3]
    exact hNe3

private theorem paid_weight_eq_z {criterion : Criterion} {dim : Dimension} {actions : Nat}
    {history : List (Laid dim actions)}
    {c2 c3 : Features.Controller (criterion.config .control) dim actions}
    {features : ActiveSet dim} {action : Features.Action actions}
    (hStep : c3 = (c2.step features action .one).1)
    (hQuiet : CtrlQuiet criterion c2 history) (row : Features.Action actions)
    (slot : FeatIdx dim) :
    numerical32 ((c3.learners.get row).state.weights.get slot).value =
      numerical32 ((c2.learners.get row).state.transient.z.get slot).value := by
  rw [hStep, ← slotOf_z]
  exact reward_writes_traces hQuiet features action row slot

theorem single_word_refutation (planning : PlanningSelection) (symbols : Patch Host.patchShape) :
    let init := (rungConstruction planning).initial.agent
    let base := executedAgent init
    let aug := wordAugmentedAgent init true (rewardPulseWord rungExtraWord)
    ∃ shown later paid : Percept Grid.interface,
      shown.reward = .zero ∧ later.reward = .zero ∧ paid.reward = .one ∧
      shown.frame.symbols = symbols ∧ later.frame.symbols = symbols ∧
      shown.frame.words.length ≤ 65 ∧ later.frame.words.length ≤ 65 ∧
      let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
      (∀ t ≤ 2, Kernel.actionAt world aug Lock.start t = Kernel.actionAt world base Lock.start t) ∧
      Kernel.perceptAt world base Lock.start 2 = paid ∧
      Kernel.perceptAt world aug Lock.start 2 = paid ∧
      Kernel.actionAt world base Lock.start 3 = rungExplorer.actionAt 1 ∧
      Kernel.actionAt world aug Lock.start 3 = rungExplorer.actionAt 0 ∧
      Kernel.actionAt world aug Lock.start 3 ≠ Kernel.actionAt world base Lock.start 3 ∧
      Kernel.actionAt world aug Lock.start 3 ≠ rungExplorer.actionAt 3 ∧
      (∀ t < 8,
        let slot := FeatIdx.fromHash (rungConstruction planning).dimension
          (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
            rungExtraWord.channel rungExtraWord.value)
        slot ∉ (laidAt init world Lock.start 3).features.indices ∧
        numerical32 (((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world
            Lock.start 3)).learners.get (rungExplorer.actionAt 0)).state.weights.get slot).value =
          numerical32 (freshChain .discounted 1) ∧
        (∀ row, row ≠ rungExplorer.actionAt 0 →
          (((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
            3)).learners.get row).state.weights.get slot).value.isZero = true)) ∧
      ((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
        3)).snapshot (laidAt init world Lock.start 3).features declaredRate).candidates =
          [rungExplorer.actionAt 1] ∧
      ((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
        3)).snapshot (wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 3)
        declaredRate).candidates = [rungExplorer.actionAt 0] := by
  dsimp only
  rw [AgentConstruction.initial_agent]
  let init := Agent.initial Grid.interface (rungConstruction planning).profile
    (rungConstruction planning).config .discounted (rungConstruction planning).dimension planning
  let base := executedAgent init
  let aug := wordAugmentedAgent init true (rewardPulseWord rungExtraWord)
  let bank0 := init.control.runtime.lifecycle.representation.bank
  let k :=
    (encode (rungConstruction planning).dimension bank0 initialFeedbackWords symbols).indices.length
  have hkGe : 67 ≤ k := by
    simpa [k] using rung_feedback_slots_ge_67 planning bank0 [] symbols
  have hkLe : k ≤ 600 := by
    have hLen :=
      encode_length (rungConstruction planning).dimension bank0 initialFeedbackWords symbols
    have hT : (rungConstruction planning).config.tilings.toNat = 8 := by cases planning <;> rfl
    have hU : (rungConstruction planning).config.units.count = 512 := by cases planning <;> rfl
    have hW : initialFeedbackWords.length = 11 := initialFeedbackWords_length
    rw [hT, hU, hW] at hLen
    exact Nat.le_trans hLen (by decide)
  obtain ⟨p, q, hpq, hq65, hBaseIneq, hAugIneq⟩ := balance_exists k (by omega) hkLe
  have hWordsLe : ∀ n ≤ 65, (selectedPool.take n).length ≤ Grid.interface.words := fun n hn => by
    have hLen : (selectedPool.take n).length = n := by
      rw [List.length_take, pool_basic_facts.1]; omega
    rw [hLen]
    change n ≤ Grid.wordBound + Grid.seatWords
    have hBd : 65 ≤ Grid.wordBound + Grid.seatWords := by decide
    omega
  have hWordsClear : ∀ n, ∀ w ∈ selectedPool.take n, Grid.interface.reserved w.channel = false :=
    fun n w hw => selectedPool_word_clear w (List.mem_of_mem_take hw)
  have hExtraWordMem : rungExtraWord ∈ selectedPool := by
    unfold rungExtraWord
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pool_basic_facts.1]; omega)]
    exact List.getElem_mem _
  have hExtraWordClear : Grid.interface.reserved rungExtraWord.channel = false :=
    selectedPool_word_clear rungExtraWord hExtraWordMem
  let shown := makePercept (selectedPool.take q) (hWordsLe q hq65) (hWordsClear q) symbols .zero
  let later := makePercept (selectedPool.take p) (hWordsLe p (by omega)) (hWordsClear p) symbols
    .zero
  let paid := makePercept (selectedPool.take p) (hWordsLe p (by omega)) (hWordsClear p) symbols .one
  have hShownLen : shown.frame.words.length ≤ 65 := by
    change (selectedPool.take q).length ≤ 65
    rw [List.length_take, pool_basic_facts.1]; omega
  have hLaterLen : later.frame.words.length ≤ 65 := by
    change (selectedPool.take p).length ≤ 65
    rw [List.length_take, pool_basic_facts.1]; omega
  refine ⟨shown, later, paid, rfl, rfl, rfl, rfl, rfl, hShownLen, hLaterLen, ?_⟩
  let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
  obtain ⟨shows, next, ended, back⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 0 rfl
  obtain ⟨showsNext, -, -, -⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid base 3 back
  have opens : Kernel.actionAt world base Lock.start 0 = rungExplorer.actionAt 0 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 0
      (fun e he => absurd he (Nat.not_lt_zero e))
  have turns : Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 1
      (fun e he => by
        obtain rfl : e = 0 := by omega
        rw [shows]
        change Binary32.zero.isZero = true
        decide)
  have paidAt : Kernel.perceptAt world base Lock.start 2 = paid := by
    change world.percept (Kernel.stateAt world base Lock.start 2) = paid
    rw [ended]
    change world.percept (Lock.done (decide (Kernel.actionAt world base Lock.start 0 =
        rungExplorer.actionAt 0) &&
      decide (Kernel.actionAt world base Lock.start 1 = rungExplorer.actionAt 1))) = paid
    rw [opens, turns, decide_eq_true rfl, decide_eq_true rfl]
    rfl
  have hSil : ∀ e < 2, (Kernel.perceptAt world base Lock.start e).reward = .zero ∧
      ZeroCumulants (Kernel.perceptAt world base Lock.start e).frame.signals := fun e he => by
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · rw [shows]; exact ⟨rfl, zeroSignals_zero _⟩
    · rw [next]; exact ⟨rfl, zeroSignals_zero _⟩
  have hSameAct012 : ∀ t ≤ 2,
      Kernel.actionAt world aug Lock.start t = Kernel.actionAt world base Lock.start t :=
        fun t ht => by
    have hA := (word_quiet_prefix (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial world Lock.start t
      (fun e he => by rw [(hSil e (by omega)).1]; decide)).2.2.2
    have hB := cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start t
      (fun e he => by rw [(hSil e (by omega)).1]; decide)
    exact hA.trans hB.symm
  have hAugPercept : ∀ t ≤ 2,
      Kernel.perceptAt world aug Lock.start t = Kernel.perceptAt world base Lock.start t :=
        fun t ht =>
    congrArg world.percept (word_quiet_prefix (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial world Lock.start t
      (fun e he => by rw [(hSil e (by omega)).1]; decide)).1
  have hPaidAug : Kernel.perceptAt world aug Lock.start 2 = paid :=
    (hAugPercept 2 le_rfl).trans paidAt
  have hAugState3 : Kernel.stateAt world aug Lock.start 3 =
    Kernel.stateAt world base Lock.start 3 := by
    have hSt2 := (word_quiet_prefix (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial world Lock.start 2
      (fun e he => by rw [(hSil e (by omega)).1]; decide)).1
    change world.step (Kernel.stateAt world aug Lock.start 2)
        (Kernel.actionAt world aug Lock.start 2) =
      world.step (Kernel.stateAt world base Lock.start 2)
        (Kernel.actionAt world base Lock.start 2)
    rw [hSt2, hSameAct012 2 le_rfl]
  have hAugPercept3 : Kernel.perceptAt world aug Lock.start 3 = shown :=
    (congrArg world.percept hAugState3).trans showsNext
  have hMemBool :
      (Kernel.memoryAt world aug Lock.start 0).2 = true ∧
      (Kernel.memoryAt world aug Lock.start 1).2 = false ∧
      (Kernel.memoryAt world aug Lock.start 2).2 = false ∧
      (Kernel.memoryAt world aug Lock.start 3).2 = true := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change (!(Kernel.perceptAt world aug Lock.start 0).reward.isZero) = false
      rw [hAugPercept 0 (by omega), shows]
      change (!Binary32.zero.isZero) = false
      decide
    · change (!(Kernel.perceptAt world aug Lock.start 1).reward.isZero) = false
      rw [hAugPercept 1 (by omega), next]
      change (!Binary32.zero.isZero) = false
      decide
    · change (!(Kernel.perceptAt world aug Lock.start 2).reward.isZero) = true
      rw [hPaidAug]
      change (!Binary32.one.isZero) = true
      decide
  have hExtendShown : (AcornVerif.LearnedState.Acorn.extend shown [rungExtraWord]).frame.words =
      selectedPool.take q ++ [rungExtraWord] := by
    unfold AcornVerif.LearnedState.Acorn.extend
    have hFits : (shown.frame.words ++ [rungExtraWord]).length ≤ Grid.interface.words ∧
        ∀ w ∈ shown.frame.words ++ [rungExtraWord], Grid.interface.reserved w.channel = false := by
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        have hBd : 66 ≤ Grid.wordBound + Grid.seatWords := by decide
        change shown.frame.words.length + 1 ≤ Grid.wordBound + Grid.seatWords
        omega
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact hWordsClear q w h1
        · obtain rfl := List.mem_singleton.mp h2
          exact hExtraWordClear
    split
    · rfl
    · rename_i hNot
      exact absurd hFits hNot
  have hWordDem : ∀ t ≤ 3,
      (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
        t).control.runtime.references.demonPredictions =
        PredictionCache.initial Grid.interface.layout ∧
      (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
        t).control.runtime.lifecycle.representation.bank =
        bank0 := by
    have hW := fun t (ht : t ≤ 2) =>
      word_zero_demons_prefix (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl rfl init true
        (rewardPulseWord rungExtraWord) Quiet.initial
        agent_initial_exactZeroDemons rfl world Lock.start t
        (by change 0 + t ≤ 1000; omega) (fun e he => hSil e (by omega))
    intro t ht
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · exact ⟨(hW t (by omega)).2.1, (hW t (by omega)).2.2⟩
    · have hW2 := hW 2 le_rfl
      have hClock := word_loop_clock (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl init true
        (rewardPulseWord rungExtraWord) world Lock.start 2
      have hD := actWithSlot_young_demons
        (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start 2) rfl
        (wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start 2) none
        (by change (wordAgentAt _ _ _ _ _ 2).clock.toNat < 1000; change _ ≤ 0 + 2 at hClock; omega)
      have hB := actWithSlot_young_bank
        (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start 2) rfl
        (wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start 2) none
        (by change (wordAgentAt _ _ _ _ _ 2).clock.toNat < 1000; change _ ≤ 0 + 2 at hClock; omega)
      rw [(word_step_eq init true (rewardPulseWord rungExtraWord) world Lock.start 2).1,
        ← actWithSlot_none]
      exact ⟨hD.1.trans (exactZeroDemons_step_predictions _ _ _ hW2.1), hB.trans hW2.2.2⟩
  have hBaseDem : ∀ t ≤ 3,
      (Kernel.memoryAt world base Lock.start t).control.runtime.references.demonPredictions =
        PredictionCache.initial Grid.interface.layout ∧
      (Kernel.memoryAt world base Lock.start t).control.runtime.lifecycle.representation.bank =
        bank0 := by
    have hNone := fun t (ht : t ≤ 2) =>
      aug_zero_demons_prefix (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl rfl init ()
        (fun _ _ _ => (none, ())) Quiet.initial
        agent_initial_exactZeroDemons rfl world Lock.start t
        (by change 0 + t ≤ 1000; omega) (fun e he => hSil e (by omega))
    intro t ht
    rw [← (augmentedAgent_none_loop init world Lock.start t).2.1]
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · exact ⟨(hNone t (by omega)).2.1, (hNone t (by omega)).2.2⟩
    · have hPaid := hNone 2 le_rfl
      have hClock := aug_loop_clock (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl init ()
        (fun _ _ _ => (none, ())) world Lock.start 2
      have hD := actWithSlot_young_demons
        (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
        (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
        none (by
          change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
          change _ ≤ 0 + 2 at hClock
          omega)
      have hB := actWithSlot_young_bank
        (augAgentAt init () (fun _ _ _ => (none, ())) world Lock.start 2) rfl
        (Kernel.perceptAt world (augmentedAgent init () (fun _ _ _ => (none, ()))) Lock.start 2)
        none (by
          change (augAgentAt _ _ _ _ _ 2).clock.toNat < 1000
          change _ ≤ 0 + 2 at hClock
          omega)
      change (augAgentAt init () (fun _ _ _ =>
        (none, ())) world Lock.start 3).control.runtime.references.demonPredictions = _ ∧
        (augAgentAt init () (fun _ _ _ =>
          (none, ())) world Lock.start 3).control.runtime.lifecycle.representation.bank = _
      rw [(aug_step_eq init () (fun _ _ _ => (none, ())) world Lock.start 2).1]
      exact ⟨hD.1.trans (exactZeroDemons_step_predictions _ _ _ hPaid.1), hB.trans hPaid.2.2⟩
  let encQ := encode (rungConstruction planning).dimension bank0
    (selectedPool.take q ++ initialFeedbackWords) symbols
  let encQExt := encode (rungConstruction planning).dimension bank0
    ((selectedPool.take q ++ [rungExtraWord]) ++ initialFeedbackWords) symbols
  let encP := encode (rungConstruction planning).dimension bank0
    (selectedPool.take p ++ initialFeedbackWords) symbols
  have hLaidEq :
      (laidAt init world Lock.start 0).features = encQ ∧
      (laidAt init world Lock.start 1).features = encP ∧
      (laidAt init world Lock.start 2).features = encP ∧
      (laidAt init world Lock.start 3).features = encQ := by
    have hGen : ∀ t ≤ 3,
        (laidAt init world Lock.start t).features =
          encode (rungConstruction planning).dimension bank0
            ((Kernel.perceptAt world base Lock.start t).frame.words ++ initialFeedbackWords)
            (Kernel.perceptAt world base Lock.start t).frame.symbols := fun t ht => by
      rw [laidAt_features_eq init world Lock.start t,
        ((Kernel.memoryAt world base Lock.start t).advanceClock.frame _).fresh, Agent.words_def]
      simp only [Agent.advanceClock, Lifecycle.advance_bank]
      change encode (rungConstruction planning).dimension
        (Kernel.memoryAt world base Lock.start t).control.runtime.lifecycle.representation.bank
        ((Kernel.perceptAt world base Lock.start t).frame.words ++
          feedbackWords Grid.interface.feedback Grid.interface.layout
            (Kernel.memoryAt world base Lock.start
              t).control.runtime.references.demonPredictions.words 0)
        (Kernel.perceptAt world base Lock.start t).frame.symbols = _
      rw [(hBaseDem t ht).2, (hBaseDem t ht).1, initial_feedback_words_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hGen 0 (by omega), shows]; rfl
    · rw [hGen 1 (by omega), next]; rfl
    · rw [hGen 2 (by omega), paidAt]; rfl
    · rw [hGen 3 (by omega), showsNext]; rfl
  have hWordActEq :
      wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 0 = encQExt ∧
      wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 1 = encP ∧
      wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 2 = encP ∧
      wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 3 = encQExt := by
    have hGen : ∀ t ≤ 3,
        wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start t =
          encode (rungConstruction planning).dimension bank0
            ((wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start
              t).frame.words ++
              initialFeedbackWords)
            (wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start
              t).frame.symbols :=
      fun t ht => by
        unfold wordActiveAt
        rw [((wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
          t).advanceClock.frame _).fresh,
          Agent.words_def]
        simp only [Agent.advanceClock, Lifecycle.advance_bank]
        change encode (rungConstruction planning).dimension
          (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
            t).control.runtime.lifecycle.representation.bank
          ((wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start t).frame.words
            ++
            feedbackWords Grid.interface.feedback Grid.interface.layout
              (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
                t).control.runtime.references.demonPredictions.words 0)
          (wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start
            t).frame.symbols = _
        rw [(hWordDem t ht).2, (hWordDem t ht).1, initial_feedback_words_eq]
    have hExtEmpty : ∀ p : Percept Grid.interface,
        AcornVerif.LearnedState.Acorn.extend p [] = p := fun p => by
      cases p with
      | mk frame reward =>
        cases frame
        unfold AcornVerif.LearnedState.Acorn.extend
        split
        · simp
        · rfl
    have hP0 : wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start 0 =
        AcornVerif.LearnedState.Acorn.extend shown [rungExtraWord] := by
      unfold wordPerceptAt wordExtraAt
      rw [hMemBool.1, hAugPercept 0 (by omega), shows]
      rfl
    have hP1 : wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start 1 =
        later := by
      unfold wordPerceptAt wordExtraAt
      rw [hMemBool.2.1, hAugPercept 1 (by omega), next]
      exact hExtEmpty later
    have hP2 : wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start 2 =
        paid := by
      unfold wordPerceptAt wordExtraAt
      rw [hMemBool.2.2.1, hPaidAug]
      exact hExtEmpty paid
    have hP3 : wordPerceptAt init true (rewardPulseWord rungExtraWord) world Lock.start 3 =
        AcornVerif.LearnedState.Acorn.extend shown [rungExtraWord] := by
      unfold wordPerceptAt wordExtraAt
      rw [hMemBool.2.2.2, hAugPercept3]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hGen 0 (by omega), hP0, hExtendShown, (extend_preserves_meta shown [rungExtraWord]).2.1]
      rfl
    · rw [hGen 1 (by omega), hP1]; rfl
    · rw [hGen 2 (by omega), hP2]; rfl
    · rw [hGen 3 (by omega), hP3, hExtendShown, (extend_preserves_meta shown [rungExtraWord]).2.1]
      rfl
  have hEncQLen := encode_take_length planning bank0 symbols q (by omega)
  have hEncPLen := encode_take_length planning bank0 symbols p (by omega)
  have hExtraFresh := extraWord_slots_fresh planning bank0 symbols q hq65
  have hSubPQ : ∀ s ∈ encP.indices, s ∈ encQ.indices := by
    intro s hs
    rw [encode_membership] at hs ⊢
    rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def] at hs ⊢
    rcases List.mem_append.mp hs with hT | hI
    · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hT
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨w, ?_, rfl⟩⟩)
      rcases List.mem_append.mp hw with hTake | hFb
      · exact List.mem_append_left _ (take_prefix_sub p q hpq w hTake)
      · exact List.mem_append_right _ hFb
    · exact List.mem_append_right _ hI
  have hSharedQP : shared encQ encP = k + 8 * p := by
    have hLe1 : shared encQ encP ≤ encP.indices.length := by
      unfold shared
      rw [List.countP_eq_length_filter]
      exact nodup_subset_length _ _ (encQ.nodup.filter _) fun s hs =>
        of_decide_eq_true (List.mem_filter.mp hs).2
    have hLe2 : encP.indices.length ≤ shared encQ encP := by
      unfold shared
      rw [List.countP_eq_length_filter]
      exact nodup_subset_length _ _ encP.nodup fun s hs =>
        List.mem_filter.mpr ⟨hSubPQ s hs, decide_eq_true hs⟩
    have hPLen : encP.indices.length = k + 8 * p := hEncPLen.1
    omega
  have hSharedExtP : shared encQExt encP = k + 8 * p := by
    have hLe1 : shared encQExt encP ≤ encP.indices.length := by
      unfold shared
      rw [List.countP_eq_length_filter]
      exact nodup_subset_length _ _ (encQExt.nodup.filter _) fun s hs =>
        of_decide_eq_true (List.mem_filter.mp hs).2
    have hLe2 : encP.indices.length ≤ shared encQExt encP := by
      unfold shared
      rw [List.countP_eq_length_filter]
      exact nodup_subset_length _ _ encP.nodup fun s hs =>
        List.mem_filter.mpr ⟨hExtraFresh.2.1 s (hSubPQ s hs), decide_eq_true hs⟩
    have hPLen : encP.indices.length = k + 8 * p := hEncPLen.1
    omega
  have hSharedQQ : shared encQ encQ = k + 8 * q := by
    rw [shared_self]; exact hEncQLen.1
  have hSharedExtExt : shared encQExt encQExt = k + 8 * q + 8 := by
    rw [shared_self, hExtraFresh.1, hEncQLen.1]
  have hSharedQExt : shared encQ encQExt = k + 8 * q := by
    have hEq : shared encQ encQExt = encQ.indices.length :=
      List.countP_eq_length.mpr fun s hs => decide_eq_true (hExtraFresh.2.1 s hs)
    rw [hEq, hEncQLen.1]
  have hQFit : encQ.indices.length ≤ 1990 :=
    Nat.le_trans (le_of_eq hEncQLen.1)
      (Nat.le_trans (Nat.add_le_add hkLe (Nat.mul_le_mul_left 8 hq65)) (by decide))
  have hPFit : encP.indices.length ≤ 1990 :=
    Nat.le_trans (le_of_eq hEncPLen.1)
      (Nat.le_trans (Nat.add_le_add hkLe (Nat.mul_le_mul_left 8 (Nat.le_trans hpq hq65)))
        (by decide))
  have hExtFit : encQExt.indices.length ≤ 1999 :=
    Nat.le_trans (le_of_eq hExtraFresh.1)
      (Nat.le_trans (Nat.add_le_add_right hQFit 8) (by decide))
  have hFitsBase : ∀ t ≤ 3,
      (laidAt init world Lock.start t).features.indices.length ≤ 1999 := by
    intro t ht
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · rw [hLaidEq.1]; exact Nat.le_trans hQFit (by decide)
    · rw [hLaidEq.2.1]; exact Nat.le_trans hPFit (by decide)
    · rw [hLaidEq.2.2.1]; exact Nat.le_trans hPFit (by decide)
    · rw [hLaidEq.2.2.2]; exact Nat.le_trans hQFit (by decide)
  have hFitsWord : ∀ t ≤ 3,
      (wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start t).indices.length ≤
        1999 := by
    intro t ht
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · rw [hWordActEq.1]; exact hExtFit
    · rw [hWordActEq.2.1]; exact Nat.le_trans hPFit (by decide)
    · rw [hWordActEq.2.2.1]; exact Nat.le_trans hPFit (by decide)
    · rw [hWordActEq.2.2.2]; exact hExtFit
  have hDistinct : ∀ o1 o2, o1 < 2 → o2 < 2 → o1 ≠ o2 →
      rungExplorer.actionAt o1 ≠ rungExplorer.actionAt o2 :=
    fun o1 o2 h1 h2 hne => rung_early_distinct o1 o2 (by omega) (by omega) hne
  have hBaseDistinct : ∀ o1 o2, o1 < 2 → o2 < 2 → o1 ≠ o2 →
      Kernel.actionAt world base Lock.start o1 ≠ Kernel.actionAt world base Lock.start o2 := by
    intro o1 o2 h1 h2 hne
    have hA1 : Kernel.actionAt world base Lock.start o1 = rungExplorer.actionAt o1 :=
      cold_actions (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start o1
        (fun e he => by rw [(hSil e (by omega)).1]; decide)
    have hA2 : Kernel.actionAt world base Lock.start o2 = rungExplorer.actionAt o2 :=
      cold_actions (profile := (rungConstruction planning).profile)
        (config := (rungConstruction planning).config)
        (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start o2
        (fun e he => by rw [(hSil e (by omega)).1]; decide)
    rw [hA1, hA2]
    exact hDistinct o1 o2 h1 h2 hne
  have hCalm := rung_calm 3 (by omega) (by omega)
  have hBase3 : Kernel.actionAt world base Lock.start 3 = rungExplorer.actionAt 1 := by
    have hCh := first_choice_leading (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init Quiet.initial
      initCtrlQuiet world Lock.start 1 (by omega) (by change 0 + 2 < 1000; decide)
      (fun e he => (hSil e he).1) (by rw [paidAt]; rfl) (fun e he => hFitsBase e (by omega))
      (hFitsBase 3 le_rfl) hBaseDistinct 1 le_rfl
      (by
        rw [Nat.sub_self, hLaidEq.2.2.2, hLaidEq.2.1, hSharedQP]
        exact own_alone 0 (k + 8 * p) (by omega) (by omega))
      (fun other hle hne => by
        obtain rfl : other = 0 := by omega
        rw [Nat.sub_self, show 1 - 0 = 1 by decide, hLaidEq.2.2.2, hLaidEq.2.1, hLaidEq.1,
          hSharedQP, hSharedQQ]
        exact leads_base_of_nat hBaseIneq)
      (by rw [rung_explorer_initial planning]; exact hCalm.1)
      (by rw [rung_explorer_initial planning]; exact hCalm.2)
    exact hCh.trans turns
  have hWordCand3 :
      (tracePolicy (controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world
        Lock.start 2)) encQExt declaredRate).candidates = [rungExplorer.actionAt 0] := by
    have hLead := (word_leading_candidate (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial initCtrlQuiet world Lock.start 1 (by omega)
      (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
      (fun e he => hFitsWord e (by omega))
      (by rw [rung_explorer_initial planning]; exact hDistinct) encQExt
      (by rw [← hWordActEq.2.2.2]; exact hFitsWord 3 le_rfl) 0 (by omega)
      (by
        rw [show 1 - 0 = 1 by decide, hWordActEq.1, hSharedExtExt]
        exact own_alone 1 (k + 8 * q + 8) (by omega) (by omega))
      (fun other hle hne => by
        obtain rfl : other = 1 := by omega
        rw [show 1 - 0 = 1 by decide, Nat.sub_self, hWordActEq.1, hWordActEq.2.1,
          hSharedExtExt, hSharedExtP]
        exact leads_aug_of_nat (d := 8) (by omega) hAugIneq)
      declaredRate).1
    rw [rung_explorer_initial planning] at hLead
    exact hLead
  have hWord3 : Kernel.actionAt world aug Lock.start 3 = rungExplorer.actionAt 0 := by
    have hCh := word_first_choice (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial initCtrlQuiet world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)
      (fun e he => hFitsWord e (by omega)) (hFitsWord 3 le_rfl)
    rw [rung_explorer_initial planning, hWordActEq.2.2.2] at hCh
    let pol := tracePolicy
      (controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start 2))
      encQExt declaredRate
    have hGr := Explorer.stepOver_greedy (rungExplorer.after 3) pol hCalm.1 hCalm.2
    rw [hCh]
    change ((rungExplorer.after 3).stepOver pol).1 = _
    rw [hGr]
    have hSup := greedy_support pol
      (beginExploration Grid.interface.actions pol.epsilon (rungExplorer.after 3).rng).2
    rw [hWordCand3] at hSup
    simpa using hSup
  have hCtrl2 := word_loop_quiet (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
    (rewardPulseWord rungExtraWord) Quiet.initial initCtrlQuiet world Lock.start 2
    (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
    (fun e he => hFitsWord e (by omega))
  have hFresh0 := word_loop_fresh (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
    (rewardPulseWord rungExtraWord) Quiet.initial initCtrlQuiet world Lock.start 0 1 (by omega)
    (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
    (fun e he => hFitsWord e (by omega))
    (fun o ho hne _ => by
      rw [rung_explorer_initial planning]
      exact hDistinct o 0 (by omega) (by omega) hne)
  rw [rung_explorer_initial planning] at hFresh0
  have hFresh1 := word_loop_fresh (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
    (rewardPulseWord rungExtraWord) Quiet.initial initCtrlQuiet world Lock.start 1 0 (by omega)
    (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
    (fun e he => hFitsWord e (by omega))
    (fun o ho hne _ => by
      rw [rung_explorer_initial planning]
      exact hDistinct o 1 (by omega) (by omega) hne)
  rw [rung_explorer_initial planning] at hFresh1
  have hSlotWeights : ∀ t < 8,
      let slot := FeatIdx.fromHash (rungConstruction planning).dimension
        (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
          rungExtraWord.channel rungExtraWord.value)
      slot ∉ (laidAt init world Lock.start 3).features.indices ∧
      numerical32 (((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world
          Lock.start 3)).learners.get (rungExplorer.actionAt 0)).state.weights.get slot).value =
        numerical32 (freshChain .discounted 1) ∧
      (∀ row, row ≠ rungExplorer.actionAt 0 →
        (((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
          3)).learners.get row).state.weights.get slot).value.isZero = true) := by
    intro t ht
    dsimp only
    let slot := FeatIdx.fromHash (rungConstruction planning).dimension
      (Rng.hash3 ((rungConstruction planning).config.seed ^^^ t.toUInt64)
        rungExtraWord.channel rungExtraWord.value)
    have hF := hExtraFresh.2.2 t ht
    have hCtrl3 := word_loop_paid (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)
    have hPaidW : ∀ row, numerical32 (((controlOf (wordAgentAt init true
        (rewardPulseWord rungExtraWord) world Lock.start 3)).learners.get row).state.weights.get
          slot).value =
        numerical32 (((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world
          Lock.start 2)).learners.get row).state.transient.z.get slot).value :=
      fun row => paid_weight_eq_z hCtrl3 hCtrl2 row slot
    refine ⟨by rw [hLaidEq.2.2.2]; exact hF.2, ?_, fun row hne => ?_⟩
    · have hZ := (hFresh0.1 slot (by rw [hWordActEq.1]; exact hF.1)).2
      rw [slotOf_z] at hZ
      exact (hPaidW (rungExplorer.actionAt 0)).trans (congrArg numerical32 hZ)
    · have hNotElig : slot ∉ ((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord)
          world Lock.start 2)).learners.get row).state.transient.eligible := by
        by_cases h1 : row = rungExplorer.actionAt 1
        · subst h1
          exact hFresh1.2 slot (by rw [hWordActEq.2.1]; intro hIn; exact hF.2 (hSubPQ slot hIn))
        · refine (ctrlQuiet_dormant hCtrl2 row slot ?_).1
          intro step member lays
          rw [List.length_map, List.length_range'] at member
          obtain ⟨idx, bound, same⟩ := List.mem_iff_getElem.mp member
          rw [List.length_drop, List.length_map, List.length_range'] at bound
          rw [List.getElem_drop, List.getElem_map, List.getElem_range'] at same
          have hPos : 0 + 1 * (2 - creditReach .discounted + idx) = idx := by
            change 0 + 1 * (2 - 119 + idx) = idx; omega
          rw [hPos] at same
          subst same
          have hIdxLt : idx < 2 := by change idx < 2 - (2 - 119) at bound; omega
          have hAct := (word_quiet_prefix (profile := (rungConstruction planning).profile)
            (config := (rungConstruction planning).config)
            (dimension := (rungConstruction planning).dimension) rfl rfl init true
            (rewardPulseWord rungExtraWord) Quiet.initial world Lock.start idx
            (fun e he => by rw [(hSil e (by omega)).1]; decide)).2.2.2
          rw [rung_explorer_initial planning] at hAct
          have hRowEq : rungExplorer.actionAt idx = row := hAct.symm.trans lays.1
          obtain rfl | rfl : idx = 0 ∨ idx = 1 := by omega
          · exact hne hRowEq.symm
          · exact h1 hRowEq.symm
      have hZ0 : (((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world
          Lock.start 2)).learners.get row).state.transient.z.get slot).value = .zero :=
        CurrentLearner.registers_zero_trace _ slot (row_supported _ row slot hNotElig)
      have hW := hPaidW row
      rw [hZ0, zero_value] at hW
      have hFin := (CurrentPrediction.weight_numerical_bound
        ((rungConstruction planning).criterion.config .control).rule
        (((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
          3)).learners.get row).state.weights.get slot)).1
      exact isZero_of_numerical32_zero _ hFin hW
  have hSnapWithout :
      ((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
        3)).snapshot (laidAt init world Lock.start 3).features declaredRate).candidates =
          [rungExplorer.actionAt 1] := by
    have hCand := reward_candidates hCtrl2
      (wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 2)
      (Kernel.actionAt world aug Lock.start 2) (laidAt init world Lock.start 3).features
      (hFitsBase 3 le_rfl) declaredRate
    rw [← word_loop_paid (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)] at hCand
    rw [hCand, hLaidEq.2.2.2]
    have hLead := (word_leading_candidate (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial initCtrlQuiet world Lock.start 1 (by omega)
      (by change 0 + 2 ≤ 1000; decide) (fun e he => (hSil e he).1)
      (fun e he => hFitsWord e (by omega))
      (by rw [rung_explorer_initial planning]; exact hDistinct) encQ
      (hLaidEq.2.2.2 ▸ hFitsBase 3 le_rfl) 1 le_rfl
      (by
        rw [Nat.sub_self, hWordActEq.2.1, hSharedQP]
        exact own_alone 0 (k + 8 * p) (by omega) (by omega))
      (fun other hle hne => by
        obtain rfl : other = 0 := by omega
        rw [Nat.sub_self, show 1 - 0 = 1 by decide, hWordActEq.2.1, hWordActEq.1,
          hSharedQP, hSharedQExt]
        exact leads_base_of_nat hBaseIneq)
      declaredRate).1
    rw [rung_explorer_initial planning] at hLead
    exact hLead
  have hSnapWith :
      ((controlOf (wordAgentAt init true (rewardPulseWord rungExtraWord) world Lock.start
        3)).snapshot (wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 3)
        declaredRate).candidates = [rungExplorer.actionAt 0] := by
    have hCand := reward_candidates hCtrl2
      (wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 2)
      (Kernel.actionAt world aug Lock.start 2)
      (wordActiveAt init true (rewardPulseWord rungExtraWord) world Lock.start 3)
      (hFitsWord 3 le_rfl) declaredRate
    rw [← word_loop_paid (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl rfl init true
      (rewardPulseWord rungExtraWord) Quiet.initial world Lock.start 2
      (by change 0 + 2 < 1000; decide) (fun e he => (hSil e he).1) (by rw [paidAt]; rfl)] at hCand
    rw [hCand, hWordActEq.2.2.2]
    exact hWordCand3
  have hNe3 : rungExplorer.actionAt 0 ≠ rungExplorer.actionAt 3 := by
    intro hSame
    have hC0 := CurrentConcealedTargetRungFirstVisit.first_actions 0 (by omega)
    have hC3 := CurrentConcealedTargetRungFirstVisit.first_actions 3 (by omega)
    rw [hSame] at hC0
    have hEq := hC0.symm.trans hC3
    revert hEq
    decide
  refine ⟨hSameAct012, paidAt, hPaidAug, hBase3, hWord3, ?_, ?_, hSlotWeights, hSnapWithout,
    hSnapWith⟩
  · change Kernel.actionAt world aug Lock.start 3 ≠ Kernel.actionAt world base Lock.start 3
    rw [hWord3, hBase3]
    exact hDistinct 0 1 (by omega) (by omega) (by omega)
  · change Kernel.actionAt world aug Lock.start 3 ≠ rungExplorer.actionAt 3
    rw [hWord3]
    exact hNe3

end Refutation

end AcornVerif.CurrentStateFeatureUse
