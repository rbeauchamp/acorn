module

public import AcornContracts.Arithmetic
public import AcornContracts.Conversion
public import AcornContracts.Cost
public import AcornContracts.Envelope
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornPrimitives.LatentActionModel

public section

namespace Acorn.V2.AmortizedPlanner

open Acorn.V2.LatentActionModel

@[expose] def maxPlanBudget : Nat := 64

@[expose] def maxQueryCapacity : Nat := 128

@[expose] def valueRange : Interval32 := rewardRange

abbrev ValueScalar := Bounded32 valueRange

@[expose] def zeroValue : ValueScalar := zeroReward

inductive PlannerSite where
  | visit
  | compare
  | read
  | model (site : ModelSite)
  | queryOp
  | valueEval
  | valueUpdate
  | backupStep
  | chooseStep
  | planClose
  deriving DecidableEq, Repr

instance : CostSite PlannerSite where
  visit := .visit
  compare := .compare
  read := .read

abbrev PlannerCosted (α : Type) := CostedWith PlannerSite α

structure PlannerConfig where
  model : ModelConfig
  planBudget : Nat
  planBudgetPos : 0 < planBudget
  planBudgetBound : planBudget ≤ maxPlanBudget
  queryCapacity : Nat
  queryCapacityPos : 0 < queryCapacity
  queryCapacityBound : queryCapacity ≤ maxQueryCapacity
  planStepSize : UnitProb
  gamma : StrictDiscount

structure LatentQuery (d actionCount : Nat) where
  latent : LatentVec d
  action : Fin actionCount
  deriving DecidableEq

def LatentQuery.initial (d actionCount : Nat) (hAct : 0 < actionCount) :
    LatentQuery d actionCount where
  latent := Vector.replicate d zeroLatent
  action := ⟨0, hAct⟩

structure QuerySet (d actionCount cap : Nat) where
  entries : Vector (LatentQuery d actionCount) cap
  writeCursor : Fin cap
  readCursor : Fin cap
  populatedCount : Nat
  populatedLe : populatedCount ≤ cap
  writeCursorAligned : populatedCount < cap → writeCursor.val = populatedCount

instance {d actionCount cap : Nat} : DecidableEq (QuerySet d actionCount cap) :=
  fun left right =>
    match decEq left.entries right.entries, decEq left.writeCursor right.writeCursor,
      decEq left.readCursor right.readCursor, decEq left.populatedCount right.populatedCount with
    | isTrue he, isTrue hw, isTrue hr, isTrue hp =>
      isTrue (by cases left; cases right; cases he; cases hw; cases hr; cases hp; rfl)
    | isFalse he, _, _, _ => isFalse (fun h => he (congrArg QuerySet.entries h))
    | _, isFalse hw, _, _ => isFalse (fun h => hw (congrArg QuerySet.writeCursor h))
    | _, _, isFalse hr, _ => isFalse (fun h => hr (congrArg QuerySet.readCursor h))
    | _, _, _, isFalse hp => isFalse (fun h => hp (congrArg QuerySet.populatedCount h))

def QuerySet.initial (d actionCount cap : Nat) (hAct : 0 < actionCount) (hCap : 0 < cap) :
    QuerySet d actionCount cap where
  entries := Vector.replicate cap (LatentQuery.initial d actionCount hAct)
  writeCursor := ⟨0, hCap⟩
  readCursor := ⟨0, hCap⟩
  populatedCount := 0
  populatedLe := Nat.zero_le cap
  writeCursorAligned := fun _ => rfl

theorem QuerySet.initial_fields (d actionCount cap : Nat) (hAct : 0 < actionCount) (hCap : 0 < cap) :
    let qs := QuerySet.initial d actionCount cap hAct hCap
    qs.writeCursor = ⟨0, hCap⟩ ∧ qs.readCursor = ⟨0, hCap⟩ ∧ qs.populatedCount = 0 :=
  ⟨rfl, rfl, rfl⟩

@[expose] def QuerySet.push {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) (q : LatentQuery d actionCount) : QuerySet d actionCount cap where
  entries := qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt
  writeCursor := ⟨(qs.writeCursor.val + 1) % cap, Nat.mod_lt _ hCap⟩
  readCursor := qs.readCursor
  populatedCount := min (qs.populatedCount + 1) cap
  populatedLe := Nat.min_le_right _ _
  writeCursorAligned := fun hLt => by
    have hOldLt : qs.populatedCount < cap := by omega
    have hNewLt : qs.populatedCount + 1 < cap := by omega
    change (qs.writeCursor.val + 1) % cap = min (qs.populatedCount + 1) cap
    rw [qs.writeCursorAligned hOldLt, Nat.mod_eq_of_lt hNewLt]
    omega

@[expose] def QuerySet.nextPopulatedQuery {d actionCount cap : Nat}
    (qs : QuerySet d actionCount cap) (hPop : 0 < qs.populatedCount) :
    Fin cap × LatentQuery d actionCount × QuerySet d actionCount cap :=
  let slot : Nat := qs.readCursor.val % qs.populatedCount
  have hSlotPop : slot < qs.populatedCount := Nat.mod_lt _ hPop
  let entryIdx : Fin cap := ⟨slot, Nat.lt_of_lt_of_le hSlotPop qs.populatedLe⟩
  let nextRead : Fin cap :=
    ⟨(qs.readCursor.val + 1) % qs.populatedCount,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ hPop) qs.populatedLe⟩
  (entryIdx, qs.entries.get entryIdx, { qs with readCursor := nextRead })

@[expose] def QuerySet.PopulatedSatisfies {d actionCount cap : Nat}
    (P : LatentQuery d actionCount → Prop) (qs : QuerySet d actionCount cap) : Prop :=
  ∀ i : Fin cap, i.val < qs.populatedCount → P (qs.entries.get i)

theorem QuerySet.push_readCursor {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) (q : LatentQuery d actionCount) :
    (qs.push hCap q).readCursor = qs.readCursor := rfl

theorem QuerySet.push_populatedCount {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) (q : LatentQuery d actionCount) :
    (qs.push hCap q).populatedCount = min (qs.populatedCount + 1) cap := rfl

theorem QuerySet.push_populatedCount_pos {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) (q : LatentQuery d actionCount) :
    0 < (qs.push hCap q).populatedCount := by
  simp only [QuerySet.push]
  omega

theorem QuerySet.nextPopulatedQuery_slot_lt {d actionCount cap : Nat}
    (qs : QuerySet d actionCount cap) (hPop : 0 < qs.populatedCount) :
    (qs.nextPopulatedQuery hPop).1.val < qs.populatedCount :=
  Nat.mod_lt _ hPop

theorem QuerySet.nextPopulatedQuery_readCursor {d actionCount cap : Nat}
    (qs : QuerySet d actionCount cap) (hPop : 0 < qs.populatedCount) :
    (qs.nextPopulatedQuery hPop).2.2.readCursor.val =
      (qs.readCursor.val + 1) % qs.populatedCount := rfl

theorem QuerySet.nextPopulatedQuery_populatedCount {d actionCount cap : Nat}
    (qs : QuerySet d actionCount cap) (hPop : 0 < qs.populatedCount) :
    (qs.nextPopulatedQuery hPop).2.2.populatedCount = qs.populatedCount := rfl

theorem QuerySet.initial_populatedSatisfies {d actionCount cap : Nat}
    (hAct : 0 < actionCount) (hCap : 0 < cap) (P : LatentQuery d actionCount → Prop) :
    (QuerySet.initial d actionCount cap hAct hCap).PopulatedSatisfies P := by
  intro i hi
  simp [QuerySet.initial] at hi

theorem QuerySet.push_populatedSatisfies {d actionCount cap : Nat}
    (qs : QuerySet d actionCount cap) (hCap : 0 < cap) (q : LatentQuery d actionCount)
    (P : LatentQuery d actionCount → Prop)
    (hPrev : qs.PopulatedSatisfies P) (hq : P q) :
    (qs.push hCap q).PopulatedSatisfies P := by
  have hLe := qs.populatedLe
  intro i hi
  by_cases hEq : i.val = qs.writeCursor.val
  · have hGet : (qs.push hCap q).entries.get i = q := by
      change (qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt)[i.val] = q
      simp [hEq]
    rw [hGet]
    exact hq
  · have hNe : qs.writeCursor.val ≠ i.val := fun h => hEq h.symm
    have hGet : (qs.push hCap q).entries.get i = qs.entries.get i := by
      change (qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt)[i.val] = qs.entries[i.val]
      simp [hNe]
    rw [hGet]
    by_cases hFull : qs.populatedCount < cap
    · have hW : qs.writeCursor.val = qs.populatedCount := qs.writeCursorAligned hFull
      have hNewPop : (qs.push hCap q).populatedCount = qs.populatedCount + 1 := by
        simp only [QuerySet.push]; omega
      rw [hNewPop] at hi
      exact hPrev i (by omega)
    · have hFullEq : qs.populatedCount = cap := by omega
      exact hPrev i (by omega)

theorem QuerySet.nextPopulatedQuery_satisfies {d actionCount cap : Nat}
    (qs : QuerySet d actionCount cap) (hPop : 0 < qs.populatedCount)
    (P : LatentQuery d actionCount → Prop) (hSat : qs.PopulatedSatisfies P) :
    P (qs.nextPopulatedQuery hPop).2.1 ∧
      (qs.nextPopulatedQuery hPop).2.2.PopulatedSatisfies P :=
  ⟨hSat (qs.nextPopulatedQuery hPop).1 (qs.nextPopulatedQuery_slot_lt hPop), hSat⟩

structure LinearHead (d : Nat) where
  weights : Vector ModelWeight d
  bias : ModelWeight
  deriving DecidableEq

def LinearHead.initial (d : Nat) : LinearHead d where
  weights := Vector.replicate d zeroWeight
  bias := zeroWeight

def LinearHead.evalCosted {d : Nat} (head : LinearHead d) (z : LatentVec d) :
    PlannerCosted ValueScalar := do
  let raw64 ← (affineWideCosted head.weights head.bias z).mapSite PlannerSite.model
  CostedWith.op .valueEval (Bounded32.project valueRange (Conversion.narrow raw64))

@[expose] def LinearHead.eval {d : Nat} (head : LinearHead d) (z : LatentVec d) : ValueScalar :=
  (head.evalCosted z).val

theorem LinearHead.initial_bias (d : Nat) : (LinearHead.initial d).bias = zeroWeight := by
  unfold LinearHead.initial
  rfl

theorem LinearHead.initial_weights (d : Nat) :
    (LinearHead.initial d).weights = Vector.replicate d zeroWeight := by
  unfold LinearHead.initial
  rfl

theorem LinearHead.eval_eq {d : Nat} (head : LinearHead d) (z : LatentVec d) :
    head.eval z = Bounded32.project valueRange
      (Conversion.narrow (affineWideCosted head.weights head.bias z).val) := by
  simp [LinearHead.eval, LinearHead.evalCosted, CostedWith.bind_val, CostedWith.mapSite_val,
    CostedWith.op_val]

@[expose] def linearEvalWork (d : Nat) (κ : CostsOf PlannerSite) : Nat :=
  affineWideWork d (fun s => κ (.model s)) + κ .valueEval

theorem LinearHead.evalCosted_within {d : Nat} (head : LinearHead d) (z : LatentVec d)
    (κ : CostsOf PlannerSite) :
    (head.evalCosted z).Within κ (linearEvalWork d κ) := by
  unfold LinearHead.evalCosted linearEvalWork
  exact CostedWith.bind_mapSite_within_all
    (affineWideCosted_within head.weights head.bias z (fun s => κ (.model s)))
    fun _ => CostedWith.op_within .valueEval _ κ

def LinearHead.updateCosted {d : Nat} (head : LinearHead d) (stepSize : UnitProb)
    (z : LatentVec d) (target : ValueScalar) : PlannerCosted (LinearHead d) := do
  let pred ← head.evalCosted z
  let err64 := (Conversion.widen target.value).sub (Conversion.widen pred.value)
  let newWeights ← CostedWith.ofFn fun idx : Fin d =>
    CostedWith.op .valueUpdate
      (updateWeight64 stepSize err64 (head.weights.get idx) (z.get idx).value)
  let newBias ← CostedWith.op .valueUpdate (updateBias64 stepSize err64 head.bias)
  CostedWith.pure ⟨newWeights, newBias⟩

@[expose] def LinearHead.update {d : Nat} (head : LinearHead d) (stepSize : UnitProb)
    (z : LatentVec d) (target : ValueScalar) : LinearHead d :=
  (head.updateCosted stepSize z target).val

theorem LinearHead.update_bias_eq {d : Nat} (head : LinearHead d) (stepSize : UnitProb)
    (z : LatentVec d) (target : ValueScalar) :
    (head.update stepSize z target).bias =
      updateBias64 stepSize
        ((Conversion.widen target.value).sub (Conversion.widen (head.eval z).value))
        head.bias := by
  simp [LinearHead.update, LinearHead.updateCosted, LinearHead.eval, CostedWith.bind_val,
    CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]

theorem LinearHead.update_weights_eq {d : Nat} (head : LinearHead d) (stepSize : UnitProb)
    (z : LatentVec d) (target : ValueScalar) (idx : Fin d) :
    (head.update stepSize z target).weights.get idx =
      updateWeight64 stepSize
        ((Conversion.widen target.value).sub (Conversion.widen (head.eval z).value))
        (head.weights.get idx) (z.get idx).value := by
  simp [LinearHead.update, LinearHead.updateCosted, LinearHead.eval, CostedWith.bind_val,
    CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val, Vector.get]
  rfl

@[expose] def linearUpdateWork (d : Nat) (κ : CostsOf PlannerSite) : Nat :=
  linearEvalWork d κ +
    (Library.ofFn.work (κ .visit) d (κ .valueUpdate) + (κ .valueUpdate + 0))

theorem LinearHead.updateCosted_within {d : Nat} (head : LinearHead d) (stepSize : UnitProb)
    (z : LatentVec d) (target : ValueScalar) (κ : CostsOf PlannerSite) :
    (head.updateCosted stepSize z target).Within κ (linearUpdateWork d κ) := by
  unfold LinearHead.updateCosted linearUpdateWork
  refine CostedWith.bind_within_all (head.evalCosted_within z κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .valueUpdate _ κ)) fun _ => ?_
  exact CostedWith.bind_within_all (CostedWith.op_within .valueUpdate _ κ) fun _ =>
    CostedWith.pure_within _ κ

structure PlannerState (cfg : PlannerConfig) where
  model : LatentModelState cfg.model
  queries : QuerySet cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity
  stateValue : LinearHead cfg.model.latentDim
  actionValues : Vector (LinearHead cfg.model.latentDim) cfg.model.actionCount
  totalBackups : UInt64
  deriving DecidableEq

def PlannerState.initial (cfg : PlannerConfig) : PlannerState cfg where
  model := LatentModelState.initial cfg.model
  queries := QuerySet.initial cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity
    cfg.model.actionCountPos cfg.queryCapacityPos
  stateValue := LinearHead.initial cfg.model.latentDim
  actionValues := Vector.replicate cfg.model.actionCount (LinearHead.initial cfg.model.latentDim)
  totalBackups := 0

private def chooseFoldStep {cfg : PlannerConfig} (state : PlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a] = true } × ValueScalar))
    (cand : Fin cfg.model.actionCount) :
    PlannerCosted
      (Option ({ a : Fin cfg.model.actionCount // allowed[a] = true } × ValueScalar)) :=
  CostedWith.dite (allowed[cand] = true)
    (fun hLegal => do
      let candVal ← (state.actionValues.get cand).evalCosted z
      CostedWith.op .chooseStep
        (match acc with
         | none => some (⟨cand, hLegal⟩, candVal)
         | some prev =>
           if prev.2.value.less candVal.value then some (⟨cand, hLegal⟩, candVal)
           else some prev))
    (fun _ => CostedWith.op .chooseStep acc)

private theorem chooseFold_isSome {cfg : PlannerConfig} (state : PlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount) :
    ∀ (items : List (Fin cfg.model.actionCount))
      (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a] = true } × ValueScalar)),
      (acc.isSome = true ∨ ∃ a ∈ items, allowed[a] = true) →
      (items.foldl (fun a c => (chooseFoldStep state z allowed a c).val) acc).isSome = true
  | [], acc, h => by
    rcases h with hSome | ⟨_, hMem, _⟩
    · exact hSome
    · exact nomatch hMem
  | head :: tail, acc, h => by
    apply chooseFold_isSome state z allowed tail
    by_cases hHead : allowed[head] = true
    · left
      dsimp only
      unfold chooseFoldStep
      rw [CostedWith.dite_val, dite_eq_left hHead, CostedWith.bind_val, CostedWith.op_val]
      cases acc with
      | none => rfl
      | some prev => dsimp only; split <;> rfl
    · rcases h with hSome | ⟨a, hMem, hLegal⟩
      · left
        dsimp only
        unfold chooseFoldStep
        rw [CostedWith.dite_val, dite_eq_right hHead, CostedWith.op_val]
        exact hSome
      · rcases List.mem_cons.mp hMem with rfl | hTail
        · exact absurd hLegal hHead
        · exact Or.inr ⟨a, hTail, hLegal⟩

def chooseCosted {cfg : PlannerConfig} (state : PlannerState cfg)
    (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    PlannerCosted { a : Fin cfg.model.actionCount // allowed[a] = true } := do
  let idxs ← CostedWith.attach (CostedWith.finRange cfg.model.actionCount)
  let best ← CostedWith.attach (CostedWith.foldl (chooseFoldStep state z allowed) none idxs.val)
  match hBest : best.val with
  | some pair => CostedWith.pure pair.1
  | none =>
    False.elim (by
      have hIsSome := chooseFold_isSome state z allowed (List.finRange cfg.model.actionCount) none
        (Or.inr (let ⟨a, ha⟩ := hNonempty; ⟨a, List.mem_finRange a, ha⟩))
      have hEq : best.val = (List.finRange cfg.model.actionCount).foldl
          (fun a c => (chooseFoldStep state z allowed a c).val) none := by
        rw [best.property, CostedWith.foldl_val, idxs.property, CostedWith.finRange_val]
      rw [← hEq, hBest] at hIsSome
      exact Bool.noConfusion hIsSome)

def choose {cfg : PlannerConfig} (state : PlannerState cfg)
    (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    Fin cfg.model.actionCount :=
  (chooseCosted state z allowed hNonempty).val.val

theorem choose_legal {cfg : PlannerConfig} (state : PlannerState cfg)
    (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    allowed[choose state z allowed hNonempty] = true :=
  (chooseCosted state z allowed hNonempty).val.property

def chooseFromMask {cfg : PlannerConfig} {maxActions : Word.Count}
    (hActions : maxActions.word.toNat = cfg.model.actionCount)
    (state : PlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (mask : Acorn.Poly.ActionMask maxActions) : Fin maxActions.word.toNat :=
  let allowed : Vector Bool cfg.model.actionCount := mask.allowed.cast hActions
  have hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true := by
    obtain ⟨a, ha⟩ := mask.nonempty
    exact ⟨a.cast hActions, by simpa [allowed] using ha⟩
  (choose state z allowed hNonempty).cast hActions.symm

theorem chooseFromMask_legal {cfg : PlannerConfig} {maxActions : Word.Count}
    (hActions : maxActions.word.toNat = cfg.model.actionCount)
    (state : PlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (mask : Acorn.Poly.ActionMask maxActions) :
    mask.allowed[chooseFromMask hActions state z mask] = true := by
  let allowed : Vector Bool cfg.model.actionCount := mask.allowed.cast hActions
  have hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true := by
    obtain ⟨a, ha⟩ := mask.nonempty
    exact ⟨a.cast hActions, by simpa [allowed] using ha⟩
  have hLegal := choose_legal state z allowed hNonempty
  simpa [chooseFromMask, allowed] using hLegal

@[expose] def chooseWorkBound (cfg : PlannerConfig) (κ : CostsOf PlannerSite) : Nat :=
  Library.finRange.control (κ .visit) cfg.model.actionCount +
    (Library.foldl.work (κ .visit) cfg.model.actionCount
      (linearEvalWork cfg.model.latentDim κ + κ .chooseStep) + 0)

theorem chooseCosted_within {cfg : PlannerConfig} (state : PlannerState cfg)
    (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true)
    (κ : CostsOf PlannerSite) :
    (chooseCosted state z allowed hNonempty).Within κ (chooseWorkBound cfg κ) := by
  unfold chooseCosted chooseWorkBound
  refine CostedWith.bind_within
    (CostedWith.attach_within (CostedWith.finRange_within cfg.model.actionCount κ)) ?_
  refine CostedWith.bind_within_all ?_ (fun best => by
    split
    · exact CostedWith.pure_within _ κ
    · rename_i hNone
      exfalso
      have hIsSome := chooseFold_isSome state z allowed (List.finRange cfg.model.actionCount) none
        (Or.inr (let ⟨a, ha⟩ := hNonempty; ⟨a, List.mem_finRange a, ha⟩))
      have hEq : best.val = (List.finRange cfg.model.actionCount).foldl
          (fun a c => (chooseFoldStep state z allowed a c).val) none := by
        rw [best.property, CostedWith.foldl_val, CostedWith.attach_val, CostedWith.finRange_val]
      rw [← hEq, hNone] at hIsSome
      exact Bool.noConfusion hIsSome)
  apply CostedWith.attach_within
  rw [CostedWith.attach_val, CostedWith.finRange_val]
  have hFold := CostedWith.foldl_within
    (step := chooseFoldStep state z allowed)
    (init := none)
    (items := List.finRange cfg.model.actionCount)
    (κ := κ)
    (bound := linearEvalWork cfg.model.latentDim κ + κ .chooseStep)
    (fun acc cand _ => by
      unfold chooseFoldStep
      exact CostedWith.dite_within
        (fun _ =>
          CostedWith.bind_within_all ((state.actionValues.get cand).evalCosted_within z κ)
            fun _ => CostedWith.op_within .chooseStep _ κ)
        (fun _ => (CostedWith.op_within .chooseStep acc κ).mono (Nat.le_add_left _ _)))
  rw [List.length_finRange] at hFold
  exact hFold

@[expose] def bellmanTarget (gamma : StrictDiscount) (reward : ModelReward)
    (vNext : ValueScalar) : ValueScalar :=
  let target64 := (Conversion.widen reward.value).add
    ((Conversion.widen gamma.value).mul (Conversion.widen vNext.value))
  Bounded32.project valueRange (Conversion.narrow target64)

def dynaBackupStepCosted {cfg : PlannerConfig} (state : PlannerState cfg) :
    PlannerCosted (PlannerState cfg) :=
  CostedWith.dite (0 < state.queries.populatedCount)
    (fun hPop => do
      let pulled ← CostedWith.op .queryOp (state.queries.nextPopulatedQuery hPop)
      let query := pulled.2.1
      let nextQueries := pulled.2.2
      let pred ← (predictTransitionCosted state.model query.latent query.action).mapSite
        PlannerSite.model
      let vNext ← state.stateValue.evalCosted pred.nextLatent
      let target := bellmanTarget cfg.gamma pred.reward vNext
      let updatedQ ← (state.actionValues.get query.action).updateCosted
        cfg.planStepSize query.latent target
      let updatedV ← state.stateValue.updateCosted cfg.planStepSize query.latent target
      CostedWith.op .backupStep
        { state with
          queries := nextQueries
          stateValue := updatedV
          actionValues := state.actionValues.set query.action.val updatedQ query.action.isLt
          totalBackups := state.totalBackups + 1 })
    (fun _ => CostedWith.op .backupStep state)

def dynaBackupStep {cfg : PlannerConfig} (state : PlannerState cfg) : PlannerState cfg :=
  (dynaBackupStepCosted state).val

@[expose] def singleBackupWork (d : Nat) (κ : CostsOf PlannerSite) : Nat :=
  κ .queryOp +
    (transitionPredictWork d (fun s => κ (.model s)) +
      (linearEvalWork d κ +
        (linearUpdateWork d κ +
          (linearUpdateWork d κ + κ .backupStep))))

theorem dynaBackupStepCosted_within {cfg : PlannerConfig} (state : PlannerState cfg)
    (κ : CostsOf PlannerSite) :
    (dynaBackupStepCosted state).Within κ (singleBackupWork cfg.model.latentDim κ) := by
  unfold dynaBackupStepCosted singleBackupWork
  refine CostedWith.dite_within (fun hPop => ?_) (fun _ => ?_)
  · refine CostedWith.bind_within_all (CostedWith.op_within .queryOp _ κ) fun pulled => ?_
    refine CostedWith.bind_mapSite_within_all
      (predictTransitionCosted_within state.model pulled.2.1.latent pulled.2.1.action
        (fun s => κ (.model s))) fun pred => ?_
    refine CostedWith.bind_within_all
      (state.stateValue.evalCosted_within pred.nextLatent κ) fun vNext => ?_
    let target := bellmanTarget cfg.gamma pred.reward vNext
    refine CostedWith.bind_within_all
      ((state.actionValues.get pulled.2.1.action).updateCosted_within
        cfg.planStepSize pulled.2.1.latent target κ) fun _ => ?_
    exact CostedWith.bind_within_all
      (state.stateValue.updateCosted_within
        cfg.planStepSize pulled.2.1.latent target κ)
      fun _ => CostedWith.op_within .backupStep _ κ
  · refine (CostedWith.op_within .backupStep state κ).mono ?_
    omega

theorem dynaBackupStep_unpopulated_noop {cfg : PlannerConfig} (state : PlannerState cfg)
    (hEmpty : state.queries.populatedCount = 0) :
    dynaBackupStep state = state := by
  have hNotPos : ¬ (0 < state.queries.populatedCount) := by omega
  simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_right hNotPos,
    CostedWith.op_val]

theorem dynaBackupStep_populatedCount {cfg : PlannerConfig} (state : PlannerState cfg) :
    (dynaBackupStep state).queries.populatedCount = state.queries.populatedCount := by
  by_cases hPop : 0 < state.queries.populatedCount
  · simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_left hPop,
      CostedWith.bind_val, CostedWith.op_val, QuerySet.nextPopulatedQuery]
  · simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_right hPop,
      CostedWith.op_val]

theorem dynaBackupStep_readCursor {cfg : PlannerConfig} (state : PlannerState cfg)
    (hPop : 0 < state.queries.populatedCount) :
    (dynaBackupStep state).queries.readCursor.val =
      (state.queries.readCursor.val + 1) % state.queries.populatedCount := by
  simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_left hPop,
    CostedWith.bind_val, CostedWith.op_val, QuerySet.nextPopulatedQuery]

theorem dynaBackupStep_totalBackups {cfg : PlannerConfig} (state : PlannerState cfg)
    (hPop : 0 < state.queries.populatedCount) :
    (dynaBackupStep state).totalBackups = state.totalBackups + 1 := by
  simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_left hPop,
    CostedWith.bind_val, CostedWith.op_val]

theorem dynaBackupStep_model {cfg : PlannerConfig} (state : PlannerState cfg) :
    (dynaBackupStep state).model = state.model := by
  by_cases hPop : 0 < state.queries.populatedCount
  · simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_left hPop,
      CostedWith.bind_val, CostedWith.op_val]
  · simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_right hPop,
      CostedWith.op_val]

theorem dynaBackupStep_preserves_populatedSatisfies {cfg : PlannerConfig}
    (state : PlannerState cfg)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P) :
    (dynaBackupStep state).queries.PopulatedSatisfies P := by
  by_cases hPop : 0 < state.queries.populatedCount
  · have hEq : (dynaBackupStep state).queries = (state.queries.nextPopulatedQuery hPop).2.2 := by
      simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.dite_val, dite_eq_left hPop,
        CostedWith.bind_val, CostedWith.op_val]
    rw [hEq]
    exact (state.queries.nextPopulatedQuery_satisfies hPop P hSat).2
  · have hEq : dynaBackupStep state = state :=
      dynaBackupStep_unpopulated_noop state (by omega)
    rw [hEq]
    exact hSat

def runBackupsCosted {cfg : PlannerConfig} (budget : Nat) (state : PlannerState cfg) :
    PlannerCosted (PlannerState cfg × Nat) := do
  let steps ← CostedWith.range budget
  CostedWith.foldl
    (fun (acc : PlannerState cfg × Nat) (_ : Nat) =>
      CostedWith.dite (0 < acc.1.queries.populatedCount)
        (fun _ => do
          let next ← dynaBackupStepCosted acc.1
          CostedWith.pure (next, acc.2 + 1))
        (fun _ => CostedWith.pure acc))
    (state, 0) steps

def runBackups {cfg : PlannerConfig} (budget : Nat) (state : PlannerState cfg) :
    PlannerState cfg × Nat :=
  (runBackupsCosted budget state).val

@[expose] def planBackupsWorkBound (budget d : Nat) (κ : CostsOf PlannerSite) : Nat :=
  Library.range.control (κ .visit) budget +
    Library.foldl.work (κ .visit) budget (singleBackupWork d κ + 0)

theorem runBackupsCosted_within {cfg : PlannerConfig} (budget : Nat) (state : PlannerState cfg)
    (κ : CostsOf PlannerSite) :
    (runBackupsCosted budget state).Within κ
      (planBackupsWorkBound budget cfg.model.latentDim κ) := by
  unfold runBackupsCosted planBackupsWorkBound
  refine CostedWith.bind_within (CostedWith.range_within budget κ) ?_
  rw [CostedWith.range_val]
  have hFold := CostedWith.foldl_within
    (step := fun (acc : PlannerState cfg × Nat) (_ : Nat) =>
      CostedWith.dite (0 < acc.1.queries.populatedCount)
        (fun _ => do
          let next ← dynaBackupStepCosted acc.1
          CostedWith.pure (next, acc.2 + 1))
        (fun _ => CostedWith.pure acc))
    (init := (state, 0))
    (items := List.range budget)
    (κ := κ)
    (bound := singleBackupWork cfg.model.latentDim κ + 0)
    (fun acc _ _ =>
      CostedWith.dite_within
        (fun _ =>
          CostedWith.bind_within_all (dynaBackupStepCosted_within acc.1 κ) fun _ =>
            CostedWith.pure_within _ κ)
        (fun _ => (CostedWith.pure_within acc κ).mono (Nat.zero_le _)))
  rw [List.length_range] at hFold
  exact hFold

private theorem foldl_backups_invariants {cfg : PlannerConfig} (items : List Nat)
    (state : PlannerState cfg) (count : Nat) (hPop : 0 < state.queries.populatedCount) :
    let res := items.foldl (fun (acc : PlannerState cfg × Nat) (_ : Nat) =>
      if 0 < acc.1.queries.populatedCount then (dynaBackupStep acc.1, acc.2 + 1) else acc)
      (state, count)
    res.2 = count + items.length ∧
      res.1.queries.readCursor.val =
        (if items.length = 0 then state.queries.readCursor.val
         else (state.queries.readCursor.val + items.length) % state.queries.populatedCount) ∧
      res.1.totalBackups = state.totalBackups + items.length.toUInt64 ∧
      res.1.model = state.model ∧
      res.1.queries.populatedCount = state.queries.populatedCount := by
  induction items generalizing state count with
  | nil =>
    simp
  | cons _ tail ih =>
    simp only [List.foldl_cons, List.length_cons, hPop, ↓reduceIte]
    have hNextPop : 0 < (dynaBackupStep state).queries.populatedCount := by
      rw [dynaBackupStep_populatedCount]
      exact hPop
    have hRest := ih (dynaBackupStep state) (count + 1) hNextPop
    have hPopEq := dynaBackupStep_populatedCount state
    have hCur := dynaBackupStep_readCursor state hPop
    have hTot := dynaBackupStep_totalBackups state hPop
    have hMod := dynaBackupStep_model state
    refine ⟨by omega, ?_, ?_, by rw [hRest.2.2.2.1, hMod], by rw [hRest.2.2.2.2, hPopEq]⟩
    · rw [ite_eq_right (Nat.succ_ne_zero tail.length)]
      cases tail with
      | nil =>
        simp only [List.length_nil, ↓reduceIte] at hRest
        rw [hRest.2.1, hCur]
        simp
      | cons _ tl =>
        simp only [List.length_cons] at hRest
        rw [ite_eq_right (Nat.succ_ne_zero tl.length)] at hRest
        rw [hRest.2.1, hPopEq, hCur, Nat.mod_add_mod]
        congr 1
        simp only [List.length_cons]
        omega
    · rw [hRest.2.2.1, hTot]
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1]
      omega

private theorem foldl_backups_preserves_populatedSatisfies {cfg : PlannerConfig} (items : List Nat)
    (state : PlannerState cfg) (count : Nat)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P) :
    (items.foldl (fun (acc : PlannerState cfg × Nat) (_ : Nat) =>
      if 0 < acc.1.queries.populatedCount then (dynaBackupStep acc.1, acc.2 + 1) else acc)
      (state, count)).1.queries.PopulatedSatisfies P := by
  induction items generalizing state count with
  | nil => exact hSat
  | cons _ tail ih =>
    simp only [List.foldl_cons]
    split
    · exact ih (dynaBackupStep state) (count + 1)
        (dynaBackupStep_preserves_populatedSatisfies state P hSat)
    · exact ih state count hSat

private theorem runBackups_eq_foldl {cfg : PlannerConfig} (budget : Nat)
    (state : PlannerState cfg) :
    runBackups budget state =
      (List.range budget).foldl
        (fun (acc : PlannerState cfg × Nat) (_ : Nat) =>
          if 0 < acc.1.queries.populatedCount then (dynaBackupStep acc.1, acc.2 + 1) else acc)
        (state, 0) := by
  simp [runBackups, runBackupsCosted, CostedWith.bind_val, CostedWith.range_val,
    CostedWith.foldl_val, CostedWith.dite_val, CostedWith.pure_val, dynaBackupStep]

theorem runBackups_invariants {cfg : PlannerConfig} (budget : Nat) (state : PlannerState cfg)
    (hPop : 0 < state.queries.populatedCount) :
    (runBackups budget state).2 = budget ∧
      (runBackups budget state).1.queries.readCursor.val =
        (if budget = 0 then state.queries.readCursor.val
         else (state.queries.readCursor.val + budget) % state.queries.populatedCount) ∧
      (runBackups budget state).1.totalBackups = state.totalBackups + budget.toUInt64 ∧
      (runBackups budget state).1.model = state.model ∧
      (runBackups budget state).1.queries.populatedCount = state.queries.populatedCount := by
  rw [runBackups_eq_foldl]
  have hInv := foldl_backups_invariants (List.range budget) state 0 hPop
  simpa only [List.length_range, Nat.zero_add] using hInv

theorem runBackups_preserves_populatedSatisfies {cfg : PlannerConfig} (budget : Nat)
    (state : PlannerState cfg)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P) :
    (runBackups budget state).1.queries.PopulatedSatisfies P := by
  rw [runBackups_eq_foldl]
  exact foldl_backups_preserves_populatedSatisfies (List.range budget) state 0 P hSat

inductive PlannerUpdateKind where
  | learnCurrent
  | planBackup
  deriving DecidableEq, Repr

structure PlannerStepReceipt where
  backupsExecuted : Nat
  updates : List PlannerUpdateKind
  deriving DecidableEq, Repr

def learnAndPlanCosted {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    PlannerCosted (PlannerState cfg × PlannerStepReceipt) := do
  let nextModel ← (LatentActionModel.stepCosted state.model input).mapSite PlannerSite.model
  let recordedQueries ← CostedWith.op .queryOp
    (state.queries.push cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩)
  let vNextReal ← state.stateValue.evalCosted input.nextLatent
  let realTarget := bellmanTarget cfg.gamma input.reward vNextReal
  let updatedQ ← (state.actionValues.get input.action).updateCosted
    cfg.planStepSize input.prevLatent realTarget
  let updatedV ← state.stateValue.updateCosted cfg.planStepSize input.prevLatent realTarget
  let afterLearn : PlannerState cfg :=
    { state with
      model := nextModel
      queries := recordedQueries
      stateValue := updatedV
      actionValues := state.actionValues.set input.action.val updatedQ input.action.isLt }
  let planned ← runBackupsCosted cfg.planBudget afterLearn
  let receipt : PlannerStepReceipt :=
    ⟨planned.2, .learnCurrent :: List.replicate planned.2 .planBackup⟩
  CostedWith.op .planClose (planned.1, receipt)

def learnAndPlan {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    PlannerState cfg × PlannerStepReceipt :=
  (learnAndPlanCosted state input).val

@[expose] def learnAndPlanWorkBound (cfg : PlannerConfig) (κ : CostsOf PlannerSite) : Nat :=
  modelStepWorkBound cfg.model (fun s => κ (.model s)) +
    (κ .queryOp +
      (linearEvalWork cfg.model.latentDim κ +
        (linearUpdateWork cfg.model.latentDim κ +
          (linearUpdateWork cfg.model.latentDim κ +
            (planBackupsWorkBound cfg.planBudget cfg.model.latentDim κ + κ .planClose)))))

theorem learnAndPlanCosted_within {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) (κ : CostsOf PlannerSite) :
    (learnAndPlanCosted state input).Within κ (learnAndPlanWorkBound cfg κ) := by
  unfold learnAndPlanCosted learnAndPlanWorkBound
  refine CostedWith.bind_mapSite_within_all
    (LatentActionModel.stepCosted_within state.model input (fun s => κ (.model s))) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .queryOp _ κ) fun _ => ?_
  refine CostedWith.bind_within_all (state.stateValue.evalCosted_within input.nextLatent κ)
    fun vNextReal => ?_
  refine CostedWith.bind_within_all
    ((state.actionValues.get input.action).updateCosted_within
      cfg.planStepSize input.prevLatent (bellmanTarget cfg.gamma input.reward vNextReal) κ)
    fun _ => ?_
  refine CostedWith.bind_within_all
    (state.stateValue.updateCosted_within
      cfg.planStepSize input.prevLatent (bellmanTarget cfg.gamma input.reward vNextReal) κ)
    fun _ => ?_
  exact CostedWith.bind_within_all (runBackupsCosted_within cfg.planBudget _ κ) fun _ =>
    CostedWith.op_within .planClose _ κ

private def afterLearnState {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) : PlannerState cfg :=
  let nextModel := LatentActionModel.step state.model input
  let recordedQueries := state.queries.push cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩
  let vNextReal := state.stateValue.eval input.nextLatent
  let realTarget := bellmanTarget cfg.gamma input.reward vNextReal
  let updatedQ := (state.actionValues.get input.action).update
    cfg.planStepSize input.prevLatent realTarget
  let updatedV := state.stateValue.update cfg.planStepSize input.prevLatent realTarget
  { state with
    model := nextModel
    queries := recordedQueries
    stateValue := updatedV
    actionValues := state.actionValues.set input.action.val updatedQ input.action.isLt }

private theorem afterLearnState_populatedPos {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    0 < (afterLearnState state input).queries.populatedCount :=
  QuerySet.push_populatedCount_pos state.queries cfg.queryCapacityPos
    ⟨input.prevLatent, input.action⟩

private theorem learnAndPlan_eq_runBackups {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    learnAndPlan state input =
      let planned := runBackups cfg.planBudget (afterLearnState state input)
      (planned.1, ⟨planned.2, .learnCurrent :: List.replicate planned.2 .planBackup⟩) := by
  simp [learnAndPlan, learnAndPlanCosted, afterLearnState, runBackups,
    LatentActionModel.stepCosted_val, LinearHead.eval, LinearHead.update,
    CostedWith.bind_val, CostedWith.op_val, CostedWith.mapSite_val]

theorem learnAndPlanCosted_val {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlanCosted state input).val = learnAndPlan state input := by rfl

theorem runBackupsCosted_val {cfg : PlannerConfig} (budget : Nat) (state : PlannerState cfg) :
    (runBackupsCosted budget state).val = runBackups budget state := by rfl

theorem learnAndPlan_backupsExecuted {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).2.backupsExecuted = cfg.planBudget := by
  rw [learnAndPlan_eq_runBackups]
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)
    (afterLearnState_populatedPos state input)).1

theorem learnAndPlan_updates {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).2.updates =
      .learnCurrent :: List.replicate cfg.planBudget .planBackup := by
  rw [learnAndPlan_eq_runBackups]
  dsimp only
  rw [(runBackups_invariants cfg.planBudget (afterLearnState state input)
    (afterLearnState_populatedPos state input)).1]

theorem learnAndPlan_readCursor_advances {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).1.queries.readCursor.val =
      (state.queries.readCursor.val + cfg.planBudget) %
        min (state.queries.populatedCount + 1) cfg.queryCapacity := by
  rw [learnAndPlan_eq_runBackups]
  have hInv := (runBackups_invariants cfg.planBudget (afterLearnState state input)
    (afterLearnState_populatedPos state input)).2.1
  have hNe : cfg.planBudget ≠ 0 := Nat.ne_of_gt cfg.planBudgetPos
  simp only [hNe, ↓reduceIte, afterLearnState, QuerySet.push] at hInv
  exact hInv

theorem learnAndPlan_totalBackups {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).1.totalBackups = state.totalBackups + cfg.planBudget.toUInt64 := by
  rw [learnAndPlan_eq_runBackups]
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)
    (afterLearnState_populatedPos state input)).2.2.1

theorem learnAndPlan_model_eq {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).1.model = LatentActionModel.step state.model input := by
  rw [learnAndPlan_eq_runBackups]
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)
    (afterLearnState_populatedPos state input)).2.2.2.1

theorem learnAndPlan_populatedCount {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).1.queries.populatedCount =
      min (state.queries.populatedCount + 1) cfg.queryCapacity := by
  rw [learnAndPlan_eq_runBackups]
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)
    (afterLearnState_populatedPos state input)).2.2.2.2

theorem learnAndPlan_populatedCount_pos {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    0 < (learnAndPlan state input).1.queries.populatedCount := by
  rw [learnAndPlan_populatedCount]
  have hCap := cfg.queryCapacityPos
  omega

theorem learnAndPlan_preserves_populatedSatisfies {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P)
    (hCur : P ⟨input.prevLatent, input.action⟩) :
    (learnAndPlan state input).1.queries.PopulatedSatisfies P := by
  rw [learnAndPlan_eq_runBackups]
  apply runBackups_preserves_populatedSatisfies
  exact state.queries.push_populatedSatisfies cfg.queryCapacityPos
    ⟨input.prevLatent, input.action⟩ P hSat hCur

theorem plansEveryStep {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) :
    PlannerUpdateKind.planBackup ∈ (learnAndPlan state input).2.updates := by
  rw [learnAndPlan_updates]
  exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt cfg.planBudgetPos, rfl⟩)

@[expose] def latentQueryFormat (d actionCount : Nat) : Checkpoint.Format (LatentQuery d actionCount) :=
  ((latentScalarFormat.vector d).pair (Checkpoint.Format.fin 4 actionCount)).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun q => (q.latent, q.action))

@[expose] def latentQueryFormat_boundedExact (d actionCount : Nat) (hFits : actionCount ≤ 256 ^ 4) :
    (latentQueryFormat d actionCount).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact latentScalarFormat_boundedExact d).named 1)
      ((Checkpoint.Format.fin_boundedExact 4 actionCount hFits).named 2))
    (fun q => by cases q; rfl)
    (fun raw => by cases raw; rfl)
    0x4c41545155455259

theorem latentQueryFormat_maxBytes (d actionCount : Nat) (hFits : actionCount ≤ 256 ^ 4) :
    (latentQueryFormat_boundedExact d actionCount hFits).bounds.maxBytes = 4 * d + 4 := by
  simp only [latentQueryFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.fin_boundedExact,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair,
    Checkpoint.CodecResourceBounds.repeatCount, Checkpoint.CodecResourceBounds.fixedBytes,
    latentScalarFormat_maxBytes]
  omega

@[expose] def querySetFormat (d actionCount cap : Nat) :
    Checkpoint.Format (QuerySet d actionCount cap) :=
  (((latentQueryFormat d actionCount).vector cap).pair
    ((Checkpoint.Format.fin 4 cap).pair
      ((Checkpoint.Format.fin 4 cap).pair (Checkpoint.Format.fin 4 (cap + 1))))).filterMap
    (fun raw =>
      if h : (raw.2.2.2.val == cap || raw.2.1.val == raw.2.2.2.val) = true then
        some ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.val, Nat.le_of_lt_succ raw.2.2.2.isLt, by
          intro hLt
          rcases Bool.or_eq_true_iff.mp h with hCap | hEq
          · exact absurd (beq_iff_eq.mp hCap) (Nat.ne_of_lt hLt)
          · exact beq_iff_eq.mp hEq⟩
      else
        none)
    (fun qs =>
      (qs.entries, (qs.writeCursor, (qs.readCursor, ⟨qs.populatedCount, Nat.lt_succ_of_le qs.populatedLe⟩))))

@[expose] def querySetFormat_boundedExact (d actionCount cap : Nat)
    (hActFits : actionCount ≤ 256 ^ 4) (hCapFits : cap + 1 ≤ 256 ^ 4) :
    (querySetFormat d actionCount cap).BoundedExact :=
  have hCapLe : cap ≤ 256 ^ 4 := Nat.le_trans (Nat.le_succ cap) hCapFits
  Checkpoint.Format.filterMap_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact
        (latentQueryFormat_boundedExact d actionCount hActFits) cap).named 1)
      (Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.fin_boundedExact 4 cap hCapLe).named 2)
        (Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.fin_boundedExact 4 cap hCapLe).named 3)
          ((Checkpoint.Format.fin_boundedExact 4 (cap + 1) hCapFits).named 4))))
    (fun qs => by
      rcases qs with ⟨e, w, r, p, hLe, hAlign⟩
      have hCond : (p == cap || w.val == p) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases hLt : p < cap
        · exact Or.inr (beq_iff_eq.mpr (hAlign hLt))
        · exact Or.inl (beq_iff_eq.mpr (by omega))
      simp only [hCond, ↓reduceDIte])
    (fun raw qs hBuilt => by
      rcases raw with ⟨e, w, r, p⟩
      dsimp only at hBuilt
      split at hBuilt
      · cases hBuilt
        rfl
      · contradiction)
    0x5155455259534554

theorem querySetFormat_maxBytes (d actionCount cap : Nat)
    (hActFits : actionCount ≤ 256 ^ 4) (hCapFits : cap + 1 ≤ 256 ^ 4) :
    (querySetFormat_boundedExact d actionCount cap hActFits hCapFits).bounds.maxBytes =
      cap * (4 * d + 4) + 12 := by
  simp only [querySetFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.fin_boundedExact,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair,
    Checkpoint.CodecResourceBounds.repeatCount, Checkpoint.CodecResourceBounds.fixedBytes,
    latentQueryFormat_maxBytes]

theorem querySetFormat_refuses_misaligned (d actionCount cap : Nat)
    (hActFits : actionCount ≤ 256 ^ 4) (hCapFits : cap + 1 ≤ 256 ^ 4)
    (entries : Vector (LatentQuery d actionCount) cap)
    (writeCursor readCursor : Fin cap) (popFin : Fin (cap + 1))
    (hLt : popFin.val < cap) (hNe : writeCursor.val ≠ popFin.val)
    (suffix : List UInt8) :
    (querySetFormat d actionCount cap).decode
      (((latentQueryFormat d actionCount).vector cap).encode entries ++
        (Checkpoint.Format.fin 4 cap).encode writeCursor ++
        (Checkpoint.Format.fin 4 cap).encode readCursor ++
        (Checkpoint.Format.fin 4 (cap + 1)).encode popFin ++ suffix) = none := by
  have hCapLe : cap ≤ 256 ^ 4 := Nat.le_trans (Nat.le_succ cap) hCapFits
  have hRawBe := Checkpoint.Format.pair_boundedExact
    (Checkpoint.Format.vector_boundedExact
      (latentQueryFormat_boundedExact d actionCount hActFits) cap)
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.fin_boundedExact 4 cap hCapLe)
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.fin_boundedExact 4 cap hCapLe)
        (Checkpoint.Format.fin_boundedExact 4 (cap + 1) hCapFits)))
  have hRaw := hRawBe.exact.lawful (entries, (writeCursor, (readCursor, popFin))) suffix
  have hBytes :
      ((latentQueryFormat d actionCount).vector cap).encode entries ++
        (Checkpoint.Format.fin 4 cap).encode writeCursor ++
        (Checkpoint.Format.fin 4 cap).encode readCursor ++
        (Checkpoint.Format.fin 4 (cap + 1)).encode popFin ++ suffix =
      (((latentQueryFormat d actionCount).vector cap).pair
        ((Checkpoint.Format.fin 4 cap).pair
          ((Checkpoint.Format.fin 4 cap).pair (Checkpoint.Format.fin 4 (cap + 1))))).encode
        (entries, (writeCursor, (readCursor, popFin))) ++ suffix := by
    simp [Checkpoint.Format.pair, List.append_assoc]
  rw [hBytes]
  simp only [querySetFormat, Checkpoint.Format.filterMap]
  rw [hRaw]
  simp [Nat.ne_of_lt hLt, hNe]

@[expose] def linearHeadFormat (d : Nat) : Checkpoint.Format (LinearHead d) :=
  ((modelWeightFormat.vector d).pair modelWeightFormat).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun h => (h.weights, h.bias))

@[expose] def linearHeadFormat_boundedExact (d : Nat) : (linearHeadFormat d).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d).named 1)
      (modelWeightFormat_boundedExact.named 2))
    (fun h => by cases h; rfl)
    (fun raw => by cases raw; rfl)
    0x4c494e4845414431

theorem linearHeadFormat_maxBytes (d : Nat) :
    (linearHeadFormat_boundedExact d).bounds.maxBytes = 4 * d + 4 := by
  simp only [linearHeadFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.repeatCount,
    modelWeightFormat_maxBytes]
  omega

@[expose] def plannerStateFormat (cfg : PlannerConfig) : Checkpoint.Format (PlannerState cfg) :=
  ((latentModelStateFormat cfg.model).pair
    ((querySetFormat cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity).pair
      ((linearHeadFormat cfg.model.latentDim).pair
        (((linearHeadFormat cfg.model.latentDim).vector cfg.model.actionCount).pair
          Checkpoint.u64Codec.format)))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2⟩)
    (fun s => (s.model, (s.queries, (s.stateValue, (s.actionValues, s.totalBackups)))))

@[expose] def plannerStateFormat_boundedExact (cfg : PlannerConfig) :
    (plannerStateFormat cfg).BoundedExact :=
  have hActFits : cfg.model.actionCount ≤ 256 ^ 4 :=
    Nat.le_trans cfg.model.actionCountBound (by decide)
  have hCapFits : cfg.queryCapacity + 1 ≤ 256 ^ 4 :=
    Nat.le_trans (Nat.succ_le_succ cfg.queryCapacityBound) (by decide)
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (latentModelStateFormat_boundedExact cfg.model)
      (Checkpoint.Format.pair_boundedExact
        (querySetFormat_boundedExact cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity
          hActFits hCapFits)
        (Checkpoint.Format.pair_boundedExact
          (linearHeadFormat_boundedExact cfg.model.latentDim)
          (Checkpoint.Format.pair_boundedExact
            (Checkpoint.Format.vector_boundedExact
              (linearHeadFormat_boundedExact cfg.model.latentDim) cfg.model.actionCount)
            (Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical)))))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨m, q, v, av, tb⟩; rfl)

theorem plannerStateFormat_refuses_misaligned_querySet (cfg : PlannerConfig)
    (model : LatentModelState cfg.model)
    (entries : Vector (LatentQuery cfg.model.latentDim cfg.model.actionCount) cfg.queryCapacity)
    (writeCursor readCursor : Fin cfg.queryCapacity) (popFin : Fin (cfg.queryCapacity + 1))
    (hLt : popFin.val < cfg.queryCapacity) (hNe : writeCursor.val ≠ popFin.val)
    (tail : List UInt8) :
    (plannerStateFormat cfg).decode
      ((latentModelStateFormat cfg.model).encode model ++
        (((latentQueryFormat cfg.model.latentDim cfg.model.actionCount).vector
            cfg.queryCapacity).encode entries ++
          (Checkpoint.Format.fin 4 cfg.queryCapacity).encode writeCursor ++
          (Checkpoint.Format.fin 4 cfg.queryCapacity).encode readCursor ++
          (Checkpoint.Format.fin 4 (cfg.queryCapacity + 1)).encode popFin ++ tail)) = none := by
  have hActFits : cfg.model.actionCount ≤ 256 ^ 4 :=
    Nat.le_trans cfg.model.actionCountBound (by decide)
  have hCapFits : cfg.queryCapacity + 1 ≤ 256 ^ 4 :=
    Nat.le_trans (Nat.succ_le_succ cfg.queryCapacityBound) (by decide)
  have hModel := (latentModelStateFormat_boundedExact cfg.model).exact.lawful model
    (((latentQueryFormat cfg.model.latentDim cfg.model.actionCount).vector
        cfg.queryCapacity).encode entries ++
      (Checkpoint.Format.fin 4 cfg.queryCapacity).encode writeCursor ++
      (Checkpoint.Format.fin 4 cfg.queryCapacity).encode readCursor ++
      (Checkpoint.Format.fin 4 (cfg.queryCapacity + 1)).encode popFin ++ tail)
  have hQs := querySetFormat_refuses_misaligned cfg.model.latentDim cfg.model.actionCount
    cfg.queryCapacity hActFits hCapFits entries writeCursor readCursor popFin hLt hNe tail
  simp only [plannerStateFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
    Checkpoint.Format.pair, bind, Option.bind]
  rw [hModel]
  simp only [hQs]

@[expose] def modelWeightLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact (.range32 weightRange.lower.bits weightRange.upper.bits .binary32)
@[expose] def modelTraceLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact (.range32 traceRange.lower.bits traceRange.upper.bits .binary32)
@[expose] def latentScalarLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact (.range32 Acorn.Poly.unitSigned.lower.bits Acorn.Poly.unitSigned.upper.bits .binary32)
@[expose] def validOptionTrackLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact (.iso 0x4f5054545241434b
    (.sum (.field 1 .unit) (.sum (.field 2 (.fin 4)) (.field 3 (.fin 4)))))
theorem validOptionTrackFormat_layout_eq (optionCount : Nat) (hFits : optionCount ≤ 256 ^ 4) :
    (validOptionTrackFormat_boundedExact optionCount hFits).layout = validOptionTrackLayout := by
  simp only [validOptionTrackLayout, validOptionTrackFormat_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.sum_boundedExact, Checkpoint.Format.unit_boundedExact,
    Checkpoint.Format.fin_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.unitCodec_boundedCanonical, Checkpoint.WireLayout.map1_exact,
    Checkpoint.WireLayout.map2_exact]
@[expose] def transitionSliceTailLayout : Checkpoint.WireLayout → Prop :=
  let wVec := Checkpoint.WireLayout.map1 .vector modelWeightLayout
  Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 4) wVec)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 5) wVec)
      (Checkpoint.WireLayout.map1 (.field 6) modelWeightLayout))
@[expose] def transitionSliceLayout : Checkpoint.WireLayout → Prop :=
  let wVec := Checkpoint.WireLayout.map1 .vector modelWeightLayout
  Checkpoint.WireLayout.map1 (.iso 0x5452414e534c4331)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) wVec)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) wVec)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) wVec)
          transitionSliceTailLayout)))
theorem transitionSliceFormat_layout_eq (d : Nat) :
    (transitionSliceFormat_boundedExact d).layout = transitionSliceLayout := by
  simp only [transitionSliceLayout, transitionSliceTailLayout, modelWeightLayout,
    transitionSliceFormat_boundedExact, modelWeightFormat_boundedExact,
    bounded32Format_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]
@[expose] def gvfHeadStateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x4756464845414431)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector modelWeightLayout))
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) modelWeightLayout)
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.map1 .vector modelTraceLayout))
          (Checkpoint.WireLayout.map1 (.field 4) latentScalarLayout))))
theorem gvfHeadStateFormat_layout_eq (d : Nat) :
    (gvfHeadStateFormat_boundedExact d).layout = gvfHeadStateLayout := by
  simp only [gvfHeadStateLayout, modelWeightLayout, modelTraceLayout, latentScalarLayout,
    gvfHeadStateFormat_boundedExact, modelWeightFormat_boundedExact, modelTraceFormat_boundedExact,
    latentScalarFormat_boundedExact, bounded32Format_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact,
    Checkpoint.WireLayout.map2_exact]
theorem modelWeightLayout_specHash :
    Checkpoint.WireLayout.SpecHash modelWeightLayout 0xe2a1ed8de3d2d7d7 := by
  unfold modelWeightLayout; exact .of_exact (by decide)
theorem modelTraceLayout_specHash :
    Checkpoint.WireLayout.SpecHash modelTraceLayout 0x52fbdff27a3f103a := by
  unfold modelTraceLayout; exact .of_exact (by decide)
theorem latentScalarLayout_specHash :
    Checkpoint.WireLayout.SpecHash latentScalarLayout 0xe9b8bdb0e8bc1bf5 := by
  unfold latentScalarLayout; exact .of_exact (by decide)
theorem validOptionTrackLayout_specHash :
    Checkpoint.WireLayout.SpecHash validOptionTrackLayout 0x95df814a0b347c93 := by
  unfold validOptionTrackLayout; exact .of_exact (by decide)
theorem transitionSliceTailLayout_specHash :
    Checkpoint.WireLayout.SpecHash transitionSliceTailLayout 0x86769d47ecdb2612 := by
  let wVec := modelWeightLayout_specHash.map1_vector
  unfold transitionSliceTailLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((wVec.map1_field 4).map2_pair ((wVec.map1_field 5).map2_pair
      (modelWeightLayout_specHash.map1_field 6))) (by decide)
theorem transitionSliceLayout_specHash :
    Checkpoint.WireLayout.SpecHash transitionSliceLayout 0x369691b7750ef8c2 := by
  let wVec := modelWeightLayout_specHash.map1_vector
  unfold transitionSliceLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((wVec.map1_field 1).map2_pair ((wVec.map1_field 2).map2_pair
      ((wVec.map1_field 3).map2_pair transitionSliceTailLayout_specHash))).map1_iso
      0x5452414e534c4331)) (by decide)
theorem gvfHeadStateLayout_specHash :
    Checkpoint.WireLayout.SpecHash gvfHeadStateLayout 0x3c96b3690e1b8237 := by
  unfold gvfHeadStateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((modelWeightLayout_specHash.map1_vector.map1_field 1).map2_pair
      ((modelWeightLayout_specHash.map1_field 2).map2_pair
        ((modelTraceLayout_specHash.map1_vector.map1_field 3).map2_pair
          (latentScalarLayout_specHash.map1_field 4)))).map1_iso 0x4756464845414431)) (by decide)

@[expose] def latentQueryLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x4c41545155455259)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector latentScalarLayout))
      (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.exact (.fin 4))))

theorem latentQueryFormat_layout_eq (d actionCount : Nat) (hFits : actionCount ≤ 256 ^ 4) :
    (latentQueryFormat_boundedExact d actionCount hFits).layout = latentQueryLayout := by
  simp only [latentQueryLayout, latentScalarLayout, latentQueryFormat_boundedExact,
    latentScalarFormat_boundedExact, bounded32Format_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.fin_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]

@[expose] def querySetLayout : Checkpoint.WireLayout → Prop :=
  let f4 := Checkpoint.WireLayout.exact (.fin 4)
  Checkpoint.WireLayout.map1 (.refine 0x5155455259534554)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector latentQueryLayout))
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) f4)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) f4)
          (Checkpoint.WireLayout.map1 (.field 4) f4))))

theorem querySetFormat_layout_eq (d actionCount cap : Nat)
    (hActFits : actionCount ≤ 256 ^ 4) (hCapFits : cap + 1 ≤ 256 ^ 4) :
    (querySetFormat_boundedExact d actionCount cap hActFits hCapFits).layout = querySetLayout := by
  simp only [querySetLayout, querySetFormat_boundedExact, latentQueryFormat_layout_eq,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.fin_boundedExact]

@[expose] def linearHeadLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x4c494e4845414431)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector modelWeightLayout))
      (Checkpoint.WireLayout.map1 (.field 2) modelWeightLayout))

theorem linearHeadFormat_layout_eq (d : Nat) :
    (linearHeadFormat_boundedExact d).layout = linearHeadLayout := by
  simp only [linearHeadLayout, modelWeightLayout, linearHeadFormat_boundedExact,
    modelWeightFormat_boundedExact, bounded32Format_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact,
    Checkpoint.WireLayout.map2_exact]

theorem latentQueryLayout_specHash :
    Checkpoint.WireLayout.SpecHash latentQueryLayout 0xfca225290301eee4 := by
  have hf := Checkpoint.WireLayout.SpecHash.of_exact (l := .fin 4) rfl
  unfold latentQueryLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((latentScalarLayout_specHash.map1_vector.map1_field 1).map2_pair
      (hf.map1_field 2)).map1_iso 0x4c41545155455259)) (by decide)

theorem querySetLayout_specHash :
    Checkpoint.WireLayout.SpecHash querySetLayout 0x4f7188cedd413967 := by
  have hf := Checkpoint.WireLayout.SpecHash.of_exact (l := .fin 4) rfl
  unfold querySetLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((latentQueryLayout_specHash.map1_vector.map1_field 1).map2_pair
      ((hf.map1_field 2).map2_pair ((hf.map1_field 3).map2_pair (hf.map1_field 4)))).map1_refine
      0x5155455259534554)) (by decide)

theorem linearHeadLayout_specHash :
    Checkpoint.WireLayout.SpecHash linearHeadLayout 0xbdf687bf8aadedfa := by
  unfold linearHeadLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((modelWeightLayout_specHash.map1_vector.map1_field 1).map2_pair
      (modelWeightLayout_specHash.map1_field 2)).map1_iso 0x4c494e4845414431)) (by decide)

end Acorn.V2.AmortizedPlanner
