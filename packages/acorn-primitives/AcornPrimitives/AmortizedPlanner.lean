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
  deriving DecidableEq

def QuerySet.initial (d actionCount cap : Nat) (hAct : 0 < actionCount) (hCap : 0 < cap) :
    QuerySet d actionCount cap where
  entries := Vector.replicate cap (LatentQuery.initial d actionCount hAct)
  writeCursor := ⟨0, hCap⟩
  readCursor := ⟨0, hCap⟩

@[expose] def QuerySet.record {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) (q : LatentQuery d actionCount) : QuerySet d actionCount cap where
  entries := qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt
  writeCursor := ⟨(qs.writeCursor.val + 1) % cap, Nat.mod_lt _ hCap⟩
  readCursor := qs.readCursor

@[expose] def QuerySet.nextQuery {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) : LatentQuery d actionCount × QuerySet d actionCount cap :=
  (qs.entries.get qs.readCursor,
    { qs with readCursor := ⟨(qs.readCursor.val + 1) % cap, Nat.mod_lt _ hCap⟩ })

theorem QuerySet.record_readCursor {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) (q : LatentQuery d actionCount) :
    (qs.record hCap q).readCursor = qs.readCursor := rfl

theorem QuerySet.nextQuery_readCursor {d actionCount cap : Nat} (qs : QuerySet d actionCount cap)
    (hCap : 0 < cap) :
    (qs.nextQuery hCap).2.readCursor.val = (qs.readCursor.val + 1) % cap := rfl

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

def LinearHead.eval {d : Nat} (head : LinearHead d) (z : LatentVec d) : ValueScalar :=
  (head.evalCosted z).val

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

def LinearHead.update {d : Nat} (head : LinearHead d) (stepSize : UnitProb)
    (z : LatentVec d) (target : ValueScalar) : LinearHead d :=
  (head.updateCosted stepSize z target).val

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
    PlannerCosted (PlannerState cfg) := do
  let pulled ← CostedWith.op .queryOp (state.queries.nextQuery cfg.queryCapacityPos)
  let query := pulled.1
  let nextQueries := pulled.2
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
      totalBackups := state.totalBackups + 1 }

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
  refine CostedWith.bind_within_all (CostedWith.op_within .queryOp _ κ) fun pulled => ?_
  refine CostedWith.bind_mapSite_within_all
    (predictTransitionCosted_within state.model pulled.1.latent pulled.1.action
      (fun s => κ (.model s))) fun pred => ?_
  refine CostedWith.bind_within_all (state.stateValue.evalCosted_within pred.nextLatent κ)
    fun vNext => ?_
  refine CostedWith.bind_within_all
    ((state.actionValues.get pulled.1.action).updateCosted_within
      cfg.planStepSize pulled.1.latent (bellmanTarget cfg.gamma pred.reward vNext) κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (state.stateValue.updateCosted_within
      cfg.planStepSize pulled.1.latent (bellmanTarget cfg.gamma pred.reward vNext) κ)
    fun _ => CostedWith.op_within .backupStep _ κ

theorem dynaBackupStep_readCursor {cfg : PlannerConfig} (state : PlannerState cfg) :
    (dynaBackupStep state).queries.readCursor.val =
      (state.queries.readCursor.val + 1) % cfg.queryCapacity := by
  simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.bind_val, CostedWith.op_val,
    QuerySet.nextQuery]

theorem dynaBackupStep_totalBackups {cfg : PlannerConfig} (state : PlannerState cfg) :
    (dynaBackupStep state).totalBackups = state.totalBackups + 1 := by
  simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.bind_val, CostedWith.op_val]

theorem dynaBackupStep_model {cfg : PlannerConfig} (state : PlannerState cfg) :
    (dynaBackupStep state).model = state.model := by
  simp [dynaBackupStep, dynaBackupStepCosted, CostedWith.bind_val, CostedWith.op_val]

def runBackupsCosted {cfg : PlannerConfig} (budget : Nat) (state : PlannerState cfg) :
    PlannerCosted (PlannerState cfg × Nat) := do
  let steps ← CostedWith.range budget
  CostedWith.foldl
    (fun (acc : PlannerState cfg × Nat) (_ : Nat) => do
      let next ← dynaBackupStepCosted acc.1
      CostedWith.pure (next, acc.2 + 1))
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
    (step := fun (acc : PlannerState cfg × Nat) (_ : Nat) => do
      let next ← dynaBackupStepCosted acc.1
      CostedWith.pure (next, acc.2 + 1))
    (init := (state, 0))
    (items := List.range budget)
    (κ := κ)
    (bound := singleBackupWork cfg.model.latentDim κ + 0)
    (fun acc _ _ =>
      CostedWith.bind_within_all (dynaBackupStepCosted_within acc.1 κ) fun _ =>
        CostedWith.pure_within _ κ)
  rw [List.length_range] at hFold
  exact hFold

private theorem foldl_backups_invariants {cfg : PlannerConfig} (items : List Nat)
    (state : PlannerState cfg) (count : Nat) :
    let res := items.foldl (fun (acc : PlannerState cfg × Nat) (_ : Nat) =>
      (dynaBackupStep acc.1, acc.2 + 1)) (state, count)
    res.2 = count + items.length ∧
      res.1.queries.readCursor.val =
        (state.queries.readCursor.val + items.length) % cfg.queryCapacity ∧
      res.1.totalBackups = state.totalBackups + items.length.toUInt64 ∧
      res.1.model = state.model := by
  induction items generalizing state count with
  | nil =>
    dsimp only [List.foldl_nil, List.length_nil]
    refine ⟨(Nat.add_zero count).symm, ?_, by simp, rfl⟩
    rw [Nat.add_zero]
    exact (Nat.mod_eq_of_lt state.queries.readCursor.isLt).symm
  | cons _ tail ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hRest := ih (dynaBackupStep state) (count + 1)
    have hCur := dynaBackupStep_readCursor state
    have hTot := dynaBackupStep_totalBackups state
    have hMod := dynaBackupStep_model state
    refine ⟨by omega, ?_, ?_, by rw [hRest.2.2.2, hMod]⟩
    · rw [hRest.2.1, hCur, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 tail.length]
    · rw [hRest.2.2.1, hTot]
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1]
      omega

theorem runBackups_invariants {cfg : PlannerConfig} (budget : Nat) (state : PlannerState cfg) :
    (runBackups budget state).2 = budget ∧
      (runBackups budget state).1.queries.readCursor.val =
        (state.queries.readCursor.val + budget) % cfg.queryCapacity ∧
      (runBackups budget state).1.totalBackups = state.totalBackups + budget.toUInt64 ∧
      (runBackups budget state).1.model = state.model := by
  have hStep : runBackups budget state =
      (List.range budget).foldl
        (fun (acc : PlannerState cfg × Nat) (_ : Nat) => (dynaBackupStep acc.1, acc.2 + 1))
        (state, 0) := by
    simp [runBackups, runBackupsCosted, CostedWith.bind_val, CostedWith.range_val,
      CostedWith.foldl_val, CostedWith.pure_val, dynaBackupStep]
  rw [hStep]
  have hInv := foldl_backups_invariants (List.range budget) state 0
  simpa only [List.length_range, Nat.zero_add] using hInv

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
    (state.queries.record cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩)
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
  let recordedQueries := state.queries.record cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩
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
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)).1

theorem learnAndPlan_updates {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).2.updates =
      .learnCurrent :: List.replicate cfg.planBudget .planBackup := by
  rw [learnAndPlan_eq_runBackups]
  dsimp only
  rw [(runBackups_invariants cfg.planBudget (afterLearnState state input)).1]

theorem learnAndPlan_readCursor_advances {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).1.queries.readCursor.val =
      (state.queries.readCursor.val + cfg.planBudget) % cfg.queryCapacity := by
  rw [learnAndPlan_eq_runBackups]
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)).2.1

theorem learnAndPlan_totalBackups {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).1.totalBackups = state.totalBackups + cfg.planBudget.toUInt64 := by
  rw [learnAndPlan_eq_runBackups]
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)).2.2.1

theorem learnAndPlan_model_eq {cfg : PlannerConfig} (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).1.model = LatentActionModel.step state.model input := by
  rw [learnAndPlan_eq_runBackups]
  exact (runBackups_invariants cfg.planBudget (afterLearnState state input)).2.2.2

theorem plansEveryStep {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) :
    PlannerUpdateKind.planBackup ∈ (learnAndPlan state input).2.updates := by
  rw [learnAndPlan_updates]
  exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt cfg.planBudgetPos, rfl⟩)

def latentQueryFormat (d actionCount : Nat) : Checkpoint.Format (LatentQuery d actionCount) :=
  ((latentScalarFormat.vector d).pair (Checkpoint.Format.fin 4 actionCount)).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun q => (q.latent, q.action))

def latentQueryFormat_boundedExact (d actionCount : Nat) (hFits : actionCount ≤ 256 ^ 4) :
    (latentQueryFormat d actionCount).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact latentScalarFormat_boundedExact d)
      (Checkpoint.Format.fin_boundedExact 4 actionCount hFits))
    (fun q => by cases q; rfl)
    (fun raw => by cases raw; rfl)

def querySetFormat (d actionCount cap : Nat) :
    Checkpoint.Format (QuerySet d actionCount cap) :=
  (((latentQueryFormat d actionCount).vector cap).pair
    ((Checkpoint.Format.fin 4 cap).pair (Checkpoint.Format.fin 4 cap))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2⟩)
    (fun qs => (qs.entries, (qs.writeCursor, qs.readCursor)))

def querySetFormat_boundedExact (d actionCount cap : Nat)
    (hActFits : actionCount ≤ 256 ^ 4) (hCapFits : cap ≤ 256 ^ 4) :
    (querySetFormat d actionCount cap).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact
        (latentQueryFormat_boundedExact d actionCount hActFits) cap)
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.fin_boundedExact 4 cap hCapFits)
        (Checkpoint.Format.fin_boundedExact 4 cap hCapFits)))
    (fun qs => by cases qs; rfl)
    (fun raw => by rcases raw with ⟨e, w, r⟩; rfl)

def linearHeadFormat (d : Nat) : Checkpoint.Format (LinearHead d) :=
  ((modelWeightFormat.vector d).pair modelWeightFormat).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun h => (h.weights, h.bias))

def linearHeadFormat_boundedExact (d : Nat) : (linearHeadFormat d).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.vector_boundedExact modelWeightFormat_boundedExact d)
      modelWeightFormat_boundedExact)
    (fun h => by cases h; rfl)
    (fun raw => by cases raw; rfl)

def plannerStateFormat (cfg : PlannerConfig) : Checkpoint.Format (PlannerState cfg) :=
  ((latentModelStateFormat cfg.model).pair
    ((querySetFormat cfg.model.latentDim cfg.model.actionCount cfg.queryCapacity).pair
      ((linearHeadFormat cfg.model.latentDim).pair
        (((linearHeadFormat cfg.model.latentDim).vector cfg.model.actionCount).pair
          Checkpoint.u64Codec.format)))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2⟩)
    (fun s => (s.model, (s.queries, (s.stateValue, (s.actionValues, s.totalBackups)))))

def plannerStateFormat_boundedExact (cfg : PlannerConfig) :
    (plannerStateFormat cfg).BoundedExact :=
  have hActFits : cfg.model.actionCount ≤ 256 ^ 4 :=
    Nat.le_trans cfg.model.actionCountBound (by decide)
  have hCapFits : cfg.queryCapacity ≤ 256 ^ 4 :=
    Nat.le_trans cfg.queryCapacityBound (by decide)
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

end Acorn.V2.AmortizedPlanner
