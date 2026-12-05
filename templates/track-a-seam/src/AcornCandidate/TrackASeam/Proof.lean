module

public import AcornCandidate.TrackASeam.Seam
public import AcornContractsVerif.CompositionLaws

@[expose] public section

namespace AcornCandidate.TrackASeam.Proof

open Acorn Acorn.Composition Acorn.Features
open AcornVerif.CompositionLaws
open AcornCandidate.TrackASeam

def baselineContextInv {count : Word.Count} (ctx : Option (ExploratoryRun count)) : Prop :=
  match ctx with
  | none => True
  | some run => 0 < run.remaining.val

def baselineContextStep (count : Word.Count)
    (ctx : Option (ExploratoryRun count)) (fallback : Action count.word.toNat)
    (_out : ExplorerSeamOutput count) : Option (ExploratoryRun count) :=
  (baselineExplorerStep count ctx fallback).2

def liftedBaselineAG (count : Word.Count) :
    AGContract (ExplorerSeamState count) (Action count.word.toNat) (ExplorerSeamOutput count) where
  Assume state _ := state.invariant
  Guarantee state fallback out next :=
    next.invariant ∧
    out = (baselineExplorerStep count state.active fallback).1 ∧
    next.active = (baselineExplorerStep count state.active fallback).2

def candidateExplorerAG (count : Word.Count) :
    AGContract (ExplorerSeamState count) (Action count.word.toNat) (ExplorerSeamOutput count) where
  Assume state _ := state.invariant
  Guarantee state fallback out next :=
    next.invariant ∧
    out = (baselineExplorerStep count state.active fallback).1 ∧
    next.active = (baselineExplorerStep count state.active fallback).2 ∧
    next.servedSteps = (if out.explored then state.servedSteps + 1 else state.servedSteps)

private theorem seamStep_serve_servedSteps (count : Word.Count) (servedSteps : UInt64)
    (fallback : Action count.word.toNat)
    (s : Option (Action count.word.toNat × ExploratoryRun count)) :
    let step : CostedWith SeamSite (ExplorerSeamOutput count × ExplorerSeamState count) :=
      match s with
      | none => CostedWith.op .fallback (⟨fallback, false⟩, ⟨none, servedSteps⟩)
      | some (act, nextRun) =>
        if 0 < nextRun.remaining.val then
          CostedWith.op .serveRun (⟨act, true⟩, ⟨some nextRun, servedSteps + 1⟩)
        else
          CostedWith.op .serveRun (⟨act, true⟩, ⟨none, servedSteps + 1⟩)
    step.val.2.servedSteps =
      if step.val.1.explored then servedSteps + 1 else servedSteps := by
  cases s with
  | none =>
    simp only [CostedWith.op_val, Bool.false_eq_true, ↓reduceIte]
  | some served =>
    cases served with
    | mk act nextRun =>
      dsimp only
      by_cases hPos : 0 < nextRun.remaining.val <;>
        simp only [hPos, ↓reduceIte, CostedWith.op_val]

theorem candidate_satisfies_ag (count : Word.Count) :
    (candidateExplorerAG count).Satisfied (seamStep count) := by
  intro state fallback _
  refine ⟨seamStep_preserves_invariant count state fallback, ?_, ?_, ?_⟩
  · unfold seamStep seamStepCosted baselineExplorerStep
    rw [CostedWith.charge_val]
    cases state.active with
    | none => exact congrArg Prod.fst (CostedWith.op_val SeamSite.fallback _)
    | some run =>
      dsimp only
      cases run.serve with
      | none => exact congrArg Prod.fst (CostedWith.op_val SeamSite.fallback _)
      | some served =>
        cases served with
        | mk act nextRun =>
          dsimp only
          by_cases hPos : 0 < nextRun.remaining.val <;>
            simp only [hPos, ↓reduceIte, CostedWith.op_val]
  · unfold seamStep seamStepCosted baselineExplorerStep
    rw [CostedWith.charge_val]
    cases state.active with
    | none =>
      simp only [CostedWith.op_val]
    | some run =>
      dsimp only
      cases run.serve with
      | none =>
        simp only [CostedWith.op_val]
      | some served =>
        cases served with
        | mk act nextRun =>
          dsimp only
          by_cases hPos : 0 < nextRun.remaining.val <;>
            simp only [hPos, ↓reduceIte, CostedWith.op_val]
  · unfold seamStep seamStepCosted
    rw [CostedWith.charge_val]
    cases state.active with
    | none =>
      simp only [CostedWith.op_val, Bool.false_eq_true, ↓reduceIte]
    | some run =>
      exact seamStep_serve_servedSteps count state.servedSteps fallback run.serve

theorem candidate_refines_baseline_ag (count : Word.Count) :
    (liftedBaselineAG count).Satisfied (seamStep count) :=
  AGContract.weaken_strengthen
    (first := candidateExplorerAG count)
    (second := liftedBaselineAG count)
    (fun _ _ hAssume => hAssume)
    (fun _ _ _ _ hGuarantee => ⟨hGuarantee.1, hGuarantee.2.1, hGuarantee.2.2.1⟩)
    (candidate_satisfies_ag count)

def explorerRuscContext (count : Word.Count) :
    RuscContext (ExplorerSeamState count) (Option (ExploratoryRun count)) where
  Rel state ctx := state.active = ctx
  Self := baselineContextInv

theorem candidate_rusc_preserved (count : Word.Count) :
    (explorerRuscContext count).Preserved (seamStep count) (baselineContextStep count) := by
  intro state ctx fallback hSelf hRel
  have hInv : state.invariant := by
    unfold ExplorerSeamState.invariant
    rw [hRel]
    exact hSelf
  have hAG := candidate_refines_baseline_ag count state fallback hInv
  have hNextEq : (seamStep count state fallback).2.active =
      (baselineExplorerStep count ctx fallback).2 := by
    rw [hAG.2.2, hRel]
  refine ⟨?_, hNextEq⟩
  unfold explorerRuscContext baselineContextStep baselineContextInv
  rw [← hNextEq]
  exact hAG.1

theorem candidate_rusc_iter (count : Word.Count)
    (initState : ExplorerSeamState count) (initCtx : Option (ExploratoryRun count))
    (hSelf0 : (explorerRuscContext count).Self initCtx)
    (hRel0 : (explorerRuscContext count).Rel initState initCtx)
    (inputs : Nat → Action count.word.toNat) (time : Nat) :
    (explorerRuscContext count).Self
        (ruscRun (seamStep count) (baselineContextStep count) initState initCtx inputs time).2 ∧
      (explorerRuscContext count).Rel
        (ruscRun (seamStep count) (baselineContextStep count) initState initCtx inputs time).1
        (ruscRun (seamStep count) (baselineContextStep count) initState initCtx inputs time).2 :=
  RuscContext.preserved_iter (explorerRuscContext count) (seamStep count)
    (baselineContextStep count) (candidate_rusc_preserved count)
    initState initCtx hSelf0 hRel0 inputs time

theorem candidate_bisimilar_baseline (count : Word.Count) :
    Grade1Bisimilar (seamStep count) (baselineExplorerStep count)
      (fun state ctx => state.active = ctx) := by
  intro state ctx fallback hRel
  unfold seamStep seamStepCosted baselineExplorerStep
  rw [CostedWith.charge_val, hRel]
  cases ctx with
  | none => simp only [CostedWith.op_val, and_self]
  | some run =>
    dsimp only
    cases run.serve with
    | none => simp only [CostedWith.op_val, and_self]
    | some served =>
      cases served with
      | mk act nextRun =>
        dsimp only
        by_cases hPos : 0 < nextRun.remaining.val <;>
          simp only [hPos, ↓reduceIte, CostedWith.op_val, and_self]

theorem candidate_trace_eq_baseline (count : Word.Count)
    (initState : ExplorerSeamState count) (initCtx : Option (ExploratoryRun count))
    (hInit : initState.active = initCtx)
    (inputs : Nat → Action count.word.toNat) (time : Nat) :
    (seamStep count (stepRun (seamStep count) initState inputs time) (inputs time)).1 =
      (baselineExplorerStep count
        (stepRun (baselineExplorerStep count) initCtx inputs time) (inputs time)).1 :=
  Grade1Bisimilar.trace_eq (candidate_bisimilar_baseline count) hInit inputs time

theorem explorerCodec_roundtrip (count : Word.Count)
    (state : ExplorerSeamState count) (suffix : List UInt8) :
    ((explorerSeamCodec count).decodeCosted
      (((explorerSeamCodec count).encodeCosted state).val ++ suffix)).val =
      some (state, suffix) :=
  ExactCodec.roundtrip_exact (explorerSeamCodec count) state suffix

theorem explorerCodec_canonical (count : Word.Count)
    (bytes : List UInt8) (state : ExplorerSeamState count) (rest : List UInt8)
    (decoded : ((explorerSeamCodec count).decodeCosted bytes).val = some (state, rest)) :
    bytes = ((explorerSeamCodec count).encodeCosted state).val ++ rest :=
  ExactCodec.canonical_exact (explorerSeamCodec count) bytes state rest decoded

def explorerUpgradeLens (count : Word.Count) :
    SymmetricUpgradeLens (Option (ExploratoryRun count)) (ExplorerSeamState count) Unit where
  migrate old := (⟨old, 0⟩, ())
  rollback new _ := new.active
  putrl _ := rfl

def explorerGrade2Upgrade (count : Word.Count) :
    VerifiedUpgrade (Option (ExploratoryRun count)) (ExplorerSeamState count) Unit
      (Option (ExploratoryRun count)) (Option (ExploratoryRun count)) where
  grade := .grade2
  oldInvariant := baselineContextInv
  newInvariant := ExplorerSeamState.invariant
  lens := explorerUpgradeLens count
  preservesInvariant _ hOld := hOld
  oldLearned := id
  newLearned := ExplorerSeamState.active
  grade2Preserved _ := ⟨id, fun _ _ h => h, fun _ _ => rfl⟩
  ownerAuthorized := True
  grade3RequiresAuth h := nomatch h
  migrationWorkBound := 1
  rollbackWorkBound := 1

end AcornCandidate.TrackASeam.Proof
