module

public import AcornContracts.Composition
public import AcornContracts.Cost
public import AcornContracts.Format
public import AcornContracts.Provenance
public import AcornPrimitives.Exploration

@[expose] public section

namespace AcornCandidate.TrackASeam

open Acorn Acorn.Checkpoint Acorn.Composition Acorn.Features

inductive SeamSite where
  | inspectRun
  | serveRun
  | fallback
  | codecOp
  deriving DecidableEq

structure ExplorerSeamState (count : Word.Count) where
  active : Option (ExploratoryRun count)
  servedSteps : UInt64

structure ExplorerSeamOutput (count : Word.Count) where
  action : Action count.word.toNat
  explored : Bool
  deriving DecidableEq

def ExplorerSeamState.initial (count : Word.Count) : ExplorerSeamState count where
  active := none
  servedSteps := 0

def ExplorerSeamState.invariant {count : Word.Count} (state : ExplorerSeamState count) : Prop :=
  match state.active with
  | none => True
  | some run => 0 < run.remaining.val

theorem ExplorerSeamState.initial_invariant (count : Word.Count) :
    (ExplorerSeamState.initial count).invariant :=
  trivial

def baselineExplorerStep (count : Word.Count)
    (ctx : Option (ExploratoryRun count)) (fallback : Action count.word.toNat) :
    ExplorerSeamOutput count × Option (ExploratoryRun count) :=
  match ctx with
  | none => (⟨fallback, false⟩, none)
  | some run =>
    match run.serve with
    | none => (⟨fallback, false⟩, none)
    | some (act, nextRun) =>
      if 0 < nextRun.remaining.val then
        (⟨act, true⟩, some nextRun)
      else
        (⟨act, true⟩, none)

def seamStepCosted (count : Word.Count)
    (state : ExplorerSeamState count) (fallback : Action count.word.toNat) :
    CostedWith SeamSite (ExplorerSeamOutput count × ExplorerSeamState count) :=
  CostedWith.charge .inspectRun <|
    match state.active with
    | none => CostedWith.op .fallback (⟨fallback, false⟩, ⟨none, state.servedSteps⟩)
    | some run =>
      match run.serve with
      | none => CostedWith.op .fallback (⟨fallback, false⟩, ⟨none, state.servedSteps⟩)
      | some (act, nextRun) =>
        if 0 < nextRun.remaining.val then
          CostedWith.op .serveRun (⟨act, true⟩, ⟨some nextRun, state.servedSteps + 1⟩)
        else
          CostedWith.op .serveRun (⟨act, true⟩, ⟨none, state.servedSteps + 1⟩)

def seamStep (count : Word.Count)
    (state : ExplorerSeamState count) (fallback : Action count.word.toNat) :
    ExplorerSeamOutput count × ExplorerSeamState count :=
  (seamStepCosted count state fallback).val

theorem seamStep_preserves_invariant (count : Word.Count)
    (state : ExplorerSeamState count) (fallback : Action count.word.toNat) :
    (seamStep count state fallback).2.invariant := by
  unfold seamStep seamStepCosted
  rw [CostedWith.charge_val]
  cases state.active with
  | none =>
    simp only [CostedWith.op_val, ExplorerSeamState.invariant]
  | some run =>
    dsimp only
    cases run.serve with
    | none =>
      simp only [CostedWith.op_val, ExplorerSeamState.invariant]
    | some served =>
      cases served with
      | mk act nextRun =>
        dsimp only
        by_cases hPos : 0 < nextRun.remaining.val
        · simp only [hPos, ↓reduceIte, CostedWith.op_val, ExplorerSeamState.invariant]
        · simp only [hPos, ↓reduceIte, CostedWith.op_val, ExplorerSeamState.invariant]

def seamStepWork (κ : CostsOf SeamSite) : Nat :=
  κ .inspectRun + (κ .serveRun + κ .fallback)

theorem seamStepCosted_within (count : Word.Count) (κ : CostsOf SeamSite)
    (state : ExplorerSeamState count) (fallback : Action count.word.toNat) :
    (seamStepCosted count state fallback).Within κ (seamStepWork κ) := by
  unfold seamStepCosted seamStepWork
  refine CostedWith.charge_within ?_
  cases state.active with
  | none =>
    exact (CostedWith.op_within SeamSite.fallback _ κ).mono (by omega)
  | some run =>
    dsimp only
    cases run.serve with
    | none =>
      exact (CostedWith.op_within SeamSite.fallback _ κ).mono (by omega)
    | some served =>
      cases served with
      | mk act nextRun =>
        dsimp only
        by_cases hPos : 0 < nextRun.remaining.val
        · simp only [hPos, ↓reduceIte]
          exact (CostedWith.op_within SeamSite.serveRun _ κ).mono (by omega)
        · simp only [hPos, ↓reduceIte]
          exact (CostedWith.op_within SeamSite.serveRun _ κ).mono (by omega)

def exploratoryRunFormat (count : Word.Count) : Format (ExploratoryRun count) :=
  ((Format.fin 8 count.word.toNat).pair (Format.fin 1 explorationCap)).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun run => (run.action, run.remaining))

def exploratoryRunFormat_boundedExact (count : Word.Count) :
    (exploratoryRunFormat count).BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact
      (Format.fin_boundedExact 8 count.word.toNat (Nat.le_of_lt count.word.toNat_lt))
      (Format.fin_boundedExact 1 explorationCap (by decide)))
    (fun run => by cases run; rfl)
    (fun raw => by cases raw; rfl)

def explorerSeamFormat (count : Word.Count) : Format (ExplorerSeamState count) :=
  ((exploratoryRunFormat count).option.pair u64Codec.format).map
    (fun raw => ⟨raw.1, raw.2⟩)
    (fun state => (state.active, state.servedSteps))

def explorerSeamFormat_boundedExact (count : Word.Count) :
    (explorerSeamFormat count).BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact
      (Format.option_boundedExact (exploratoryRunFormat_boundedExact count))
      (Format.ofCodecBounded u64Codec_boundedCanonical))
    (fun state => by cases state; rfl)
    (fun raw => by cases raw; rfl)

def chargeCodecWork : Nat → {α : Type} → α → CostedWith SeamSite α
  | 0, _, value => CostedWith.pure value
  | 1, _, value => CostedWith.op .codecOp value
  | n + 2, _, value => CostedWith.charge .codecOp (chargeCodecWork (n + 1) value)

theorem chargeCodecWork_val {α : Type} :
    ∀ (n : Nat) (value : α), (chargeCodecWork n value).val = value
  | 0, value => CostedWith.pure_val value
  | 1, value => CostedWith.op_val SeamSite.codecOp value
  | n + 2, value =>
    (CostedWith.charge_val SeamSite.codecOp _).trans (chargeCodecWork_val (n + 1) value)

theorem chargeCodecWork_within {α : Type} :
    ∀ (n : Nat) (value : α) (κ : CostsOf SeamSite),
      (chargeCodecWork n value).Within κ (n * κ .codecOp)
  | 0, value, κ => by
    simp only [chargeCodecWork, Nat.zero_mul]
    exact CostedWith.pure_within value κ
  | 1, value, κ => by
    simp only [chargeCodecWork, Nat.one_mul]
    exact CostedWith.op_within .codecOp value κ
  | n + 2, value, κ => by
    simp only [chargeCodecWork]
    refine (CostedWith.charge_within (site := .codecOp)
      (chargeCodecWork_within (n + 1) value κ)).mono ?_
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul]
    omega

def explorerSeamCodec (count : Word.Count) : ExactCodec (ExplorerSeamState count) SeamSite :=
  let be := explorerSeamFormat_boundedExact count
  { format := explorerSeamFormat count
    exact := be.exact
    budget :=
      { maxBytes := be.bounds.maxBytes
        encodeWorkBound := be.bounds.maxEncodeSteps
        decodeWorkBound := be.bounds.maxDecodeSteps
        memoryBoundBytes := be.bounds.maxHeapBytes }
    encodedBounded := be.encodedBounded
    encodeCosted := fun value => chargeCodecWork be.bounds.maxEncodeSteps
      ((explorerSeamFormat count).encode value)
    decodeCosted := fun bytes => chargeCodecWork be.bounds.maxDecodeSteps
      ((explorerSeamFormat count).decode bytes)
    encodeMatches := fun value => chargeCodecWork_val _ _
    decodeMatches := fun bytes => chargeCodecWork_val _ _
    encodeWork := fun κ => be.bounds.maxEncodeSteps * κ .codecOp
    decodeWork := fun κ => be.bounds.maxDecodeSteps * κ .codecOp
    encodeWithin := fun κ value => chargeCodecWork_within _ _ κ
    decodeWithin := fun κ bytes => chargeCodecWork_within _ _ κ
    encodeUnitBound := by simp
    decodeUnitBound := by simp }

def explorerSeamPartition (count : Word.Count) : StatePartition (ExplorerSeamState count) where
  learned := ⟨Option (ExploratoryRun count), ExplorerSeamState.active⟩
  auxiliary := ⟨UInt64, ExplorerSeamState.servedSteps⟩
  reconstruct := fun active servedSteps => ⟨active, servedSteps⟩
  splitReconstruct := fun state => by cases state; rfl
  learnedReconstruct := fun _ _ => rfl
  auxiliaryReconstruct := fun _ _ => rfl

def explorerSeamStatefulContract (count : Word.Count) :
    StatefulContract (ExplorerSeamState count) (Action count.word.toNat)
      (ExplorerSeamOutput count) SeamSite where
  Invariant := ExplorerSeamState.invariant
  initial := ExplorerSeamState.initial count
  initialValid := ExplorerSeamState.initial_invariant count
  step := seamStepCosted count
  stepPreserves := fun state fallback _ => seamStep_preserves_invariant count state fallback
  maxBytes := (explorerSeamFormat_boundedExact count).bounds.maxBytes
  codec := explorerSeamCodec count
  codecBytesFit := Nat.le_refl _
  stepWork := seamStepWork
  stepWithin := fun κ state fallback _ => seamStepCosted_within count κ state fallback
  partition := explorerSeamPartition count
  departures := [.explorationDuration]

end AcornCandidate.TrackASeam
