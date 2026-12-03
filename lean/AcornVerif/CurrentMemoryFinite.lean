module

public import AcornVerif.CurrentAccounting
public import AcornVerif.CurrentRunningMemory
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace AcornVerif.CurrentMemoryFinite
open Acorn Acorn.Checkpoint Acorn.Features Acorn.Handcrafted Acorn.Lifetime

def sameLearners (construction : AgentConstruction) : Setoid construction.State where
  r first second :=
    CurrentAccounting.learners first.agent.control =
      CurrentAccounting.learners second.agent.control
  iseqv := ⟨fun _ => rfl, fun same => same.symm, fun first second => first.trans second⟩

abbrev Memory (construction : AgentConstruction) : Type :=
  Quotient (sameLearners construction)

def canonicalControl (construction : AgentConstruction)
    (control : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension) :
    TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension :=
  CurrentAccounting.relabel control (Stats.initial Grid.interface.layout)

theorem canonicalControl_of_same (construction : AgentConstruction)
    (first second : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension)
    (same : CurrentAccounting.learners first = CurrentAccounting.learners second) :
    canonicalControl construction first = canonicalControl construction second := by
  have relabeled := CurrentAccounting.relabel_of_learners first second same
  rw [relabeled]
  rfl

theorem same_of_canonicalControl (construction : AgentConstruction)
    (first second : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension)
    (same : canonicalControl construction first = canonicalControl construction second) :
    CurrentAccounting.learners first = CurrentAccounting.learners second :=
  ((CurrentAccounting.learners_relabel first _).symm.trans
    (congrArg CurrentAccounting.learners same)).trans
    (CurrentAccounting.learners_relabel second _)

def controlBytes (construction : AgentConstruction)
    (control : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension) : List UInt8 :=
  (controlFormat Grid.interface construction.profile construction.config
    construction.criterion construction.dimension).encode
    (canonicalControl construction control)

def controlCode (construction : AgentConstruction)
    (control : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension) : Nat :=
  CurrentRunningMemory.code (controlBytes construction control)

theorem controlCode_of_same (construction : AgentConstruction)
    (first second : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension)
    (same : CurrentAccounting.learners first = CurrentAccounting.learners second) :
    controlCode construction first = controlCode construction second := by
  unfold controlCode controlBytes
  rw [canonicalControl_of_same construction first second same]

theorem controlCode_injective (construction : AgentConstruction)
    (first second : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension)
    (same : controlCode construction first = controlCode construction second) :
    CurrentAccounting.learners first = CurrentAccounting.learners second := by
  have bytes : controlBytes construction first = controlBytes construction second :=
    CurrentRunningMemory.code_injective _ _ same
  have exact := CurrentImage.controlFormat_exact Grid.interface construction.profile
    construction.config construction.criterion construction.dimension
  have one := exact.lawful (canonicalControl construction first) []
  have two := exact.lawful (canonicalControl construction second) []
  change (controlFormat Grid.interface construction.profile construction.config
      construction.criterion construction.dimension).decode
      (controlBytes construction first ++ []) = _ at one
  change (controlFormat Grid.interface construction.profile construction.config
      construction.criterion construction.dimension).decode
      (controlBytes construction second ++ []) = _ at two
  rw [bytes, two] at one
  have controls : canonicalControl construction second = canonicalControl construction first :=
    congrArg Prod.fst (Option.some.inj one)
  exact same_of_canonicalControl construction first second controls.symm

theorem initial_records_zero : ∀ discounts : List Discount,
    ∀ value ∈ CurrentCheckpointSize.recordsNaturals (DemonRecords.initial discounts), value = 0
  | [], _, member => by
    rw [DemonRecords.initial_nil] at member
    exact nomatch member
  | _ :: rest, value, member => by
    rw [DemonRecords.initial_cons] at member
    rcases List.mem_cons.mp member with zero | later
    · exact zero
    · exact initial_records_zero rest value later

theorem initial_stats_allowed (discounts : List Discount) :
    CurrentCheckpointSize.Allowed
      (CurrentCheckpointSize.statsNaturals (Stats.initial discounts)) := by
  intro value member
  rcases List.mem_append.mp member with record | point
  · rw [initial_records_zero discounts value record]
    exact CurrentRunningMemory.natural_allowed (Nat.pow_pos (by decide))
  · obtain ⟨entry, listed, inside⟩ := List.mem_flatMap.mp point
    change entry ∈ (Vector.replicate Acorn.FeatureConstants.historyBins
      (none : Option AgreementPoint)).toList at listed
    rw [Vector.toList_replicate] at listed
    rw [List.eq_of_mem_replicate listed] at inside
    cases inside

theorem controlBytes_length (construction : AgentConstruction)
    (control : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension) :
    (controlBytes construction control).length ≤ imageBytes construction :=
  CurrentCheckpointSize.controlFormat_fits (canonicalControl construction control)
    (initial_stats_allowed Grid.interface.layout)

theorem controlCode_lt (construction : AgentConstruction)
    (control : TemporalControl Grid.interface construction.profile construction.config
      construction.criterion construction.dimension) :
    controlCode construction control < 2 ^ (8 * (imageBytes construction + 1)) := by
  have size := controlBytes_length construction control
  calc controlCode construction control
      < 256 ^ ((controlBytes construction control).length + 1) := CurrentRunningMemory.code_lt _
    _ ≤ 256 ^ (imageBytes construction + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ size)
    _ = 2 ^ (8 * (imageBytes construction + 1)) := (Nat.pow_mul 2 8 _).symm

def memoryCode (construction : AgentConstruction) : Memory construction → Nat :=
  Quotient.lift (fun state : construction.State => controlCode construction state.agent.control)
    (fun first second same =>
      controlCode_of_same construction first.agent.control second.agent.control same)

theorem memoryCode_injective (construction : AgentConstruction) :
    Function.Injective (memoryCode construction) := by
  intro first second same
  refine Quotient.inductionOn₂ first second (fun left right equal => ?_) same
  exact Quotient.sound
    (controlCode_injective construction left.agent.control right.agent.control equal)

theorem memoryCode_lt (construction : AgentConstruction) (memory : Memory construction) :
    memoryCode construction memory < 2 ^ (8 * (imageBytes construction + 1)) :=
  Quotient.inductionOn memory fun state => controlCode_lt construction state.agent.control

theorem memory_bits (construction : AgentConstruction) :
    Nonempty (Memory construction ↪ Fin (2 ^ (8 * (imageBytes construction + 1)))) :=
  ⟨⟨fun memory => ⟨memoryCode construction memory, memoryCode_lt construction memory⟩,
    fun _ _ same => memoryCode_injective construction (Fin.mk.inj same)⟩⟩

theorem memory_finite (construction : AgentConstruction) : Finite (Memory construction) := by
  obtain ⟨embedding⟩ := memory_bits construction
  exact Finite.of_injective embedding embedding.injective

theorem quotient_finite (construction : AgentConstruction) (equiv : Setoid construction.State)
    (same : ∀ first second, equiv.r first second ↔
      CurrentAccounting.learners first.agent.control =
        CurrentAccounting.learners second.agent.control) :
    Finite (Quotient equiv) := by
  let code : Quotient equiv → Fin (2 ^ (8 * (imageBytes construction + 1))) :=
    Quotient.lift
      (fun state : construction.State =>
        ⟨controlCode construction state.agent.control,
          controlCode_lt construction state.agent.control⟩)
      (fun first second related => Fin.ext
        (controlCode_of_same construction first.agent.control second.agent.control
          ((same first second).mp related)))
  refine Finite.of_injective code fun first second equal => ?_
  refine Quotient.inductionOn₂ first second (fun left right equal => ?_) equal
  exact Quotient.sound ((same left right).mpr
    (controlCode_injective construction left.agent.control right.agent.control (Fin.mk.inj equal)))

end AcornVerif.CurrentMemoryFinite
