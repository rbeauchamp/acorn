module

public import AcornPrimitives.FeatureLifecycle
public import AcornVerif.CurrentLearnerCheck

@[expose] public section

namespace AcornVerif.CurrentFeatureConsumers
open Acorn Acorn.Features AcornVerif.CurrentLearner

variable {actions : Word.Count}

theorem managed_schedule {config : Acorn.Config} {dimension : Dimension}
    (learner : Managed config dimension) : ScheduleInv learner.state learner.phase := by
  rcases learner with ⟨state, phase, admitted⟩
  induction admitted with
  | initial => exact ⟨initial_core, initial_ready.1, fun _ => initial_ready⟩
  | transition entry permitted _ ih => exact entry_schedule entry _ _ permitted ih
  | durable checked => exact (CurrentLearnerCheck.resumable_iff _ _).mp checked

theorem managed_resumable {config : Acorn.Config} {dimension : Dimension}
    (learner : Managed config dimension) : learner.state.resumable learner.phase = true :=
  (CurrentLearnerCheck.resumable_iff _ _).mpr (managed_schedule learner)

theorem retire_absent {config : Acorn.Config} {dimension : Dimension}
    (state : NumericState config dimension) (feature : FeatIdx dimension)
    (unique : state.transient.eligible.toList.Nodup) :
    feature ∉ (state.retireIndex feature).transient.eligible := by
  rw [NumericState.retireIndex_def]
  split
  · rename_i pos found
    obtain ⟨valid, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have equality : state.transient.eligible[pos] = feature := by simpa using same
    have removed := swap_remove_absent state.transient.eligible pos valid unique
    rw [equality] at removed
    exact removed
  · rename_i found
    intro member
    have absent := Array.findIdx?_eq_none_iff.mp found feature member
    simp at absent

theorem managed_retire_absent {config : Acorn.Config} {dimension : Dimension}
    (learner : Managed config dimension) (feature : FeatIdx dimension) :
    feature ∉ (learner.retire feature).state.transient.eligible := by
  rw [Managed.retire_def, Managed.apply_state, SwiftTd.Entry.apply_def]
  exact retire_absent learner.state feature (managed_schedule learner).2.1

theorem ensemble_reset {config : Features.Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount}
    (ensemble : Ensemble actions config criterion dimension discounts) (feature : FeatIdx dimension)
    (reader : PackedLearner dimension) (member : reader ∈ (ensemble.retire feature).readers) :
    registers reader.2.state feature = Vector.replicate 9 Binary32.zero ∧
    (reader.2.state.weights.get feature).value = Binary32.zero ∧
    (reader.2.state.beta.get feature).value = reader.2.state.rails.initial.value ∧
    (∃ before ∈ ensemble.readers,
      reader.2.state.transient.vOld = before.2.state.transient.vOld ∧
      reader.2.state.transient.vDelta = before.2.state.transient.vDelta) ∧
    feature ∉ reader.2.state.transient.eligible := by
  rw [Ensemble.retire_readers] at member
  obtain ⟨before, beforeMember, same⟩ := List.mem_map.mp member
  subst reader
  have cleared := retire_registers before.2.state feature
  have rails : (before.2.state.retireIndex feature).rails = before.2.state.rails := by
    rw [NumericState.retireIndex_def]
    split <;> simp only [NumericState.writeBetaValue, NumericState.writeWeight,
      NumericState.clearFeatureRegisters, NumericState.writeZ, NumericState.writeP,
      NumericState.writeZBar, NumericState.writeDeltaWeight, NumericState.writeZDelta,
      NumericState.writeH, NumericState.writeHOld, NumericState.writeHTemp,
      NumericState.writeLastAlpha, NumericState.removeEligibleAt]
  have absent := managed_retire_absent before.2 feature
  have hst : (before.2.retire feature).state = before.2.state.retireIndex feature := by
    rw [Managed.retire_def, Managed.apply_state, SwiftTd.Entry.apply_def]
  change registers (before.2.retire feature).state feature = Vector.replicate 9 Binary32.zero ∧
    ((before.2.retire feature).state.weights.get feature).value = Binary32.zero ∧
    ((before.2.retire feature).state.beta.get feature).value =
      (before.2.retire feature).state.rails.initial.value ∧
    (∃ prior ∈ ensemble.readers,
      (before.2.retire feature).state.transient.vOld = prior.2.state.transient.vOld ∧
      (before.2.retire feature).state.transient.vDelta = prior.2.state.transient.vDelta) ∧
    feature ∉ (before.2.retire feature).state.transient.eligible
  rw [hst] at absent ⊢
  exact ⟨cleared.1, cleared.2.1,
    cleared.2.2.1.trans (congrArg (fun r : StepSizeRails before.1 => r.initial.value) rails.symm),
    ⟨before, beforeMember, cleared.2.2.2.1, cleared.2.2.2.2⟩,
    absent⟩

theorem managed_capacity {config : Acorn.Config} {dimension : Dimension}
    (learner : Managed config dimension) : learner.state.eligibleCount ≤ dimension.capacity :=
  eligible_cardinality learner.state (managed_schedule learner).2.1

theorem readers_capacity {dimension : Dimension} (readers : List (PackedLearner dimension)) :
    (readers.map (fun reader => reader.2.state.eligibleCount)).sum ≤
      readers.length * dimension.capacity := by
  induction readers with
  | nil => simp
  | cons reader rest ih =>
    have bound := managed_capacity reader.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem ensemble_capacity {config : Features.Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount}
    (ensemble : Ensemble actions config criterion dimension discounts) :
    (ensemble.readers.map (fun reader => reader.2.state.eligibleCount)).sum ≤
      (actions.word.toNat + Acorn.FeatureConstants.metaActionCount +
        Acorn.FeatureConstants.skillCount * (actions.word.toNat + 3) +
        discounts.length) *
        dimension.capacity := by
  have bound := readers_capacity ensemble.readers
  rw [Ensemble.reader_count] at bound
  exact bound

end AcornVerif.CurrentFeatureConsumers
