module

public import AcornVerif.Intent.BigClassConsequences
public import AcornVerif.Intent.OneStream
public import AcornVerif.Intent.StreamPostconditionConsequences

@[expose] public section

namespace AcornVerif.Intent.MissionTheorem

open LeanIntent WorldInterface Postcondition BigClass OneStream

structure Rung extends Trial where
  updates : agent.Memory → Obs × Rat → List Update
  work : agent.Memory → Obs × Rat → Nat
  resume : agent.Memory → agent.Memory

def Rung.learner (r : Rung) (i : r.Index) : Learner :=
  OneStream.learner (r.member i).world r.agent r.updates r.work r.resume

structure Mission (r : Rung) : Prop where
  interface : ∀ i, worldInterface.Meets (couple (r.member i).world r.agent)
  big : bigClass.Meets r.toTrial
  stream : ∀ i, oneStream.Meets (r.learner i)
  achieves : postcondition.Meets r.toTrial

theorem Rung.interface_met (r : Rung) (i : r.Index) :
    worldInterface.Meets (couple (r.member i).world r.agent) :=
  couple_meets _ _ fun _ _ => trivial

theorem Mission.of_records {r : Rung} (big : bigClass.Meets r.toTrial)
    (stream : ∀ i, oneStream.Meets (r.learner i)) (achieves : postcondition.Meets r.toTrial) :
    Mission r :=
  ⟨r.interface_met, big, stream, achieves⟩

def MemoryBounded (r : Rung) : Prop :=
  ∃ L : List r.agent.Memory, ∀ i ins t s (m : r.agent.Memory),
    (r.learner i).Reaches ins t s m → m ∈ L

def WorkBounded (r : Rung) : Prop :=
  ∃ W : Nat, ∀ i ins t s m, (r.learner i).Takes ins t s m →
    (r.learner i).stepWork s m (ins t) ≤ W ∧ ((r.learner i).stepUpdates s m (ins t)).length ≤ W

def LearnsOnArrival (r : Rung) : Prop :=
  ∀ i, learnsOnArrival.holds (r.learner i)

def KeepsDiscipline (r : Rung) : Prop :=
  ∀ i, learnsEveryStep.holds (r.learner i) ∧ plansEveryStep.holds (r.learner i) ∧
    neverResetsItself.holds (r.learner i) ∧ resumesWhereStopped.holds (r.learner i)

theorem Rung.stream_met {r : Rung} (memory : MemoryBounded r) (work : WorkBounded r)
    (once : LearnsOnArrival r) (discipline : KeepsDiscipline r) :
    ∀ i, oneStream.Meets (r.learner i) := by
  obtain ⟨L, held⟩ := memory
  obtain ⟨W, spent⟩ := work
  exact fun i => oneStream_meets.mpr ⟨once i, ⟨W, spent i⟩, ⟨L, held i⟩, (discipline i).1,
    (discipline i).2.1, (discipline i).2.2.1, fun _ _ _ _ _ => rfl, (discipline i).2.2.2⟩

theorem six_memories : ∀ m : Option Bool × Bool, m ∈ ([(none, false), (none, true),
    (some false, false), (some false, true), (some true, false), (some true, true)] :
      List (Option Bool × Bool)) := by
  rintro ⟨_ | _ | _, _ | _⟩ <;> decide

theorem finder_finite : ∃ L : List finder.Memory, ∀ m, m ∈ L :=
  ⟨_, six_memories⟩

def doorsRung (total : List Rat → Rat) (pay : Rat) : Rung where
  toTrial := doors total pay finder
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

theorem doors_mission (total : List Rat → Rat) (pay : Rat) (h : Fair total pay) :
    Mission (doorsRung total pay) :=
  Mission.of_records (doors_big total pay finder)
    (fun _ => learner_meets _ _ _ _ _ (fun _ _ => Nat.le_refl _)
      (fun _ _ d hd => by
        rcases List.mem_cons.mp hd with h1 | h2
        · exact Update.learn.inj h1
        · exact nomatch List.mem_singleton.mp h2)
      ⟨2, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩ finder_finite
      (.inl fun _ _ => ⟨_, List.mem_cons_self⟩)
      (.inr fun _ _ hp => by
        rcases List.mem_cons.mp hp with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      (fun _ _ hr => by
        rcases List.mem_cons.mp hr with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      fun _ => rfl)
    (doors_finder_meets total pay h)

abbrev ModeAMission (r : Rung) : Prop :=
  Mission r

structure ModeABoundedMission (r : Rung) : Prop where
  interface : ∀ i, worldInterface.Meets (couple (r.member i).world r.agent)
  big : bigClass.Meets r.toTrial
  stream : ∀ i, oneStream.Meets (r.learner i)
  achieves : boundedPostcondition.Meets r.toTrial

theorem ModeABoundedMission.of_records {r : Rung} (big : bigClass.Meets r.toTrial)
    (stream : ∀ i, oneStream.Meets (r.learner i))
    (achieves : boundedPostcondition.Meets r.toTrial) :
    ModeABoundedMission r :=
  ⟨r.interface_met, big, stream, achieves⟩

theorem doors_modeABounded_mission (total : List Rat → Rat) (pay : Rat) (h : Fair total pay) :
    ModeABoundedMission (doorsRung total pay) :=
  ModeABoundedMission.of_records (doors_big total pay finder)
    (doors_mission total pay h).stream
    (doors_finder_meets_bounded total pay h)

structure StreamRung extends StreamPostcondition.StreamTrial where
  updates : agent.Memory → Obs × Rat → List Update
  work : agent.Memory → Obs × Rat → Nat
  resume : agent.Memory → agent.Memory

def StreamRung.learner (r : StreamRung) (i : r.Index) : Learner :=
  OneStream.learner (r.member i).world r.agent r.updates r.work r.resume

theorem StreamRung.interface_met (r : StreamRung) (i : r.Index) :
    worldInterface.Meets (couple (r.member i).world r.agent) :=
  couple_meets _ _ fun _ _ => trivial

structure ModeBMission (r : StreamRung) : Prop where
  interface : ∀ i, worldInterface.Meets (couple (r.member i).world r.agent)
  stream : ∀ i, oneStream.Meets (r.learner i)
  achieves : StreamPostcondition.streamPostcondition.Meets r.toStreamTrial

theorem ModeBMission.of_records {r : StreamRung}
    (stream : ∀ i, oneStream.Meets (r.learner i))
    (achieves : StreamPostcondition.streamPostcondition.Meets r.toStreamTrial) :
    ModeBMission r :=
  ⟨r.interface_met, stream, achieves⟩

theorem ModeBMission.not_freezes {r : StreamRung} (m : ModeBMission r) :
    ¬ StreamPostcondition.FreezesOnTrial r.toStreamTrial r.agent r.stopStep :=
  StreamPostcondition.streamLearnerNotFreezes_holds r.toStreamTrial m.achieves

theorem ModeBMission.threeRivals_not_rewardDriven {r : StreamRung}
    (hMode : r.mode = .threeRivals) (m : ModeBMission r) :
    ¬ StreamPostcondition.RewardDriven r.agent :=
  StreamPostcondition.streamThreeRivals_refuses_rewardDriven hMode m.achieves

theorem ModeBMission.threeRivals_perceivingDecides {r : StreamRung}
    (hMode : r.mode = .threeRivals) (m : ModeBMission r) :
    StreamPostcondition.PerceivingDecidesPromise r.toStreamTrial :=
  StreamPostcondition.streamThreeRivalsPerceivingDecidesPromise_holds r.toStreamTrial m.achieves
    hMode

def streamBaseRung : StreamRung where
  toStreamTrial := StreamPostcondition.streamBase
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

theorem streamBase_modeB_mission : ModeBMission streamBaseRung :=
  ModeBMission.of_records
    (fun _ => learner_meets _ _ _ _ _ (fun _ _ => Nat.le_refl _)
      (fun _ _ d hd => by
        rcases List.mem_cons.mp hd with h1 | h2
        · exact Update.learn.inj h1
        · exact nomatch List.mem_singleton.mp h2)
      ⟨2, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
      ⟨List.finRange 4, fun m => List.mem_finRange m⟩
      (.inl fun _ _ => ⟨_, List.mem_cons_self⟩)
      (.inr fun _ _ hp => by
        rcases List.mem_cons.mp hp with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      (fun _ _ hr => by
        rcases List.mem_cons.mp hr with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      fun _ => rfl)
    StreamPostcondition.streamBase_meets

def twoRivalsBaseRung : StreamRung where
  toStreamTrial := StreamPostcondition.twoRivalsRewardOnlyTrial
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

theorem twoRivalsBase_modeB_mission : ModeBMission twoRivalsBaseRung :=
  ModeBMission.of_records
    (fun _ => learner_meets _ _ _ _ _ (fun _ _ => Nat.le_refl _)
      (fun _ _ d hd => by
        rcases List.mem_cons.mp hd with h1 | h2
        · exact Update.learn.inj h1
        · exact nomatch List.mem_singleton.mp h2)
      ⟨2, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
      ⟨List.finRange 6, fun m => List.mem_finRange m⟩
      (.inl fun _ _ => ⟨_, List.mem_cons_self⟩)
      (.inr fun _ _ hp => by
        rcases List.mem_cons.mp hp with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      (fun _ _ hr => by
        rcases List.mem_cons.mp hr with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      fun _ => rfl)
    StreamPostcondition.twoRivalsRewardOnlyTrial_meets

theorem modeB_twoRivals_vs_threeRivals_separation :
    ModeBMission twoRivalsBaseRung ∧
      StreamPostcondition.RewardDriven twoRivalsBaseRung.agent ∧
      ∀ r : StreamRung, r.mode = .threeRivals → ModeBMission r →
        ¬ StreamPostcondition.RewardDriven r.agent :=
  ⟨twoRivalsBase_modeB_mission,
    StreamPostcondition.unitObs_rewardDriven StreamPostcondition.rewardOnlyLearner,
    fun _ hMode hm => hm.threeRivals_not_rewardDriven hMode⟩

theorem modeA_vs_modeB_separation :
    ModeAMission (doorsRung List.sum 1) ∧
      ModeBMission streamBaseRung ∧
      streamBaseRung.mode = .threeRivals ∧
      ¬ StreamPostcondition.RewardDriven streamBaseRung.agent ∧
      ¬ StreamPostcondition.FreezesOnTrial streamBaseRung.toStreamTrial
          streamBaseRung.agent streamBaseRung.stopStep :=
  ⟨doors_mission List.sum 1 fair_sum_one,
    streamBase_modeB_mission,
    rfl,
    streamBase_modeB_mission.threeRivals_not_rewardDriven rfl,
    streamBase_modeB_mission.not_freezes⟩

end AcornVerif.Intent.MissionTheorem
