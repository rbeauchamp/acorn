module

public import AcornVerif.Targets.Registry

@[expose] public section

namespace AcornVerif.Landings

def entryMissionMatches (mission : Nat) (entry : Targets.Landing) : Bool :=
  match Targets.registry.find? (·.name == entry.target) with
  | some target => target.mission == mission
  | none => false

theorem entryMissionMatches_sound {mission : Nat} {entry : Targets.Landing}
    (matched : entryMissionMatches mission entry = true) :
    ∃ target ∈ Targets.registry, target.name = entry.target ∧ target.mission = mission := by
  unfold entryMissionMatches at matched
  cases h : Targets.registry.find? (·.name == entry.target) with
  | none =>
    rw [h] at matched
    exact nomatch matched
  | some target =>
    rw [h] at matched
    have named : (target.name == entry.target) = true :=
      List.find?_some (p := fun t : Targets.Target => t.name == entry.target) h
    exact ⟨target, List.mem_of_find?_eq_some h, eq_of_beq named, eq_of_beq matched⟩

structure LandingShard where
  mission : Nat
  moduleName : Lean.Name
  entries : List Targets.Landing
  forMission : ∀ entry ∈ entries,
    ∃ target ∈ Targets.registry, target.name = entry.target ∧ target.mission = mission

def LandingShard.mkChecked (mission : Nat) (moduleName : Lean.Name)
    (entries : List Targets.Landing)
    (checked : entries.all (entryMissionMatches mission) = true) : LandingShard where
  mission := mission
  moduleName := moduleName
  entries := entries
  forMission := fun entry mem =>
    entryMissionMatches_sound (List.all_eq_true.mp checked entry mem)

def collectLandings (shards : List LandingShard) : List Targets.Landing :=
  shards.flatMap (·.entries)

def shardModules (shards : List LandingShard) : List Lean.Name :=
  shards.map (·.moduleName)

def landingTargets (entries : List Targets.Landing) : List Lean.Name :=
  entries.map (·.target)

theorem collectLandings_mem_iff {shards : List LandingShard} {entry : Targets.Landing} :
    entry ∈ collectLandings shards ↔ ∃ shard ∈ shards, entry ∈ shard.entries := by
  simp [collectLandings]

theorem collectLandings_proves {shards : List LandingShard} {entry : Targets.Landing}
    (_ : entry ∈ collectLandings shards) :
    ∃ target ∈ Targets.registry, target.name = entry.target ∧ target.statement :=
  entry.proves

theorem collectLandings_mission_linked {shards : List LandingShard} {entry : Targets.Landing}
    (mem : entry ∈ collectLandings shards) :
    ∃ shard ∈ shards, ∃ target ∈ Targets.registry,
      entry ∈ shard.entries ∧ target.name = entry.target ∧
        target.mission = shard.mission := by
  obtain ⟨shard, shardMem, entryMem⟩ := collectLandings_mem_iff.mp mem
  obtain ⟨target, targetMem, named, missionEq⟩ := shard.forMission entry entryMem
  exact ⟨shard, shardMem, target, targetMem, entryMem, named, missionEq⟩

end AcornVerif.Landings
