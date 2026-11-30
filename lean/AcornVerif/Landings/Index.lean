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

def isLandingShardModule : Lean.Name → Bool
  | .str `AcornVerif.Landings label => label != "Index"
  | .str parent _ => isLandingShardModule parent
  | .num parent _ => isLandingShardModule parent
  | .anonymous => false

def unregisteredShards (discovered : List Lean.Name) (shards : List LandingShard) :
    List Lean.Name :=
  (discovered.filter isLandingShardModule).filter fun mod => !(shardModules shards).contains mod

def staleShards (discovered : List Lean.Name) (shards : List LandingShard) : List Lean.Name :=
  (shardModules shards).filter fun mod => !(discovered.filter isLandingShardModule).contains mod

def duplicateNames : List Lean.Name → List Lean.Name
  | [] => []
  | head :: tail =>
    if tail.contains head then head :: duplicateNames tail else duplicateNames tail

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

theorem unregisteredShards_eq_nil_iff (discovered : List Lean.Name) (shards : List LandingShard) :
    unregisteredShards discovered shards = [] ↔
      ∀ mod ∈ discovered, isLandingShardModule mod = true → mod ∈ shardModules shards := by
  unfold unregisteredShards
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h mod mem isShard
    have absent := h mod (List.mem_filter.mpr ⟨mem, isShard⟩)
    simp only [Bool.not_eq_true', Bool.not_eq_false] at absent
    exact List.contains_iff_mem.mp absent
  · intro h mod mem
    obtain ⟨discMem, isShard⟩ := List.mem_filter.mp mem
    simp [h mod discMem isShard]

theorem staleShards_eq_nil_iff (discovered : List Lean.Name) (shards : List LandingShard) :
    staleShards discovered shards = [] ↔
      ∀ mod ∈ shardModules shards, mod ∈ discovered ∧ isLandingShardModule mod = true := by
  unfold staleShards
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h mod mem
    have present := h mod mem
    simp only [Bool.not_eq_true', Bool.not_eq_false] at present
    exact List.mem_filter.mp (List.contains_iff_mem.mp present)
  · intro h mod mem
    simp [h mod mem]

theorem duplicateNames_eq_nil_iff (names : List Lean.Name) :
    duplicateNames names = [] ↔ names.Nodup := by
  induction names with
  | nil => simp [duplicateNames]
  | cons head tail ih =>
    unfold duplicateNames
    cases h : tail.contains head with
    | true =>
      have mem : head ∈ tail := List.contains_iff_mem.mp h
      simp [List.nodup_cons, mem]
    | false =>
      have notMem : head ∉ tail := fun mem => by
        have ht := List.contains_iff_mem.mpr mem
        rw [ht] at h
        exact nomatch h
      simp [ih, List.nodup_cons, notMem]

theorem isLandingShardModule_root_false :
    isLandingShardModule `AcornVerif.Landings = false := by
  decide

theorem isLandingShardModule_index_false :
    isLandingShardModule `AcornVerif.Landings.Index = false := by
  decide

end AcornVerif.Landings
