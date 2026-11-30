module

public import AcornVerif.Targets.Registry
public import AcornVerif.Landings.Index

@[expose] public section

namespace AcornVerif

def landingShards : List Landings.LandingShard := []

def landings : List Targets.Landing := Landings.collectLandings landingShards

theorem landings_proves : ∀ entry ∈ landings,
    ∃ target ∈ Targets.registry, target.name = entry.target ∧ target.statement :=
  fun _ mem => Landings.collectLandings_proves mem

theorem landingShards_modules_nodup : (Landings.shardModules landingShards).Nodup := by
  simp [landingShards, Landings.shardModules]

theorem landings_targets_nodup : (Landings.landingTargets landings).Nodup := by
  simp [landings, landingShards, Landings.collectLandings, Landings.landingTargets]

end AcornVerif
