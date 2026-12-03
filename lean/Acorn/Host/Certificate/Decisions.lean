module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import AcornWorlds.Certificate
public import AcornWorlds.WorldObservation

@[expose] public section

namespace Acorn.Decisions
open Features
private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

private theorem accepts_iff_not.{u} {α : Type u} {refusal : Prop} {result : Option α}
    (refuses : result = none ↔ refusal) : result.isSome = true ↔ ¬refusal := by
  rw [Option.isSome_iff_ne_none]
  exact not_congr refuses

private def wide : Host.WorldConfig :=
  ⟨⟨0, ⟨2 ^ 63 - 1, by decide⟩, 1, 0, 0, 0, 0, ⟨0x3f800000⟩⟩, by decide, by decide⟩

def last : Host.Position := ⟨⟨2 ^ 63 - 1, by decide⟩, ⟨0, by decide⟩⟩

private theorem ite_isSome.{u} {α : Type u} {condition : Prop} [Decidable condition]
    (value : α) : (if condition then some value else none).isSome = true ↔ condition := by
  split <;> simp_all

private theorem present.{u, v} {α : Sort u} {payload : α → Type v} {spec : α → Prop}
    {f : ∀ x, Option (payload x)} (iff : ∀ x, (f x).isSome = true ↔ spec x)
    (holds : ∃ x, spec x) (fails : ∃ x, ¬spec x) :
    Regula.Decides (· = true) spec (Regula.Dependent.isSome f) :=
  decides iff holds fails

private theorem written.{u, v} {σ : Sort u} {β : Type v} {write : β → σ} {parse : σ → Option β}
    (roundtrip : ∀ x, parse (write x) = some x)
    (canonical : ∀ s x, parse s = some x → s = write x) (s : σ) :
    (parse s).isSome = true ↔ ∃ x, s = write x :=
  ⟨fun accepted =>
      (Option.isSome_iff_exists.mp accepted).elim fun x admitted => ⟨x, canonical s x admitted⟩,
    fun ⟨x, same⟩ => by rw [same, roundtrip]; rfl⟩

theorem coordinate_checked : Regula.ExecutableContract Host.Coordinate.checked
    (Regula.Decides (·.isSome = true)
      (fun value : Int => -(2 ^ 63) ≤ value ∧ value < 2 ^ 63)) :=
  ⟨decides
    (fun value => (accepts_iff_not (Host.Coordinate.checked_none value)).trans
      Classical.not_not)
    ⟨0, by decide⟩ ⟨2 ^ 63, by decide⟩⟩

theorem Host_Coordinate_checked_registered :
    Regula.RegisteredDecision @Host.Coordinate.checked := ⟨⟩

theorem is_past_last : Regula.ExecutableContract Host.isPastLast
    (Regula.Decides (· = true) Host.QuotientPastLast) :=
  ⟨decides
    Host.isPastLast_iff_units
    ⟨⟨0x5f000000⟩, (Host.isPastLast_iff_units _).mp (by decide)⟩
    ⟨⟨0⟩, fun h => absurd ((Host.isPastLast_iff_units _).mpr h) (by decide)⟩⟩

theorem Host_isPastLast_registered : Regula.RegisteredDecision @Host.isPastLast := ⟨⟩

theorem scale_admits_octave : Regula.ExecutableContract Host.scaleAdmitsOctave (fun admits =>
    Regula.Decides (· = true)
      (fun input : Host.Coordinate × Host.Coordinate × Binary32 =>
        ¬Host.QuotientPastLast ((Host.coordinateFloat input.1).div input.2.2) ∧
          ¬Host.QuotientPastLast ((Host.coordinateFloat input.2.1).div input.2.2))
      (fun input => admits input.1 input.2.1 input.2.2)) :=
  ⟨decides
    (fun input => Host.scaleAdmitsOctave_spec_iff input.1 input.2.1 input.2.2)
    ⟨(⟨-5, by decide⟩, ⟨5, by decide⟩, ⟨0x3f800000⟩),
      (Host.scaleAdmitsOctave_spec_iff _ _ _).mp (by decide)⟩
    ⟨(⟨-5, by decide⟩, ⟨5, by decide⟩, ⟨0⟩),
      fun h => absurd ((Host.scaleAdmitsOctave_spec_iff _ _ _).mpr h) (by decide)⟩⟩

theorem Host_scaleAdmitsOctave_registered :
    Regula.RegisteredDecision @Host.scaleAdmitsOctave := ⟨⟩

theorem scale_admits_range : Regula.ExecutableContract Host.scaleAdmitsRange (fun admits =>
    Regula.Decides (· = true)
      (fun input : Host.Coordinate × Host.Coordinate × Binary32 =>
        Host.ScaleAdmitsRange input.1 input.2.1 input.2.2)
      (fun input => admits input.1 input.2.1 input.2.2)) :=
  ⟨decides
    (fun input => Host.scaleAdmitsRange_spec_iff input.1 input.2.1 input.2.2)
    ⟨(⟨-5, by decide⟩, ⟨5, by decide⟩, ⟨0x3f800000⟩),
      (Host.scaleAdmitsRange_spec_iff _ _ _).mp (by decide)⟩
    ⟨(⟨-5, by decide⟩, ⟨5, by decide⟩, ⟨0⟩),
      fun h => absurd ((Host.scaleAdmitsRange_spec_iff _ _ _).mpr h) (by decide)⟩⟩

theorem Host_scaleAdmitsRange_registered :
    Regula.RegisteredDecision @Host.scaleAdmitsRange := ⟨⟩

theorem raw_world_config_admissible :
    Regula.ExecutableContract Host.RawWorldConfig.admissible
      (Regula.Decides (· = true) Host.RawWorldConfig.Admissible) :=
  ⟨decides
    Host.RawWorldConfig.admissible_spec_iff
    ⟨⟨0, ⟨1, by decide⟩, 8, 0, 0, 0, 0, ⟨0x42800000⟩⟩,
      (Host.RawWorldConfig.admissible_spec_iff _).mp (by decide)⟩
    ⟨⟨0, ⟨0, by decide⟩, 8, 0, 0, 0, 0, ⟨0x42800000⟩⟩,
      fun h => absurd ((Host.RawWorldConfig.admissible_spec_iff _).mpr h) (by decide)⟩⟩

theorem Host_RawWorldConfig_admissible_registered :
    Regula.RegisteredDecision @Host.RawWorldConfig.admissible := ⟨⟩

theorem world_config_admit : Regula.ExecutableContract Host.WorldConfig.admit
    (Regula.Decides (·.isOk = true) Host.RawWorldConfig.Admissible) :=
  ⟨decides
    (fun raw => (Host.WorldConfig.admit_isOk_iff raw).trans
      (Host.RawWorldConfig.admissible_spec_iff raw))
    ⟨⟨0, ⟨1, by decide⟩, 8, 0, 0, 0, 0, ⟨0x42800000⟩⟩,
      (Host.RawWorldConfig.admissible_spec_iff _).mp (by decide)⟩
    ⟨⟨0, ⟨0, by decide⟩, 8, 0, 0, 0, 0, ⟨0x42800000⟩⟩,
      fun h => absurd ((Host.RawWorldConfig.admissible_spec_iff _).mpr h) (by decide)⟩⟩

theorem Host_WorldConfig_admit_registered : Regula.RegisteredDecision @Host.WorldConfig.admit := ⟨⟩

theorem world_config_standard :
    Regula.ExecutableContract Host.WorldConfig.standard (fun standard =>
      Regula.Decides (·.isOk = true)
        (fun input : UInt64 × Host.Coordinate =>
          (Acorn.FeatureConstants.worldMinSide : Int) ≤ input.2.val ∧
            input.2.val ≤ (Acorn.FeatureConstants.worldMaxSide : Int))
        (Function.uncurry standard)) :=
  ⟨decides
    (fun input => by
      show (Host.WorldConfig.standard input.1 input.2).isOk = true ↔ _
      unfold Host.WorldConfig.standard
      by_cases low : input.2.val < Acorn.FeatureConstants.worldMinSide
      · simp [low, Except.isOk, Except.toBool] <;> omega
      · by_cases high : input.2.val > Acorn.FeatureConstants.worldMaxSide
        · simp [low, high, Except.isOk, Except.toBool] <;> omega
        · simp [low, high, Except.isOk, Except.toBool] <;> omega)
    ⟨(0, ⟨64, by decide⟩), by decide⟩ ⟨(0, ⟨63, by decide⟩), by decide⟩⟩

theorem Host_WorldConfig_standard_registered :
    Regula.RegisteredDecision @Host.WorldConfig.standard := ⟨⟩

theorem world_area : Regula.ExecutableContract Host.RawWorldConfig.area
    (Regula.Decides (·.isSome = true) (fun raw : Host.RawWorldConfig =>
      -(2 ^ 63) ≤ raw.side.val * raw.side.val ∧ raw.side.val * raw.side.val < 2 ^ 63)) :=
  ⟨decides (fun raw => coordinate_checked.evidence.iff (raw.side.val * raw.side.val))
    ⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide⟩
    ⟨⟨0, ⟨2 ^ 62, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide⟩⟩

theorem Host_RawWorldConfig_area_registered :
    Regula.RegisteredDecision @Host.RawWorldConfig.area := ⟨⟩

theorem energy_spend : Regula.ExecutableContract Host.Energy.spend (fun spend =>
    Regula.Decides (·.isSome = true)
      (fun input : Host.Energy × Nat => input.2 ≤ input.1.val) (Function.uncurry spend)) :=
  ⟨decides
    (fun input => by
      show (Host.Energy.spend input.1 input.2).isSome = true ↔ _
      unfold Host.Energy.spend
      split <;> simp_all)
    ⟨(Host.Energy.new 0, 0), Nat.zero_le _⟩ ⟨(Host.Energy.new 0, 1), by decide⟩⟩

theorem Host_Energy_spend_registered : Regula.RegisteredDecision @Host.Energy.spend := ⟨⟩

private theorem harvest_beq (action : Host.Action) :
    (action == .harvest) = true ↔ action = .harvest := by
  cases action <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun same => absurd same (by decide), fun same => nomatch same⟩

theorem raw_energy_cost : Regula.ExecutableContract Host.Action.rawEnergyCost (fun cost =>
    Regula.Decides (·.isSome = true)
      (fun input : Host.Action × UInt32 =>
        (input.1 = .harvest → Acorn.FeatureConstants.harvestCost * input.2.toNat < 2 ^ 32) ∧
          (input.1 ≠ .harvest → input.2.toNat < 2 ^ 32))
      (Function.uncurry cost)) :=
  ⟨decides
    (fun ⟨action, multiplier⟩ => by
      show (Host.Action.rawEnergyCost action multiplier).isSome = true ↔ _
      unfold Host.Action.rawEnergyCost
      dsimp only
      rw [ite_isSome]
      by_cases harvest : action = .harvest
      · rw [ite_eq_left ((harvest_beq action).mpr harvest)]
        exact ⟨fun fits => ⟨fun _ => fits, fun differs => absurd harvest differs⟩,
          fun both => both.1 harvest⟩
      · have test : ¬(action == .harvest) = true := fun same =>
          harvest ((harvest_beq action).mp same)
        rw [ite_eq_right test, Nat.one_mul]
        exact ⟨fun fits => ⟨fun same => absurd same harvest, fun _ => fits⟩,
          fun both => both.2 harvest⟩)
    ⟨(.wait, 0), by decide⟩ ⟨(.harvest, 0xffffffff), by decide⟩⟩

theorem Host_Action_rawEnergyCost_registered :
    Regula.RegisteredDecision @Host.Action.rawEnergyCost := ⟨⟩

theorem inventory_craft : Regula.ExecutableContract Host.Inventory.craft (fun craft =>
    Regula.Decides (·.isOk = true)
      (fun input : Host.Inventory × Host.Craftable =>
        ¬input.1.Owns input.2 ∧ input.2.recipe.1 ≤ input.1.wood.toNat ∧
          input.2.recipe.2 ≤ input.1.stone.toNat)
      (Function.uncurry craft)) :=
  ⟨decides
    (fun ⟨inventory, tool⟩ => by
      show (inventory.craft tool).isOk = true ↔ ¬inventory.Owns tool ∧
        tool.recipe.1 ≤ inventory.wood.toNat ∧ tool.recipe.2 ≤ inventory.stone.toNat
      rcases recipe : tool.recipe with ⟨wood, stone⟩
      by_cases owned : inventory.Owns tool
      · simp [Host.Inventory.craft, owned, Except.isOk, Except.toBool]
      · by_cases short : inventory.wood.toNat < wood
        · simp [Host.Inventory.craft, recipe, owned, short, Except.isOk, Except.toBool] <;>
            omega
        · by_cases shortStone : inventory.stone.toNat < stone
          · simp [Host.Inventory.craft, recipe, owned, short, shortStone, Except.isOk,
              Except.toBool] <;> omega
          · simp [Host.Inventory.craft, recipe, owned, short, shortStone, Except.isOk,
              Except.toBool] <;> omega)
    ⟨(⟨100, 100, 0, 0, false, false⟩, .axe), by decide⟩
    ⟨(⟨0, 0, 0, 0, true, false⟩, .axe), by decide⟩⟩

theorem Host_Inventory_craft_registered : Regula.RegisteredDecision @Host.Inventory.craft := ⟨⟩

theorem tile_walkable : Regula.ExecutableContract Host.TileKind.walkable
    (Regula.Decides (· = true)
      (fun kind : Host.TileKind => kind ≠ .water ∧ kind ≠ .mountain)) :=
  ⟨decides (fun kind => by cases kind <;> simp [Host.TileKind.walkable])
    ⟨.grass, by decide⟩ ⟨.water, by decide⟩⟩

theorem Host_TileKind_walkable_registered : Regula.RegisteredDecision @Host.TileKind.walkable := ⟨⟩

theorem region_member : Regula.ExecutableContract Host.inRegion (fun test =>
    Regula.Decides (· = true)
      (fun input : List Host.Position × Host.Position => input.2 ∈ input.1)
      (Function.uncurry test)) :=
  ⟨decides (fun input => by simp [Function.uncurry, Host.inRegion])
    ⟨([⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩], ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩),
      List.mem_singleton.mpr rfl⟩
    ⟨([], ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩), List.not_mem_nil⟩⟩

theorem Host_inRegion_registered : Regula.RegisteredDecision @Host.inRegion := ⟨⟩

theorem box_member : Regula.ExecutableContract Host.inBox (fun test =>
    Regula.Decides (· = true)
      (fun input : Host.WorldConfig × Host.Position =>
        (0 ≤ input.2.x.val ∧ input.2.x.val < input.1.side) ∧
          (0 ≤ input.2.y.val ∧ input.2.y.val < input.1.side))
      (Function.uncurry test)) :=
  ⟨decides (fun input => Host.inBox_iff input.1 input.2)
    ⟨(⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide, by decide⟩,
        ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩), by decide⟩
    ⟨(⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide, by decide⟩,
        ⟨⟨-1, by decide⟩, ⟨0, by decide⟩⟩), by decide⟩⟩

theorem Host_inBox_registered : Regula.RegisteredDecision @Host.inBox := ⟨⟩

theorem region_covers : Regula.ExecutableContract Host.covered (fun test =>
    Regula.Decides (· = true)
      (fun input : (Host.WorldConfig × List Host.Position) × Option Host.Position =>
        ∀ tile, input.2 = some tile → tile ∈ input.1.2 ∨ ¬Host.InBox input.1.1 tile)
      (Function.uncurry (Function.uncurry test))) :=
  ⟨decides
    (fun ⟨⟨config, cells⟩, candidate⟩ => by
      cases candidate with
      | none => simp [Function.uncurry, Host.covered]
      | some tile =>
        simp [Function.uncurry, Host.covered, Host.inRegion, ← Host.inBox_iff])
    ⟨((⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide, by decide⟩, []), none),
      fun _ absent => nomatch absent⟩
    ⟨((⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide, by decide⟩, []),
        some ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩),
      fun covers =>
        (covers _ rfl).elim List.not_mem_nil (fun outside => absurd outside (by decide))⟩⟩

theorem Host_covered_registered : Regula.RegisteredDecision @Host.covered := ⟨⟩

theorem tile_impassable : Regula.ExecutableContract Host.impassable (fun test =>
    Regula.Decides (· = true)
      (fun input : (Host.WorldConfig × Bool) × Host.Position =>
        Host.terrain input.2 input.1.1.raw.seed input.1.1.raw.baseScale = .ok .mountain ∨
          (Host.terrain input.2 input.1.1.raw.seed input.1.1.raw.baseScale = .ok .water ∧
            input.1.2 = false))
      (Function.uncurry (Function.uncurry test))) :=
  ⟨.of_iff
    (fun ⟨⟨config, boat⟩, tile⟩ => by
      show Host.impassable config boat tile = true ↔ _
      unfold Host.impassable
      cases Host.terrain tile config.raw.seed config.raw.baseScale with
      | error refusal => simp
      | ok kind => cases kind <;> simp)
    ⟨((wide, false), ⟨⟨15, by decide⟩, ⟨0, by decide⟩⟩), by decide +kernel⟩
    ⟨((wide, true), last), by decide +kernel⟩⟩

theorem Host_impassable_registered : Regula.RegisteredDecision @Host.impassable := ⟨⟩

theorem inventory_owns : Regula.ExecutableContract Host.Inventory.owns (fun owns =>
    Regula.Decides (· = true)
      (fun input : Host.Inventory × Host.Craftable =>
        (input.2 = .axe ∧ input.1.axe = true) ∨ (input.2 = .boat ∧ input.1.boat = true))
      (Function.uncurry owns)) :=
  ⟨decides
    (fun ⟨inventory, tool⟩ => by cases tool <;> simp [Function.uncurry, Host.Inventory.owns])
    ⟨(⟨0, 0, 0, 0, true, false⟩, .axe), by decide⟩
    ⟨(⟨0, 0, 0, 0, false, false⟩, .axe), by decide⟩⟩

theorem Host_Inventory_owns_registered : Regula.RegisteredDecision @Host.Inventory.owns := ⟨⟩

theorem harvest_yield : Regula.ExecutableContract Host.TileKind.harvestYield
    (Regula.Decides (·.isSome = true)
      (fun kind : Host.TileKind => kind = .tree ∨ kind = .stone ∨ kind = .ore)) :=
  ⟨decides (fun kind => by cases kind <;> simp [Host.TileKind.harvestYield])
    ⟨.tree, .inl rfl⟩ ⟨.grass, by decide⟩⟩

theorem Host_TileKind_harvestYield_registered :
    Regula.RegisteredDecision @Host.TileKind.harvestYield := ⟨⟩

theorem Host_instDecidableWalkable_registered :
    Regula.RegisteredDecision @Host.instDecidableWalkable := ⟨⟩

theorem Host_instDecidableOwns_registered : Regula.RegisteredDecision @Host.instDecidableOwns := ⟨⟩

theorem Host_instDecidableInBox_registered :
    Regula.RegisteredDecision @Host.instDecidableInBox := ⟨⟩

theorem Host_instDecidableGoalSatisfied_registered :
    Regula.RegisteredDecision @Host.instDecidableGoalSatisfied := ⟨⟩

theorem Host_instDecidableFoodDue_registered :
    Regula.RegisteredDecision @Host.instDecidableFoodDue := ⟨⟩

structure BoxChecked where
  config : Host.WorldConfig
  x : Int
  y : Int

private theorem checked_coordinates {config : Host.WorldConfig} (raw : Int × Int)
    (position : Host.BoxPosition config)
    (admitted : Host.BoxPosition.checked config raw.1 raw.2 = some position) :
    raw = (position.position.x.val, position.position.y.val) := by
  unfold Host.BoxPosition.checked at admitted
  split at admitted
  · rename_i column
    split at admitted
    · rename_i row
      cases admitted
      simp [Host.BoxPosition.position, Int.toNat_of_nonneg column.1, Int.toNat_of_nonneg row.1]
    · contradiction
  · contradiction

theorem box_position_checked : Regula.ExecutableContract Host.BoxPosition.checked
    (fun checked =>
      Regula.Decides (· = true)
        (fun input : BoxChecked => ∃ position : Host.BoxPosition input.config,
          (input.x, input.y) = (position.position.x.val, position.position.y.val))
        (Regula.Dependent.isSome fun input : BoxChecked =>
          checked input.config input.x input.y)) :=
  ⟨.of_iff
    (fun input => written (parse := fun raw : Int × Int =>
      Host.BoxPosition.checked input.config raw.1 raw.2)
      (fun _ => Host.BoxPosition.checked_position _) checked_coordinates (input.x, input.y))
    ⟨⟨wide, 0, 0⟩, by decide⟩ ⟨⟨wide, -1, 0⟩, by decide⟩⟩

theorem Host_BoxPosition_checked_registered :
    Regula.RegisteredDecision @Host.BoxPosition.checked := ⟨⟩

theorem box_position_checked_value : Regula.ExecutableContract Host.BoxPosition.checked
    (fun checked =>
      ∀ (config : Host.WorldConfig) (position : Host.BoxPosition config),
        checked config position.position.x.val position.position.y.val = some position) :=
  ⟨fun _ => Host.BoxPosition.checked_position⟩

theorem harvest_key : Regula.ExecutableContract Host.harvestKey (fun admit =>
    Regula.Decides (· = true)
      (fun input : Host.WorldConfig × Host.Position =>
        (-1 ≤ input.2.x.val ∧ input.2.x.val ≤ input.1.side) ∧
          (-1 ≤ input.2.y.val ∧ input.2.y.val ≤ input.1.side))
      (Regula.Dependent.isSome fun input : Host.WorldConfig × Host.Position =>
        admit input.1 input.2)) :=
  ⟨present
    (fun input => by
      unfold Host.harvestKey
      by_cases column : -1 ≤ input.2.x.val ∧ input.2.x.val ≤ input.1.side
      · by_cases row : -1 ≤ input.2.y.val ∧ input.2.y.val ≤ input.1.side <;>
          simp [column, row]
      · simp [column])
    ⟨(wide, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩), by decide⟩
    ⟨(wide, ⟨⟨-2, by decide⟩, ⟨0, by decide⟩⟩), by decide⟩⟩

theorem Host_harvestKey_registered : Regula.RegisteredDecision @Host.harvestKey := ⟨⟩

theorem action_direction : Regula.ExecutableContract Host.Action.direction
    (Regula.Decides (·.isSome = true) (fun action : Host.Action =>
      action = .north ∨ action = .south ∨ action = .east ∨ action = .west)) :=
  ⟨decides (fun action => by cases action <;> simp [Host.Action.direction])
    ⟨.north, .inl rfl⟩ ⟨.wait, by simp⟩⟩

theorem Host_Action_direction_registered : Regula.RegisteredDecision @Host.Action.direction := ⟨⟩

theorem world_step : Regula.ExecutableContract @Host.World.step (fun step =>
    ∀ (config : Host.WorldConfig) (world next : Host.World config) (action : Host.Action)
      (events : Host.StepResult), @step config world action = .ok (next, events) →
        next.time = world.time + 1) :=
  ⟨fun _ => Host.World.step_clock⟩

theorem food_due : Regula.ExecutableContract Host.foodDue (fun due =>
    Regula.Decides (· = true)
      (fun input : UInt64 × UInt64 => input.2.toNat ∣ input.1.toNat)
      (Function.uncurry due)) :=
  ⟨decides
    (fun input => by
      change Host.foodDue input.1 input.2 = true ↔ _
      rw [Host.foodDue_iff]
      unfold Host.FoodDue
      by_cases zero : input.2 = 0
      · simp only [zero, UInt64.toNat_zero, Nat.zero_dvd, true_and, ne_eq, not_true_eq_false,
          false_and, or_false]
        exact ⟨fun same => by rw [same]; rfl, fun same => UInt64.toNat_inj.mp same⟩
      · simp [zero, Nat.dvd_iff_mod_eq_zero])
    ⟨(0, 0), Nat.dvd_refl 0⟩ ⟨(1, 0), by decide⟩⟩

theorem Host_foodDue_registered : Regula.RegisteredDecision @Host.foodDue := ⟨⟩

theorem coordinate_float : Regula.ExecutableContract Host.coordinateFloat (fun convert =>
    ∀ coordinate : Host.Coordinate, convert coordinate =
      let magnitude := Binary32.ofUInt64 coordinate.val.natAbs.toUInt64
      if coordinate.val < 0 then ⟨magnitude.bits ^^^ 0x80000000⟩ else magnitude) :=
  ⟨Host.coordinateFloat_eq⟩

theorem reach_distance : Regula.ExecutableContract Host.ReachRelation.distance (fun distance =>
    (∀ (relation : Host.ReachRelation) (steps : Nat), distance relation ≤ steps ↔
      relation.dx.val.natAbs ≤ FeatureConstants.reachRadius + steps ∧
        relation.dy.val.natAbs ≤ FeatureConstants.reachRadius + steps) ∧
      distance ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ = 0 ∧
      distance ⟨⟨5, by decide⟩, ⟨-2, by decide⟩⟩ = 2) :=
  ⟨⟨fun relation steps => by
      unfold Host.ReachRelation.distance
      constructor
      · intro within
        constructor <;> omega
      · intro ⟨across, down⟩
        omega,
    rfl, rfl⟩⟩

def twentyStepDay : Host.WorldConfig :=
  ⟨⟨0, ⟨64, by decide⟩, 20, 0, 0, 0, 0, ⟨0x3f800000⟩⟩, by decide, by decide⟩

theorem day_phase : Regula.ExecutableContract @Host.World.dayPhase (fun phase =>
    (∀ {config : Host.WorldConfig} (world : Host.World config) (bucket : Nat), bucket < 8 →
      (bucket ≤ (phase world).val ↔
        if world.time.toNat % config.raw.dayLength.toNat < config.raw.dayLength.toNat / 2 then
          bucket < 4 ∧ bucket * max 1 (config.raw.dayLength.toNat / 8) ≤
            world.time.toNat % config.raw.dayLength.toNat
        else bucket ≤ 4 ∨ (bucket - 4) * max 1 (config.raw.dayLength.toNat / 8) ≤
          world.time.toNat % config.raw.dayLength.toNat - config.raw.dayLength.toNat / 2)) ∧
      (phase { Host.World.empty twentyStepDay with time := 9 }).val = 3 ∧
      (phase { Host.World.empty twentyStepDay with time := 10 }).val = 4) :=
  ⟨⟨fun {config} world bucket below => by
      have positive : 0 < max 1 (config.raw.dayLength.toNat / 8) :=
        Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
      have scaled := fun count slot =>
        Nat.le_div_iff_mul_le (k := max 1 (config.raw.dayLength.toNat / 8)) (x := count)
          (y := slot) positive
      unfold Host.World.dayPhase
      simp only [FeatureConstants.dayPhases]
      split
      · rw [← scaled]
        dsimp only
        generalize world.time.toNat % config.raw.dayLength.toNat /
          max 1 (config.raw.dayLength.toNat / 8) = quotient
        constructor
        · intro within
          exact ⟨by omega, by omega⟩
        · intro ⟨_, within⟩
          omega
      · rw [← scaled]
        dsimp only
        generalize (world.time.toNat % config.raw.dayLength.toNat -
          config.raw.dayLength.toNat / 2) / max 1 (config.raw.dayLength.toNat / 8) = quotient
        omega,
    by decide, by decide⟩⟩

theorem craft_recipe : Regula.ExecutableContract Host.Craftable.recipe (fun recipe =>
    recipe .axe = (3, 2) ∧ recipe .boat = (4, 0)) :=
  ⟨⟨rfl, rfl⟩⟩

theorem world_side : Regula.ExecutableContract Host.WorldConfig.side (fun side =>
    ∀ config : Host.WorldConfig, ((side config : Nat) : Int) = config.raw.side.val ∧
      0 < side config) :=
  ⟨fun config => by
    have positive := config.positiveSide
    unfold Host.WorldConfig.side
    omega⟩

theorem box_position : Regula.ExecutableContract @Host.BoxPosition.position (fun position =>
    ∀ (config : Host.WorldConfig) (body : Host.BoxPosition config),
      (position body).x.val = body.x.val ∧ (position body).y.val = body.y.val) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩⟩

theorem box_center : Regula.ExecutableContract Host.BoxPosition.center (fun center =>
    ∀ config : Host.WorldConfig, (center config).x.val = config.side / 2 ∧
      (center config).y.val = config.side / 2) :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

theorem world_initial : Regula.ExecutableContract Host.World.initial (fun initial =>
    ∀ (config : Host.WorldConfig) (world : Host.World config), initial config = .ok world →
      world.time = 0 ∧ world.goal = none ∧ world.goalStart = 0 ∧
        world.body.energy = Host.Energy.new FeatureConstants.energyMax ∧
        world.body.facing = .north ∧ world.food.entries = #[] ∧ world.harvested.size = 0) :=
  ⟨fun config world initialized => Host.World.initial_fields config world initialized⟩

theorem world_observe : Regula.ExecutableContract @Host.World.observe (fun observe =>
    ∀ {config} (world : Host.World config) (observation : Host.Observation),
      observe world = .ok observation → observation.task = world.taskObservation) :=
  ⟨fun world observation observed => Host.World.observe_task world observation observed⟩

theorem Host_Position_translate_registered :
    Regula.RegisteredDecision @Host.Position.translate := ⟨⟩

theorem Host_TaskObservation_satisfied_registered :
    Regula.RegisteredDecision @Host.TaskObservation.satisfied := ⟨⟩

theorem Host_World_goalSatisfied_registered :
    Regula.RegisteredDecision @Host.World.goalSatisfied := ⟨⟩

theorem Host_World_advanceActions_registered :
    Regula.RegisteredDecision @Host.World.advanceActions := ⟨⟩

theorem Host_World_tileKind_registered : Regula.RegisteredDecision @Host.World.tileKind := ⟨⟩

theorem Host_World_enterable_registered : Regula.RegisteredDecision @Host.World.enterable := ⟨⟩

theorem Host_terrain_registered : Regula.RegisteredDecision @Host.terrain := ⟨⟩

theorem Host_walkableTile_registered : Regula.RegisteredDecision @Host.walkableTile := ⟨⟩

theorem Host_regionBlocked_registered : Regula.RegisteredDecision @Host.regionBlocked := ⟨⟩

theorem Host_replayCertified_registered : Regula.RegisteredDecision @Host.replayCertified := ⟨⟩

theorem Host_stanceCertified_registered : Regula.RegisteredDecision @Host.stanceCertified := ⟨⟩

theorem Host_ReplayCertificate_check_registered :
    Regula.RegisteredDecision @Host.ReplayCertificate.check := ⟨⟩

theorem Host_StanceCertificate_check_registered :
    Regula.RegisteredDecision @Host.StanceCertificate.check := ⟨⟩

theorem Host_BlockedCertificate_check_registered :
    Regula.RegisteredDecision @Host.BlockedCertificate.check := ⟨⟩

theorem Host_countKindNear_registered : Regula.RegisteredDecision @Host.countKindNear := ⟨⟩

theorem Host_considerSpawn_registered : Regula.RegisteredDecision @Host.considerSpawn := ⟨⟩

theorem Host_payAndAct_registered : Regula.RegisteredDecision @Host.payAndAct := ⟨⟩

theorem Host_performAction_registered : Regula.RegisteredDecision @Host.performAction := ⟨⟩

theorem Host_valueNoise_registered : Regula.RegisteredDecision @Host.valueNoise := ⟨⟩

theorem Host_octaveLoop_registered : Regula.RegisteredDecision @Host.octaveLoop := ⟨⟩

theorem Host_fbm_registered : Regula.RegisteredDecision @Host.fbm := ⟨⟩

theorem Host_World_initial_registered : Regula.RegisteredDecision @Host.World.initial := ⟨⟩

theorem Host_World_observe_registered : Regula.RegisteredDecision @Host.World.observe := ⟨⟩

theorem Host_World_observeTile_registered : Regula.RegisteredDecision @Host.World.observeTile := ⟨⟩

theorem Host_World_step_registered : Regula.RegisteredDecision @Host.World.step := ⟨⟩

theorem Host_wanderPopulation_registered : Regula.RegisteredDecision @Host.wanderPopulation := ⟨⟩

theorem Host_foodTrials_registered : Regula.RegisteredDecision @Host.foodTrials := ⟨⟩

theorem Host_spawnFood_registered : Regula.RegisteredDecision @Host.spawnFood := ⟨⟩

theorem Host_selectSpawn_registered : Regula.RegisteredDecision @Host.selectSpawn := ⟨⟩

theorem Host_initializeDeer_registered : Regula.RegisteredDecision @Host.initializeDeer := ⟨⟩

end Acorn.Decisions
