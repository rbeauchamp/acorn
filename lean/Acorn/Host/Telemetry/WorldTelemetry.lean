module

public import AcornWorlds.Attempt
public import Acorn.Host.Telemetry.TelemetryValue

@[expose] public section

namespace Acorn.Host.Viewer

def directionCode : Direction → Nat
  | .north => 0 | .south => 1 | .east => 2 | .west => 3

def eventCode (events : StepResult) : Nat :=
  (if events.harvested.isSome then 1 else 0) + (if events.ate then 2 else 0) +
  (if events.crafted.isSome then 4 else 0) + (if events.pickedFood > 0 then 8 else 0) +
  (if events.exhausted then 16 else 0) + (if events.moved then 32 else 0)

def goalTelemetry (goal : Option Goal) : GoalKind × GoalItem × Int × Int × Nat :=
  match goal with
  | none => (none, none, 0, 0, 0)
  | some (.reach target) => (some .reach, none, target.x.val, target.y.val, 0)
  | some (.collect item count) => (some .collect, some (.inl item), 0, 0, count.toNat)
  | some (.craft tool) => (some .craft, some (.inr tool), 0, 0, 0)
  | some (.survive count) => (some .survive, none, 0, 0, count.toNat)
  | some (.find target) => (some .reach, none, target.x.val, target.y.val, 0)

theorem goalTelemetry_admitted (goal : Option Goal) :
    (goalTelemetry goal).1.code ∈ goalKindCodes ∧
      (goalTelemetry goal).2.1.code ∈ goalItemCodes :=
  ⟨goalKind_admitted _, goalItem_admitted _⟩

theorem goalTelemetry_meaning (goal : Option Goal) :
    decodeGoalKind (goalTelemetry goal).1.code = some (goalTelemetry goal).1 ∧
      decodeGoalItem (goalTelemetry goal).2.1.code = some (goalTelemetry goal).2.1 :=
  ⟨goalKind_roundtrip _, goalItem_roundtrip _⟩

theorem goalTelemetry_family (goal : Option Goal) :
    (goalTelemetry goal).1 = goal.map Goal.family := by
  cases goal with
  | none => rfl
  | some goal => cases goal <;> rfl

def observationVector (observation : Observation) (read : TileObservation → Nat) :
    Vector Nat (patchSide * patchSide) :=
  Vector.ofFn fun index =>
    let row : Fin patchSide := ⟨index.val / patchSide,
      Nat.div_lt_of_lt_mul index.isLt⟩
    let col : Fin patchSide := ⟨index.val % patchSide,
      Nat.mod_lt _ (by decide)⟩
    read ((observation.tiles.get row).get col)

def worldTelemetry {β : Type} (frame : StepFrame β) (terminal : Bool) : List TelemetryField :=
  let config := frame.worldConfig.raw
  let (kind, item, gx, gy, quantity) := goalTelemetry frame.task
  [⟨"world_step", .natural, frame.worldTime.toNat⟩,
   ⟨"seed", .natural, config.seed.toNat⟩,
   ⟨"side", .natural, frame.worldConfig.side⟩,
   ⟨"day_length", .natural, config.dayLength.toNat⟩,
   ⟨"regrow", .natural, config.regrow.toNat⟩,
   ⟨"food_interval", .natural, config.foodInterval.toNat⟩,
   ⟨"food_cap", .natural, config.foodCap.toNat⟩,
   ⟨"deer_cap", .natural, config.deerCap.toNat⟩,
   ⟨"x", .integer, frame.position.x.val⟩,
   ⟨"y", .integer, frame.position.y.val⟩,
   ⟨"facing", .natural, directionCode frame.facing⟩,
   ⟨"energy", .natural, frame.energy.val⟩,
   ⟨"wood", .natural, frame.inventory.wood.toNat⟩,
   ⟨"stone", .natural, frame.inventory.stone.toNat⟩,
   ⟨"food", .natural, frame.inventory.food.toNat⟩,
   ⟨"gold", .natural, frame.inventory.gold.toNat⟩,
   ⟨"axe", .flag, frame.inventory.axe⟩,
   ⟨"boat", .flag, frame.inventory.boat⟩,
   ⟨"action", .natural, frame.action.index.val⟩,
   ⟨"reward", .binary32, frame.result.reward⟩,
   ⟨"done", .flag, frame.result.events.done⟩,
   ⟨"ev", .natural, eventCode frame.result.events⟩,
   ⟨"goal", .natural, frame.goal.index.toNat⟩,
   ⟨"attempt", .natural, frame.goal.attempt.toNat⟩,
   ⟨"tier", .natural, frame.goal.tier.toNat⟩,
   ⟨"cycle", .natural, frame.goal.cycle.toNat⟩,
   ⟨"gkind", .goalKind, kind⟩,
   ⟨"gitem", .goalItem, item⟩,
   ⟨"gx", .integer, gx⟩,
   ⟨"gy", .integer, gy⟩,
   ⟨"gn", .natural, quantity⟩,
   ⟨"tiles", .array (patchSide * patchSide) .natural,
      observationVector frame.observation (·.kind.toNat)⟩,
   ⟨"tile_extra", .array (patchSide * patchSide) .natural,
      observationVector frame.observation (fun tile => tile.food.toNat + 2 * tile.deer.toNat)⟩,
   ⟨"end", .flag, terminal⟩]

theorem directionCode_roundtrip (direction : Direction) :
    Direction.fromIndex ⟨directionCode direction, by cases direction <;> decide⟩ = direction := by
  cases direction <;> rfl

theorem goalTelemetry_collect (item : Item) (count : UInt32) :
    goalTelemetry (some (.collect item count)) = (some .collect, some (.inl item), 0, 0, count.toNat) := rfl

end Acorn.Host.Viewer
