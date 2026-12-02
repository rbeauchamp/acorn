module

public import Regula.Contract
import all Regula.Contract
public import AcornWorlds.Attempt
public import AcornVerif.CurrentActions
public import AcornVerif.CurrentCertificates
public import AcornVerif.CurrentRunner
public import AcornVerif.CurrentTerrain
public import AcornVerif.Decimal
public import AcornVerif.Endurance

@[expose] public section

namespace AcornVerif.Decisions
open Acorn

def wide : Host.WorldConfig :=
  ⟨⟨0, ⟨2 ^ 63 - 1, by decide⟩, 1, 0, 0, 0, 0, ⟨0x3f800000⟩⟩, by decide, by decide⟩

private def last : Host.Position := ⟨⟨2 ^ 63 - 1, by decide⟩, ⟨0, by decide⟩⟩

private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

def stand : Host.BoxPosition wide := ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩

private theorem stood : Host.stanceCertified wide stand .west .wood = true := by
  decide +kernel

def Achieved (goal : Host.Goal) (position : Host.Position) (inventory : Host.Inventory)
    (elapsed : UInt64) : Prop :=
  match goal with
  | .reach target => CurrentGoals.InGoalBox target position
  | .collect item count => count.toNat ≤ (inventory.count item).toNat
  | .craft tool => inventory.Owns tool
  | .survive required => required.toNat ≤ elapsed.toNat
  | .find target => CurrentGoals.InGoalBox target position

structure Replay where
  config : Host.WorldConfig
  world : Host.World config
  goal : Host.Goal
  cap : Nat
  actions : List Host.Action

def Replays {config : Host.WorldConfig} (world : Host.World config) (goal : Host.Goal) (cap : Nat)
    (actions : List Host.Action) : Prop :=
  0 < actions.length ∧ actions.length ≤ cap ∧
    ∃ (trace : List (Host.Action × Host.StepResult)) (final : Host.World config),
      CurrentStep.Trace (world.setGoal goal) trace final ∧ trace.map (·.1) = actions ∧
        final.Attained goal

private theorem replayCertified_iff {config : Host.WorldConfig} (world : Host.World config)
    (goal : Host.Goal) (cap : Nat) (actions : List Host.Action) :
    Host.replayCertified world goal cap actions = true ↔ Replays world goal cap actions := by
  constructor
  · intro accepted
    unfold Host.replayCertified at accepted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨⟨nonempty, short⟩, replayed⟩ := accepted
    cases run : (world.setGoal goal).advanceActions actions with
    | error error =>
      rw [run] at replayed
      exact absurd replayed Bool.false_ne_true
    | ok final =>
      rw [run] at replayed
      obtain ⟨trace, traced, mapped⟩ := CurrentStep.actions_trace _ _ _ run
      have installed : final.goal = some goal := by
        rw [CurrentCertificates.trace_goal traced]
        rfl
      obtain ⟨other, same, attained⟩ := (Host.World.goalSatisfied_iff final).mp replayed
      rw [installed] at same
      cases same
      refine ⟨?_, short, trace, final, traced, mapped, attained⟩
      cases actions with
      | nil => exact absurd nonempty (by decide)
      | cons action rest => exact Nat.succ_pos _
  · rintro ⟨positive, short, trace, final, traced, mapped, attained⟩
    have run := CurrentStep.trace_actions traced
    rw [mapped] at run
    have installed : final.goal = some goal := by
      rw [CurrentCertificates.trace_goal traced]
      rfl
    unfold Host.replayCertified
    simp only [run, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, short⟩, (Host.World.goalSatisfied_iff final).mpr ⟨goal, installed, attained⟩⟩
    cases actions with
    | nil => exact absurd positive (Nat.lt_irrefl 0)
    | cons action rest => rfl

private theorem vector_mapM_stateT_isOk_eq {ε S α β : Type} {n : Nat}
    (f : α → StateT S (Except ε) β) (xs : Vector α n) (s : S) :
    ((Vector.mapM f xs).run s).isOk = ((List.mapM f xs.toArray.toList).run s).isOk := by
  have h1 : ((Vector.toArray <$> Vector.mapM f xs).run s).isOk =
      ((Vector.mapM f xs).run s).isOk := by
    simp only [Functor.map, StateT.map, StateT.run, bind, Except.bind, pure, Except.pure,
      Except.isOk, Except.toBool]
    cases Vector.mapM f xs s <;> rfl
  have h2 : ((Array.toList <$> Array.mapM f xs.toArray).run s).isOk =
      ((Array.mapM f xs.toArray).run s).isOk := by
    simp only [Functor.map, StateT.map, StateT.run, bind, Except.bind, pure, Except.pure,
      Except.isOk, Except.toBool]
    cases Array.mapM f xs.toArray s <;> rfl
  rw [← h1, Vector.toArray_mapM, ← h2, Array.toList_mapM]

private theorem wander_empty_isOk {config : Host.WorldConfig} (world : Host.World config)
    (noDeer : world.deer.entries = #[]) : (Host.wanderPopulation world).isOk = true := by
  unfold Host.wanderPopulation
  dsimp only [bind, Except.bind, pure, Except.pure]
  let op : Host.Position → StateT Rng.Xoshiro256 (Except Host.WorldError) Host.Position :=
    fun position rng => Host.wanderDeer world position rng
  have hm := vector_mapM_stateT_isOk_eq op ⟨world.deer.entries, rfl⟩ world.rng
  cases h : (Vector.mapM op ⟨world.deer.entries, rfl⟩).run world.rng with
  | error e =>
    rw [h, noDeer] at hm
    simp [Except.isOk, Except.toBool, List.mapM, List.mapM.loop, StateT.run, pure,
      StateT.pure, Except.pure] at hm
  | ok val => rfl

private theorem wide_wait_step_ok :
    ∃ next ev, ((Host.World.empty wide).setGoal (.survive 0)).step .wait = .ok (next, ev) := by
  let w := (Host.World.empty wide).setGoal (.survive 0)
  have hpay : (Host.payAndAct w .wait).isOk = true := by decide
  cases hp : Host.payAndAct w .wait with
  | error e => rw [hp] at hpay; cases hpay
  | ok active =>
    have hdeer : (Host.wanderPopulation
        { w.applyActive active with time := (w.applyActive active).time + 1 }).isOk = true :=
      wander_empty_isOk _ rfl
    cases hw : Host.wanderPopulation
        { w.applyActive active with time := (w.applyActive active).time + 1 } with
    | error e => rw [hw] at hdeer; cases hdeer
    | ok moved =>
      have hfood : Host.spawnFood
          { w.applyActive active with time := (w.applyActive active).time + 1 } moved.2 =
          .ok ((w.applyActive active).food, moved.2) := by
        unfold Host.spawnFood
        have hlt : ((w.applyActive active).food.entries.size < wide.raw.foodCap.toNat) =
            false := by
          change ((w.applyActive active).food.entries.size < 0) = false
          simp
        simp [hlt, pure, Except.pure]
      let next := (w.applyActive active).applyPassive
        ⟨moved.1, (w.applyActive active).food, moved.2⟩
      let ev : Host.StepResult := { active.events with done := decide next.GoalSatisfied }
      refine ⟨next, ev, ?_⟩
      dsimp only [w] at hp hw hfood
      unfold Host.World.step Host.passiveChange
      simp only [hp, hw, hfood, bind, Except.bind, pure, Except.pure]
      rfl

private theorem wide_wait_replay :
    Host.replayCertified (Host.World.empty wide) (.survive 0) 1 [.wait] = true := by
  obtain ⟨next, ev, hstep⟩ := wide_wait_step_ok
  have hgoal := Host.World.step_goal _ next .wait ev hstep
  unfold Host.replayCertified Host.World.advanceActions
  simp only [hstep, bind, Except.bind]
  change (true && true) && next.goalSatisfied = true
  simp only [Bool.and_self, Bool.true_and]
  exact (Host.World.goalSatisfied_iff next).mpr ⟨.survive 0, hgoal.1, Nat.zero_le _⟩

theorem replay_certified : Regula.ExecutableContract @Host.replayCertified (fun check =>
    Regula.Decides (· = true)
      (fun input : Replay => Replays input.world input.goal input.cap input.actions)
      (fun input : Replay =>
        @check input.config input.world input.goal input.cap input.actions)) :=
  ⟨decides (fun input => replayCertified_iff input.world input.goal input.cap input.actions)
    ⟨⟨wide, Host.World.empty wide, .survive 0, 1, [.wait]⟩,
      (replayCertified_iff _ _ _ _).mp wide_wait_replay⟩
    ⟨⟨wide, Host.World.empty wide, .survive 0, 1, []⟩,
      fun ⟨positive, _⟩ => absurd positive (Nat.lt_irrefl 0)⟩⟩

def Unreachable (config : Host.WorldConfig) (boat : Bool) (target start : Host.Position) :
    Prop :=
  ∀ world final : Host.World config, world.body.position.position = start →
    CurrentGoals.Later world final → (boat = false → final.body.inventory.boat = false) →
      ¬CurrentGoals.InGoalBox target final.body.position.position

theorem region_blocked : Regula.ExecutableContract Host.regionBlocked (fun check =>
    Regula.DecidesSoundly (· = true)
      (fun input :
          (((Host.WorldConfig × Bool) × Host.Position) × List Host.Position) × Host.Position =>
        Unreachable input.1.1.1.1 input.1.1.1.2 input.1.1.2 input.2)
      (Function.uncurry (Function.uncurry (Function.uncurry (Function.uncurry check))))) :=
  ⟨{ sound := fun input accepted world final located later boatless =>
       CurrentCertificates.blocked_outside (cells := input.1.2)
         (by rw [located]; exact accepted) later boatless
     accepted := ⟨((((⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide, by decide⟩, true),
       ⟨⟨100, by decide⟩, ⟨100, by decide⟩⟩), []), ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩),
       by decide⟩ }⟩

def Heads (action : Host.Action) (direction : Host.Direction) : Prop :=
  (action = .north ∧ direction = .north) ∨ (action = .south ∧ direction = .south) ∨
    (action = .east ∧ direction = .east) ∨ (action = .west ∧ direction = .west)

private theorem heads_direction {action : Host.Action} {direction : Host.Direction}
    (heads : Heads action direction) : action.direction = some direction := by
  rcases heads with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem single_refused {config : Host.WorldConfig} (single : config.side = 1)
    (stance : Host.BoxPosition config) (direction : Host.Direction) (item : Host.Item) :
    Host.stanceCertified config stance direction item = false := by
  cases refused : Host.stanceCertified config stance direction item with
  | false => rfl
  | true =>
    obtain ⟨approach, moved, -⟩ := CurrentCertificates.stance_approach refused
    obtain ⟨column, row⟩ := CurrentCertificates.translate_some _ _ _ _ moved
    have approachColumn := approach.x.isLt
    have stanceColumn := stance.x.isLt
    have approachRow := approach.y.isLt
    have stanceRow := stance.y.isLt
    simp only [Host.BoxPosition.position] at column row
    cases direction <;> simp only [Host.Direction.delta] at column row <;> omega

def Offset (direction : Host.Direction) (dx dy : Int) : Prop :=
  (direction = .north ∧ dx = 0 ∧ dy = -1) ∨ (direction = .south ∧ dx = 0 ∧ dy = 1) ∨
    (direction = .east ∧ dx = 1 ∧ dy = 0) ∨ (direction = .west ∧ dx = -1 ∧ dy = 0)

private theorem offset_delta {direction : Host.Direction} {dx dy : Int}
    (offset : Offset direction dx dy) : direction.delta = (dx, dy) := by
  rcases offset with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

def Harvests (config : Host.WorldConfig) (stance : Host.BoxPosition config)
    (direction : Host.Direction) (item : Host.Item) : Prop :=
  ∀ dx dy : Int, Offset direction dx dy →
    (∀ (world next : Host.World config) (events : Host.StepResult) (ahead : Host.Position),
      ahead.x.val = stance.x.val + dx → ahead.y.val = stance.y.val + dy →
      world.body.position = stance → world.body.facing = direction →
      (item = .wood → world.tileKind ahead = .ok .tree) →
      world.step .harvest = .ok (next, events) → events.exhausted = false →
        events.harvested = some item ∧
          next.body.inventory = world.body.inventory.add item
            (if item == .wood && world.body.inventory.axe then 3 else 1)) ∧
    (∀ (world next : Host.World config) (action : Host.Action) (events : Host.StepResult),
      Heads action direction →
      (stance.x.val : Int) = world.body.position.x.val + dx →
      (stance.y.val : Int) = world.body.position.y.val + dy →
      world.step action = .ok (next, events) → events.exhausted = false →
        next.body.position = stance ∧ next.body.facing = direction) ∧
    ∃ approach : Host.BoxPosition config,
      (stance.x.val : Int) = approach.x.val + dx ∧ (stance.y.val : Int) = approach.y.val + dy ∧
        ∀ (world : Host.World config) (tile : Host.Position),
          tile.x.val = approach.x.val → tile.y.val = approach.y.val →
            world.enterable tile = .ok true

private theorem stance_sound {config : Host.WorldConfig} {stance : Host.BoxPosition config}
    {direction : Host.Direction} {item : Host.Item}
    (accepted : Host.stanceCertified config stance direction item = true) :
    Harvests config stance direction item := by
  intro dx dy offset
  have delta := offset_delta offset
  have first : direction.delta.1 = dx := by rw [delta]
  have second : direction.delta.2 = dy := by rw [delta]
  refine ⟨fun world next events ahead column row standing faced grown stepped paid => ?_,
    fun world next action events heads column row stepped paid => ?_, ?_⟩
  · have same : stance.facingPosition direction = ahead :=
      CurrentActions.position_ext (by rw [column, ← first]; rfl) (by rw [row, ← second]; rfl)
    exact CurrentCertificates.stance_harvest accepted world next events standing faced
      (by rw [same]; exact grown) stepped paid
  · exact CurrentCertificates.stance_enter accepted world next action events
      (heads_direction heads)
      (CurrentCertificates.translate_of_eq _ _ _ _ (by rw [first]; exact column)
        (by rw [second]; exact row)) stepped paid
  · obtain ⟨approach, moved, walkable⟩ := CurrentCertificates.stance_approach accepted
    obtain ⟨column, row⟩ := CurrentCertificates.translate_some _ _ _ _ moved
    refine ⟨approach, by rw [← first]; exact column, by rw [← second]; exact row,
      fun world tile tileColumn tileRow => ?_⟩
    have same : tile = approach.position := CurrentActions.position_ext tileColumn tileRow
    rw [same]
    exact CurrentCertificates.walkable_enterable world approach.position walkable

structure StanceCertified where
  config : Host.WorldConfig
  stance : Host.BoxPosition config
  direction : Host.Direction
  item : Host.Item

theorem stance_certified : Regula.ExecutableContract Host.stanceCertified (fun check =>
    Regula.DecidesSoundly (· = true)
      (fun input : StanceCertified =>
        Harvests input.config input.stance input.direction input.item)
      (fun input : StanceCertified =>
        check input.config input.stance input.direction input.item)) :=
  ⟨{ sound := fun _ accepted => stance_sound accepted
     accepted := ⟨⟨wide, stand, .west, .wood⟩, stood⟩ }⟩

theorem stance_certified_refused : Regula.ExecutableContract Host.stanceCertified (fun check =>
    ∀ (config : Host.WorldConfig) (stance : Host.BoxPosition config)
      (direction : Host.Direction) (item : Host.Item),
      config.side = 1 → check config stance direction item = false) :=
  ⟨fun _ stance direction item single => single_refused single stance direction item⟩

theorem replay_check : Regula.ExecutableContract @Host.ReplayCertificate.check (fun check =>
    Regula.Decides (· = true)
      (fun input : Replay => Replays input.world input.goal input.cap input.actions)
      (Regula.Dependent.isSome fun input : Replay =>
        @check input.config input.world input.goal input.cap input.actions)) :=
  ⟨.of_iff
    (fun input => by
      change (Host.ReplayCertificate.check input.world input.goal input.cap input.actions).isSome =
        true ↔ _
      rw [← replayCertified_iff]
      unfold Host.ReplayCertificate.check
      split
      · exact ⟨fun _ => by assumption, fun _ => rfl⟩
      · exact ⟨fun present => by simp at present, fun accepted => by contradiction⟩)
    ⟨⟨wide, Host.World.empty wide, .survive 0, 1, [.wait]⟩, by
      change (Host.ReplayCertificate.check (Host.World.empty wide) (.survive 0) 1
        [.wait]).isSome = true
      unfold Host.ReplayCertificate.check
      rw [dite_eq_left_of_eq_true (eq_true wide_wait_replay)]
      rfl⟩
    ⟨⟨wide, Host.World.empty wide, .survive 0, 1, []⟩, by decide⟩⟩

structure BlockedCheck where
  config : Host.WorldConfig
  boat : Bool
  target : Host.Position
  start : Host.Position
  cells : List Host.Position

theorem blocked_check : Regula.ExecutableContract Host.BlockedCertificate.check (fun check =>
    Regula.DecidesSoundly (· = true)
      (fun input : BlockedCheck => Unreachable input.config input.boat input.target input.start)
      (Regula.Dependent.isSome fun input : BlockedCheck =>
        check input.config input.boat input.target input.start input.cells)) :=
  ⟨{ sound := fun input present world final located later boatless => by
       have present : (Host.BlockedCertificate.check input.config input.boat input.target
         input.start input.cells).isSome = true := present
       obtain ⟨certificate, -⟩ := Option.isSome_iff_exists.mp present
       exact CurrentCertificates.blocked_outside (cells := certificate.cells)
         (by rw [located]; exact certificate.accepted) later boatless
     accepted := ⟨⟨⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 0, .zero⟩, by decide, by decide⟩, true,
       ⟨⟨100, by decide⟩, ⟨100, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, []⟩,
       by decide⟩ }⟩

theorem blocked_check_refused : Regula.ExecutableContract Host.BlockedCertificate.check
    (fun check =>
      ∀ (config : Host.WorldConfig) (boat : Bool) (target start : Host.Position),
        check config boat target start [start] = none) :=
  ⟨fun _ _ _ _ => by simp [Host.BlockedCertificate.check, Host.regionBlocked, Host.inRegion]⟩

structure StanceCheck where
  config : Host.WorldConfig
  item : Host.Item
  stance : Host.BoxPosition config
  direction : Host.Direction

theorem stance_check : Regula.ExecutableContract Host.StanceCertificate.check (fun check =>
    Regula.DecidesSoundly (· = true)
      (fun input : StanceCheck => Harvests input.config input.stance input.direction input.item)
      (Regula.Dependent.isSome fun input : StanceCheck =>
        check input.config input.item input.stance input.direction)) :=
  ⟨{ sound := fun input present => by
       have present : (Host.StanceCertificate.check input.config input.item input.stance
         input.direction).isSome = true := present
       obtain ⟨certificate, built⟩ := Option.isSome_iff_exists.mp present
       have accepted : Host.stanceCertified input.config input.stance input.direction
           input.item = true := by
         unfold Host.StanceCertificate.check at built
         split at built
         · assumption
         · exact absurd built (by simp)
       exact stance_certified.evidence.sound ⟨input.config, input.stance, input.direction,
         input.item⟩ accepted
     accepted := ⟨⟨wide, .wood, stand, .west⟩,
       Option.isSome_iff_exists.mpr
         ⟨⟨stand, .west, stood⟩, dite_eq_left_of_eq_true (eq_true stood)⟩⟩ }⟩

theorem stance_check_refused : Regula.ExecutableContract Host.StanceCertificate.check
    (fun check =>
      ∀ (config : Host.WorldConfig) (item : Host.Item) (stance : Host.BoxPosition config)
        (direction : Host.Direction),
        config.side = 1 → check config item stance direction = none) :=
  ⟨fun _ item stance direction single => by
    simp [Host.StanceCertificate.check, single_refused single stance direction item]⟩

private theorem enterable_walkable {config : Host.WorldConfig} {tile : Host.Position}
    (enterable : ∀ world : Host.World config, world.enterable tile = .ok true) :
    Host.walkableTile config tile = true := by
  have empty := enterable (Host.World.empty config)
  rw [CurrentStep.enterable_static] at empty
  unfold Host.walkableTile
  cases located : Host.terrain tile config.raw.seed config.raw.baseScale with
  | error refusal =>
    rw [located] at empty
    exact absurd empty (by simp [Except.map])
  | ok kind =>
    rw [located] at empty
    cases kind <;>
      simp_all [Except.map, CurrentStep.passable, Host.TileKind.walkable, Host.World.empty]

theorem terrain_walkable : Regula.ExecutableContract Host.walkableTile (fun test =>
    Regula.Decides (· = true)
      (fun input : Host.WorldConfig × Host.Position =>
        ∀ world : Host.World input.1, world.enterable input.2 = .ok true)
      (Function.uncurry test)) :=
  ⟨.of_iff
    (fun input =>
      ⟨fun accepted world => CurrentCertificates.walkable_enterable world input.2 accepted,
        enterable_walkable⟩)
    ⟨(wide, ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩), by decide +kernel⟩
    ⟨(wide, last), by decide +kernel⟩⟩

theorem position_translate : Regula.ExecutableContract Host.Position.translate (fun translate =>
    Regula.Decides (·.isSome = true)
      (fun input : (Host.Position × Int) × Int =>
        ∃ tile : Host.Position, tile.x.val = input.1.1.x.val + input.1.2 ∧
          tile.y.val = input.1.1.y.val + input.2)
      (Function.uncurry (Function.uncurry translate))) :=
  ⟨.of_iff
    (fun input =>
      ⟨fun accepted => by
        obtain ⟨tile, moved⟩ := Option.isSome_iff_exists.mp accepted
        exact ⟨tile, CurrentCertificates.translate_some input.1.1 tile input.1.2 input.2 moved⟩,
      fun ⟨tile, column, row⟩ => by
        change (input.1.1.translate input.1.2 input.2).isSome = true
        rw [CurrentCertificates.translate_of_eq input.1.1 tile input.1.2 input.2 column row]
        rfl⟩)
    ⟨((⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, 0), 0), by decide⟩
    ⟨((⟨⟨2 ^ 63 - 1, by decide⟩, ⟨0, by decide⟩⟩, 1), 0), by decide⟩⟩

theorem task_satisfied : Regula.ExecutableContract Host.TaskObservation.satisfied
    (Regula.DecidesCompletely (· = true)
      (fun observation => ∃ goal position inventory elapsed,
        Achieved goal position inventory elapsed ∧
          observation = goal.observe position inventory elapsed)) :=
  ⟨{ complete := fun observation ⟨goal, position, inventory, elapsed, achieved, same⟩ => by
       rw [same]
       cases goal with
       | reach target =>
         exact (CurrentGoals.reach_satisfied_iff target position inventory elapsed).mpr achieved
       | collect item count =>
         exact (CurrentGoals.collect_satisfied_iff item count position inventory elapsed).mpr
           achieved
       | craft tool =>
         rw [CurrentGoals.craft_satisfied]
         exact (Host.Inventory.owns_iff _ _).mpr achieved
       | survive required =>
         exact (CurrentGoals.survive_satisfied_iff required position inventory elapsed).mpr
           achieved
       | find target =>
         exact (CurrentGoals.find_satisfied_iff target position inventory elapsed).mpr achieved
     refused := ⟨.none, by decide⟩ }⟩

theorem task_observed : Regula.ExecutableContract Host.TaskObservation.satisfied
    (fun satisfied =>
    (∀ (target position : Host.Position) (inventory : Host.Inventory) (elapsed : UInt64),
        satisfied ((Host.Goal.reach target).observe position inventory elapsed) = true ↔
          CurrentGoals.InGoalBox target position) ∧
      (∀ (item : Host.Item) (count : UInt32) (position : Host.Position)
        (inventory : Host.Inventory) (elapsed : UInt64),
        satisfied ((Host.Goal.collect item count).observe position inventory elapsed) = true ↔
          count.toNat ≤ (inventory.count item).toNat) ∧
      (∀ (required : UInt64) (position : Host.Position) (inventory : Host.Inventory)
        (elapsed : UInt64),
        satisfied ((Host.Goal.survive required).observe position inventory elapsed) = true ↔
          required.toNat ≤ elapsed.toNat) ∧
      (∀ (tool : Host.Craftable) (position : Host.Position) (inventory : Host.Inventory)
        (elapsed : UInt64),
        satisfied ((Host.Goal.craft tool).observe position inventory elapsed) =
          inventory.owns tool) ∧
      ∀ (target position : Host.Position) (inventory : Host.Inventory) (elapsed : UInt64),
        satisfied ((Host.Goal.find target).observe position inventory elapsed) = true ↔
          CurrentGoals.InGoalBox target position) :=
  ⟨⟨CurrentGoals.reach_satisfied_iff, CurrentGoals.collect_satisfied_iff,
    CurrentGoals.survive_satisfied_iff, CurrentGoals.craft_satisfied,
    CurrentGoals.find_satisfied_iff⟩⟩

theorem rank_index : Regula.ExecutableContract Host.Endurance.rankIndex (fun index =>
    Regula.DecidesSoundly (·.isSome = true)
      (fun input : ((Nat × Nat) × Nat) × List Nat =>
        ∃ i, input.1.1.1 ≤ input.1.1.2 * (input.1.2 + (input.2.take (i + 1)).sum))
      (Function.uncurry (Function.uncurry (Function.uncurry index)))) :=
  ⟨{ sound := fun input accepted => by
       obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp accepted
       exact ⟨i, (Endurance.rankIndex_spec input.1.1.1 input.1.1.2 input.1.2 input.2 i found).1⟩
     accepted := ⟨(((0, 1), 0), [0]), by decide⟩ }⟩

def Moves {config : Host.WorldConfig} (world : Host.World config) (action : Host.Action)
    (direction : Host.Direction) (position : Host.BoxPosition config) : Prop :=
  Heads action direction ∧
    position.position.x.val = world.body.position.position.x.val + direction.delta.1 ∧
    position.position.y.val = world.body.position.position.y.val + direction.delta.2 ∧
    world.enterable position.position = .ok true

theorem perform_action : Regula.ExecutableContract @Host.performAction (fun perform =>
    ∀ (config : Host.WorldConfig) (world : Host.World config) (action : Host.Action)
      (direction : Host.Direction) (position : Host.BoxPosition config)
      (active : Host.ActionChange config), Moves world action direction position →
      @perform config world action = .ok active →
        active.body.position = position ∧ active.body.facing = direction) :=
  ⟨fun _ world action direction position active ⟨heads, column, row, enter⟩ performed =>
    CurrentCertificates.perform_move world action direction position (heads_direction heads)
      (CurrentCertificates.translate_of_eq _ _ _ _ column row) enter active performed⟩

def fresh (cap : UInt64) : Host.Attempt wide Unit (.survive 0) cap :=
  ⟨⟨(Host.World.empty wide).setGoal (.survive 0), (), {}, 0⟩, rfl, 0, .zero, .wait⟩

private theorem ok_of_isOk {ε α : Type} {result : Except ε α} (accepted : result.isOk = true) :
    ∃ value, result = .ok value := by
  cases result with
  | error error => exact absurd accepted (by simp [Except.isOk, Except.toBool])
  | ok value => exact ⟨value, rfl⟩

private theorem ofFnM_isOk {ε α : Type} {n : Nat} (f : Fin n → Except ε α)
    (each : ∀ index, (f index).isOk = true) : (Vector.ofFnM f).isOk = true := by
  have values : f = fun index => pure (Classical.choose (ok_of_isOk (each index))) :=
    funext fun index => Classical.choose_spec (ok_of_isOk (each index))
  rw [values, Vector.ofFnM_pure]
  rfl

private theorem observe_isOk {config : Host.WorldConfig} (world : Host.World config)
    (window : ∀ row column : Fin Host.patchSide, ∃ tile,
      world.body.position.position.translate ((column.val : Int) - (Host.patchSide / 2 : Nat))
          ((row.val : Int) - (Host.patchSide / 2 : Nat)) = some tile ∧
        CurrentTerrain.LatticeAdmits tile config.raw.baseScale) :
    world.observe.isOk = true := by
  have tiles : ∀ row column, (world.observeTile world.occupancy row column).isOk = true := by
    intro row column
    obtain ⟨tile, translated, admits⟩ := window row column
    obtain ⟨kind, kinded⟩ := ok_of_isOk ((CurrentTerrain.tileKind_isOk world tile).mpr admits)
    unfold Host.World.observeTile
    simp only [translated, kinded]
    rfl
  obtain ⟨rows, built⟩ := ok_of_isOk (ofFnM_isOk _ fun row => ofFnM_isOk _ (tiles row))
  unfold Host.World.observe
  simp only [built, bind, Except.bind, pure, Except.pure]
  rfl

private theorem window_admits : ∀ offset : Fin Host.patchSide, ∀ octave : Fin 4,
    ¬CurrentTerrain.PastLast
      ((Host.coordinateFloatWord (Int64.ofInt (2 ^ 62 - 6 + offset.val))).div
        (CurrentTerrain.octaveScale ⟨0x3f800000⟩ octave.val)) := by
  decide +kernel

private theorem fresh_observes (cap : UInt64) : ((fresh cap).run.world.observe).isOk = true := by
  have center : ((Host.World.empty wide).body.position.x.val : Int) = 2 ^ 62 - 1 ∧
      ((Host.World.empty wide).body.position.y.val : Int) = 2 ^ 62 - 1 := by decide
  have radius : ((Host.patchSide / 2 : Nat) : Int) = 5 := rfl
  refine observe_isOk _ fun row column => ?_
  have columnBound := column.isLt
  have rowBound := row.isLt
  have side : Host.patchSide = 11 := rfl
  refine ⟨⟨⟨2 ^ 62 - 6 + column.val, by omega⟩, ⟨2 ^ 62 - 6 + row.val, by omega⟩⟩,
    CurrentCertificates.translate_of_eq _ _ _ _ ?_ ?_,
    fun octave below => ⟨window_admits column ⟨octave, below⟩, window_admits row ⟨octave, below⟩⟩⟩
  · change (2 ^ 62 - 6 + column.val : Int) = ((Host.World.empty wide).body.position.x.val : Int) + _
    rw [center.1]
    omega
  · change (2 ^ 62 - 6 + row.val : Int) = ((Host.World.empty wide).body.position.y.val : Int) + _
    rw [center.2]
    omega

private theorem fresh_waits : ((fresh 1).run.world.step .wait).isOk = true := by
  obtain ⟨next, ev, hstep⟩ := wide_wait_step_ok
  change (((Host.World.empty wide).setGoal (.survive 0)).step .wait).isOk = true
  rw [hstep]
  rfl

private theorem finish_isOk {order : StepOrder} {config : Host.WorldConfig} {α β : Type}
    {goal : Host.Goal} {cap : UInt64} (callbacks : Host.AgentCallbacks order α β)
    (context : Host.GoalContext) (attempt : Host.Attempt config α goal cap)
    (observed : attempt.run.world.observe.isOk = true) :
    (attempt.finish callbacks context).isOk = true := by
  obtain ⟨observation, observed⟩ := ok_of_isOk observed
  unfold Host.Attempt.finish
  simp only [observed, bind, Except.bind, pure, Except.pure]
  rfl

private theorem complete_isOk {order : StepOrder} {config : Host.WorldConfig} {α β : Type}
    {goal : Host.Goal} {cap : UInt64} (callbacks : Host.AgentCallbacks order α β)
    (context : Host.GoalContext) (attempt : Host.Attempt config α goal cap)
    (finished : (attempt.finish callbacks context).isOk = true) :
    (Host.Attempt.complete callbacks context 0 attempt).isOk = true := by
  obtain ⟨result, finished⟩ := ok_of_isOk finished
  simp only [Host.Attempt.complete, Host.Attempt.close, finished]
  rfl

theorem attempt_finish_accepts : Regula.ExecutableContract @Host.Attempt.finish (fun finish =>
    ∀ {order β} (callbacks : Host.AgentCallbacks order Unit β) (context : Host.GoalContext)
      (cap : UInt64), (finish callbacks context (fresh cap)).isOk = true) :=
  ⟨fun callbacks context cap => finish_isOk callbacks context (fresh cap) (fresh_observes cap)⟩

theorem attempt_complete_accepts : Regula.ExecutableContract @Host.Attempt.complete
    (fun complete =>
      ∀ {order β} (callbacks : Host.AgentCallbacks order Unit β) (context : Host.GoalContext)
        (cap : UInt64), (complete callbacks context 0 (fresh cap)).isOk = true) :=
  ⟨fun callbacks context cap => complete_isOk callbacks context (fresh cap)
    (finish_isOk callbacks context (fresh cap) (fresh_observes cap))⟩

structure ReleasedEnvironment where
  config : Host.WorldConfig
  agent : Type
  goal : Host.Goal
  cap : UInt64
  released : Host.Released config agent goal cap

theorem released_environment_exact : Regula.ExecutableContract @Host.Released.environment
    (fun environment =>
      Regula.Decides (· = true)
        (fun input : ReleasedEnvironment => ∃ accepted, input.released = .accepted accepted)
        (Regula.Dependent.isOk fun input : ReleasedEnvironment =>
          @environment input.config input.agent input.goal input.cap input.released)) := by
  obtain ⟨observation, sensed⟩ := ok_of_isOk (fresh_observes 1)
  obtain ⟨⟨world, result⟩, stepped⟩ := ok_of_isOk fresh_waits
  let stage : Host.OwnedStep wide Unit (.survive 0) 1 :=
    ⟨fresh 1, by decide, observation, sensed, .wait, ()⟩
  exact ⟨decides
    (fun input => by
      cases input with
      | mk config agent goal cap released =>
        cases released <;> simp [Regula.Dependent.isOk, Host.Released.environment, Except.isOk,
          Except.toBool])
    ⟨⟨_, _, _, _, .accepted ⟨stage, world, result, stepped⟩⟩, _, rfl⟩
    ⟨⟨_, _, _, _, .refused .coordinateOverflow stage⟩, fun ⟨_, refused⟩ => nomatch refused⟩⟩

theorem baseline_corresponds : Regula.ExecutableContract @Host.BaselineAttempt.tick
    (fun tick =>
      ∀ {order config α β goal cap} (callbacks : Host.AgentCallbacks order α β)
        (context : Host.GoalContext) (attempt next : Host.Attempt config α goal cap)
        (state : Host.BaselineAttempt config cap), CurrentRunner.Corresponds attempt state →
        (attempt.tick callbacks context = .ok (next, none) → tick state = .ok state) ∧
          ∀ frame, attempt.tick callbacks context = .ok (next, some frame) →
            (Host.baselineAction state.rng).1 = frame.action →
            ∃ after, tick state = .ok after ∧ CurrentRunner.Corresponds next after ∧
              after.rng = (Host.baselineAction state.rng).2) :=
  ⟨fun callbacks context attempt next state related =>
    ⟨fun idle => CurrentRunner.idle_corresponds callbacks context attempt next state related idle,
      fun frame acted drawn => CurrentRunner.tick_corresponds callbacks context attempt next frame
        state related acted drawn⟩⟩

theorem campaign_finishes : Regula.ExecutableContract @Host.runBaselineCampaign (fun run =>
    (∀ {config} (curriculum : Host.Curriculum) (plan : Host.CampaignPlan curriculum.size)
      (cursor : Host.CampaignCursor plan) (world : Host.World config) (rng : Rng.Xoshiro256)
      (outcomes : Array Host.BaselineOutcome),
      run curriculum plan 0 cursor world rng outcomes = .error .unfinished) ∧
    ∀ {config} (curriculum : Host.Curriculum) (plan : Host.CampaignPlan curriculum.size)
      (fuel : Nat) (cursor : Host.CampaignCursor plan) (world : Host.World config)
      (rng : Rng.Xoshiro256) (outcomes : Array Host.BaselineOutcome),
      cursor.cycle.toNat < plan.cycles.toNat →
      plan.attemptBudget ≤ fuel + CurrentRunner.cursorRank cursor →
      run curriculum plan fuel cursor world rng outcomes ≠ .error .unfinished) :=
  ⟨⟨fun _ _ _ _ _ _ => rfl,
    fun curriculum plan fuel cursor world rng outcomes before covered =>
      CurrentRunner.baseline_campaign_finishes curriculum plan fuel cursor world rng outcomes
        before covered⟩⟩

theorem random_baseline_finishes : Regula.ExecutableContract Host.runRandomBaseline (fun run =>
    (∀ (config : Host.WorldConfig) (seed attempts goals cycles : UInt64),
      run config seed ⟨0, attempts, goals, cycles⟩ = .error (.campaign .stepCapZero)) ∧
    (∀ (config : Host.WorldConfig) (seed steps attempts : UInt64), 0 < steps.toNat →
      run config seed ⟨steps, attempts, 0, 0⟩ = .error (.campaign .emptyUnbounded)) ∧
    ∀ (config : Host.WorldConfig) (seed : UInt64) (spec : Host.CampaignSpec)
      (plan : Host.CampaignPlan (Host.standardCurriculum config seed).size),
      Host.CampaignPlan.admit (Host.standardCurriculum config seed).size spec = .ok plan →
      plan.cycles.toNat ≠ 0 → run config seed spec ≠ .error .unfinished) :=
  ⟨⟨fun _ _ _ _ _ => by simp [Host.runRandomBaseline, Host.CampaignPlan.admit],
    fun _ _ _ _ positive => by
      simp only [Host.runRandomBaseline, CurrentRunner.empty_unbounded_refused, positive,
        ↓reduceIte],
    fun config seed spec plan admitted bounded =>
      CurrentRunner.baseline_finishes config seed spec plan admitted bounded⟩⟩

theorem digits_spelled : Regula.ExecutableContract Host.Microduck.spelled (fun spell =>
    (∀ digits : List Char, (∀ c ∈ digits, Json.Numeral.Digit c) →
      spell digits = Decimal.numberOf digits) ∧ spell ['4', '2'] = 42) :=
  ⟨⟨Decimal.spelled_numberOf, rfl⟩⟩

theorem decimal_of_numeral : Regula.ExecutableContract Host.Microduck.Decimal.ofNumeral
    (fun read =>
      (∀ numeral : Json.Numeral, numeral.Formed →
        Decimal.value (read numeral) = Decimal.written numeral) ∧
        read ⟨true, ['1'], some ['5'], none⟩ = ⟨true, 15, -1⟩) :=
  ⟨⟨Decimal.ofNumeral_value, rfl⟩⟩

def tens : Host.Microduck.Scale := ⟨0, -10, 10, by decide⟩

theorem decimal_fixed : Regula.ExecutableContract @Host.Microduck.Decimal.fixed (fun fixed =>
    (∀ (scale : Host.Microduck.Scale) (decimal : Host.Microduck.Decimal) (nearest : Int),
      Decimal.Nearest (Decimal.value decimal * (10 : ℚ) ^ scale.places) nearest →
        (fixed scale decimal).val = max scale.low (min scale.high nearest)) ∧
      (fixed tens ⟨true, 15, -1⟩).val = -2 ∧ (fixed tens ⟨false, 0, 0⟩).val = 0) :=
  ⟨⟨Decimal.fixed_nearest, by decide +kernel, by decide +kernel⟩⟩

theorem facing_position : Regula.ExecutableContract @Host.BoxPosition.facingPosition
    (fun facing =>
      (∀ (config : Host.WorldConfig) (body : Host.BoxPosition config)
        (direction : Host.Direction) (dx dy : Int), Offset direction dx dy →
          (facing body direction).x.val = body.x.val + dx ∧
            (facing body direction).y.val = body.y.val + dy) ∧
        ∀ direction, ∃ dx dy, Offset direction dx dy) :=
  ⟨⟨fun _ _ _ _ _ offset => by
      rcases offset with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨rfl, rfl⟩,
    fun direction => by
      cases direction
      · exact ⟨0, -1, .inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨0, 1, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨1, 0, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
      · exact ⟨-1, 0, .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩⟩⟩

theorem direction_delta : Regula.ExecutableContract Host.Direction.delta (fun delta =>
    ∀ (direction : Host.Direction) (dx dy : Int), delta direction = (dx, dy) ↔
      Offset direction dx dy) :=
  ⟨fun direction dx dy => by
    cases direction <;> simp [Offset, Host.Direction.delta, Prod.ext_iff, eq_comm]⟩

end AcornVerif.Decisions
