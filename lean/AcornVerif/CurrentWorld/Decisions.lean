module

public import Regula.Contract
import all Regula.Contract
public import AcornVerif.CurrentActions
public import AcornVerif.CurrentCertificates
public import AcornVerif.CurrentSpawn
public import AcornVerif.CurrentTerrain
public import AcornVerif.CurrentWorld

@[expose] public section

namespace AcornVerif.Decisions
open Acorn

private def wide : Host.WorldConfig :=
  ⟨⟨0, ⟨2 ^ 63 - 1, by decide⟩, 1, 0, 0, 0, 0, ⟨0x3f800000⟩⟩, by decide, by decide⟩

private def last : Host.Position := ⟨⟨2 ^ 63 - 1, by decide⟩, ⟨0, by decide⟩⟩

private def wideAt (scale : Binary32) : Host.WorldConfig :=
  ⟨{ wide.raw with baseScale := scale }, wide.positiveSide, wide.positiveDay⟩

private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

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

theorem value_noise_lattice : Regula.ExecutableContract Host.valueNoise (fun valueNoise =>
    Regula.Decides (·.isOk = true)
      (fun input : (Host.Position × Binary32) × UInt64 =>
        ¬CurrentTerrain.PastLast ((Host.coordinateFloat input.1.1.x).div input.1.2) ∧
          ¬CurrentTerrain.PastLast ((Host.coordinateFloat input.1.1.y).div input.1.2))
      (Function.uncurry (Function.uncurry valueNoise))) :=
  ⟨decides (fun input => CurrentTerrain.valueNoise_isOk input.1.1 input.1.2 input.2)
    ⟨((last, ⟨0x40000000⟩), 0), by decide +kernel⟩
    ⟨((last, ⟨0x3f000000⟩), 0), by decide +kernel⟩⟩

structure OctaveLoop where
  count : Nat
  position : Host.Position
  seed : UInt64
  scale : Binary32
  amplitude : Binary32
  sum : Binary32

theorem octave_loop_lattice : Regula.ExecutableContract Host.octaveLoop (fun octaveLoop =>
    Regula.Decides (·.isOk = true)
      (fun input : OctaveLoop =>
        ∀ octave < input.count,
          ¬CurrentTerrain.PastLast ((Host.coordinateFloat input.position.x).div
              (CurrentTerrain.octaveScale input.scale octave)) ∧
            ¬CurrentTerrain.PastLast ((Host.coordinateFloat input.position.y).div
              (CurrentTerrain.octaveScale input.scale octave)))
      (fun input : OctaveLoop => octaveLoop input.count input.position input.seed input.scale
        input.amplitude input.sum)) :=
  ⟨decides (fun input => CurrentTerrain.octaveLoop_isOk input.count input.position input.seed
      input.scale input.amplitude input.sum)
    ⟨⟨4, last, 0, ⟨0x40000000⟩, ⟨0x3f000000⟩, ⟨0⟩⟩, by decide +kernel⟩
    ⟨⟨4, last, 0, ⟨0x3f000000⟩, ⟨0x3f000000⟩, ⟨0⟩⟩, by decide +kernel⟩⟩

theorem fbm_lattice : Regula.ExecutableContract Host.fbm (fun fbm =>
    Regula.Decides (·.isOk = true)
      (fun input : (Host.Position × UInt64) × Binary32 =>
        CurrentTerrain.LatticeAdmits input.1.1 input.2)
      (Function.uncurry (Function.uncurry fbm))) :=
  ⟨decides (fun input => CurrentTerrain.fbm_isOk input.1.1 input.1.2 input.2)
    ⟨((last, 0), ⟨0x40000000⟩), by decide +kernel⟩
    ⟨((last, 0), ⟨0x3f000000⟩), by decide +kernel⟩⟩

structure WorldTile where
  config : Host.WorldConfig
  world : Host.World config
  position : Host.Position

theorem terrain_lattice : Regula.ExecutableContract Host.terrain (fun terrain =>
    Regula.Decides (·.isOk = true)
      (fun input : (Host.Position × UInt64) × Binary32 =>
        CurrentTerrain.LatticeAdmits input.1.1 input.2)
      (Function.uncurry (Function.uncurry terrain))) :=
  ⟨decides (fun input => CurrentTerrain.terrain_isOk input.1.1 input.1.2 input.2)
    ⟨((last, 0), ⟨0x40000000⟩), by decide +kernel⟩
    ⟨((last, 0), ⟨0x3f000000⟩), by decide +kernel⟩⟩

theorem tile_kind_lattice : Regula.ExecutableContract @Host.World.tileKind (fun tileKind =>
    Regula.Decides (·.isOk = true)
      (fun input : WorldTile =>
        CurrentTerrain.LatticeAdmits input.position input.config.raw.baseScale)
      (fun input : WorldTile => @tileKind input.config input.world input.position)) :=
  ⟨decides (fun input => CurrentTerrain.tileKind_isOk input.world input.position)
    ⟨⟨wideAt ⟨0x40000000⟩, Host.World.empty _, last⟩, by decide +kernel⟩
    ⟨⟨wideAt ⟨0x3f000000⟩, Host.World.empty _, last⟩, by decide +kernel⟩⟩

theorem world_enterable_lattice : Regula.ExecutableContract @Host.World.enterable
    (fun enterable =>
    Regula.Decides (·.isOk = true)
      (fun input : WorldTile =>
        CurrentTerrain.LatticeAdmits input.position input.config.raw.baseScale)
      (fun input : WorldTile => @enterable input.config input.world input.position)) :=
  ⟨decides (fun input => CurrentTerrain.enterable_isOk input.world input.position)
    ⟨⟨wideAt ⟨0x40000000⟩, Host.World.empty _, last⟩, by decide +kernel⟩
    ⟨⟨wideAt ⟨0x3f000000⟩, Host.World.empty _, last⟩, by decide +kernel⟩⟩

theorem world_enterable : Regula.ExecutableContract @Host.World.enterable (fun enterable =>
    ∀ (config : Host.WorldConfig) (world : Host.World config) (position : Host.Position),
      @enterable config world position =
        (Host.terrain position config.raw.seed config.raw.baseScale).map
          (fun base => CurrentStep.passable base world.body.inventory.boat)) :=
  ⟨fun _ => CurrentStep.enterable_static⟩

theorem goal_satisfied : Regula.ExecutableContract @Host.World.goalSatisfied (fun satisfied =>
    Regula.Decides (· = true)
      (fun input : (config : Host.WorldConfig) × Host.World config => ∃ goal,
        input.2.goal = some goal ∧ input.2.Attained goal)
      (fun input : (config : Host.WorldConfig) × Host.World config =>
        @satisfied input.1 input.2)) :=
  ⟨decides (fun input => Host.World.goalSatisfied_iff input.2)
    ⟨⟨wide, (Host.World.empty wide).setGoal (.survive 0)⟩, .survive 0, rfl, Nat.zero_le _⟩
    ⟨⟨wide, .empty wide⟩, fun ⟨_, installed, _⟩ => (nomatch installed)⟩⟩

theorem terrain_read : Regula.ExecutableContract Host.terrain (fun terrain =>
    ∀ (config : Host.WorldConfig),
      (∀ (world : Host.World config) (position : Host.Position),
        world.enterable position =
          (terrain position config.raw.seed config.raw.baseScale).map
            (fun base => CurrentStep.passable base world.body.inventory.boat)) ∧
        ∀ (world next : Host.World config) (action : Host.Action) (events : Host.StepResult),
          world.step action = .ok (next, events) →
          next.body.position ≠ world.body.position →
            terrain next.body.position.position config.raw.seed config.raw.baseScale ≠
                .ok .mountain ∧
              (terrain next.body.position.position config.raw.seed config.raw.baseScale =
                  .ok .water → world.body.inventory.boat = true)) :=
  ⟨fun _ => ⟨CurrentStep.enterable_static, CurrentStep.step_terrain⟩⟩

theorem tile_kind : Regula.ExecutableContract @Host.World.tileKind (fun tileKind =>
    ∀ (config : Host.WorldConfig) (world : Host.World config) (position : Host.Position)
      (refusal : Host.WorldError),
      @tileKind config world position = .error refusal ↔
        Host.terrain position config.raw.seed config.raw.baseScale = .error refusal) :=
  ⟨fun config world position refusal => by
    unfold Host.World.tileKind
    cases Host.terrain position config.raw.seed config.raw.baseScale with
    | error other => simp [bind, Except.bind]
    | ok base =>
      simp only [bind, Except.bind, pure, Except.pure, reduceCtorEq, iff_false]
      repeat' split
      all_goals simp⟩

structure WorldAction where
  config : Host.WorldConfig
  world : Host.World config
  action : Host.Action

def faced : Host.Position := ⟨⟨2 ^ 62 - 1, by decide⟩, ⟨2 ^ 62 - 2, by decide⟩⟩

private theorem harvest_faced (scale : Binary32) :
    CurrentActions.ActionAdmits (Host.World.empty (wideAt scale)) .harvest ↔
      CurrentTerrain.LatticeAdmits faced scale := by
  have column : ((Host.World.empty (wideAt scale)).body.position.x.val : Int) =
      ((Host.World.empty wide).body.position.x.val : Int) := rfl
  have row : ((Host.World.empty (wideAt scale)).body.position.y.val : Int) =
      ((Host.World.empty wide).body.position.y.val : Int) := rfl
  have center : ((Host.World.empty wide).body.position.x.val : Int) = 2 ^ 62 - 1 ∧
      ((Host.World.empty wide).body.position.y.val : Int) = 2 ^ 62 - 1 := by decide
  constructor
  · intro admits
    exact admits faced (by rw [column, center.1]; decide) (by rw [row, center.2]; decide)
  · intro admits tile tileColumn tileRow
    have same : tile = faced :=
      CurrentActions.position_ext (by rw [tileColumn, column, center.1]; decide)
        (by rw [tileRow, row, center.2]; decide)
    rw [same]
    exact admits

private theorem harvest_paid :
    CurrentActions.Affords (Host.World.empty (wideAt ⟨0x3f000000⟩)) .harvest :=
  ⟨FeatureConstants.harvestCost * FeatureConstants.nightMultiplier,
    .inl ⟨rfl, by decide, rfl⟩, by decide⟩

theorem perform_action_lattice : Regula.ExecutableContract @Host.performAction (fun perform =>
    Regula.Decides (· = true)
      (fun input : WorldAction => CurrentActions.ActionAdmits input.world input.action)
      (Regula.Dependent.isOk fun input : WorldAction =>
        @perform input.config input.world input.action)) :=
  ⟨decides (fun input => CurrentActions.performAction_isOk input.world input.action)
    ⟨⟨wideAt ⟨0x40000000⟩, Host.World.empty _, .harvest⟩,
      (harvest_faced ⟨0x40000000⟩).mpr (by decide +kernel)⟩
    ⟨⟨wideAt ⟨0x3f000000⟩, Host.World.empty _, .harvest⟩,
      fun admits => absurd ((harvest_faced ⟨0x3f000000⟩).mp admits) (by decide +kernel)⟩⟩

theorem pay_and_act_lattice : Regula.ExecutableContract @Host.payAndAct (fun pay =>
    Regula.Decides (· = true)
      (fun input : WorldAction =>
        CurrentActions.Affords input.world input.action →
          CurrentActions.ActionAdmits input.world input.action)
      (Regula.Dependent.isOk fun input : WorldAction =>
        @pay input.config input.world input.action)) :=
  ⟨decides (fun input => CurrentActions.payAndAct_isOk input.world input.action)
    ⟨⟨wideAt ⟨0x40000000⟩, Host.World.empty _, .harvest⟩,
      fun _ => (harvest_faced ⟨0x40000000⟩).mpr (by decide +kernel)⟩
    ⟨⟨wideAt ⟨0x3f000000⟩, Host.World.empty _, .harvest⟩, fun admits =>
      absurd ((harvest_faced ⟨0x3f000000⟩).mp (admits harvest_paid)) (by decide +kernel)⟩⟩

theorem pay_and_act : Regula.ExecutableContract @Host.payAndAct (fun pay =>
    ∀ (config : Host.WorldConfig) (world : Host.World config) (action : Host.Action)
      (active : Host.ActionChange config), @pay config world action = .ok active →
        ∃ night,
          (world.body.energy.spend (action.energyCost night) = none ∧
            active.body = { world.body with energy := world.body.energy.gain .rest } ∧
            active.events.exhausted = true) ∨
          (∃ energy, world.body.energy.spend (action.energyCost night) = some energy ∧
            active.events.exhausted = false)) :=
  ⟨fun _ world action active paid => by
      obtain ⟨night, short | ⟨energy, spent, -, awake⟩⟩ :=
        CurrentStep.payAndAct_outcome world action active paid
      · exact ⟨night, .inl short⟩
      · exact ⟨night, .inr ⟨energy, spent, awake⟩⟩⟩

structure AdvanceActions where
  config : Host.WorldConfig
  world : Host.World config
  actions : List Host.Action

theorem advance_actions_value : Regula.ExecutableContract @Host.World.advanceActions
    (fun advance =>
      ∀ (config : Host.WorldConfig) (world final : Host.World config)
        (actions : List Host.Action),
        @advance config world actions = .ok final ↔
          ∃ trace, CurrentStep.Trace world trace final ∧ trace.map (·.1) = actions) :=
  ⟨fun _ world final actions =>
    ⟨CurrentStep.actions_trace world final actions,
      fun ⟨_, run, same⟩ => same ▸ CurrentStep.trace_actions run⟩⟩

private theorem step_paid {config : Host.WorldConfig} {world middle : Host.World config}
    {action : Host.Action} {events : Host.StepResult}
    (stepped : world.step action = .ok (middle, events)) :
    (Host.payAndAct world action).isOk = true := by
  obtain ⟨active, paid, -⟩ := CurrentStep.step_active world middle action events stepped
  rw [paid]
  rfl

theorem advance_actions : Regula.ExecutableContract @Host.World.advanceActions (fun advance =>
    Regula.Decides (· = true)
      (fun input : AdvanceActions => ∃ (trace : List (Host.Action × Host.StepResult))
        (final : Host.World input.config),
        CurrentStep.Trace input.world trace final ∧ trace.map (·.1) = input.actions)
      (Regula.Dependent.isOk fun input : AdvanceActions =>
        @advance input.config input.world input.actions)) :=
  ⟨decides
    (fun input => by
      change (input.world.advanceActions input.actions).isOk = true ↔ _
      constructor
      · intro accepted
        cases run : input.world.advanceActions input.actions with
        | error error =>
          rw [run] at accepted
          exact absurd accepted (by simp [Except.isOk, Except.toBool])
        | ok final =>
          obtain ⟨trace, traced, mapped⟩ := CurrentStep.actions_trace _ _ _ run
          exact ⟨trace, final, traced, mapped⟩
      · rintro ⟨trace, final, traced, mapped⟩
        rw [← mapped, CurrentStep.trace_actions traced]
        rfl)
    ⟨⟨wide, Host.World.empty wide, []⟩, [], _, .done _, rfl⟩
    ⟨⟨wideAt ⟨0x3f000000⟩, Host.World.empty _, [.harvest]⟩, fun ⟨trace, final, traced, mapped⟩ => by
      cases traced with
      | done => exact absurd mapped (by simp)
      | step stepped later =>
        simp only [List.map_cons, List.cons.injEq] at mapped
        rw [mapped.1] at stepped
        exact absurd ((harvest_faced ⟨0x3f000000⟩).mp
          ((CurrentActions.payAndAct_isOk _ _).mp (step_paid stepped) harvest_paid))
          (by decide +kernel)⟩⟩

private theorem ok_of_isOk {ε α : Type} {result : Except ε α} (accepted : result.isOk = true) :
    ∃ value, result = .ok value := by
  cases result with
  | error error => exact absurd accepted (by simp [Except.isOk, Except.toBool])
  | ok value => exact ⟨value, rfl⟩

private theorem bind_isOk {ε α β : Type} (first : Except ε α) (rest : α → Except ε β)
    (accepted : first.isOk = true) (each : ∀ value, (rest value).isOk = true) :
    (first >>= rest).isOk = true := by
  obtain ⟨value, same⟩ := ok_of_isOk accepted
  rw [same]
  exact each value

private theorem isOk_of_bind {ε α β : Type} {first : Except ε α} {rest : α → Except ε β}
    (accepted : (first >>= rest).isOk = true) : first.isOk = true := by
  cases first with
  | error refusal => exact accepted
  | ok value => rfl

private theorem forIn_range_passes {ε σ : Type} (count : Nat) (init : σ)
    (body : Nat → σ → Except ε (ForInStep σ))
    (yields : ∀ index state next, body index state = .ok next → ∃ after, next = .yield after)
    (accepted : (forIn [:count] init body).isOk = true) :
    ∀ index, index < count → ∃ state, (body index state).isOk = true := by
  obtain ⟨result, finished⟩ := ok_of_isOk accepted
  refine (CurrentSpawn.forIn_range_indexed count
    (fun passed _ => ∀ index, index < passed → ∃ state, (body index state).isOk = true)
    (fun _ => False) body ?_ init result (fun _ below => absurd below (Nat.not_lt_zero _))
    finished).elim False.elim id
  intro index state next _ held taken
  refine ⟨fun _ _ earlier below => ?_, fun after done => ?_⟩
  · by_cases before : earlier < index
    · exact held earlier before
    · have same : earlier = index := by omega
      exact ⟨state, by rw [same, taken]; rfl⟩
  · obtain ⟨other, yielded⟩ := yields index state next taken
    rw [done] at yielded
    cases yielded

def SquareAdmits (x y : Int) (radius : Nat) (scale : Binary32) : Prop :=
  ∀ row column, row < 2 * radius + 1 → column < 2 * radius + 1 → ∃ tile : Host.Position,
    tile.x.val = x + ((column : Int) - radius) ∧ tile.y.val = y + ((row : Int) - radius) ∧
      CurrentTerrain.LatticeAdmits tile scale

private theorem countKindNear_isOk {config : Host.WorldConfig} (world : Host.World config)
    (position : Host.Position) (radius : Nat) (kind : Host.TileKind)
    (admits : SquareAdmits position.x.val position.y.val radius config.raw.baseScale) :
    (Host.countKindNear world position radius kind).isOk = true := by
  unfold Host.countKindNear
  dsimp only
  refine bind_isOk _ _ ?_ fun _ => rfl
  refine CurrentWorld.forIn_range_isOk _ _ _ fun row state rowBound => ?_
  refine bind_isOk _ _ ?_ fun _ => rfl
  refine CurrentWorld.forIn_range_isOk _ _ _ fun column count columnBound => ?_
  obtain ⟨tile, tileColumn, tileRow, admitted⟩ := admits row column rowBound columnBound
  have translated := CurrentCertificates.translate_of_eq _ _ _ _ tileColumn tileRow
  obtain ⟨found, located⟩ := ok_of_isOk ((CurrentTerrain.tileKind_isOk world tile).mpr admitted)
  simp only [translated, located, bind, Except.bind]
  split <;> rfl

private theorem countKindNear_admits {config : Host.WorldConfig} (world : Host.World config)
    (position : Host.Position) (radius : Nat) (kind : Host.TileKind)
    (accepted : (Host.countKindNear world position radius kind).isOk = true) :
    SquareAdmits position.x.val position.y.val radius config.raw.baseScale := by
  unfold Host.countKindNear at accepted
  dsimp only at accepted
  intro row column rowBound columnBound
  obtain ⟨state, rowPass⟩ := forIn_range_passes _ _ _
    (fun _ _ next taken => by
      obtain ⟨sum, -, rest⟩ := CurrentSpawn.bind_ok _ _ _ taken
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      exact ⟨sum, rest.symm⟩)
    (isOk_of_bind accepted) row rowBound
  obtain ⟨count, columnPass⟩ := forIn_range_passes _ _ _
    (fun _ _ next taken => by
      split at taken
      · obtain ⟨_, -, rest⟩ := CurrentSpawn.bind_ok _ _ _ taken
        split at rest <;>
          simp only [pure, Except.pure, Except.ok.injEq] at rest <;> exact ⟨_, rest.symm⟩
      · simp [bind, Except.bind] at taken)
    (isOk_of_bind rowPass) column columnBound
  split at columnPass
  · rename_i tile translated
    obtain ⟨tileColumn, tileRow⟩ := CurrentCertificates.translate_some _ _ _ _ translated
    exact ⟨tile, tileColumn, tileRow,
      (CurrentTerrain.tileKind_isOk world tile).mp (isOk_of_bind columnPass)⟩
  · simp [bind, Except.bind, Except.isOk, Except.toBool] at columnPass

private theorem checked_some {config : Host.WorldConfig} {x y : Int}
    {position : Host.BoxPosition config}
    (admitted : Host.BoxPosition.checked config x y = some position) :
    (0 ≤ x ∧ x < config.side ∧ 0 ≤ y ∧ y < config.side) ∧
      position.position.x.val = x ∧ position.position.y.val = y := by
  unfold Host.BoxPosition.checked at admitted
  split at admitted
  · split at admitted
    · rename_i column row
      cases admitted
      exact ⟨⟨column.1, column.2, row.1, row.2⟩, Int.toNat_of_nonneg column.1,
        Int.toNat_of_nonneg row.1⟩
    · cases admitted
  · cases admitted

private theorem considerSpawn_iff {config : Host.WorldConfig} (world : Host.World config)
    (x y : Int) (best : Option (Host.SpawnCandidate config)) :
    (Host.considerSpawn world x y best).isOk = true ↔
      ¬(0 ≤ x ∧ x < config.side ∧ 0 ≤ y ∧ y < config.side) ∨
        SquareAdmits x y 4 config.raw.baseScale := by
  unfold Host.considerSpawn
  cases admitted : Host.BoxPosition.checked config x y with
  | none =>
    refine ⟨fun _ => .inl fun ⟨column, columnBound, row, rowBound⟩ => ?_, fun _ => rfl⟩
    simp [Host.BoxPosition.checked, column, columnBound, row, rowBound] at admitted
  | some position =>
    obtain ⟨inside, column, row⟩ := checked_some admitted
    simp only
    constructor
    · intro accepted
      have admits := countKindNear_admits world position.position 4 .tree (isOk_of_bind accepted)
      rw [column, row] at admits
      exact .inr admits
    · rintro (outside | admits)
      · exact absurd inside outside
      · rw [← column, ← row] at admits
        obtain ⟨tile, tileColumn, tileRow, admitted⟩ := admits 4 4 (by decide) (by decide)
        have center : tile = position.position :=
          CurrentActions.position_ext (by omega) (by omega)
        rw [center] at admitted
        refine bind_isOk _ _ (countKindNear_isOk _ _ _ _ admits) fun _ => ?_
        refine bind_isOk _ _ (countKindNear_isOk _ _ _ _ admits) fun _ => ?_
        refine bind_isOk _ _ ((CurrentTerrain.tileKind_isOk _ _).mpr admitted) fun _ => ?_
        split <;> rfl

structure KindSquare where
  config : Host.WorldConfig
  world : Host.World config
  position : Host.Position
  radius : Nat
  kind : Host.TileKind

theorem spawn_count : Regula.ExecutableContract @Host.countKindNear (fun count =>
    Regula.Decides (·.isOk = true)
      (fun input : KindSquare => SquareAdmits input.position.x.val input.position.y.val
        input.radius input.config.raw.baseScale)
      (fun input : KindSquare =>
        @count input.config input.world input.position input.radius input.kind)) :=
  ⟨decides
    (fun input => ⟨countKindNear_admits input.world input.position input.radius input.kind,
      countKindNear_isOk input.world input.position input.radius input.kind⟩)
    ⟨⟨wide, Host.World.empty wide, (Host.World.empty wide).body.position.position, 0, .tree⟩, by
      change SquareAdmits (Host.World.empty wide).body.position.position.x.val
        (Host.World.empty wide).body.position.position.y.val 0 wide.raw.baseScale
      intro row column rowBound columnBound
      exact ⟨(Host.World.empty wide).body.position.position, by omega, by omega,
        by decide +kernel⟩⟩
    ⟨⟨wide, Host.World.empty wide, last, 0, .tree⟩, fun admits => by
      have square : SquareAdmits last.x.val last.y.val 0 wide.raw.baseScale := admits
      obtain ⟨tile, tileColumn, tileRow, admitted⟩ := square 0 0 (by decide) (by decide)
      have same : tile = last := CurrentActions.position_ext (by omega) (by omega)
      rw [same] at admitted
      exact absurd admitted (by decide +kernel)⟩⟩

theorem spawn_count_value : Regula.ExecutableContract @Host.countKindNear (fun count =>
    ∀ {config} (world : Host.World config) (position : Host.Position) (radius found : Nat)
      (kind : Host.TileKind), count world position radius kind = .ok found →
        found = CurrentSpawn.squareCount world position radius kind (2 * radius + 1)) :=
  ⟨fun world position radius found kind counted =>
    CurrentSpawn.countKindNear_eq world position radius found kind counted⟩

structure SpawnCoordinate where
  config : Host.WorldConfig
  world : Host.World config
  x : Int
  y : Int
  best : Option (Host.SpawnCandidate config)

theorem spawn_consider : Regula.ExecutableContract @Host.considerSpawn (fun consider =>
    Regula.Decides (· = true)
      (fun input : SpawnCoordinate =>
        ¬(0 ≤ input.x ∧ input.x < input.config.side ∧ 0 ≤ input.y ∧
            input.y < input.config.side) ∨
          SquareAdmits input.x input.y 4 input.config.raw.baseScale)
      (Regula.Dependent.isOk fun input : SpawnCoordinate =>
        @consider input.config input.world input.x input.y input.best)) :=
  ⟨decides (fun input => considerSpawn_iff input.world input.x input.y input.best)
    ⟨⟨wide, Host.World.empty wide, -1, 0, none⟩,
      .inl fun ⟨nonnegative, _⟩ => absurd nonnegative (by decide)⟩
    ⟨⟨wide, Host.World.empty wide, 2 ^ 63 - 2, 0, none⟩, fun
      | .inl outside => outside ⟨by decide, by decide, by decide, by decide⟩
      | .inr admits => by
        have square : SquareAdmits (2 ^ 63 - 2) 0 4 wide.raw.baseScale := admits
        obtain ⟨tile, tileColumn, -, -⟩ := square 4 8 (by decide) (by decide)
        have bound := tile.x.property.2
        rw [tileColumn] at bound
        omega⟩⟩

theorem spawn_consider_value : Regula.ExecutableContract @Host.considerSpawn (fun consider =>
    ∀ {config} (world : Host.World config) (x y : Int)
      (best selected : Option (Host.SpawnCandidate config)) (finished : Bool),
      consider world x y best = .ok (selected, finished) →
        CurrentSpawn.Considered world x y best selected finished) :=
  ⟨fun world x y best selected finished considered =>
    CurrentSpawn.considerSpawn_outcome world x y best selected finished considered⟩

def oneTile : Host.WorldConfig :=
  ⟨⟨0, ⟨1, by decide⟩, 8, 0, 0, 0, 0, ⟨0x3f800000⟩⟩, by decide, by decide⟩

theorem spawn_select : Regula.ExecutableContract @Host.selectSpawn (fun select =>
    (∀ {config} (world : Host.World config) (spawn : Host.BoxPosition config),
      select world = .ok spawn →
        CurrentSpawn.Exited world spawn ∨
          ((∀ tile, ¬CurrentSpawn.Rich world tile) ∧
            ((∃ chosen, CurrentSpawn.Scored world chosen ∧ chosen.position = spawn ∧
                ∀ other, CurrentSpawn.Scored world other → other.score ≤ chosen.score) ∨
              (spawn = Host.BoxPosition.center config ∧
                ∀ tile, ¬CurrentSpawn.Walkable world tile)))) ∧
      ∃ (config : Host.WorldConfig) (world : Host.World config), (select world).isOk = true) :=
  ⟨⟨fun world spawn selected => CurrentSpawn.selectSpawn_post world spawn selected,
    ⟨oneTile, Host.World.empty oneTile,
      CurrentWorld.admissible_selectSpawn_isOk (by decide) _⟩⟩⟩

theorem world_initial_accepts : Regula.ExecutableContract Host.World.initial (fun initial =>
    Regula.Decides (· = true)
      (fun config : Host.WorldConfig => config.raw.Admissible)
      (Regula.Dependent.isOk initial)) :=
  ⟨decides
    (fun config => (CurrentWorld.initial_isOk_iff config).trans
      (Host.RawWorldConfig.admissible_spec_iff config.raw))
    ⟨oneTile, (Host.RawWorldConfig.admissible_spec_iff oneTile.raw).mp (by decide)⟩
    ⟨wide, fun h => absurd
      ((Host.RawWorldConfig.admissible_spec_iff wide.raw).mpr h) (by decide)⟩⟩

theorem world_observe_accepts : Regula.ExecutableContract @Host.World.observe (fun observe =>
    Regula.DecidesCompletely (·.isOk = true)
      (fun input : (config : Host.WorldConfig) × Host.World config => input.1.raw.Admissible)
      (fun input : (config : Host.WorldConfig) × Host.World config =>
        @observe input.1 input.2)) :=
  ⟨{ complete := fun input hspec =>
       CurrentWorld.admissible_observe_isOk
         ((Host.RawWorldConfig.admissible_spec_iff input.1.raw).mpr hspec)
         input.2
     refused := by
       let base := Host.World.empty wide
       let edgePos : Host.BoxPosition wide := ⟨⟨2 ^ 63 - 2, by decide⟩, ⟨0, by decide⟩⟩
       let edgeWorld : Host.World wide :=
         { base with body := { base.body with position := edgePos } }
       refine ⟨⟨wide, edgeWorld⟩, ?_⟩
       have href : (edgeWorld.observe).isOk = false :=
         CurrentWorld.observe_refuses_exceeds_maxSide (by decide) edgeWorld (by decide)
       rw [href]
       exact Bool.false_ne_true }⟩

theorem world_step_accepts : Regula.ExecutableContract @Host.World.step (fun step =>
    Regula.DecidesCompletely (· = true)
      (fun input : WorldAction => input.config.raw.Admissible)
      (Regula.Dependent.isOk fun input : WorldAction =>
        @step input.config input.world input.action)) :=
  ⟨{ complete := fun input hspec =>
       CurrentWorld.admissible_step_isOk
         ((Host.RawWorldConfig.admissible_spec_iff input.config.raw).mpr hspec)
         input.world input.action
     refused :=
       ⟨⟨wideAt ⟨0x3f000000⟩, Host.World.empty _, .harvest⟩, fun accepted => by
         obtain ⟨⟨next, events⟩, stepped⟩ := (Regula.Dependent.isOk_eq_true_iff _ _).mp accepted
         exact absurd ((harvest_faced ⟨0x3f000000⟩).mp
           ((CurrentActions.payAndAct_isOk _ _).mp (step_paid stepped) harvest_paid))
           (by decide +kernel)⟩ }⟩

theorem spawn_select_accepts : Regula.ExecutableContract @Host.selectSpawn (fun select =>
    Regula.DecidesCompletely (· = true)
      (fun input : (config : Host.WorldConfig) × Host.World config => input.1.raw.Admissible)
      (Regula.Dependent.isOk fun input : (config : Host.WorldConfig) × Host.World config =>
        @select input.1 input.2)) :=
  ⟨{ complete := fun input hspec =>
       CurrentWorld.admissible_selectSpawn_isOk
         ((Host.RawWorldConfig.admissible_spec_iff input.1.raw).mpr hspec)
         input.2
     refused := by
       let zeroTile : Host.WorldConfig :=
         ⟨{ oneTile.raw with baseScale := ⟨0x00000000⟩ },
           oneTile.positiveSide, oneTile.positiveDay⟩
       refine ⟨⟨zeroTile, Host.World.empty zeroTile⟩, ?_⟩
       change ¬ (Host.selectSpawn (Host.World.empty zeroTile)).isOk = true
       unfold Host.selectSpawn
       simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
         Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
       have h0 : (Host.considerSpawn (Host.World.empty zeroTile) 0 0 none).isOk = false := by
         unfold Host.considerSpawn Host.countKindNear
         simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
           Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
         decide +kernel
       have hside : zeroTile.side = 1 := rfl
       cases hc : Host.considerSpawn (Host.World.empty zeroTile) 0 0 none with
       | ok v => rw [hc] at h0; cases h0
       | error e =>
         simp [hside, List.range', List.forIn_cons, List.forIn_nil, Host.Direction.fromIndex,
           Host.Direction.delta, hc, bind, Except.bind, pure, Except.pure,
           Except.isOk, Except.toBool] }⟩

structure WorldObserveTile where
  config : Host.WorldConfig
  world : Host.World config
  occupied : Host.Occupancy
  row : Fin Host.patchSide
  column : Fin Host.patchSide

theorem observe_tile_accepts : Regula.ExecutableContract @Host.World.observeTile
    (fun observeTile =>
      Regula.DecidesCompletely (·.isOk = true)
        (fun input : WorldObserveTile => input.config.raw.Admissible)
        (fun input : WorldObserveTile =>
          @observeTile input.config input.world input.occupied input.row input.column)) :=
  ⟨{ complete := fun input hspec =>
       CurrentWorld.admissible_observeTile_isOk
         ((Host.RawWorldConfig.admissible_spec_iff input.config.raw).mpr hspec)
         input.world input.occupied input.row input.column
     refused := by
       let base := Host.World.empty wide
       let edgePos : Host.BoxPosition wide := ⟨⟨2 ^ 63 - 2, by decide⟩, ⟨0, by decide⟩⟩
       let edgeWorld : Host.World wide :=
         { base with body := { base.body with position := edgePos } }
       refine ⟨⟨wide, edgeWorld, ∅, ⟨5, by decide⟩, ⟨10, by decide⟩⟩, ?_⟩
       have htr : edgeWorld.body.position.position.translate
           (10 - (Host.patchSide : Int) / 2) (5 - (Host.patchSide : Int) / 2) = none := by
         decide
       simp [Host.World.observeTile, htr, Except.isOk, Except.toBool] }⟩

theorem wander_population_accepts : Regula.ExecutableContract @Host.wanderPopulation
    (fun wander =>
      Regula.DecidesCompletely (· = true)
        (fun input : (config : Host.WorldConfig) × Host.World config => input.1.raw.Admissible)
        (Regula.Dependent.isOk fun input : (config : Host.WorldConfig) × Host.World config =>
          @wander input.1 input.2)) :=
  ⟨{ complete := fun input hspec =>
       CurrentWorld.admissible_wanderPopulation_isOk
         ((Host.RawWorldConfig.admissible_spec_iff input.1.raw).mpr hspec)
         input.2
     refused := by
       let deerCfg : Host.WorldConfig :=
         ⟨⟨0, ⟨1, by decide⟩, 1, 0, 0, 0, 1, ⟨0x00000000⟩⟩, by decide, by decide⟩
       let deerPos : Host.Position := ⟨⟨10, by decide⟩, ⟨10, by decide⟩⟩
       let deerWorld : Host.World deerCfg :=
         { Host.World.empty deerCfg with
           deer := ⟨#[deerPos], by decide⟩
           rng := Rng.Xoshiro256.zero }
       refine ⟨⟨deerCfg, deerWorld⟩, ?_⟩
       change ¬ (Host.wanderPopulation deerWorld).isOk = true
       unfold Host.wanderPopulation
       dsimp only [bind, Except.bind, pure, Except.pure]
       let op : Host.Position → StateT Rng.Xoshiro256 (Except Host.WorldError) Host.Position :=
         fun position rng => Host.wanderDeer deerWorld position rng
       have hm := vector_mapM_stateT_isOk_eq op ⟨deerWorld.deer.entries, rfl⟩ deerWorld.rng
       have herr : ((List.mapM op [deerPos]).run deerWorld.rng).isOk = false := by
         decide +kernel
       cases h : (Vector.mapM op ⟨deerWorld.deer.entries, rfl⟩).run deerWorld.rng with
       | error e => simp [Except.isOk, Except.toBool]
       | ok val =>
         rw [h] at hm
         change true = ((List.mapM op [deerPos]).run deerWorld.rng).isOk at hm
         rw [herr] at hm
         cases hm }⟩

structure FoodTrialsInput where
  config : Host.WorldConfig
  world : Host.World config
  count : Nat
  rng : Rng.Xoshiro256

theorem food_trials_accepts : Regula.ExecutableContract @Host.foodTrials
    (fun trials =>
      Regula.DecidesCompletely (· = true)
        (fun input : FoodTrialsInput => input.config.raw.Admissible)
        (Regula.Dependent.isOk fun input : FoodTrialsInput =>
          @trials input.config input.world input.count input.rng)) :=
  ⟨{ complete := fun input hspec =>
       (Regula.Dependent.isOk_eq_true_iff _ input).mpr
         (CurrentWorld.admissible_foodTrials_isOk
           ((Host.RawWorldConfig.admissible_spec_iff input.config.raw).mpr hspec)
           input.world input.count input.rng)
     refused := by
       let twoZero : Host.WorldConfig :=
         ⟨⟨0, ⟨2, by decide⟩, 1, 0, 1, 1, 1, ⟨0x00000000⟩⟩, by decide, by decide⟩
       refine ⟨⟨twoZero, Host.World.empty twoZero, 8, Rng.Xoshiro256.seed 0⟩, ?_⟩
       decide +kernel }⟩

structure SpawnFoodInput where
  config : Host.WorldConfig
  world : Host.World config
  rng : Rng.Xoshiro256

theorem spawn_food_accepts : Regula.ExecutableContract @Host.spawnFood
    (fun spawn =>
      Regula.DecidesCompletely (· = true)
        (fun input : SpawnFoodInput => input.config.raw.Admissible)
        (Regula.Dependent.isOk fun input : SpawnFoodInput =>
          @spawn input.config input.world input.rng)) :=
  ⟨{ complete := fun input hspec =>
       CurrentWorld.admissible_spawnFood_isOk
         ((Host.RawWorldConfig.admissible_spec_iff input.config.raw).mpr hspec)
         input.world input.rng
     refused := by
       let twoZero : Host.WorldConfig :=
         ⟨⟨0, ⟨2, by decide⟩, 1, 0, 1, 1, 1, ⟨0x00000000⟩⟩, by decide, by decide⟩
       refine ⟨⟨twoZero, Host.World.empty twoZero, Rng.Xoshiro256.seed 0⟩, ?_⟩
       decide +kernel }⟩

theorem initialize_deer_accepts : Regula.ExecutableContract @Host.initializeDeer
    (fun init =>
      Regula.DecidesCompletely (· = true)
        (fun input : (config : Host.WorldConfig) × Host.World config => input.1.raw.Admissible)
        (Regula.Dependent.isOk fun input : (config : Host.WorldConfig) × Host.World config =>
          @init input.1 input.2)) :=
  ⟨{ complete := fun input hspec =>
       CurrentWorld.admissible_initializeDeer_isOk
         ((Host.RawWorldConfig.admissible_spec_iff input.1.raw).mpr hspec)
         input.2
     refused := by
       let twoZero : Host.WorldConfig :=
         ⟨⟨0, ⟨2, by decide⟩, 1, 0, 1, 1, 1, ⟨0x00000000⟩⟩, by decide, by decide⟩
       refine ⟨⟨twoZero, Host.World.empty twoZero⟩, ?_⟩
       change ¬ (Host.initializeDeer (Host.World.empty twoZero)).isOk = true
       unfold Host.initializeDeer
       simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
         Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
       decide +kernel }⟩

theorem world_admitted_nonrefusal {raw : Host.RawWorldConfig} {config : Host.WorldConfig}
    (hadmit : Host.WorldConfig.admit raw = .ok config) (initial world : Host.World config)
    (hinit : Host.World.initial config = .ok initial)
    (hreach : CurrentWorld.Reachable initial world) :
    (world.observe).isOk = true ∧
      (∀ action : Host.Action, (world.step action).isOk = true) ∧
      (∀ actions : List Host.Action, (world.advanceActions actions).isOk = true) :=
  CurrentWorld.admitted_config_reachable_nonrefusal hadmit initial world hinit hreach

end AcornVerif.Decisions
