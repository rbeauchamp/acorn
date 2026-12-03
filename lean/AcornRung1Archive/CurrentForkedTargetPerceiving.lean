module

public import AcornRung1Archive.CurrentForkedTargetRung
public import AcornContractsVerif.Perceiving

@[expose] public section

namespace AcornVerif.CurrentForkedTargetPerceiving
open Acorn Acorn.Features Acorn.Handcrafted
open AcornVerif.CurrentGridWorld AcornVerif.CurrentConcealedTarget
open AcornVerif.CurrentConcealedTargetMission AcornVerif.CurrentForkedTarget
open AcornVerif.CurrentForkedTargetRung

theorem rung_fork_perceiving (mode : TaskFeatureMode) (bound limit : ℕ) {κ : Type}
    (key : (rungForks mode).Index → κ) :
    Kernel.PerceivingNeeded
      (fun percept : Percept Grid.interface => (percept.reward, percept.frame.achieved))
      (Kernel.turnRuns (rungForks mode) 7)
      (Kernel.MastersBy (rungForks mode) (rungForkGoals mode) 7 bound key limit) := by
  rintro agent ⟨shadow, blind, same⟩ masters
  exact forked_blind mode witnessLive duskLive 7 dusk_carried blind bound limit key
    (Kernel.MastersBy.of_states (fun index order time => same (index, order) time) masters)

theorem rung_fork_decides (mode : TaskFeatureMode) :
    Kernel.PerceivingDecides
      (fun percept : Percept Grid.interface => (percept.reward, percept.frame.achieved))
      (Kernel.turnRuns (rungForks mode) 7)
      (Kernel.MastersBy (rungForks mode) (rungForkGoals mode) 7 (49 + 7 * 7)
        (firstTarget mode witnessLive duskLive 7) 6) :=
  ⟨rung_fork_perceiving mode (49 + 7 * 7) 6 _, forkWitness, witness_masters mode⟩

theorem rung_fork_perceiving_reward (mode : TaskFeatureMode) (bound limit : ℕ) {κ : Type}
    (key : (rungForks mode).Index → κ) :
    Kernel.PerceivingNeeded
      (fun percept : Percept Grid.interface => percept.reward)
      (Kernel.turnRuns (rungForks mode) 7)
      (Kernel.MastersBy (rungForks mode) (rungForkGoals mode) 7 bound key limit) :=
  (rung_fork_perceiving mode bound limit key).of_comp Prod.fst (fun _ => rfl)

theorem rung_fork_decides_reward (mode : TaskFeatureMode) :
    Kernel.PerceivingDecides
      (fun percept : Percept Grid.interface => percept.reward)
      (Kernel.turnRuns (rungForks mode) 7)
      (Kernel.MastersBy (rungForks mode) (rungForkGoals mode) 7 (49 + 7 * 7)
        (firstTarget mode witnessLive duskLive 7) 6) :=
  (rung_fork_decides mode).of_comp Prod.fst (fun _ => rfl)

theorem start_achieved_eq_reward (mode : TaskFeatureMode) (pair : (rungForks mode).Index)
    (situation : Bool) :
    ((gridWorld witnessConfig mode).percept
        ((rungForks mode).start pair situation)).frame.achieved =
      decide (((gridWorld witnessConfig mode).percept
        ((rungForks mode).start pair situation)).reward = Binary32.one) := by
  cases situation <;> rfl

theorem step_achieved_eq_reward (mode : TaskFeatureMode) (state : Option (Live witnessConfig))
    (action : Kernel.Act Grid.interface) :
    ((gridWorld witnessConfig mode).percept
        ((gridWorld witnessConfig mode).step state action)).frame.achieved =
      decide (((gridWorld witnessConfig mode).percept
        ((gridWorld witnessConfig mode).step state action)).reward = Binary32.one) := by
  rw [reward_word_step]
  cases met : goalMet ((gridWorld witnessConfig mode).step state action) with
  | false =>
    have quiet : ((gridWorld witnessConfig mode).percept
        ((gridWorld witnessConfig mode).step state action)).frame.achieved = false :=
      Bool.eq_false_iff.mpr (fun shown => by
        have sat := (achieved_decodes witnessConfig mode 7 state action).mp shown
        have on := (goalMet_iff mode 7 _).mpr sat
        rw [met] at on
        exact Bool.noConfusion on)
    rw [quiet]
    decide
  | true =>
    have loud : ((gridWorld witnessConfig mode).percept
        ((gridWorld witnessConfig mode).step state action)).frame.achieved = true :=
      (achieved_decodes witnessConfig mode 7 state action).mpr ((goalMet_iff mode 7 _).mp met)
    rw [loud]
    decide

theorem rungForks_achieved_eq_reward (mode : TaskFeatureMode) (pair : (rungForks mode).Index)
    (order : ℕ → Bool) (agent : Kernel.Agent Grid.interface) (time : ℕ) :
    (Kernel.perceptAt
        (Kernel.turns ((rungForks mode).world pair) ((rungForks mode).start pair) order 7)
        agent
        (Kernel.turnStart ((rungForks mode).world pair) ((rungForks mode).start pair) order 7 0)
        time).frame.achieved =
      decide ((Kernel.perceptAt
        (Kernel.turns ((rungForks mode).world pair) ((rungForks mode).start pair) order 7)
        agent
        (Kernel.turnStart ((rungForks mode).world pair) ((rungForks mode).start pair) order 7 0)
        time).reward = Binary32.one) := by
  cases time with
  | zero => exact start_achieved_eq_reward mode pair (order 0)
  | succ time =>
    let world := Kernel.turns ((rungForks mode).world pair) ((rungForks mode).start pair) order 7
    let origin := Kernel.turnStart ((rungForks mode).world pair) ((rungForks mode).start pair)
      order 7 0
    have hnext : Kernel.perceptAt world agent origin (time + 1) =
        (gridWorld witnessConfig mode).percept
          (world.step (Kernel.stateAt world agent origin time)
            (Kernel.actionAt world agent origin time)).1 := rfl
    change (Kernel.perceptAt world agent origin (time + 1)).frame.achieved =
      decide ((Kernel.perceptAt world agent origin (time + 1)).reward = Binary32.one)
    rw [hnext]
    dsimp only [world, Kernel.turns]
    split
    · exact step_achieved_eq_reward mode _ _
    · exact start_achieved_eq_reward mode pair _

def liftGridReward (mode : TaskFeatureMode) (value : Binary32) : Percept Grid.interface :=
  Grid.percept mode blank value (decide (value = Binary32.one))

theorem rung_fork_runsAsDriven_iff (mode : TaskFeatureMode) (agent : Kernel.Agent Grid.interface) :
    Kernel.RunsAsDriven
        (fun percept : Percept Grid.interface => (percept.reward, percept.frame.achieved))
        (Kernel.turnRuns (rungForks mode) 7) agent ↔
      Kernel.RunsAsDriven
        (fun percept : Percept Grid.interface => percept.reward)
        (Kernel.turnRuns (rungForks mode) 7) agent :=
  ⟨fun driven => driven.of_reachable_factor (liftGridReward mode) (fun index runner time =>
      Prod.ext rfl (rungForks_achieved_eq_reward mode index.1 index.2 runner time).symm),
    fun driven => driven.of_comp Prod.fst (fun _ => rfl)⟩

end AcornVerif.CurrentForkedTargetPerceiving
