module

public import AcornPrimitives.Policy

public section

namespace Acorn.Features

structure CreditGap where
  steps : UInt8
  reward : Binary32

def CreditGap.closed : CreditGap := ⟨0, .zero⟩

theorem CreditGap.closed_reward : CreditGap.closed.reward = .zero := by
  rfl

def CreditGap.accumulate (gap : CreditGap) (reward gamma : Binary32) : CreditGap :=
  { gap with reward := gap.reward.add (reward.mul (Portable.pow gamma gap.steps.toUInt32)) }

theorem CreditGap.accumulate_reward (gap : CreditGap) (reward gamma : Binary32) :
    (gap.accumulate reward gamma).reward =
      gap.reward.add (reward.mul (Portable.pow gamma gap.steps.toUInt32)) := by
  rfl

def CreditGap.skip (gap : CreditGap) : CreditGap :=
  { gap with steps := if gap.steps == 255 then 255 else gap.steps + 1 }

theorem CreditGap.skip_reward (gap : CreditGap) : gap.skip.reward = gap.reward := by
  rfl

def CreditGap.close (gap : CreditGap) : Binary32 × UInt32 := (gap.reward, gap.steps.toUInt32 + 1)

theorem CreditGap.close_fst (gap : CreditGap) : gap.close.1 = gap.reward := by
  rfl

inductive PrimitiveCredit where
  | perStep
  | catchUp (gap : CreditGap)
  | noSpan

structure PrimitiveControl (criterion : Criterion) (dimension : Dimension) (actions : Nat) where
  controller : Controller (criterion.config .control) dimension actions
  credit : PrimitiveCredit
  average : AverageRewardTracker
  pending : Bool

def PrimitiveControl.initial (criterion : Criterion) (dimension : Dimension) (actions : Nat)
    (credit : PrimitiveCredit) : PrimitiveControl criterion dimension actions :=
  ⟨Controller.initial _ _ _, credit, .initial, false⟩

theorem PrimitiveControl.initial_credit (criterion : Criterion) (dimension : Dimension)
    (actions : Nat) (credit : PrimitiveCredit) :
    (PrimitiveControl.initial criterion dimension actions credit).credit = credit := by
  rfl

variable {criterion : Criterion} {dimension : Dimension} {actions : Nat}

def PrimitiveControl.creditStep (state : PrimitiveControl criterion dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (own : Bool)
    (reward : Binary32) : PrimitiveControl criterion dimension actions :=
  match state.credit with
  | .perStep => { state with controller :=
      (state.controller.step features action (criterion.center reward 1 state.average.rate)).1 }
  | .noSpan => if own then { state with controller :=
      (state.controller.step features action (criterion.center reward 1 state.average.rate)).1 } else state
  | .catchUp gap =>
    let gap := gap.accumulate reward criterion.rule.gamma
    if own then
      let owed := gap.close
      let controller := (state.controller.smdpStep features action
        (criterion.center owed.1 owed.2 state.average.rate) owed.2).1
      { state with controller := controller, credit := .catchUp .closed }
    else { state with credit := .catchUp gap.skip }

theorem PrimitiveControl.creditStep_def (state : PrimitiveControl criterion dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (own : Bool)
    (reward : Binary32) :
    state.creditStep features action own reward =
      match state.credit with
      | .perStep => { state with controller :=
          (state.controller.step features action (criterion.center reward 1 state.average.rate)).1 }
      | .noSpan => if own then { state with controller :=
          (state.controller.step features action
            (criterion.center reward 1 state.average.rate)).1 } else state
      | .catchUp gap =>
        let gap := gap.accumulate reward criterion.rule.gamma
        if own then
          let owed := gap.close
          let controller := (state.controller.smdpStep features action
            (criterion.center owed.1 owed.2 state.average.rate) owed.2).1
          { state with controller := controller, credit := .catchUp .closed }
        else { state with credit := .catchUp gap.skip } := by
  rfl

@[expose] def PrimitiveControl.finish (state : PrimitiveControl criterion dimension actions)
    (learning : Bool) (reward : Binary32) : PrimitiveControl criterion dimension actions :=
  { state with average := criterion.observe state.average state.pending learning reward, pending := true }

theorem PrimitiveControl.credit_preserves_clock (state : PrimitiveControl criterion dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (own : Bool) (reward : Binary32) :
    (state.creditStep features action own reward).average = state.average ∧
    (state.creditStep features action own reward).pending = state.pending := by
  unfold creditStep
  split <;> first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩)

theorem PrimitiveControl.creditStep_perStep (state : PrimitiveControl criterion dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (own : Bool)
    (reward : Binary32) (h : state.credit = .perStep) :
    (state.creditStep features action own reward).credit = .perStep := by
  simp [PrimitiveControl.creditStep, h]

theorem PrimitiveControl.creditStep_noSpan (state : PrimitiveControl criterion dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (own : Bool)
    (reward : Binary32) (h : state.credit = .noSpan) :
    (state.creditStep features action own reward).credit = .noSpan := by
  cases own <;> simp [PrimitiveControl.creditStep, h]

theorem PrimitiveControl.creditStep_catchUp (state : PrimitiveControl criterion dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (own : Bool)
    (reward : Binary32) (gap : CreditGap) (h : state.credit = .catchUp gap) :
    (state.creditStep features action own reward).credit =
      if own then .catchUp .closed else .catchUp (gap.accumulate reward criterion.rule.gamma).skip := by
  cases own <;> simp [PrimitiveControl.creditStep, h]

theorem PrimitiveControl.finish_preserves_credit (state : PrimitiveControl criterion dimension actions)
    (learning : Bool) (reward : Binary32) :
    (state.finish learning reward).controller = state.controller ∧
    (state.finish learning reward).credit = state.credit := by
  exact ⟨rfl, rfl⟩

theorem CreditGap.close_duration (gap : CreditGap) :
    1 ≤ gap.close.2.toNat ∧ gap.close.2.toNat ≤ 256 := by
  have bound := gap.steps.toNat_lt
  simp only [CreditGap.close, UInt32.toNat_add, UInt8.toNat_toUInt32, UInt32.toNat_ofNat]
  omega

end Acorn.Features
