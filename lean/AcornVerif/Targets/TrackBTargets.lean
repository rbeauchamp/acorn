module

public import AcornVerif.Targets.RLComparators
public import AcornContractsVerif.Targets.TrackBRung
public import AcornContractsVerif.Targets.TrackBRungWitnesses

@[expose] public section

namespace AcornVerif.Targets.TrackBTargets
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung AcornVerif.Targets.RLComparators

def banditTok0 : SensorWord := ⟨0, 0⟩

def banditTok1 : SensorWord := ⟨0, 1⟩

theorem banditToks_ne : banditTok0 ≠ banditTok1 := by decide +kernel

private theorem b32_zero_beq_one_tbt : (Binary32.zero == Binary32.one) = false := by decide +kernel
private theorem b32_one_beq_one_tbt : (Binary32.one == Binary32.one) = true := by decide +kernel
private theorem nine_pos_tbt : 0 < 9 := Nat.zero_lt_succ 8
private theorem zero_lt_9_tbt : 0 < 9 := Nat.zero_lt_succ 8
private theorem zero_lt_13_tbt : 0 < 13 := Nat.zero_lt_succ 12
private theorem zero_le_1_tbt : 0 ≤ 1 := Nat.zero_le 1
private theorem work8_le_16_tbt : 8 * 1 ≤ 16 := by decide +kernel

def banditPercept (tok : SensorWord) (reward : Binary32) : PolyPercept polyGridInterface where
  obs := ⟨[tok], polyGridInterface_hasTok, #v[], #v[]⟩
  available := ActionMask.all polyGridInterface.maxActions
  reward := reward
  signals := Vector.replicate polyGridInterface.signalCount .zero

def banditQuiet0 : PolyPercept polyGridInterface :=
  banditPercept banditTok0 .zero

def banditQuiet1 : PolyPercept polyGridInterface :=
  banditPercept banditTok1 .zero

def banditHit0 : PolyPercept polyGridInterface :=
  banditPercept banditTok0 .one

def polyBanditWorld (idx : Fin 9 × Bool) : PolyWorld polyGridInterface where
  State := ℕ × Bool
  step s a := (s.1 + 1, decide (a.val = idx.1.val))
  percept s :=
    if s.1 ≤ 9 then (if s.2 then banditHit0 else banditQuiet0)
    else if s.1 = 10 then (if idx.2 then banditQuiet1 else banditQuiet0)
    else banditQuiet0

abbrev polyBanditClass : PolyWorldClass polyGridInterface where
  Index := Fin 9 × Bool
  world idx := polyBanditWorld idx
  start _ := (0, false)

theorem polyBanditWorld_inj {i₁ i₂ : Fin 9 × Bool}
    (hw : polyBanditWorld i₁ = polyBanditWorld i₂) : i₁ = i₂ := by
  rcases i₁ with ⟨a1, b1⟩
  rcases i₂ with ⟨a2, b2⟩
  have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
  have hPer := eq_of_heq (PolyWorld.mk.inj hw).2.2
  have hA : a1 = a2 := by
    have hLt : a1.val < polyGridInterface.maxActions.word.toNat :=
      Nat.lt_of_lt_of_eq a1.isLt polyGridInterface_actions.symm
    have hEv : decide (a1.val = a1.val) = decide (a1.val = a2.val) :=
      congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨a1.val, hLt⟩)
    rw [decide_eq_true rfl] at hEv
    exact Fin.ext (of_decide_eq_true hEv.symm)
  subst hA
  have hB : b1 = b2 := by
    have hEv :
        (if b1 then banditQuiet1 else banditQuiet0).obs.tokens =
          (if b2 then banditQuiet1 else banditQuiet0).obs.tokens :=
      congrArg (fun p : PolyPercept polyGridInterface => p.obs.tokens)
        (congrFun hPer (10, false))
    cases b1 <;> cases b2
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, banditQuiet0, banditQuiet1, banditPercept,
        List.cons.injEq, and_true] at hEv
      exact False.elim (banditToks_ne hEv)
    · simp only [Bool.false_eq_true, ↓reduceIte, banditQuiet0, banditQuiet1, banditPercept,
        List.cons.injEq, and_true] at hEv
      exact False.elim (banditToks_ne hEv.symm)
    · rfl
  subst hB
  rfl

def polyBanditTask : PolyTask polyGridInterface where
  family := polyBanditClass
  horizon := 12
  Goal idx tr := (tr 11).2.val = idx.1.val ∧ ((tr 12).2.val = idx.1.val ↔ idx.2 = false)
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 11 (by decide), ← hEq 12 le_rfl]
    exact holds
  sameWorld first second hw _ _ holds := by
    have hEq := polyBanditWorld_inj hw
    subst hEq
    exact holds

theorem polyBanditWorld_state_fst (idx : Fin 9 × Bool)
    (π : ActionPerm polyGridInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel polyGridInterface) (agent : PolyAgent polyGridInterface) : ∀ t : ℕ,
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (polyBanditWorld idx)))
      agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (polyBanditWorld idx)))
      agent (0, false) t).1 + 1 = t + 1
    rw [polyBanditWorld_state_fst idx π σ agent t]

theorem polyBanditWorld_raw_state_fst (idx : Fin 9 × Bool)
    (agent : PolyAgent polyGridInterface) : ∀ t : ℕ,
    (PolyKernel.stateAt (polyBanditWorld idx) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt (polyBanditWorld idx) agent (0, false) t).1 + 1 = t + 1
    rw [polyBanditWorld_raw_state_fst idx agent t]

theorem polyBanditTask_freezesWindow_fails (rival : PolyAgent polyGridInterface) {w : ℕ}
    (hw : w ≤ 1) (frozen : PolyFreezesWithWindowOnClass polyBanditClass rival 1 w) :
    PolyDeterministicFails polyBanditTask rival := by
  by_contra hAll
  let a0 := PolyKernel.actionAt (polyBanditWorld (⟨0, by decide⟩, false)) rival (0, false) 0
  have ha0Lt : a0.val < 9 :=
    Nat.lt_of_lt_of_eq a0.isLt polyGridInterface_actions
  let arm1 : Fin 9 := ⟨(a0.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
  let arm2 : Fin 9 := ⟨(a0.val + 2) % 9, Nat.mod_lt _ (by decide)⟩
  have hArmNe : arm1.val ≠ arm2.val := by
    change (a0.val + 1) % 9 ≠ (a0.val + 2) % 9
    omega
  have hMet1 : (polyTraceOf (polyBanditWorld (arm1, false)) rival (0, false) 11).2.val =
      arm1.val :=
    (Classical.byContradiction fun hNot => hAll ⟨(arm1, false), hNot⟩).1
  have hMet2 : (polyTraceOf (polyBanditWorld (arm2, false)) rival (0, false) 11).2.val =
      arm2.val :=
    (Classical.byContradiction fun hNot => hAll ⟨(arm2, false), hNot⟩).1
  have hMem1 :
      PolyKernel.memoryAt (polyBanditWorld (arm1, false)) rival (0, false) 1 =
        PolyKernel.memoryAt (polyBanditWorld (arm2, false)) rival (0, false) 1 := rfl
  have hPerQuiet : ∀ (arm : Fin 9) (t : ℕ), 10 ≤ t →
      PolyKernel.perceptAt (polyBanditWorld (arm, false)) rival (0, false) t = banditQuiet0 := by
    intro arm t ht
    have hFst := polyBanditWorld_raw_state_fst (arm, false) rival t
    have hNot9 : ¬ t ≤ 9 := by omega
    change (if (PolyKernel.stateAt (polyBanditWorld (arm, false)) rival (0, false) t).1 ≤ 9 then
        (if (PolyKernel.stateAt (polyBanditWorld (arm, false)) rival (0, false) t).2 then
          banditHit0 else banditQuiet0)
      else if (PolyKernel.stateAt (polyBanditWorld (arm, false)) rival (0, false) t).1 = 10 then
        banditQuiet0 else banditQuiet0) = banditQuiet0
    rw [hFst, ite_eq_right hNot9, ite_self]
  have hActEq :
      PolyKernel.actionAt (polyBanditWorld (arm1, false)) rival (0, false) 11 =
        PolyKernel.actionAt (polyBanditWorld (arm2, false)) rival (0, false) 11 := by
    refine (frozen (arm1, false)).actionAt_eq_of_recent_eq (later := 10) hMem1
      fun k hle hwin => ?_
    rw [hPerQuiet arm1 (1 + k) (by omega), hPerQuiet arm2 (1 + k) (by omega)]
  exact hArmNe (hMet1.symm.trans ((congrArg Fin.val hActEq).trans hMet2))

theorem polyBanditTask_rewardOnly_fails (rival : PolyAgent polyGridInterface)
    (blind : PolyRunsAsRewardOnly polyBanditClass rival) :
    PolyDeterministicFails polyBanditTask rival := by
  by_contra hAll
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  let arm0 : Fin 9 := ⟨0, by decide⟩
  let wF := polyBanditWorld (arm0, false)
  let wT := polyBanditWorld (arm0, true)
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hPerSignals : ∀ st : ℕ × Bool,
      (wF.percept st).reward = (wT.percept st).reward ∧
      (wF.percept st).available = (wT.percept st).available ∧
      (wF.percept st).signals = (wT.percept st).signals := by
    intro st
    by_cases h9 : st.1 ≤ 9
    · simp only [wF, wT, polyBanditWorld, h9, ↓reduceIte, and_self]
    · by_cases h10 : st.1 = 10
      · have hNot10 : ¬ 10 ≤ 9 := by decide
        simp only [wF, wT, polyBanditWorld, h10, hNot10, ↓reduceIte, Bool.false_eq_true,
          banditQuiet0, banditQuiet1, banditPercept, and_self]
      · simp only [wF, wT, polyBanditWorld, h9, h10, ↓reduceIte, and_self]
  have hSameUpTo : ∀ t : ℕ,
      (∀ k ≤ t, PolyKernel.stateAt wF shadow s0F k = PolyKernel.stateAt wT shadow s0T k) ∧
      (∀ k ≤ t, PolyKernel.actionAt wF shadow s0F k = PolyKernel.actionAt wT shadow s0T k) := by
    intro t
    induction t with
    | zero =>
      have hA0 : PolyKernel.actionAt wF shadow s0F 0 = PolyKernel.actionAt wT shadow s0T 0 := by
        rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
        refine hDriven _ _ 0 fun k hk => ?_
        cases Nat.le_zero.mp hk
        exact hPerSignals (0, false)
      exact ⟨fun k hk => by cases Nat.le_zero.mp hk; rfl,
        fun k hk => by cases Nat.le_zero.mp hk; exact hA0⟩
    | succ t ih =>
      have hStSucc : PolyKernel.stateAt wF shadow s0F (t + 1) =
          PolyKernel.stateAt wT shadow s0T (t + 1) := by
        have hS : PolyKernel.stateAt wF shadow s0F t = PolyKernel.stateAt wT shadow s0T t :=
          ih.1 t le_rfl
        have hA : PolyKernel.actionAt wF shadow s0F t = PolyKernel.actionAt wT shadow s0T t :=
          ih.2 t le_rfl
        change ((PolyKernel.stateAt wF shadow s0F t).1 + 1,
            decide ((PolyKernel.actionAt wF shadow s0F t).val = arm0.val)) =
          ((PolyKernel.stateAt wT shadow s0T t).1 + 1,
            decide ((PolyKernel.actionAt wT shadow s0T t).val = arm0.val))
        rw [hS, hA]
      have hStAll : ∀ k ≤ t + 1,
          PolyKernel.stateAt wF shadow s0F k = PolyKernel.stateAt wT shadow s0T k := fun k hk => by
        by_cases hEq : k = t + 1
        · subst hEq; exact hStSucc
        · exact ih.1 k (by omega)
      have hActSucc : PolyKernel.actionAt wF shadow s0F (t + 1) =
          PolyKernel.actionAt wT shadow s0T (t + 1) := by
        rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
        refine hDriven _ _ (t + 1) fun k hk => ?_
        unfold PolyKernel.perceptAt
        have hSk : PolyKernel.stateAt wF shadow s0F k = PolyKernel.stateAt wT shadow s0T k :=
          hStAll k hk
        change (wF.percept (PolyKernel.stateAt wF shadow s0F k)).reward =
            (wT.percept (PolyKernel.stateAt wT shadow s0T k)).reward ∧
          (wF.percept (PolyKernel.stateAt wF shadow s0F k)).available =
            (wT.percept (PolyKernel.stateAt wT shadow s0T k)).available ∧
          (wF.percept (PolyKernel.stateAt wF shadow s0F k)).signals =
            (wT.percept (PolyKernel.stateAt wT shadow s0T k)).signals
        rw [hSk]
        exact hPerSignals _
      exact ⟨hStAll, fun k hk => by
        by_cases hEq : k = t + 1
        · subst hEq; exact hActSucc
        · exact ih.2 k (by omega)⟩
  have hAct12Shadow := (hSameUpTo 12).2 12 le_rfl
  have hAct12Rival :
      PolyKernel.actionAt wF rival s0F 12 = PolyKernel.actionAt wT rival s0T 12 :=
    (hTrace (arm0, false) 12).2.trans (hAct12Shadow.trans (hTrace (arm0, true) 12).2.symm)
  have hMetF := (Classical.byContradiction fun hNot => hAll ⟨(arm0, false), hNot⟩).2
  have hMetT := (Classical.byContradiction fun hNot => hAll ⟨(arm0, true), hNot⟩).2
  have hEq0 : (PolyKernel.actionAt wF rival s0F 12).val = arm0.val := hMetF.mpr rfl
  have hNe0 : (PolyKernel.actionAt wT rival s0T 12).val ≠ arm0.val := fun h =>
    Bool.noConfusion (hMetT.mp h)
  exact hNe0 ((congrArg Fin.val hAct12Rival).symm.trans hEq0)

def polyBanditAction (idx : Fin 9) : PolyAction polyGridInterface :=
  ⟨idx.val, by rw [polyGridInterface_actions]; exact idx.isLt⟩

def polyBanditLearner : PolyAgent polyGridInterface where
  Memory := Fin 13 × Fin 9 × Bool × Option SensorWord
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, false, none)
  act mem percept :=
    let step := mem.1
    let bestArm := mem.2.1
    let shiftFlag := mem.2.2.1
    let refTok := mem.2.2.2
    let nextStep : Fin 13 := if h : step.val + 1 < 13 then ⟨step.val + 1, h⟩ else step
    let nextBest : Fin 9 :=
      if h : 1 ≤ step.val ∧ step.val ≤ 9 ∧ percept.reward == .one then
        ⟨step.val - 1, by omega⟩
      else bestArm
    let nextRef : Option SensorWord :=
      if step.val = 9 then percept.obs.tokens.head? else refTok
    let nextShift : Bool :=
      if step.val = 10 then percept.obs.tokens.head? != refTok else shiftFlag
    let chosenIdx : Fin 9 :=
      if h : step.val < 9 then ⟨step.val, h⟩
      else if step.val = 12 ∧ shiftFlag then
        ⟨(bestArm.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
      else bestArm
    (chooseLegal percept.available (polyBanditAction chosenIdx),
      (nextStep, nextBest, nextShift, nextRef))
  legal _ percept := chooseLegal_allowed percept.available _

def polyBanditFormat : Format (Fin 13 × Fin 9 × Bool × Option SensorWord) :=
  (Format.fin 1 13).pair ((Format.fin 1 9).pair (Format.bool.pair sensorWordFormat.option))

def polyBanditFormat_boundedExact : polyBanditFormat.BoundedExact :=
  Format.pair_boundedExact (Format.fin_boundedExact 1 13 (by decide))
    (Format.pair_boundedExact (Format.fin_boundedExact 1 9 (by decide))
      (Format.pair_boundedExact Format.bool_boundedExact
        (Format.option_boundedExact sensorWordFormat_boundedExact)))

def polyBanditBounds : CodecResourceBounds :=
  polyBanditFormat_boundedExact.bounds

def polyBanditCodec : ExactCodec (Fin 13 × Fin 9 × Bool × Option SensorWord) Unit :=
  exactCodecOfBounded polyBanditFormat_boundedExact

private theorem memoryAt_succ_eq {iface : PolyInterface} (w : PolyWorld iface)
    (a : PolyAgent iface) (s0 : w.State) (t : ℕ) :
    PolyKernel.memoryAt w a s0 (t + 1) =
      (a.act (PolyKernel.memoryAt w a s0 t) (PolyKernel.perceptAt w a s0 t)).2 := rfl

private theorem perceptAt_eq {iface : PolyInterface} (w : PolyWorld iface)
    (a : PolyAgent iface) (s0 : w.State) (t : ℕ) :
    PolyKernel.perceptAt w a s0 t = w.percept (PolyKernel.stateAt w a s0 t) := rfl

private theorem polyBanditLearner_act_fst (mem : polyBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (polyBanditLearner.act mem percept).1 =
      chooseLegal percept.available
        (polyBanditAction
          (if h : mem.1.val < 9 then ⟨mem.1.val, h⟩
           else if mem.1.val = 12 ∧ mem.2.2.1 then
             ⟨(mem.2.1.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
           else mem.2.1)) := rfl

private theorem polyBanditLearner_act_best (mem : polyBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (polyBanditLearner.act mem percept).2.2.1 =
      if h : 1 ≤ mem.1.val ∧ mem.1.val ≤ 9 ∧ percept.reward == .one then
        ⟨mem.1.val - 1, by omega⟩
      else mem.2.1 := rfl

private theorem polyBanditLearner_act_shift (mem : polyBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (polyBanditLearner.act mem percept).2.2.2.1 =
      if mem.1.val = 10 then percept.obs.tokens.head? != mem.2.2.2 else mem.2.2.1 := rfl

private theorem polyBanditLearner_act_ref (mem : polyBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (polyBanditLearner.act mem percept).2.2.2.2 =
      if mem.1.val = 9 then percept.obs.tokens.head? else mem.2.2.2 := rfl

private theorem polyBanditLearner_step (idx : Fin 9 × Bool)
    (π : ActionPerm polyGridInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel polyGridInterface) : ∀ (t : ℕ) (_ht : t ≤ 12),
    (PolyKernel.memoryAt
      (permutePolyWorld π (relabelPolyWorld σ (polyBanditWorld idx)))
      polyBanditLearner (0, false) t).1 = ⟨t, by omega⟩
  | 0, _ => rfl
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (polyBanditWorld idx))
    have ih : (PolyKernel.memoryAt w polyBanditLearner (0, false) t).1 = ⟨t, by omega⟩ :=
      polyBanditLearner_step idx π σ t (by omega)
    change (if h : (PolyKernel.memoryAt w polyBanditLearner (0, false) t).1.val + 1 < 13 then
        ⟨(PolyKernel.memoryAt w polyBanditLearner (0, false) t).1.val + 1, h⟩
      else (PolyKernel.memoryAt w polyBanditLearner (0, false) t).1) = ⟨t + 1, by omega⟩
    rw [ih]
    rw [dite_eq_left (Nat.lt_succ_of_le ht)]

theorem polyBanditLearner_joint_solves (idx : Fin 9 × Bool)
    (π : ActionPerm polyGridInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel polyGridInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (polyBanditWorld idx))
    (π.invFun (PolyKernel.actionAt w polyBanditLearner (0, false) 11)).val = idx.1.val ∧
      ((π.invFun (PolyKernel.actionAt w polyBanditLearner (0, false) 12)).val = idx.1.val ↔
        idx.2 = false) := by
  let w := permutePolyWorld π (relabelPolyWorld σ (polyBanditWorld idx))
  let s0 : w.State := (0, false)
  let idxAct : PolyAction polyGridInterface := polyBanditAction idx.1
  let targetAct : PolyAction polyGridInterface := π.toFun idxAct
  have hTargetLt : targetAct.val < 9 :=
    Nat.lt_of_lt_of_eq targetAct.isLt polyGridInterface_actions
  let target : Fin 9 := ⟨targetAct.val, hTargetLt⟩
  have hTargetActEq : polyBanditAction target = targetAct := Fin.ext rfl
  have hMask : permuteActionMask π (ActionMask.all polyGridInterface.maxActions) =
      ActionMask.all polyGridInterface.maxActions := permuteActionMask_all π
  have hAvail : ∀ t, (PolyKernel.perceptAt w polyBanditLearner s0 t).available =
      ActionMask.all polyGridInterface.maxActions := by
    intro t
    change permuteActionMask π ((polyBanditWorld idx).percept
      (PolyKernel.stateAt w polyBanditLearner s0 t)).available = _
    unfold polyBanditWorld
    dsimp only
    split
    · split <;> exact hMask
    · split
      · cases idx.2 <;> exact hMask
      · exact hMask
  have hSweepAct : ∀ (t : ℕ) (ht : t < 9),
      PolyKernel.actionAt w polyBanditLearner s0 t = polyBanditAction ⟨t, ht⟩ := by
    intro t ht
    have hSt := polyBanditLearner_step idx π σ t
      (Nat.le_trans (Nat.le_of_lt ht) (by decide +kernel))
    refine Eq.trans (polyBanditLearner_act_fst
      (PolyKernel.memoryAt w polyBanditLearner s0 t)
      (PolyKernel.perceptAt w polyBanditLearner s0 t)) ?_
    rw [hAvail t, chooseLegal_all, hSt, dite_eq_left ht]
  have hHitAt : ∀ (t : ℕ) (ht : t < 9),
      (PolyKernel.stateAt w polyBanditLearner s0 (t + 1)).2 =
        decide (t = target.val) := by
    intro t ht
    change decide ((π.invFun (PolyKernel.actionAt w polyBanditLearner s0 t)).val = idx.1.val) = _
    rw [hSweepAct t ht]
    have hIff :
        (π.invFun (polyBanditAction ⟨t, ht⟩)).val = idx.1.val ↔ t = target.val := by
      constructor
      · intro hVal
        have hFin : π.invFun (polyBanditAction ⟨t, ht⟩) = idxAct := Fin.ext hVal
        have hTo := congrArg π.toFun hFin
        rw [π.right_inv] at hTo
        exact congrArg Fin.val hTo
      · intro hEq
        have hActEq : polyBanditAction ⟨t, ht⟩ = targetAct := Fin.ext hEq
        rw [hActEq]
        exact congrArg Fin.val (π.left_inv idxAct)
    by_cases h : t = target.val
    · rw [decide_eq_true (hIff.mpr h), decide_eq_true h]
    · rw [decide_eq_false (fun hv => h (hIff.mp hv)), decide_eq_false h]
  have hRewAt : ∀ (t : ℕ), 1 ≤ t → t ≤ 9 →
      ((PolyKernel.perceptAt w polyBanditLearner s0 t).reward == .one) =
        decide (t - 1 = target.val) := by
    intro t h1 h9
    have hFst : (PolyKernel.stateAt w polyBanditLearner s0 t).1 = t :=
      polyBanditWorld_state_fst idx π σ polyBanditLearner t
    have hPrevLt : t - 1 < 9 := by omega
    have hSnd : (PolyKernel.stateAt w polyBanditLearner s0 t).2 =
        decide (t - 1 = target.val) := by
      have hHit := hHitAt (t - 1) hPrevLt
      have hEqT : t - 1 + 1 = t := by omega
      rwa [hEqT] at hHit
    have hPerEq :
        (PolyKernel.perceptAt w polyBanditLearner s0 t).reward =
          (if decide (t - 1 = target.val) then banditHit0 else banditQuiet0).reward := by
      change (permutePolyPercept π (relabelPolyPercept σ
        (if (PolyKernel.stateAt w polyBanditLearner s0 t).1 ≤ 9 then
          if (PolyKernel.stateAt w polyBanditLearner s0 t).2 then banditHit0 else banditQuiet0
        else _))).reward = _
      rw [hFst, hSnd, ite_eq_left h9]
      cases decide (t - 1 = target.val) <;> rfl
    rw [hPerEq]
    cases decide (t - 1 = target.val)
    · exact b32_zero_beq_one_tbt
    · exact b32_one_beq_one_tbt
  have hBestAfter : ∀ (t : ℕ) (_ht1 : target.val + 2 ≤ t) (_ht2 : t ≤ 12),
      (PolyKernel.memoryAt w polyBanditLearner s0 t).2.1 = target := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro h1 h2
      have hStepT : (PolyKernel.memoryAt w polyBanditLearner s0 t).1 = ⟨t, by omega⟩ :=
        polyBanditLearner_step idx π σ t (by omega)
      rw [memoryAt_succ_eq w polyBanditLearner s0 t, polyBanditLearner_act_best]
      have hValT : (PolyKernel.memoryAt w polyBanditLearner s0 t).1.val = t :=
        congrArg Fin.val hStepT
      by_cases hHit : t = target.val + 1
      · have hLow : 1 ≤ t := by omega
        have hHigh : t ≤ 9 := by have := target.isLt; omega
        have hRew := hRewAt t hLow hHigh
        have hSub : t - 1 = target.val := by omega
        rw [hSub, decide_eq_true rfl] at hRew
        have hCond : 1 ≤ (PolyKernel.memoryAt w polyBanditLearner s0 t).1.val ∧
            (PolyKernel.memoryAt w polyBanditLearner s0 t).1.val ≤ 9 ∧
            ((PolyKernel.perceptAt w polyBanditLearner s0 t).reward == .one) = true := by
          rw [hValT]
          exact ⟨hLow, hHigh, hRew⟩
        rw [dite_eq_left hCond]
        apply Fin.ext
        dsimp only
        rw [hValT]
        exact hSub
      · have hPrev := ih (by omega) (by omega)
        have hNotCond : ¬ (1 ≤ (PolyKernel.memoryAt w polyBanditLearner s0 t).1.val ∧
            (PolyKernel.memoryAt w polyBanditLearner s0 t).1.val ≤ 9 ∧
            ((PolyKernel.perceptAt w polyBanditLearner s0 t).reward == .one) = true) := by
          rw [hValT]
          intro hCond
          have hRew := hRewAt t hCond.1 hCond.2.1
          rw [hCond.2.2] at hRew
          have hSub := of_decide_eq_true hRew.symm
          omega
        rw [dite_eq_right hNotCond]
        exact hPrev
  have hBest11 : (PolyKernel.memoryAt w polyBanditLearner s0 11).2.1 = target :=
    hBestAfter 11 (Nat.add_le_add_right (Nat.le_of_lt_succ (Nat.lt_succ_of_lt target.isLt)) 2)
      (by decide +kernel)
  have hBest12 : (PolyKernel.memoryAt w polyBanditLearner s0 12).2.1 = target :=
    hBestAfter 12 (Nat.le_trans
      (Nat.add_le_add_right (Nat.le_of_lt_succ (Nat.lt_succ_of_lt target.isLt)) 2)
      (by decide +kernel)) le_rfl
  have hwPer : ∀ st : w.State,
      w.percept st = permutePolyPercept π (relabelPolyPercept σ
        (if st.1 ≤ 9 then (if st.2 then banditHit0 else banditQuiet0)
         else if st.1 = 10 then (if idx.2 then banditQuiet1 else banditQuiet0)
         else banditQuiet0)) := fun _ => rfl
  have hTok9 : (PolyKernel.perceptAt w polyBanditLearner s0 9).obs.tokens.head? =
      some (relabelSensorWord σ banditTok0) := by
    have hFst : (PolyKernel.stateAt w polyBanditLearner s0 9).1 = 9 :=
      polyBanditWorld_state_fst idx π σ polyBanditLearner 9
    rw [perceptAt_eq, hwPer, hFst, ite_eq_left le_rfl]
    cases (PolyKernel.stateAt w polyBanditLearner s0 9).2
    · change (relabelTokens σ [banditTok0]).head? = _
      rw [relabelTokens_singleton]; rfl
    · change (relabelTokens σ [banditTok0]).head? = _
      rw [relabelTokens_singleton]; rfl
  have hTok10 : (PolyKernel.perceptAt w polyBanditLearner s0 10).obs.tokens.head? =
      some (relabelSensorWord σ (if idx.2 then banditTok1 else banditTok0)) := by
    have hFst : (PolyKernel.stateAt w polyBanditLearner s0 10).1 = 10 :=
      polyBanditWorld_state_fst idx π σ polyBanditLearner 10
    rw [perceptAt_eq, hwPer, hFst,
      ite_eq_right (Nat.not_succ_le_self 9), ite_eq_left rfl]
    cases idx.2
    · change (relabelTokens σ [banditTok0]).head? = _
      rw [relabelTokens_singleton]; rfl
    · change (relabelTokens σ [banditTok1]).head? = _
      rw [relabelTokens_singleton]; rfl
  have hRef10 : (PolyKernel.memoryAt w polyBanditLearner s0 10).2.2.2 =
      some (relabelSensorWord σ banditTok0) := by
    have hS9 := polyBanditLearner_step idx π σ 9 (by decide +kernel)
    rw [memoryAt_succ_eq w polyBanditLearner s0 9, polyBanditLearner_act_ref,
      congrArg Fin.val hS9, ite_eq_left rfl]
    exact hTok9
  have hShift11 : (PolyKernel.memoryAt w polyBanditLearner s0 11).2.2.1 = idx.2 := by
    have hS10 := polyBanditLearner_step idx π σ 10 (by decide +kernel)
    rw [memoryAt_succ_eq w polyBanditLearner s0 10, polyBanditLearner_act_shift,
      congrArg Fin.val hS10, ite_eq_left rfl, hTok10, hRef10]
    have hRelNe : relabelSensorWord σ banditTok1 ≠ relabelSensorWord σ banditTok0 :=
      fun hEq => banditToks_ne (relabelSensorWord_injective σ hEq).symm
    cases idx.2
    · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    · simp only [↓reduceIte, bne_iff_ne, ne_eq, Option.some.injEq]
      exact hRelNe
  have hShift12 : (PolyKernel.memoryAt w polyBanditLearner s0 12).2.2.1 = idx.2 := by
    have hS11 := polyBanditLearner_step idx π σ 11 (by decide +kernel)
    rw [memoryAt_succ_eq w polyBanditLearner s0 11, polyBanditLearner_act_shift,
      congrArg Fin.val hS11, ite_eq_right (Nat.succ_ne_self 10)]
    exact hShift11
  have hAct11 : PolyKernel.actionAt w polyBanditLearner s0 11 = targetAct := by
    have hS11 := polyBanditLearner_step idx π σ 11 (by decide +kernel)
    refine Eq.trans (polyBanditLearner_act_fst
      (PolyKernel.memoryAt w polyBanditLearner s0 11)
      (PolyKernel.perceptAt w polyBanditLearner s0 11)) ?_
    rw [hAvail 11, chooseLegal_all, hS11, hBest11]
    exact hTargetActEq
  have hAct12 : PolyKernel.actionAt w polyBanditLearner s0 12 =
      if idx.2 then polyBanditAction ⟨(target.val + 1) % 9, Nat.mod_lt _ nine_pos_tbt⟩
      else targetAct := by
    have hS12 := polyBanditLearner_step idx π σ 12 le_rfl
    refine Eq.trans (polyBanditLearner_act_fst
      (PolyKernel.memoryAt w polyBanditLearner s0 12)
      (PolyKernel.perceptAt w polyBanditLearner s0 12)) ?_
    rw [hAvail 12, chooseLegal_all, hS12, hBest12, hShift12]
    cases idx.2
    · exact hTargetActEq
    · rfl
  constructor
  · change (π.invFun (PolyKernel.actionAt w polyBanditLearner s0 11)).val = idx.1.val
    rw [hAct11]
    exact congrArg Fin.val (π.left_inv idxAct)
  · change (π.invFun (PolyKernel.actionAt w polyBanditLearner s0 12)).val = idx.1.val ↔
      idx.2 = false
    rw [hAct12]
    cases idx.2
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
      exact congrArg Fin.val (π.left_inv idxAct)
    · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
      intro hVal
      have hFin : π.invFun (polyBanditAction ⟨(target.val + 1) % 9, Nat.mod_lt _ nine_pos_tbt⟩) =
          idxAct := Fin.ext hVal
      have hBack := congrArg π.toFun hFin
      rw [π.right_inv] at hBack
      have hv := congrArg Fin.val hBack
      have hLt := target.isLt
      change (target.val + 1) % 9 = target.val at hv
      omega

def trackBPolyBanditSpec : TrackBRungSpec Unit polyGridInterface where
  scope := .monolithicTrackB
  task := polyBanditTask
  maxBytes := max xoshiro256Bounds.maxBytes polyBanditBounds.maxBytes
  maxEncodeWork := max xoshiro256Bounds.maxEncodeSteps polyBanditBounds.maxEncodeSteps
  maxDecodeWork := max xoshiro256Bounds.maxDecodeSteps polyBanditBounds.maxDecodeSteps
  maxMemoryBytes := max xoshiro256Bounds.maxHeapBytes polyBanditBounds.maxHeapBytes
  maxWorkPerStep := 16
  cutoff := 1
  freezeWindow := 1
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers :=
    { Params := Rng.Xoshiro256
      Admissible := fun _ => True
      nonempty := ⟨Rng.Xoshiro256.seed 0, trivial⟩
      solver := polyGridComparator
      within := fun _ _ =>
        ⟨Unit, xoshiro256ExactCodec, Nat.le_max_left _ _, Nat.le_max_left _ _,
          Nat.le_max_left _ _, Nat.le_max_left _ _, xoshiro256Bounds.bytesLeHeap⟩ }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => polyGridComparator (Rng.Xoshiro256.seed 0)
      within := fun _ _ =>
        ⟨Unit, xoshiro256ExactCodec, Nat.le_max_left _ _, Nat.le_max_left _ _,
          Nat.le_max_left _ _, Nat.le_max_left _ _, xoshiro256Bounds.bytesLeHeap⟩ }

def trackBPolyBanditCandidate : TrackBCandidate Unit polyGridInterface where
  seeded := ⟨fun _ => polyBanditLearner⟩
  costSite := Unit
  codec := fun _ => polyBanditCodec
  actCosted := fun _ mem percept => chargeWork 8 (polyBanditLearner.act mem percept)
  actMatches := fun _ mem percept => chargeWork_val 8 (polyBanditLearner.act mem percept)
  stepWork := fun _ κ => 8 * κ ()
  stepWithin := fun _ κ mem percept =>
    chargeWork_within 8 (polyBanditLearner.act mem percept) κ

def trackB_polyBandit_witness : Prop :=
  ∃ candidate : TrackBCandidate Unit polyGridInterface,
    TrackBRungStatement trackBPolyBanditSpec candidate

theorem trackB_polyBandit_witness_inhabited : trackB_polyBandit_witness := by
  refine ⟨trackBPolyBanditCandidate, ?_⟩
  have hJoint : ∀ idx : Fin 9 × Bool,
      PolyJointRelabelTraceInvariant (polyBanditWorld idx) (0, false)
        (polyBanditTask.Goal idx) trackBPolyBanditCandidate.seeded.agent :=
    fun idx π σ _ => polyBanditLearner_joint_solves idx π σ
  have hMeets : PolyDeterministicMeets polyBanditTask trackBPolyBanditCandidate.seeded := by
    intro _ idx
    have hId := polyBanditLearner_joint_solves idx
      (ActionPerm.id polyGridInterface.maxActions.word.toNat)
      (PolyObsRelabel.id polyGridInterface)
    have hA11 := (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id polyGridInterface) (polyBanditWorld idx))
      polyBanditLearner (0, false) 11).trans
      (actionAt_relabelPolyWorld_id (polyBanditWorld idx) polyBanditLearner (0, false) 11)
    have hA12 := (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id polyGridInterface) (polyBanditWorld idx))
      polyBanditLearner (0, false) 12).trans
      (actionAt_relabelPolyWorld_id (polyBanditWorld idx) polyBanditLearner (0, false) 12)
    have hIdInv : ∀ x : PolyAction polyGridInterface,
        (ActionPerm.id polyGridInterface.maxActions.word.toNat).invFun x = x := fun _ => rfl
    have hTrAct : ∀ t : ℕ,
        (polyTraceOf (polyBanditWorld idx) polyBanditLearner (0, false) t).2 =
          PolyKernel.actionAt (polyBanditWorld idx) polyBanditLearner (0, false) t :=
      fun _ => rfl
    dsimp only at hId
    rw [hIdInv, hIdInv, hA11, hA12] at hId
    dsimp only [polyBanditTask, polyBanditClass, trackBPolyBanditCandidate]
    rw [hTrAct 11, hTrAct 12]
    exact hId
  exact
    { frame2 :=
        { cutoffPos := trackBPolyBanditSpec.cutoffPos
          beforeHorizon := trackBPolyBanditSpec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨Unit, polyBanditCodec, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, Nat.le_max_right _ _, polyBanditBounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            polyBanditTask_freezesWindow_fails rival (w := 0) (by decide)
              (free.freezesWithWindowOnClass polyBanditClass 1 0)
          beatsReactive := fun rival react =>
            polyBanditTask_freezesWindow_fails rival (w := 0) (by decide)
              (react.freezesWithWindowOnClass polyBanditClass 1 0)
          beatsRewardOnly := fun _ rival blind => polyBanditTask_rewardOnly_fails rival blind
          beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
            polyBanditTask_freezesWindow_fails
              (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
              ((polyFreezeWindowAt_freezesWithWindowOnClass polyBanditClass t w rival
                postPolicy postPolicyLegal).mono_time ht)
          beatsPublicSolver := fun stream _ =>
            polyBanditTask_freezesWindow_fails (polyGridComparator stream) (w := 0) (by decide)
              (polyGridComparator_freezesWithWindowOnClass polyBanditClass stream 1 0)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          Nat.le_max_right _ _, polyBanditBounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => show 8 * 1 ≤ 16 by decide }

def pairToggleWiring {iface : PolyInterface} (a0 a1 : PolyAgent iface) : PolyAgent iface where
  Memory := Bool × a0.Memory × a1.Memory
  initial := (false, a0.initial, a1.initial)
  act mem percept :=
    let r0 := a0.act mem.2.1 percept
    let r1 := a1.act mem.2.2 percept
    (if mem.1 then r1.1 else r0.1, (!mem.1, r0.2, r1.2))
  legal mem percept := by
    dsimp only
    cases mem.1
    · exact a0.legal mem.2.1 percept
    · exact a1.legal mem.2.2 percept

private theorem pairToggleWiring_driven {iface : PolyInterface} (a0 a1 : PolyAgent iface)
    (ps : ℕ → PolyPercept iface) : ∀ t : ℕ,
    PolyKernel.driven (pairToggleWiring a0 a1) ps t =
      (decide (t % 2 = 1), PolyKernel.driven a0 ps t, PolyKernel.driven a1 ps t)
  | 0 => rfl
  | t + 1 => by
    have ih := pairToggleWiring_driven a0 a1 ps t
    change ((pairToggleWiring a0 a1).act (PolyKernel.driven (pairToggleWiring a0 a1) ps t)
      (ps t)).2 = _
    rw [ih]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    change (!decide (t % 2 = 1)) = decide ((t + 1) % 2 = 1)
    by_cases h : t % 2 = 1
    · have h' : (t + 1) % 2 ≠ 1 := by omega
      rw [decide_eq_true h, decide_eq_false h']; rfl
    · have h' : (t + 1) % 2 = 1 := by omega
      rw [decide_eq_false h, decide_eq_true h']; rfl

private theorem pairToggleWiring_response_congr {iface : PolyInterface}
    {a0 a1 b0 b1 : PolyAgent iface}
    (h0 : PolyAgentsResponseEquiv a0 b0) (h1 : PolyAgentsResponseEquiv a1 b1) :
    PolyAgentsResponseEquiv (pairToggleWiring a0 a1) (pairToggleWiring b0 b1) := by
  intro ps t
  change ((pairToggleWiring a0 a1).act (PolyKernel.driven (pairToggleWiring a0 a1) ps t)
      (ps t)).1 =
    ((pairToggleWiring b0 b1).act (PolyKernel.driven (pairToggleWiring b0 b1) ps t)
      (ps t)).1
  rw [pairToggleWiring_driven a0 a1 ps t, pairToggleWiring_driven b0 b1 ps t]
  dsimp only [pairToggleWiring]
  cases decide (t % 2 = 1)
  · exact h0 ps t
  · exact h1 ps t

private theorem pairToggleWiring_experienceFree {iface : PolyInterface}
    {a0 a1 : PolyAgent iface} (h0 : PolyExperienceFree a0) (h1 : PolyExperienceFree a1) :
    PolyExperienceFree (pairToggleWiring a0 a1) := by
  obtain ⟨adv0, law0⟩ := h0
  obtain ⟨adv1, law1⟩ := h1
  refine ⟨fun mem => (!mem.1, adv0 mem.2.1, adv1 mem.2.2), fun mem percept => ?_⟩
  change (!mem.1, (a0.act mem.2.1 percept).2, (a1.act mem.2.2 percept).2) = _
  rw [law0 mem.2.1 percept, law1 mem.2.2 percept]

def boolUnitUnitFormat : Format (Bool × Unit × Unit) :=
  Format.bool.pair (Format.unit.pair Format.unit)

def boolUnitUnitFormat_boundedExact : boolUnitUnitFormat.BoundedExact :=
  Format.pair_boundedExact Format.bool_boundedExact
    (Format.pair_boundedExact Format.unit_boundedExact Format.unit_boundedExact)

def boolUnitUnitCodec : ExactCodec (Bool × Unit × Unit) Unit :=
  exactCodecOfBounded boolUnitUnitFormat_boundedExact

def cueMatchFormat : Format (Fin 3 × Bool × Option SensorWord) :=
  (Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)

def cueMatchFormat_boundedExact : cueMatchFormat.BoundedExact :=
  Format.pair_boundedExact (Format.fin_boundedExact 1 3 (by decide))
    (Format.pair_boundedExact Format.bool_boundedExact
      (Format.option_boundedExact sensorWordFormat_boundedExact))

def cueMatchBounds : CodecResourceBounds :=
  cueMatchFormat_boundedExact.bounds

def cueMatchBoundedCodec : ExactCodec (Fin 3 × Bool × Option SensorWord) Unit :=
  exactCodecOfBounded cueMatchFormat_boundedExact

private theorem cueMatch_enc_ge_1 : 1 ≤ cueMatchBounds.maxEncodeSteps := by decide +kernel
private theorem cueMatch_dec_ge_1 : 1 ≤ cueMatchBounds.maxDecodeSteps := by decide +kernel

theorem perceivingConstWithinCue :
    PolyCodecWithin perceivingConstAgent0
      cueMatchBounds.maxBytes cueMatchBounds.maxEncodeSteps
      cueMatchBounds.maxDecodeSteps cueMatchBounds.maxHeapBytes :=
  ⟨Unit, unitExactCodec, Nat.zero_le _, cueMatch_enc_ge_1, cueMatch_dec_ge_1, Nat.zero_le _, le_rfl⟩

def trackBCompositionalPerceivingSpec : TrackBRungSpec Unit perceivingPolyInterface where
  scope := .compositional
  task := polyDelayedCueMatchTask
  maxBytes := cueMatchBounds.maxBytes
  maxEncodeWork := cueMatchBounds.maxEncodeSteps
  maxDecodeWork := cueMatchBounds.maxDecodeSteps
  maxMemoryBytes := cueMatchBounds.maxHeapBytes
  maxWorkPerStep := 16
  cutoff := 1
  freezeWindow := 1
  cutoffPos := by decide +kernel
  beforeHorizon := by decide +kernel
  requirePerceiving := true
  publicSolvers :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => perceivingConstAgent0
      within := fun _ _ => perceivingConstWithinCue }
  constituents := perceivingConstituents
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        pairToggleWiring (f false (List.Mem.head _))
          (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ =>
        ⟨Unit, boolUnitUnitCodec, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, boolUnitUnitFormat_boundedExact.bounds.bytesLeHeap⟩ }

def trackB_compositional_perceiving_witness : Prop :=
  ∃ candidate : TrackBCandidate Unit perceivingPolyInterface,
    TrackBRungStatement trackBCompositionalPerceivingSpec candidate

private def altConstAgent1 : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (chooseLegal percept.available ⟨1, by decide⟩, ())
  legal _ percept := chooseLegal_allowed percept.available _

private theorem polyMeets_of_joint_id_delayed {I : PolyInterface}
    (W : PolyWorld I) (A : PolyAgent I) (s0 : W.State) (pred : W.State → Prop) (target : Nat)
    (h1 : pred (PolyKernel.stateAt
      (permutePolyWorld (ActionPerm.id I.maxActions.word.toNat)
        (relabelPolyWorld (PolyObsRelabel.id I) W)) A s0 4))
    (h2 : ((ActionPerm.id I.maxActions.word.toNat).invFun
      (PolyKernel.actionAt
        (permutePolyWorld (ActionPerm.id I.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id I) W)) A s0 3)).val = target) :
    pred (PolyKernel.stateAt W A s0 4) ∧
      (PolyKernel.actionAt W A s0 3).val = target := by
  have hL := (loop_permutePolyWorld_id (relabelPolyWorld (PolyObsRelabel.id I) W) A s0 4).trans
    (loop_relabelPolyWorld_id W A s0 4)
  have hA := (actionAt_permutePolyWorld_id (relabelPolyWorld (PolyObsRelabel.id I) W) A s0 3).trans
    (actionAt_relabelPolyWorld_id W A s0 3)
  exact ⟨(congrArg (fun p => pred p.1) hL).mp h1, (congrArg Fin.val hA).symm.trans h2⟩

theorem trackB_compositional_perceiving_witness_inhabited :
    trackB_compositional_perceiving_witness := by
  let learner := polyCueMatchLearner perceivingTwo
  let cand : TrackBCandidate Unit perceivingPolyInterface :=
    { seeded := ⟨fun _ => learner⟩
      costSite := Unit
      codec := fun _ => cueMatchBoundedCodec
      actCosted := fun _ mem percept => chargeWork 8 (learner.act mem percept)
      actMatches := fun _ mem percept => chargeWork_val 8 (learner.act mem percept)
      stepWork := fun _ κ => 8 * κ ()
      stepWithin := fun _ κ mem percept => chargeWork_within 8 (learner.act mem percept) κ }
  have hConstFree : ∀ c : perceivingConstituents.ConstituentId,
      PolyExperienceFree (perceivingConstituents.agent c) :=
    fun c => ⟨id, perceivingConstituents_memInvariant c⟩
  have hConstFail : ∀ c : perceivingConstituents.ConstituentId,
      ¬ polyDelayedCueMatchTask.Goal (true, true)
          (polyTraceOf (polyDelayedCueMatchClass.world (true, true))
            (perceivingConstituents.agent c) (polyDelayedCueMatchClass.start (true, true))) := by
    intro c
    cases c
    · intro hMet
      have hState : (PolyKernel.stateAt (polyDelayedCueMatchClass.world (true, true))
          perceivingConstAgent0 (0, false) 4).2 = true := hMet.1
      simp only [polyDelayedCueMatchClass, polyDelayedCueMatchWorld, mkTokenPercept,
        PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, perceivingConstAgent0] at hState
      exact Bool.noConfusion hState
    · intro hMet
      have hState : (PolyKernel.stateAt (polyDelayedCueMatchClass.world (true, true))
          perceivingRewardOneAgent (0, false) 4).2 = true := hMet.1
      simp only [polyDelayedCueMatchClass, polyDelayedCueMatchWorld, mkTokenPercept,
        PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, perceivingRewardOneAgent,
        chooseLegal_all, b32_zero_beq_one_tbt, Bool.false_eq_true, ↓reduceIte] at hState
      exact Bool.noConfusion hState
  have hAct1Ne :
      PolyKernel.actionAt (polyDelayedCueMatchClass.world (false, true))
          (perceivingConstituents.agent false) (polyDelayedCueMatchClass.start (false, true)) 1 ≠
        PolyKernel.actionAt (polyDelayedCueMatchClass.world (false, true))
          (perceivingConstituents.agent true) (polyDelayedCueMatchClass.start (false, true)) 1 := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp only [perceivingConstituents, polyDelayedCueMatchClass, polyDelayedCueMatchWorld,
      mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
      PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, perceivingConstAgent0,
      perceivingRewardOneAgent, Bool.false_eq_true, ↓reduceIte] at hVal
    exact Nat.noConfusion hVal
  have hAlt1Within : trackBCompositionalPerceivingSpec.Within altConstAgent1 :=
    ⟨Unit, unitExactCodec, Nat.zero_le _, cueMatch_enc_ge_1, cueMatch_dec_ge_1,
      Nat.zero_le _, le_rfl⟩
  have hJoint : ∀ idx : Bool × Bool,
      PolyJointRelabelTraceInvariant (polyDelayedCueMatchClass.world idx)
        (polyDelayedCueMatchClass.start idx) (polyDelayedCueMatchTask.Goal idx)
        cand.seeded.agent := fun idx π σ _ =>
    polyCueMatchLearner_delayed_joint_solves idx.1 idx.2 π σ
  have hMeets : PolyDeterministicMeets polyDelayedCueMatchTask cand.seeded := by
    intro _ ⟨secret, queryIsFirst⟩
    have hId := polyCueMatchLearner_delayed_joint_solves secret queryIsFirst
      (ActionPerm.id perceivingPolyInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingPolyInterface)
    exact polyMeets_of_joint_id_delayed
      (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst)
      learner (0, false) (fun s => s.2 = true)
      (if (if queryIsFirst then secret else !secret) then 1 else 0) hId.1 hId.2
  refine ⟨cand, ?_⟩
  exact
    { frame2 :=
        { cutoffPos := trackBCompositionalPerceivingSpec.cutoffPos
          beforeHorizon := trackBCompositionalPerceivingSpec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨Unit, cueMatchBoundedCodec, le_rfl, le_rfl, le_rfl, le_rfl,
              cueMatchBounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
              (free.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
          beatsReactive := fun rival react =>
            polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
              (react.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
          beatsRewardOnly := fun _ rival blind =>
            polyDelayedCueMatchTask_rewardOnly_fails rival blind
          beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
            polyDelayedCueMatchTask_freezesWindow_fails
              (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
              ((polyFreezeWindowAt_freezesWithWindowOnClass polyDelayedCueMatchClass t w rival
                postPolicy postPolicyLegal).mono_time ht)
          beatsPublicSolver := fun _ _ => ⟨(true, true), hConstFail false⟩
          constituentsDistinct := fun _ =>
            ⟨false, true, Bool.noConfusion, (false, true), 1, by decide, Or.inr hAct1Ne⟩
          naiveWiringCovers := fun _ => by
            refine ⟨(), trivial,
              fun f g hEq => pairToggleWiring_response_congr (hEq false (List.Mem.head _))
                (hEq true (List.Mem.tail _ (List.Mem.head _))),
              false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _), Bool.noConfusion,
              ⟨(false, true), 1, by decide, Or.inr hAct1Ne⟩, ?_, ?_⟩
            · refine ⟨altConstAgent1, hAlt1Within, (true, true), 0, Nat.zero_le 4, Or.inr ?_⟩
              intro hEq
              have hSubF := polySubstConstituent_self (constituents := perceivingConstituents)
                [false, true] false altConstAgent1 (List.Mem.head _)
              have hSubT := polySubstConstituent_ne (constituents := perceivingConstituents)
                [false, true] Bool.false_ne_true.symm altConstAgent1
                (List.Mem.tail _ (List.Mem.head _))
              dsimp only [trackBCompositionalPerceivingSpec, polyDelayedCueMatchTask,
                PolySoundNaiveWiring.wired] at hEq
              rw [hSubF, hSubT] at hEq
              have hVal := congrArg Fin.val hEq
              simp only [pairToggleWiring, perceivingConstituents, perceivingConstAgent0,
                altConstAgent1, polyDelayedCueMatchClass, polyDelayedCueMatchWorld,
                mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
                PolyKernel.stateAt, PolyKernel.loop, chooseLegal_all, Bool.false_eq_true,
                ↓reduceIte] at hVal
              exact Nat.noConfusion hVal
            · refine ⟨altConstAgent1, hAlt1Within, (true, true), 1, by decide +kernel, Or.inr ?_⟩
              intro hEq
              have hSubF := polySubstConstituent_ne (constituents := perceivingConstituents)
                [false, true] Bool.false_ne_true altConstAgent1 (List.Mem.head _)
              have hSubT := polySubstConstituent_self (constituents := perceivingConstituents)
                [false, true] true altConstAgent1 (List.Mem.tail _ (List.Mem.head _))
              dsimp only [trackBCompositionalPerceivingSpec, polyDelayedCueMatchTask,
                PolySoundNaiveWiring.wired] at hEq
              rw [hSubF, hSubT] at hEq
              have hVal := congrArg Fin.val hEq
              simp only [pairToggleWiring, perceivingConstituents, perceivingConstAgent0,
                altConstAgent1, perceivingRewardOneAgent, polyDelayedCueMatchClass,
                polyDelayedCueMatchWorld, mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt,
                PolyKernel.perceptAt, PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact,
                Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hVal
              exact Nat.noConfusion hVal
          constituentsFail := fun _ c => ⟨(true, true), hConstFail c⟩
          naiveWiringFails := fun _ _ _ =>
            polyDelayedCueMatchTask_freezesWindow_fails _ (w := 0) zero_le_1_tbt
              ((pairToggleWiring_experienceFree (hConstFree false)
                (hConstFree true)).freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
          beatsUncoupledRouter := fun _ rival hRouter =>
            polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) zero_le_1_tbt
              ((hRouter.experienceFree perceivingConstituents_memInvariant).freezesWithWindowOnClass
                polyDelayedCueMatchClass 1 0)
          nonDecomposable := fun _ ⟨cover, hCover⟩ =>
            hConstFail (cover (true, true)) (hCover (true, true))
          nonFactorized := fun _ ⟨split⟩ => by
            have hFree : PolyExperienceFree split.parallelProduct :=
              split.parallelProduct_experienceFree fun j => hConstFree (split.member j)
            obtain ⟨idx, hFail⟩ := polyDelayedCueMatchTask_freezesWindow_fails
              split.parallelProduct (w := 0) zero_le_1_tbt
              (hFree.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
            exact hFail (split.parallelProduct_meets idx) }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, cueMatchBounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => work8_le_16_tbt }

theorem eighth_bounds :
    (0 : ℚ) < (1 : ℚ) / 8 ∧ (1 : ℚ) / 8 < (1 : ℚ) / 2 ∧ (1 : ℚ) / 8 < 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem four_eighths_eq_half :
    ((1 : ℚ) / 8 + (1 : ℚ) / 8) + ((1 : ℚ) / 8 + (1 : ℚ) / 8) = (1 : ℚ) / 2 := by
  decide +kernel

def delayedCueMatchMet (idx : Bool × Bool)
    (tr : ℕ → (polyDelayedCueMatchClass.world idx).State × PolyAction perceivingPolyInterface) :
    Bool :=
  (tr 4).1.2 &&
    ((tr 3).2.val == if (if idx.2 then idx.1 else !idx.1) then 1 else 0)

private theorem delayedCueMatchMet_eq_true_iff (idx : Bool × Bool)
    (tr : ℕ → (polyDelayedCueMatchClass.world idx).State × PolyAction perceivingPolyInterface) :
    delayedCueMatchMet idx tr = true ↔ polyDelayedCueMatchTask.Goal idx tr := by
  simp only [delayedCueMatchMet, polyDelayedCueMatchTask, Bool.and_eq_true, beq_iff_eq]

private theorem polyWorld_step_heq_local {iface : PolyInterface} {w₁ w₂ : PolyWorld iface}
    (h : w₁ = w₂) : HEq w₁.step w₂.step := by
  cases h
  exact HEq.rfl

private theorem polyDelayedCueMatchClass_world_inj {first second : Bool × Bool}
    (hw : polyDelayedCueMatchClass.world first = polyDelayedCueMatchClass.world second) :
    first = second := by
  rcases first with ⟨s1, q1⟩
  rcases second with ⟨s2, q2⟩
  have hStep :
      (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s1 q1).step =
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s2 q2).step :=
    eq_of_heq (polyWorld_step_heq_local hw)
  cases s1 <;> cases s2
  · cases q1 <;> cases q2
    · rfl
    · exfalso
      have h := congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide +kernel⟩)
      exact Bool.noConfusion h
    · exfalso
      have h := congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide +kernel⟩)
      exact Bool.noConfusion h
    · rfl
  · exfalso
    have h := congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨0, by decide +kernel⟩)
    exact Bool.noConfusion h
  · exfalso
    have h := congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨0, by decide +kernel⟩)
    exact Bool.noConfusion h
  · cases q1 <;> cases q2
    · rfl
    · exfalso
      have h := congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide +kernel⟩)
      exact Bool.noConfusion h
    · exfalso
      have h := congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide +kernel⟩)
      exact Bool.noConfusion h
    · rfl

def trackBDelayedLossSpec :
    PolyExpectedRegretSpec Bool perceivingPolyInterface polyDelayedCueMatchClass where
  dist := skewedBoolDist ((1 : ℚ) / 8) eighth_bounds.1 eighth_bounds.2.2
  regret idx _ tr := if delayedCueMatchMet idx tr then 0 else 1
  regretNonneg idx _ tr := by
    cases delayedCueMatchMet idx tr
    · exact zero_le_one
    · exact le_rfl
  minHorizon := 4
  withinHorizon idx _ hMin tr₁ tr₂ hEq := by
    have h4 := congrArg (fun p => p.1.2) (hEq 4 (le_trans le_rfl hMin))
    have h3 := congrArg (fun p => p.2.val) (hEq 3 (le_trans (by decide : 3 ≤ 4) hMin))
    have hMet : delayedCueMatchMet idx tr₁ = delayedCueMatchMet idx tr₂ := by
      dsimp only [delayedCueMatchMet]
      rw [h4, h3]
    exact congrArg (fun b : Bool => if b then (0 : ℚ) else 1) hMet
  bound := fun _ => (1 : ℚ) / 8
  sameWorld first second hw _ _ _ := by
    have hEq := polyDelayedCueMatchClass_world_inj hw
    subst hEq
    rfl

def trackBExpectedLossSpec : TrackBExpectedRegretSpec Bool perceivingPolyInterface where
  scope := .monolithicTrackB
  family := polyDelayedCueMatchClass
  spec := trackBDelayedLossSpec
  maxHorizon := 4
  maxBytes := cueMatchBounds.maxBytes
  maxEncodeWork := cueMatchBounds.maxEncodeSteps
  maxDecodeWork := cueMatchBounds.maxDecodeSteps
  maxMemoryBytes := cueMatchBounds.maxHeapBytes
  maxWorkPerStep := 16
  cutoff := 1
  freezeWindow := 1
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := true
  publicSolvers :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => perceivingConstAgent0
      within := fun _ _ => perceivingConstWithinCue }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => perceivingConstAgent0
      within := fun _ _ => perceivingConstWithinCue }

def trackBHighProbSpec : TrackBHighProbSpec Bool perceivingPolyInterface where
  scope := .monolithicTrackB
  family := polyDelayedCueMatchClass
  spec := PolyHighProbSpec.ofPolyTask polyDelayedCueMatchTask
    (skewedBoolDist ((1 : ℚ) / 8) eighth_bounds.1 eighth_bounds.2.2)
    ((1 : ℚ) / 8) eighth_bounds.1 eighth_bounds.2.2
  maxBytes := cueMatchBounds.maxBytes
  maxEncodeWork := cueMatchBounds.maxEncodeSteps
  maxDecodeWork := cueMatchBounds.maxDecodeSteps
  maxMemoryBytes := cueMatchBounds.maxHeapBytes
  maxWorkPerStep := 16
  cutoff := 1
  freezeWindow := 1
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => perceivingConstAgent0
      within := fun _ _ => perceivingConstWithinCue }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => perceivingConstAgent0
      within := fun _ _ => perceivingConstWithinCue }

def trackB_expectedLoss_witness : Prop :=
  ∃ candidate : TrackBCandidate Bool perceivingPolyInterface,
    TrackBExpectedRegretStatement trackBExpectedLossSpec candidate

def trackB_highProb_witness : Prop :=
  ∃ candidate : TrackBCandidate Bool perceivingPolyInterface,
    TrackBHighProbStatement trackBHighProbSpec candidate

private def stochasticPerceivingCandidate : TrackBCandidate Bool perceivingPolyInterface where
  seeded := ⟨fun b => if b then perceivingConstAgent0 else polyCueMatchLearner perceivingTwo⟩
  costSite := Unit
  codec b :=
    match b with
    | false => cueMatchBoundedCodec
    | true => unitExactCodec
  actCosted b mem percept :=
    match b with
    | false => chargeWork 8 ((polyCueMatchLearner perceivingTwo).act mem percept)
    | true => chargeWork 8 (perceivingConstAgent0.act mem percept)
  actMatches b mem percept := by
    cases b
    · exact chargeWork_val 8 ((polyCueMatchLearner perceivingTwo).act mem percept)
    · exact chargeWork_val 8 (perceivingConstAgent0.act mem percept)
  stepWork _ κ := 8 * κ ()
  stepWithin b κ mem percept := by
    cases b
    · exact chargeWork_within 8 ((polyCueMatchLearner perceivingTwo).act mem percept) κ
    · exact chargeWork_within 8 (perceivingConstAgent0.act mem percept) κ

private theorem delayedCueMatch_rival_fails
    {Within : PolyAgent perceivingPolyInterface → Prop}
    {publicSolvers : PolyPublicSolverClass perceivingPolyInterface Within}
    {constituents : PolyUncomposedConstituents perceivingPolyInterface}
    {naiveWiring : PolySoundNaiveWiring perceivingPolyInterface Within constituents}
    (hPub : ∀ p, publicSolvers.Admissible p → PolyExperienceFree (publicSolvers.solver p))
    {rival : PolyAgent perceivingPolyInterface}
    (hRiv : IsPolyActiveRival .monolithicTrackB polyDelayedCueMatchClass
      Within 1 1 true publicSolvers constituents naiveWiring rival) :
    PolyDeterministicFails polyDelayedCueMatchTask rival := by
  rcases hRiv with hFree | hReact | ⟨_, hReward⟩ |
      ⟨base, _, t, ht, w, hw, postPolicy, postPolicyLegal, rfl⟩ |
      ⟨p, hp, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
  · exact polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
      (hFree.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
  · exact polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
      (hReact.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
  · exact polyDelayedCueMatchTask_rewardOnly_fails rival hReward
  · exact polyDelayedCueMatchTask_freezesWindow_fails
      (polyFreezeWindowAt t w base postPolicy postPolicyLegal) hw
      ((polyFreezeWindowAt_freezesWithWindowOnClass polyDelayedCueMatchClass t w base
        postPolicy postPolicyLegal).mono_time ht)
  · exact polyDelayedCueMatchTask_freezesWindow_fails (publicSolvers.solver p) (w := 0) (by decide)
      ((hPub p hp).freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
  · exact Frame2Scope.noConfusion hScope
  · exact Frame2Scope.noConfusion hScope
  · exact Frame2Scope.noConfusion hScope

private theorem eighth_mul_bool_le (b : Bool) :
    (1 - (1 : ℚ) / 8) * 0 + (1 : ℚ) / 8 * (if b then (0 : ℚ) else 1) ≤ (1 : ℚ) / 8 := by
  cases b
  · rw [mul_zero, zero_add, ite_eq_right Bool.false_ne_true, mul_one]
  · rw [mul_zero, zero_add, ite_eq_left rfl, mul_zero]; exact eighth_bounds.1.le

private theorem trackBExpectedLoss_joint :
    PolyJointRelabelExpectedRegretInvariant trackBDelayedLossSpec
      stochasticPerceivingCandidate.seeded := by
  intro π σ idx h hMin
  refine le_trans (le_of_eq (skewedBoolDist_expect ((1 : ℚ) / 8)
    eighth_bounds.1 eighth_bounds.2.2 _)) ?_
  dsimp only [trackBDelayedLossSpec, stochasticPerceivingCandidate]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let b0 := delayedCueMatchMet idx
    (fun t =>
      (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (polyDelayedCueMatchClass.world idx)))
        (polyCueMatchLearner perceivingTwo) (polyDelayedCueMatchClass.start idx) t,
       π.invFun (PolyKernel.actionAt
        (permutePolyWorld π (relabelPolyWorld σ (polyDelayedCueMatchClass.world idx)))
        (polyCueMatchLearner perceivingTwo) (polyDelayedCueMatchClass.start idx) t)))
  let b1 := delayedCueMatchMet idx
    (fun t =>
      (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (polyDelayedCueMatchClass.world idx)))
        perceivingConstAgent0 (polyDelayedCueMatchClass.start idx) t,
       π.invFun (PolyKernel.actionAt
        (permutePolyWorld π (relabelPolyWorld σ (polyDelayedCueMatchClass.world idx)))
        perceivingConstAgent0 (polyDelayedCueMatchClass.start idx) t)))
  have hMet : b0 = true :=
    (delayedCueMatchMet_eq_true_iff idx _).mpr
      (polyCueMatchLearner_delayed_joint_solves idx.1 idx.2 π σ)
  have hAux : ∀ x y : Bool, x = true →
      (1 - (1 : ℚ) / 8) * (if x then (0 : ℚ) else 1) +
        (1 : ℚ) / 8 * (if y then (0 : ℚ) else 1) ≤ (1 : ℚ) / 8 := by
    intro x y hx
    subst hx
    exact eighth_mul_bool_le y
  exact hAux b0 b1 hMet

private theorem trackBExpectedLoss_beatsMix {S : Type} (rivalDist : SeedDist S)
    (rival : SeededPolyAgent S perceivingPolyInterface)
    (hMix : ∀ s ∈ rivalDist.support,
      IsPolyActiveRival .monolithicTrackB polyDelayedCueMatchClass
        trackBExpectedLossSpec.Within
        1 1 true trackBExpectedLossSpec.publicSolvers trackBExpectedLossSpec.constituents
        trackBExpectedLossSpec.naiveWiring (rival.agent s)) :
    ¬ PolyMeetsExpectedRegret ((trackBDelayedLossSpec.withDist rivalDist).upTo 4) rival := by
  intro hMet
  rw [polyMeetsExpectedRegret_upTo_iff] at hMet
  have hFF := hMet (false, false) 4 le_rfl le_rfl
  have hFT := hMet (false, true) 4 le_rfl le_rfl
  have hTF := hMet (true, false) 4 le_rfl le_rfl
  have hTT := hMet (true, true) 4 le_rfl le_rfl
  let rAt : Bool × Bool → S → ℚ := fun idx s =>
    (trackBDelayedLossSpec.withDist rivalDist).regret idx 4
      (polyTraceOf (polyDelayedCueMatchClass.world idx) (rival.agent s)
        (polyDelayedCueMatchClass.start idx))
  have hPointwise : ∀ s ∈ rivalDist.support,
      (1 : ℚ) ≤ (rAt (false, false) s + rAt (false, true) s) +
        (rAt (true, false) s + rAt (true, true) s) := by
    intro s hs
    obtain ⟨⟨a, b⟩, hIdxFail⟩ :=
      delayedCueMatch_rival_fails (fun _ _ => ⟨id, fun _ _ => rfl⟩) (hMix s hs)
    have hNonneg : ∀ j, (0 : ℚ) ≤ rAt j s := fun j =>
      trackBDelayedLossSpec.regretNonneg j 4
        (polyTraceOf (polyDelayedCueMatchClass.world j) (rival.agent s)
          (polyDelayedCueMatchClass.start j))
    have hNotMet :
        delayedCueMatchMet (a, b)
          (polyTraceOf (polyDelayedCueMatchClass.world (a, b)) (rival.agent s)
            (polyDelayedCueMatchClass.start (a, b))) = false :=
      Bool.eq_false_iff.mpr fun hT =>
        hIdxFail ((delayedCueMatchMet_eq_true_iff (a, b) _).mp hT)
    have hAtOne : rAt (a, b) s = 1 := by
      dsimp only [rAt, PolyExpectedRegretSpec.withDist, trackBDelayedLossSpec]
      rw [hNotMet]
      rfl
    have h0 := hNonneg (false, false)
    have h1 := hNonneg (false, true)
    have h2 := hNonneg (true, false)
    have h3 := hNonneg (true, true)
    cases a <;> cases b
    · rw [← hAtOne]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right h1) (add_nonneg h2 h3)
    · rw [← hAtOne]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left h0) (add_nonneg h2 h3)
    · rw [← hAtOne]; exact le_add_of_nonneg_of_le (add_nonneg h0 h1) (le_add_of_nonneg_right h3)
    · rw [← hAtOne]; exact le_add_of_nonneg_of_le (add_nonneg h0 h1) (le_add_of_nonneg_left h2)
  have hOneLe : (1 : ℚ) ≤
      ((1 : ℚ) / 8 + (1 : ℚ) / 8) + ((1 : ℚ) / 8 + (1 : ℚ) / 8) := by
    have hE1 : (1 : ℚ) ≤ rivalDist.expect (fun s =>
        (rAt (false, false) s + rAt (false, true) s) +
        (rAt (true, false) s + rAt (true, true) s)) :=
      (rivalDist.expect_const 1).symm.le.trans (rivalDist.expect_mono hPointwise)
    rw [rivalDist.expect_add, rivalDist.expect_add, rivalDist.expect_add] at hE1
    exact hE1.trans (add_le_add (add_le_add hFF hFT) (add_le_add hTF hTT))
  rw [four_eighths_eq_half] at hOneLe
  exact not_lt_of_ge hOneLe half_bounds.2

theorem trackB_expectedLoss_witness_inhabited : trackB_expectedLoss_witness := by
  refine ⟨stochasticPerceivingCandidate, ?_⟩
  exact
    { frame2 :=
        { cutoffPos := trackBExpectedLossSpec.cutoffPos
          beforeHorizon := trackBExpectedLossSpec.beforeHorizon
          horizonActive := trackBExpectedLossSpec.horizonActive
          candidateMeets := trackBExpectedLoss_joint.toMeets
          candidateWithin := fun b => by
            cases b
            · exact ⟨Unit, cueMatchBoundedCodec, le_rfl, le_rfl, le_rfl, le_rfl,
                cueMatchBounds.bytesLeHeap⟩
            · exact perceivingConstWithinCue
          beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
            trackBExpectedLoss_beatsMix rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := trackBExpectedLoss_joint
      codecWithin := fun b => by
        cases b
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, cueMatchBounds.bytesLeHeap⟩
        · exact ⟨Nat.zero_le _, cueMatch_enc_ge_1, cueMatch_dec_ge_1, Nat.zero_le _, le_rfl⟩
      stepWorkWithin := fun _ => work8_le_16_tbt }

private theorem trackBHighProb_joint :
    PolyJointRelabelHighProbInvariant trackBHighProbSpec.spec
      stochasticPerceivingCandidate.seeded := by
  intro π σ idx
  dsimp only [trackBHighProbSpec, PolyHighProbSpec.ofPolyTask, polyDelayedCueMatchClass]
  have hWin : polyDelayedCueMatchTask.Goal idx
      (fun t =>
        (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2)))
          (stochasticPerceivingCandidate.seeded.agent false) (0, false) t,
         π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2)))
          (stochasticPerceivingCandidate.seeded.agent false) (0, false) t))) :=
    polyCueMatchLearner_delayed_joint_solves idx.1 idx.2 π σ
  by_cases hConst : polyDelayedCueMatchTask.Goal idx
      (fun t =>
        (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2)))
          (stochasticPerceivingCandidate.seeded.agent true) (0, false) t,
         π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2)))
          (stochasticPerceivingCandidate.seeded.agent true) (0, false) t)))
  · rw [skewedBoolDist_failProb_none ((1 : ℚ) / 8) eighth_bounds.1 eighth_bounds.2.2 _
      (not_not.mpr hWin) (not_not.mpr hConst)]
    exact le_of_lt eighth_bounds.1
  · rw [skewedBoolDist_failProb_trueOnly ((1 : ℚ) / 8) eighth_bounds.1 eighth_bounds.2.2 _
      (not_not.mpr hWin) hConst]

theorem trackB_highProb_witness_inhabited : trackB_highProb_witness := by
  refine ⟨stochasticPerceivingCandidate, ?_⟩
  exact
    { frame2 :=
        { cutoffPos := trackBHighProbSpec.cutoffPos
          beforeHorizon := trackBHighProbSpec.beforeHorizon
          candidateMeets := trackBHighProb_joint.toMeets
          candidateWithin := fun b => by
            cases b
            · exact ⟨Unit, cueMatchBoundedCodec, le_rfl, le_rfl, le_rfl, le_rfl,
                cueMatchBounds.bytesLeHeap⟩
            · exact perceivingConstWithinCue
          beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet => by
            have hFF := hMet (false, false)
            have hFT := hMet (false, true)
            have hTF := hMet (true, false)
            have hTT := hMet (true, true)
            let failAt : Bool × Bool → _ → Prop := fun idx s =>
              ¬ polyDelayedCueMatchTask.Goal idx
                  (polyTraceOf (polyDelayedCueMatchClass.world idx) (rival.agent s)
                    (polyDelayedCueMatchClass.start idx))
            have hOneLe : (1 : ℚ) ≤
                ((1 : ℚ) / 8 + (1 : ℚ) / 8) + ((1 : ℚ) / 8 + (1 : ℚ) / 8) := by
              calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
                _ ≤ rivalDist.failProb (fun s =>
                      (failAt (false, false) s ∨ failAt (false, true) s) ∨
                      (failAt (true, false) s ∨ failAt (true, true) s)) := by
                      refine rivalDist.failProb_mono fun s hs _ => ?_
                      obtain ⟨⟨a, b⟩, hIdxFail⟩ :=
                        delayedCueMatch_rival_fails (fun _ _ => ⟨id, fun _ _ => rfl⟩) (hMix s hs)
                      cases a <;> cases b
                      · exact Or.inl (Or.inl hIdxFail)
                      · exact Or.inl (Or.inr hIdxFail)
                      · exact Or.inr (Or.inl hIdxFail)
                      · exact Or.inr (Or.inr hIdxFail)
                _ ≤ rivalDist.failProb (fun s => failAt (false, false) s ∨ failAt (false, true) s) +
                    rivalDist.failProb (fun s => failAt (true, false) s ∨ failAt (true, true) s) :=
                      rivalDist.failProb_union_le _ _
                _ ≤ (rivalDist.failProb (failAt (false, false)) +
                      rivalDist.failProb (failAt (false, true))) +
                    (rivalDist.failProb (failAt (true, false)) +
                      rivalDist.failProb (failAt (true, true))) :=
                      add_le_add (rivalDist.failProb_union_le _ _) (rivalDist.failProb_union_le _ _)
                _ ≤ ((1 : ℚ) / 8 + (1 : ℚ) / 8) + ((1 : ℚ) / 8 + (1 : ℚ) / 8) :=
                      add_le_add (add_le_add hFF hFT) (add_le_add hTF hTT)
            rw [four_eighths_eq_half] at hOneLe
            exact not_lt_of_ge hOneLe half_bounds.2
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := trackBHighProb_joint
      codecWithin := fun b => by
        cases b
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, cueMatchBounds.bytesLeHeap⟩
        · exact ⟨Nat.zero_le _, cueMatch_enc_ge_1, cueMatch_dec_ge_1, Nat.zero_le _, le_rfl⟩
      stepWorkWithin := fun _ => work8_le_16_tbt }

end AcornVerif.Targets.TrackBTargets
