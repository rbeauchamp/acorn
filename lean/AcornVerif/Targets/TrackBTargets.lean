module

public import AcornVerif.Targets.RLComparators
public import AcornContractsVerif.Targets.TrackBRung
public import AcornContractsVerif.Targets.TrackBRungWitnesses

@[expose] public section

namespace AcornVerif.Targets.TrackBTargets
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung AcornVerif.Targets.RLComparators

private theorem polyWorld_step_heq_t {iface : PolyInterface} {w₁ w₂ : PolyWorld iface}
    (h : w₁ = w₂) : HEq w₁.step w₂.step := by
  cases h
  rfl

def banditTok0 : SensorWord := ⟨0, 0⟩

def banditTok1 : SensorWord := ⟨0, 1⟩

theorem banditToks_ne : banditTok0 ≠ banditTok1 := by decide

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

def gridRLBanditWorld (idx : Fin 9 × Bool) : PolyWorld polyGridInterface where
  State := ℕ × Bool
  step s a := (s.1 + 1, decide (a.val = idx.1.val))
  percept s :=
    if s.1 ≤ 9 then (if s.2 then banditHit0 else banditQuiet0)
    else if s.1 = 10 then (if idx.2 then banditQuiet1 else banditQuiet0)
    else banditQuiet0

abbrev gridRLBanditClass : PolyWorldClass polyGridInterface where
  Index := Fin 9 × Bool
  world idx := gridRLBanditWorld idx
  start _ := (0, false)

theorem gridRLBanditWorld_inj {i₁ i₂ : Fin 9 × Bool}
    (hw : gridRLBanditWorld i₁ = gridRLBanditWorld i₂) : i₁ = i₂ := by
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

def gridRLBanditTask : PolyTask polyGridInterface where
  family := gridRLBanditClass
  horizon := 12
  Goal idx tr := (tr 11).2.val = idx.1.val ∧ ((tr 12).2.val = idx.1.val ↔ idx.2 = false)
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 11 (by decide), ← hEq 12 le_rfl]
    exact holds
  sameWorld first second hw _ _ holds := by
    have hEq := gridRLBanditWorld_inj hw
    subst hEq
    exact holds

theorem gridRLBanditWorld_state_fst (idx : Fin 9 × Bool)
    (π : ActionPerm polyGridInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel polyGridInterface) (agent : PolyAgent polyGridInterface) : ∀ t : ℕ,
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (gridRLBanditWorld idx)))
      agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (gridRLBanditWorld idx)))
      agent (0, false) t).1 + 1 = t + 1
    rw [gridRLBanditWorld_state_fst idx π σ agent t]

theorem gridRLBanditWorld_raw_state_fst (idx : Fin 9 × Bool)
    (agent : PolyAgent polyGridInterface) : ∀ t : ℕ,
    (PolyKernel.stateAt (gridRLBanditWorld idx) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt (gridRLBanditWorld idx) agent (0, false) t).1 + 1 = t + 1
    rw [gridRLBanditWorld_raw_state_fst idx agent t]

theorem gridRLBanditTask_freezesWindow_fails (rival : PolyAgent polyGridInterface) {w : ℕ}
    (hw : w ≤ 1) (frozen : PolyFreezesWithWindowOnClass gridRLBanditClass rival 1 w) :
    PolyDeterministicFails gridRLBanditTask rival := by
  by_contra hAll
  let a0 := PolyKernel.actionAt (gridRLBanditWorld (⟨0, by decide⟩, false)) rival (0, false) 0
  have ha0Lt : a0.val < 9 :=
    Nat.lt_of_lt_of_eq a0.isLt polyGridInterface_actions
  let arm1 : Fin 9 := ⟨(a0.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
  let arm2 : Fin 9 := ⟨(a0.val + 2) % 9, Nat.mod_lt _ (by decide)⟩
  have hArmNe : arm1.val ≠ arm2.val := by
    change (a0.val + 1) % 9 ≠ (a0.val + 2) % 9
    omega
  have hMet1 : (polyTraceOf (gridRLBanditWorld (arm1, false)) rival (0, false) 11).2.val =
      arm1.val :=
    (Classical.byContradiction fun hNot => hAll ⟨(arm1, false), hNot⟩).1
  have hMet2 : (polyTraceOf (gridRLBanditWorld (arm2, false)) rival (0, false) 11).2.val =
      arm2.val :=
    (Classical.byContradiction fun hNot => hAll ⟨(arm2, false), hNot⟩).1
  have hMem1 :
      PolyKernel.memoryAt (gridRLBanditWorld (arm1, false)) rival (0, false) 1 =
        PolyKernel.memoryAt (gridRLBanditWorld (arm2, false)) rival (0, false) 1 := rfl
  have hPerQuiet : ∀ (arm : Fin 9) (t : ℕ), 10 ≤ t →
      PolyKernel.perceptAt (gridRLBanditWorld (arm, false)) rival (0, false) t = banditQuiet0 := by
    intro arm t ht
    have hFst := gridRLBanditWorld_raw_state_fst (arm, false) rival t
    have hNot9 : ¬ t ≤ 9 := by omega
    change (if (PolyKernel.stateAt (gridRLBanditWorld (arm, false)) rival (0, false) t).1 ≤ 9 then
        (if (PolyKernel.stateAt (gridRLBanditWorld (arm, false)) rival (0, false) t).2 then
          banditHit0 else banditQuiet0)
      else if (PolyKernel.stateAt (gridRLBanditWorld (arm, false)) rival (0, false) t).1 = 10 then
        banditQuiet0 else banditQuiet0) = banditQuiet0
    rw [hFst]
    simp [hNot9]
  have hActEq :
      PolyKernel.actionAt (gridRLBanditWorld (arm1, false)) rival (0, false) 11 =
        PolyKernel.actionAt (gridRLBanditWorld (arm2, false)) rival (0, false) 11 := by
    refine (frozen (arm1, false)).actionAt_eq_of_recent_eq (later := 10) hMem1
      fun k hle hwin => ?_
    rw [hPerQuiet arm1 (1 + k) (by omega), hPerQuiet arm2 (1 + k) (by omega)]
  exact hArmNe (hMet1.symm.trans ((congrArg Fin.val hActEq).trans hMet2))

theorem gridRLBanditTask_rewardOnly_fails (rival : PolyAgent polyGridInterface)
    (blind : PolyRunsAsRewardOnly gridRLBanditClass rival) :
    PolyDeterministicFails gridRLBanditTask rival := by
  by_contra hAll
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  let arm0 : Fin 9 := ⟨0, by decide⟩
  let wF := gridRLBanditWorld (arm0, false)
  let wT := gridRLBanditWorld (arm0, true)
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hPerSignals : ∀ st : ℕ × Bool,
      (wF.percept st).reward = (wT.percept st).reward ∧
      (wF.percept st).available = (wT.percept st).available ∧
      (wF.percept st).signals = (wT.percept st).signals := by
    intro st
    by_cases h9 : st.1 ≤ 9
    · simp only [wF, wT, gridRLBanditWorld, h9, ↓reduceIte, and_self]
    · by_cases h10 : st.1 = 10
      · have hNot10 : ¬ 10 ≤ 9 := by decide
        simp only [wF, wT, gridRLBanditWorld, h10, hNot10, ↓reduceIte, Bool.false_eq_true,
          banditQuiet0, banditQuiet1, banditPercept, and_self]
      · simp only [wF, wT, gridRLBanditWorld, h9, h10, ↓reduceIte, and_self]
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

def gridRLBanditAction (idx : Fin 9) : PolyAction polyGridInterface :=
  ⟨idx.val, by rw [polyGridInterface_actions]; exact idx.isLt⟩

def gridRLBanditLearner : PolyAgent polyGridInterface where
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
    (chooseLegal percept.available (gridRLBanditAction chosenIdx),
      (nextStep, nextBest, nextShift, nextRef))
  legal _ percept := chooseLegal_allowed percept.available _

def gridRLBanditCodec : ExactCodec (Fin 13 × Fin 9 × Bool × Option SensorWord) Unit where
  format :=
    (Format.fin 1 13).pair ((Format.fin 1 9).pair (Format.bool.pair sensorWordFormat.option))
  exact := Format.pair_exact (Format.fin_exact 1 13 (by decide))
    (Format.pair_exact (Format.fin_exact 1 9 (by decide))
      (Format.pair_exact Format.bool_exact (Format.option_exact sensorWordFormat_exact)))
  budget :=
    { maxBytes := 20
      encodeWorkBound := 4
      decodeWorkBound := 4
      memoryBoundBytes := 20 }
  encodedBounded mem := by
    rcases mem with ⟨step, best, flag, tok⟩
    have h1 : ((Format.fin 1 13).encode step).length = 1 := by
      simp [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length]
    have h2 : ((Format.fin 1 9).encode best).length = 1 := by
      simp [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length]
    have h3 : (Format.bool.encode flag).length = 1 := by cases flag <;> rfl
    have h4 : (sensorWordFormat.option.encode tok).length ≤ 17 := by
      cases tok with
      | none => decide
      | some w => simp [Format.option, sensorWordFormat_length]
    simp only [Format.pair, List.length_append, h1, h2, h3]
    omega
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 13).pair
          ((Format.fin 1 9).pair (Format.bool.pair sensorWordFormat.option))).encode mem))))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 13).pair
          ((Format.fin 1 9).pair (Format.bool.pair sensorWordFormat.option))).decode bytes))))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _)))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _)))
  encodeWork κ := κ () + (κ () + (κ () + κ ()))
  decodeWork κ := κ () + (κ () + (κ () + κ ()))
  encodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.charge_within
      (CostedWith.op_within () _ κ)))
  decodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.charge_within
      (CostedWith.op_within () _ κ)))
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

private theorem memoryAt_succ_eq {iface : PolyInterface} (w : PolyWorld iface)
    (a : PolyAgent iface) (s0 : w.State) (t : ℕ) :
    PolyKernel.memoryAt w a s0 (t + 1) =
      (a.act (PolyKernel.memoryAt w a s0 t) (PolyKernel.perceptAt w a s0 t)).2 := rfl

private theorem perceptAt_eq {iface : PolyInterface} (w : PolyWorld iface)
    (a : PolyAgent iface) (s0 : w.State) (t : ℕ) :
    PolyKernel.perceptAt w a s0 t = w.percept (PolyKernel.stateAt w a s0 t) := rfl

private theorem gridRLBanditLearner_act_fst (mem : gridRLBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (gridRLBanditLearner.act mem percept).1 =
      chooseLegal percept.available
        (gridRLBanditAction
          (if h : mem.1.val < 9 then ⟨mem.1.val, h⟩
           else if mem.1.val = 12 ∧ mem.2.2.1 then
             ⟨(mem.2.1.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
           else mem.2.1)) := rfl

private theorem gridRLBanditLearner_act_best (mem : gridRLBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (gridRLBanditLearner.act mem percept).2.2.1 =
      if h : 1 ≤ mem.1.val ∧ mem.1.val ≤ 9 ∧ percept.reward == .one then
        ⟨mem.1.val - 1, by omega⟩
      else mem.2.1 := rfl

private theorem gridRLBanditLearner_act_shift (mem : gridRLBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (gridRLBanditLearner.act mem percept).2.2.2.1 =
      if mem.1.val = 10 then percept.obs.tokens.head? != mem.2.2.2 else mem.2.2.1 := rfl

private theorem gridRLBanditLearner_act_ref (mem : gridRLBanditLearner.Memory)
    (percept : PolyPercept polyGridInterface) :
    (gridRLBanditLearner.act mem percept).2.2.2.2 =
      if mem.1.val = 9 then percept.obs.tokens.head? else mem.2.2.2 := rfl

private theorem gridRLBanditLearner_step (idx : Fin 9 × Bool)
    (π : ActionPerm polyGridInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel polyGridInterface) : ∀ (t : ℕ) (_ht : t ≤ 12),
    (PolyKernel.memoryAt
      (permutePolyWorld π (relabelPolyWorld σ (gridRLBanditWorld idx)))
      gridRLBanditLearner (0, false) t).1 = ⟨t, by omega⟩
  | 0, _ => rfl
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (gridRLBanditWorld idx))
    have ih : (PolyKernel.memoryAt w gridRLBanditLearner (0, false) t).1 = ⟨t, by omega⟩ :=
      gridRLBanditLearner_step idx π σ t (by omega)
    change (if h : (PolyKernel.memoryAt w gridRLBanditLearner (0, false) t).1.val + 1 < 13 then
        ⟨(PolyKernel.memoryAt w gridRLBanditLearner (0, false) t).1.val + 1, h⟩
      else (PolyKernel.memoryAt w gridRLBanditLearner (0, false) t).1) = ⟨t + 1, by omega⟩
    rw [ih]
    simp [show t + 1 < 13 by omega]

theorem gridRLBanditLearner_joint_solves (idx : Fin 9 × Bool)
    (π : ActionPerm polyGridInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel polyGridInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (gridRLBanditWorld idx))
    (π.invFun (PolyKernel.actionAt w gridRLBanditLearner (0, false) 11)).val = idx.1.val ∧
      ((π.invFun (PolyKernel.actionAt w gridRLBanditLearner (0, false) 12)).val = idx.1.val ↔
        idx.2 = false) := by
  let w := permutePolyWorld π (relabelPolyWorld σ (gridRLBanditWorld idx))
  let s0 : w.State := (0, false)
  let idxAct : PolyAction polyGridInterface := gridRLBanditAction idx.1
  let targetAct : PolyAction polyGridInterface := π.toFun idxAct
  have hTargetLt : targetAct.val < 9 :=
    Nat.lt_of_lt_of_eq targetAct.isLt polyGridInterface_actions
  let target : Fin 9 := ⟨targetAct.val, hTargetLt⟩
  have hTargetActEq : gridRLBanditAction target = targetAct := Fin.ext rfl
  have hMask : permuteActionMask π (ActionMask.all polyGridInterface.maxActions) =
      ActionMask.all polyGridInterface.maxActions := permuteActionMask_all π
  have hAvail : ∀ t, (PolyKernel.perceptAt w gridRLBanditLearner s0 t).available =
      ActionMask.all polyGridInterface.maxActions := by
    intro t
    change (permutePolyPercept π (relabelPolyPercept σ
      ((gridRLBanditWorld idx).percept
        (PolyKernel.stateAt w gridRLBanditLearner s0 t)))).available = _
    unfold gridRLBanditWorld
    dsimp only
    split
    · split <;> simp [banditHit0, banditQuiet0, banditPercept, permutePolyPercept,
        relabelPolyPercept, hMask]
    · split
      · cases idx.2 <;> simp [banditQuiet1, banditQuiet0, banditPercept, permutePolyPercept,
          relabelPolyPercept, hMask]
      · simp [banditQuiet0, banditPercept, permutePolyPercept, relabelPolyPercept, hMask]
  have hSweepAct : ∀ (t : ℕ) (ht : t < 9),
      PolyKernel.actionAt w gridRLBanditLearner s0 t = gridRLBanditAction ⟨t, ht⟩ := by
    intro t ht
    have hSt := gridRLBanditLearner_step idx π σ t (by omega)
    refine Eq.trans (gridRLBanditLearner_act_fst
      (PolyKernel.memoryAt w gridRLBanditLearner s0 t)
      (PolyKernel.perceptAt w gridRLBanditLearner s0 t)) ?_
    rw [hAvail t, chooseLegal_all, hSt]
    simp [ht]
  have hHitAt : ∀ (t : ℕ) (ht : t < 9),
      (PolyKernel.stateAt w gridRLBanditLearner s0 (t + 1)).2 =
        decide (t = target.val) := by
    intro t ht
    change decide ((π.invFun (PolyKernel.actionAt w gridRLBanditLearner s0 t)).val = idx.1.val) = _
    rw [hSweepAct t ht]
    have hIff :
        (π.invFun (gridRLBanditAction ⟨t, ht⟩)).val = idx.1.val ↔ t = target.val := by
      constructor
      · intro hVal
        have hFin : π.invFun (gridRLBanditAction ⟨t, ht⟩) = idxAct := Fin.ext hVal
        have hTo := congrArg π.toFun hFin
        rw [π.right_inv] at hTo
        exact congrArg Fin.val hTo
      · intro hEq
        have hActEq : gridRLBanditAction ⟨t, ht⟩ = targetAct := Fin.ext hEq
        rw [hActEq]
        exact congrArg Fin.val (π.left_inv idxAct)
    by_cases h : t = target.val
    · rw [decide_eq_true (hIff.mpr h), decide_eq_true h]
    · rw [decide_eq_false (fun hv => h (hIff.mp hv)), decide_eq_false h]
  have hRewAt : ∀ (t : ℕ), 1 ≤ t → t ≤ 9 →
      ((PolyKernel.perceptAt w gridRLBanditLearner s0 t).reward == .one) =
        decide (t - 1 = target.val) := by
    intro t h1 h9
    have hFst : (PolyKernel.stateAt w gridRLBanditLearner s0 t).1 = t :=
      gridRLBanditWorld_state_fst idx π σ gridRLBanditLearner t
    have hPrevLt : t - 1 < 9 := by omega
    have hSnd : (PolyKernel.stateAt w gridRLBanditLearner s0 t).2 =
        decide (t - 1 = target.val) := by
      have hHit := hHitAt (t - 1) hPrevLt
      have hEqT : t - 1 + 1 = t := by omega
      rwa [hEqT] at hHit
    have hPerEq :
        (PolyKernel.perceptAt w gridRLBanditLearner s0 t).reward =
          (if decide (t - 1 = target.val) then banditHit0 else banditQuiet0).reward := by
      change (permutePolyPercept π (relabelPolyPercept σ
        (if (PolyKernel.stateAt w gridRLBanditLearner s0 t).1 ≤ 9 then
          if (PolyKernel.stateAt w gridRLBanditLearner s0 t).2 then banditHit0 else banditQuiet0
        else _))).reward = _
      rw [hFst, hSnd, ite_eq_left h9]
      cases decide (t - 1 = target.val) <;> rfl
    rw [hPerEq]
    cases decide (t - 1 = target.val)
    · decide
    · decide
  have hBestAfter : ∀ (t : ℕ) (_ht1 : target.val + 2 ≤ t) (_ht2 : t ≤ 12),
      (PolyKernel.memoryAt w gridRLBanditLearner s0 t).2.1 = target := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro h1 h2
      have hStepT : (PolyKernel.memoryAt w gridRLBanditLearner s0 t).1 = ⟨t, by omega⟩ :=
        gridRLBanditLearner_step idx π σ t (by omega)
      rw [memoryAt_succ_eq w gridRLBanditLearner s0 t, gridRLBanditLearner_act_best]
      have hValT : (PolyKernel.memoryAt w gridRLBanditLearner s0 t).1.val = t :=
        congrArg Fin.val hStepT
      by_cases hHit : t = target.val + 1
      · have hLow : 1 ≤ t := by omega
        have hHigh : t ≤ 9 := by have := target.isLt; omega
        have hRew := hRewAt t hLow hHigh
        have hSub : t - 1 = target.val := by omega
        rw [hSub, decide_eq_true rfl] at hRew
        have hCond : 1 ≤ (PolyKernel.memoryAt w gridRLBanditLearner s0 t).1.val ∧
            (PolyKernel.memoryAt w gridRLBanditLearner s0 t).1.val ≤ 9 ∧
            ((PolyKernel.perceptAt w gridRLBanditLearner s0 t).reward == .one) = true := by
          rw [hValT]
          exact ⟨hLow, hHigh, hRew⟩
        rw [dite_eq_left hCond]
        apply Fin.ext
        dsimp only
        rw [hValT]
        exact hSub
      · have hPrev := ih (by omega) (by omega)
        have hNotCond : ¬ (1 ≤ (PolyKernel.memoryAt w gridRLBanditLearner s0 t).1.val ∧
            (PolyKernel.memoryAt w gridRLBanditLearner s0 t).1.val ≤ 9 ∧
            ((PolyKernel.perceptAt w gridRLBanditLearner s0 t).reward == .one) = true) := by
          rw [hValT]
          intro hCond
          have hRew := hRewAt t hCond.1 hCond.2.1
          rw [hCond.2.2] at hRew
          have hSub := of_decide_eq_true hRew.symm
          omega
        rw [dite_eq_right hNotCond]
        exact hPrev
  have hBest11 : (PolyKernel.memoryAt w gridRLBanditLearner s0 11).2.1 = target :=
    hBestAfter 11 (by have := target.isLt; omega) (by decide)
  have hBest12 : (PolyKernel.memoryAt w gridRLBanditLearner s0 12).2.1 = target :=
    hBestAfter 12 (by have := target.isLt; omega) le_rfl
  have hwPer : ∀ st : w.State,
      w.percept st = permutePolyPercept π (relabelPolyPercept σ
        (if st.1 ≤ 9 then (if st.2 then banditHit0 else banditQuiet0)
         else if st.1 = 10 then (if idx.2 then banditQuiet1 else banditQuiet0)
         else banditQuiet0)) := fun _ => rfl
  have hTok9 : (PolyKernel.perceptAt w gridRLBanditLearner s0 9).obs.tokens.head? =
      some (relabelSensorWord σ banditTok0) := by
    have hFst : (PolyKernel.stateAt w gridRLBanditLearner s0 9).1 = 9 :=
      gridRLBanditWorld_state_fst idx π σ gridRLBanditLearner 9
    rw [perceptAt_eq, hwPer, hFst, ite_eq_left (by decide : 9 ≤ 9)]
    cases (PolyKernel.stateAt w gridRLBanditLearner s0 9).2
    · change (relabelTokens σ [banditTok0]).head? = _
      rw [relabelTokens_singleton]; rfl
    · change (relabelTokens σ [banditTok0]).head? = _
      rw [relabelTokens_singleton]; rfl
  have hTok10 : (PolyKernel.perceptAt w gridRLBanditLearner s0 10).obs.tokens.head? =
      some (relabelSensorWord σ (if idx.2 then banditTok1 else banditTok0)) := by
    have hFst : (PolyKernel.stateAt w gridRLBanditLearner s0 10).1 = 10 :=
      gridRLBanditWorld_state_fst idx π σ gridRLBanditLearner 10
    rw [perceptAt_eq, hwPer, hFst,
      ite_eq_right (by decide : ¬ 10 ≤ 9), ite_eq_left rfl]
    cases idx.2
    · change (relabelTokens σ [banditTok0]).head? = _
      rw [relabelTokens_singleton]; rfl
    · change (relabelTokens σ [banditTok1]).head? = _
      rw [relabelTokens_singleton]; rfl
  have hRef10 : (PolyKernel.memoryAt w gridRLBanditLearner s0 10).2.2.2 =
      some (relabelSensorWord σ banditTok0) := by
    have hS9 := gridRLBanditLearner_step idx π σ 9 (by decide)
    rw [memoryAt_succ_eq w gridRLBanditLearner s0 9, gridRLBanditLearner_act_ref,
      congrArg Fin.val hS9, ite_eq_left rfl]
    exact hTok9
  have hShift11 : (PolyKernel.memoryAt w gridRLBanditLearner s0 11).2.2.1 = idx.2 := by
    have hS10 := gridRLBanditLearner_step idx π σ 10 (by decide)
    rw [memoryAt_succ_eq w gridRLBanditLearner s0 10, gridRLBanditLearner_act_shift,
      congrArg Fin.val hS10, ite_eq_left rfl, hTok10, hRef10]
    have hRelNe : relabelSensorWord σ banditTok1 ≠ relabelSensorWord σ banditTok0 :=
      fun hEq => banditToks_ne (relabelSensorWord_injective σ hEq).symm
    cases idx.2
    · simp
    · simp [bne, hRelNe]
  have hShift12 : (PolyKernel.memoryAt w gridRLBanditLearner s0 12).2.2.1 = idx.2 := by
    have hS11 := gridRLBanditLearner_step idx π σ 11 (by decide)
    rw [memoryAt_succ_eq w gridRLBanditLearner s0 11, gridRLBanditLearner_act_shift,
      congrArg Fin.val hS11, ite_eq_right (by decide : 11 ≠ 10)]
    exact hShift11
  have hAct11 : PolyKernel.actionAt w gridRLBanditLearner s0 11 = targetAct := by
    have hS11 := gridRLBanditLearner_step idx π σ 11 (by decide)
    refine Eq.trans (gridRLBanditLearner_act_fst
      (PolyKernel.memoryAt w gridRLBanditLearner s0 11)
      (PolyKernel.perceptAt w gridRLBanditLearner s0 11)) ?_
    rw [hAvail 11, chooseLegal_all, hS11, hBest11]
    exact hTargetActEq
  have hAct12 : PolyKernel.actionAt w gridRLBanditLearner s0 12 =
      if idx.2 then gridRLBanditAction ⟨(target.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
      else targetAct := by
    have hS12 := gridRLBanditLearner_step idx π σ 12 le_rfl
    refine Eq.trans (gridRLBanditLearner_act_fst
      (PolyKernel.memoryAt w gridRLBanditLearner s0 12)
      (PolyKernel.perceptAt w gridRLBanditLearner s0 12)) ?_
    rw [hAvail 12, chooseLegal_all, hS12, hBest12, hShift12]
    cases idx.2
    · exact hTargetActEq
    · rfl
  constructor
  · change (π.invFun (PolyKernel.actionAt w gridRLBanditLearner s0 11)).val = idx.1.val
    rw [hAct11]
    exact congrArg Fin.val (π.left_inv idxAct)
  · change (π.invFun (PolyKernel.actionAt w gridRLBanditLearner s0 12)).val = idx.1.val ↔
      idx.2 = false
    rw [hAct12]
    cases idx.2
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
      exact congrArg Fin.val (π.left_inv idxAct)
    · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
      intro hVal
      have hFin : π.invFun (gridRLBanditAction ⟨(target.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) =
          idxAct := Fin.ext hVal
      have hBack := congrArg π.toFun hFin
      rw [π.right_inv] at hBack
      have hv := congrArg Fin.val hBack
      have hLt := target.isLt
      change (target.val + 1) % 9 = target.val at hv
      omega

def trackBGridRLBanditSpec : TrackBRungSpec Unit polyGridInterface where
  scope := .monolithicTrackB
  task := gridRLBanditTask
  maxBytes := 32
  maxEncodeWork := 4
  maxDecodeWork := 4
  maxMemoryBytes := 32
  maxWorkPerStep := 1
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
      within := fun s _ => polyGridComparator_codecWithin s }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => polyGridComparator (Rng.Xoshiro256.seed 0)
      within := fun _ _ => polyGridComparator_codecWithin _ }

def trackBGridRLBanditCandidate : TrackBCandidate Unit polyGridInterface where
  seeded := ⟨fun _ => gridRLBanditLearner⟩
  costSite := Unit
  codec := fun _ => gridRLBanditCodec
  actCosted := fun _ mem percept => CostedWith.op () (gridRLBanditLearner.act mem percept)
  actMatches := fun _ mem percept => CostedWith.op_val () (gridRLBanditLearner.act mem percept)
  stepWork := fun _ κ => κ ()
  stepWithin := fun _ κ mem percept =>
    CostedWith.op_within () (gridRLBanditLearner.act mem percept) κ

def trackB_gridRL_bandit : Prop :=
  ∃ candidate : TrackBCandidate Unit polyGridInterface,
    TrackBRungStatement trackBGridRLBanditSpec candidate

theorem trackB_gridRL_bandit_inhabited : trackB_gridRL_bandit := by
  refine ⟨trackBGridRLBanditCandidate, ?_⟩
  have hJoint : ∀ idx : Fin 9 × Bool,
      PolyJointRelabelTraceInvariant (gridRLBanditWorld idx) (0, false)
        (gridRLBanditTask.Goal idx) trackBGridRLBanditCandidate.seeded.agent :=
    fun idx π σ _ => gridRLBanditLearner_joint_solves idx π σ
  have hMeets : PolyDeterministicMeets gridRLBanditTask trackBGridRLBanditCandidate.seeded := by
    intro _ idx
    have hId := gridRLBanditLearner_joint_solves idx
      (ActionPerm.id polyGridInterface.maxActions.word.toNat)
      (PolyObsRelabel.id polyGridInterface)
    have hA11 := (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id polyGridInterface) (gridRLBanditWorld idx))
      gridRLBanditLearner (0, false) 11).trans
      (actionAt_relabelPolyWorld_id (gridRLBanditWorld idx) gridRLBanditLearner (0, false) 11)
    have hA12 := (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id polyGridInterface) (gridRLBanditWorld idx))
      gridRLBanditLearner (0, false) 12).trans
      (actionAt_relabelPolyWorld_id (gridRLBanditWorld idx) gridRLBanditLearner (0, false) 12)
    have hIdInv : ∀ x : PolyAction polyGridInterface,
        (ActionPerm.id polyGridInterface.maxActions.word.toNat).invFun x = x := fun _ => rfl
    have hTrAct : ∀ t : ℕ,
        (polyTraceOf (gridRLBanditWorld idx) gridRLBanditLearner (0, false) t).2 =
          PolyKernel.actionAt (gridRLBanditWorld idx) gridRLBanditLearner (0, false) t :=
      fun _ => rfl
    dsimp only at hId
    rw [hIdInv, hIdInv, hA11, hA12] at hId
    dsimp only [gridRLBanditTask, gridRLBanditClass, trackBGridRLBanditCandidate]
    rw [hTrAct 11, hTrAct 12]
    exact hId
  exact
    { frame2 :=
        { cutoffPos := trackBGridRLBanditSpec.cutoffPos
          beforeHorizon := trackBGridRLBanditSpec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨Unit, gridRLBanditCodec, show 20 ≤ 32 by decide, le_rfl, le_rfl,
              show 20 ≤ 32 by decide, le_rfl⟩
          beatsExperienceFree := fun rival free =>
            gridRLBanditTask_freezesWindow_fails rival (w := 0) (by decide)
              (free.freezesWithWindowOnClass gridRLBanditClass 1 0)
          beatsReactive := fun rival react =>
            gridRLBanditTask_freezesWindow_fails rival (w := 0) (by decide)
              (react.freezesWithWindowOnClass gridRLBanditClass 1 0)
          beatsRewardOnly := fun _ rival blind => gridRLBanditTask_rewardOnly_fails rival blind
          beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
            gridRLBanditTask_freezesWindow_fails
              (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
              ((polyFreezeWindowAt_freezesWithWindowOnClass gridRLBanditClass t w rival
                postPolicy postPolicyLegal).mono_time ht)
          beatsPublicSolver := fun stream _ =>
            gridRLBanditTask_freezesWindow_fails (polyGridComparator stream) (w := 0) (by decide)
              (polyGridComparator_freezesWithWindowOnClass gridRLBanditClass stream 1 0)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨show 20 ≤ 32 by decide, le_rfl, le_rfl, show 20 ≤ 32 by decide, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }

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
      simp [h, h']
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']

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

def boolUnitBoolCodec : ExactCodec (Bool × Unit × Bool) Unit where
  format := Format.bool.pair (Format.unit.pair Format.bool)
  exact :=
    Format.pair_exact Format.bool_exact (Format.pair_exact Format.unit_exact Format.bool_exact)
  budget :=
    { maxBytes := 2
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := 2 }
  encodedBounded mem := by
    rcases mem with ⟨b1, ⟨⟩, b2⟩
    cases b1 <;> cases b2 <;> decide
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () ((Format.bool.pair (Format.unit.pair Format.bool)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () ((Format.bool.pair (Format.unit.pair Format.bool)).decode bytes)))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  encodeWork κ := κ () + (κ () + κ ())
  decodeWork κ := κ () + (κ () + κ ())
  encodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  decodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  encodeUnitBound := by decide
  decodeUnitBound := by decide

def trackBCompositionalPerceivingSpec : TrackBRungSpec Unit perceivingPolyInterface where
  scope := .compositional
  task := polyDelayedCueMatchTask
  maxBytes := 19
  maxEncodeWork := 3
  maxDecodeWork := 3
  maxMemoryBytes := 19
  maxWorkPerStep := 2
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
      within := fun _ _ =>
        ⟨Unit, unitExactCodec, by decide, by decide, by decide, by decide, le_rfl⟩ }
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
        ⟨Unit, boolUnitBoolCodec, by decide, by decide, by decide, by decide, le_rfl⟩ }

def trackB_compositional_perceiving : Prop :=
  ∃ candidate : TrackBCandidate Unit perceivingPolyInterface,
    TrackBRungStatement trackBCompositionalPerceivingSpec candidate

private def altConstAgent1 : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (chooseLegal percept.available ⟨1, by decide⟩, ())
  legal _ percept := chooseLegal_allowed percept.available _

theorem trackB_compositional_perceiving_inhabited : trackB_compositional_perceiving := by
  let learner := polyCueMatchLearner perceivingTwo
  let cand : TrackBCandidate Unit perceivingPolyInterface :=
    { seeded := ⟨fun _ => learner⟩
      costSite := Unit
      codec := fun _ => cueMatchMemExactCodec
      actCosted := fun _ mem percept =>
        CostedWith.charge () (CostedWith.op () (learner.act mem percept))
      actMatches := fun _ mem percept =>
        (CostedWith.charge_val () _).trans (CostedWith.op_val () (learner.act mem percept))
      stepWork := fun _ κ => κ () + κ ()
      stepWithin := fun _ κ mem percept =>
        CostedWith.charge_within (CostedWith.op_within () (learner.act mem percept) κ) }
  have hConstFree : ∀ c : perceivingConstituents.ConstituentId,
      PolyExperienceFree (perceivingConstituents.agent c) := by
    intro c
    cases c
    · exact ⟨id, fun _ _ => rfl⟩
    · exact ⟨fun _ => false, fun _ _ => rfl⟩
  have hConstFail : ∀ c : perceivingConstituents.ConstituentId,
      ¬ polyDelayedCueMatchTask.Goal (true, true)
          (polyTraceOf (polyDelayedCueMatchClass.world (true, true))
            (perceivingConstituents.agent c) (polyDelayedCueMatchClass.start (true, true))) := by
    intro c
    cases c
    · intro hMet
      have hState : (PolyKernel.stateAt (polyDelayedCueMatchClass.world (true, true))
          perceivingConstAgent0 (0, false) 4).2 = true := hMet.1
      simp [polyDelayedCueMatchClass, polyDelayedCueMatchWorld, mkTokenPercept,
        PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, perceivingConstAgent0,
        chooseLegal_all] at hState
    · intro hMet
      have hState : (PolyKernel.stateAt (polyDelayedCueMatchClass.world (true, true))
          perceivingOneShotFlipAgent (0, false) 4).2 = true := hMet.1
      simp [polyDelayedCueMatchClass, polyDelayedCueMatchWorld, mkTokenPercept,
        PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, perceivingOneShotFlipAgent,
        chooseLegal_all] at hState
  have hAct0Ne :
      PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
          (perceivingConstituents.agent false) (polyDelayedCueMatchClass.start (true, true)) 0 ≠
        PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
          (perceivingConstituents.agent true) (polyDelayedCueMatchClass.start (true, true)) 0 := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp [perceivingConstituents, polyDelayedCueMatchClass, polyDelayedCueMatchWorld,
      mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
      PolyKernel.stateAt, PolyKernel.loop, perceivingConstAgent0, perceivingOneShotFlipAgent,
      chooseLegal_all] at hVal
  have hAlt1Within : trackBCompositionalPerceivingSpec.Within altConstAgent1 :=
    ⟨Unit, unitExactCodec, by decide, by decide, by decide, by decide, le_rfl⟩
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
    have hL := (loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface)
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
          secret queryIsFirst))
      learner (0, false) 4).trans
      (loop_relabelPolyWorld_id
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
          secret queryIsFirst)
        learner (0, false) 4)
    have hA := (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface)
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
          secret queryIsFirst))
      learner (0, false) 3).trans
      (actionAt_relabelPolyWorld_id
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
          secret queryIsFirst)
        learner (0, false) 3)
    exact ⟨(congrArg (fun p => p.1.2) hL).symm.trans hId.1,
      (congrArg Fin.val hA).symm.trans hId.2⟩
  refine ⟨cand, ?_⟩
  exact
    { frame2 :=
        { cutoffPos := trackBCompositionalPerceivingSpec.cutoffPos
          beforeHorizon := trackBCompositionalPerceivingSpec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨Unit, cueMatchMemExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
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
            ⟨false, true, Bool.noConfusion, (true, true), 0, Nat.zero_le 4, Or.inr hAct0Ne⟩
          naiveWiringCovers := fun _ => by
            refine ⟨(), trivial,
              fun f g hEq => pairToggleWiring_response_congr (hEq false (List.Mem.head _))
                (hEq true (List.Mem.tail _ (List.Mem.head _))),
              false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _), Bool.noConfusion,
              ⟨(true, true), 0, Nat.zero_le 4, Or.inr hAct0Ne⟩, ?_, ?_⟩
            · refine ⟨altConstAgent1, hAlt1Within, (true, true), 0, Nat.zero_le 4, Or.inr ?_⟩
              intro hEq
              have hSubF := polySubstConstituent_self (constituents := perceivingConstituents)
                [false, true] false altConstAgent1 (List.Mem.head _)
              have hSubT := polySubstConstituent_ne (constituents := perceivingConstituents)
                [false, true] (by decide : true ≠ false) altConstAgent1
                (List.Mem.tail _ (List.Mem.head _))
              dsimp only [trackBCompositionalPerceivingSpec, polyDelayedCueMatchTask,
                PolySoundNaiveWiring.wired] at hEq
              rw [hSubF, hSubT] at hEq
              have hVal := congrArg Fin.val hEq
              simp [pairToggleWiring, perceivingConstituents, perceivingConstAgent0,
                altConstAgent1, polyDelayedCueMatchClass, polyDelayedCueMatchWorld,
                mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
                PolyKernel.stateAt, PolyKernel.loop, chooseLegal_all] at hVal
            · refine ⟨altConstAgent1, hAlt1Within, (true, true), 1, by decide, Or.inr ?_⟩
              intro hEq
              have hSubF := polySubstConstituent_ne (constituents := perceivingConstituents)
                [false, true] (by decide : false ≠ true) altConstAgent1 (List.Mem.head _)
              have hSubT := polySubstConstituent_self (constituents := perceivingConstituents)
                [false, true] true altConstAgent1 (List.Mem.tail _ (List.Mem.head _))
              dsimp only [trackBCompositionalPerceivingSpec, polyDelayedCueMatchTask,
                PolySoundNaiveWiring.wired] at hEq
              rw [hSubF, hSubT] at hEq
              have hVal := congrArg Fin.val hEq
              simp [pairToggleWiring, perceivingConstituents, perceivingConstAgent0,
                altConstAgent1, perceivingOneShotFlipAgent, polyDelayedCueMatchClass,
                polyDelayedCueMatchWorld, mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt,
                PolyKernel.perceptAt, PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact,
                chooseLegal_all] at hVal
          constituentsFail := fun _ c => ⟨(true, true), hConstFail c⟩
          naiveWiringFails := fun _ _ _ =>
            polyDelayedCueMatchTask_freezesWindow_fails _ (w := 0) (by decide)
              ((pairToggleWiring_experienceFree (hConstFree false)
                (hConstFree true)).freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
          beatsUncoupledRouter := fun _ rival hRouter =>
            polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
              ((hRouter.experienceFree hConstFree).freezesWithWindowOnClass
                polyDelayedCueMatchClass 1 0)
          nonDecomposable := fun _ ⟨cover, hCover⟩ =>
            hConstFail (cover (true, true)) (hCover (true, true))
          nonFactorized := fun _ ⟨split⟩ => by
            have hFree : PolyExperienceFree split.parallelProduct :=
              split.parallelProduct_experienceFree fun j => hConstFree (split.member j)
            obtain ⟨idx, hFail⟩ := polyDelayedCueMatchTask_freezesWindow_fails
              split.parallelProduct (w := 0) (by decide)
              (hFree.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
            exact hFail (split.parallelProduct_meets idx) }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }

def trackBDelayedRegretSpec :
    PolyExpectedRegretSpec Bool draftPolyInterface
      (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) where
  dist := skewedBoolDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2
  regret := fun _ _ tr => if (tr 6).1.2 then 0 else 1
  regretNonneg := fun _ _ tr => by cases (tr 6).1.2 <;> [exact zero_le_one; exact le_rfl]
  minHorizon := 6
  withinHorizon := fun _ _ hMin _ _ hEq => by rw [hEq 6 hMin]
  bound := fun _ => (1 : ℚ) / 4
  sameWorld := fun first second hw _ _ _ => by
    cases first <;> cases second
    · rfl
    · exfalso
      have hStep : (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false).step =
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true).step :=
        eq_of_heq (polyWorld_step_heq_t hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
      simp [polyDelayedTwoPhaseWorld] at hEval
    · exfalso
      have hStep : (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true).step =
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false).step :=
        eq_of_heq (polyWorld_step_heq_t hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
      simp [polyDelayedTwoPhaseWorld] at hEval
    · rfl

theorem draftConstWithin2 : PolyCodecWithin draftConstPolyAgent 2 2 2 2 :=
  ⟨Unit, unitExactCodec, Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩

def trackBExpectedRegretSpec : TrackBExpectedRegretSpec Bool draftPolyInterface where
  scope := .monolithicTrackB
  family := polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept
  spec := trackBDelayedRegretSpec
  maxHorizon := 6
  maxBytes := 2
  maxEncodeWork := 2
  maxDecodeWork := 2
  maxMemoryBytes := 2
  maxWorkPerStep := 1
  cutoff := 2
  freezeWindow := 1
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := false
  publicSolvers :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ => draftConstWithin2 }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => draftConstPolyAgent
      within := fun _ _ => draftConstWithin2 }

def trackBHighProbSpec : TrackBHighProbSpec Bool draftPolyInterface where
  scope := .monolithicTrackB
  family := polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept
  spec := PolyHighProbSpec.ofPolyTask
    (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept)
    (skewedBoolDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2)
    ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2
  maxBytes := 2
  maxEncodeWork := 2
  maxDecodeWork := 2
  maxMemoryBytes := 2
  maxWorkPerStep := 1
  cutoff := 2
  freezeWindow := 1
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ => draftConstWithin2 }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => draftConstPolyAgent
      within := fun _ _ => draftConstWithin2 }

def trackB_expectedRegret : Prop :=
  ∃ candidate : TrackBCandidate Bool draftPolyInterface,
    TrackBExpectedRegretStatement trackBExpectedRegretSpec candidate

def trackB_highProb : Prop :=
  ∃ candidate : TrackBCandidate Bool draftPolyInterface,
    TrackBHighProbStatement trackBHighProbSpec candidate

private def stochasticDraftCandidate : TrackBCandidate Bool draftPolyInterface where
  seeded := ⟨fun b => if b then draftConstPolyAgent else draftLearner⟩
  costSite := Unit
  codec b :=
    match b with
    | false => boolPairExactCodec
    | true => unitExactCodec
  actCosted b mem percept :=
    match b with
    | false => CostedWith.op () (draftLearner.act mem percept)
    | true => CostedWith.op () (draftConstPolyAgent.act mem percept)
  actMatches b mem percept := by
    cases b
    · exact CostedWith.op_val () (draftLearner.act mem percept)
    · exact CostedWith.op_val () (draftConstPolyAgent.act mem percept)
  stepWork _ κ := κ ()
  stepWithin b κ mem percept := by
    cases b
    · exact CostedWith.op_within () (draftLearner.act mem percept) κ
    · exact CostedWith.op_within () (draftConstPolyAgent.act mem percept) κ

private theorem delayedTwoPhase_rival_fails
    {rival : PolyAgent draftPolyInterface}
    (hRiv : IsPolyActiveRival .monolithicTrackB
      (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept)
      (fun a => PolyCodecWithin a 2 2 2 2) 2 1 false
      trackBExpectedRegretSpec.publicSolvers trackBExpectedRegretSpec.constituents
      trackBExpectedRegretSpec.naiveWiring rival) :
    PolyDeterministicFails
      (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) rival := by
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ |
      ⟨base, _, t, ht, w, hw, postPolicy, postPolicyLegal, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
      (w := 0) (by decide)
      (hFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
      (w := 0) (by decide)
      (hReact.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  · exact Bool.noConfusion hFalse
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
      (polyFreezeWindowAt t w base postPolicy postPolicyLegal) hw
      ((polyFreezeWindowAt_freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) t w base
        postPolicy postPolicyLegal).mono_time ht)
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
      draftConstPolyAgent (w := 0) (by decide)
      (hConstFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  · exact Frame2Scope.noConfusion hScope
  · exact Frame2Scope.noConfusion hScope
  · exact Frame2Scope.noConfusion hScope

private theorem quarter_mul_bool_le (b : Bool) :
    (1 - (1 : ℚ) / 4) * 0 + (1 : ℚ) / 4 * (if b then (0 : ℚ) else 1) ≤ (1 : ℚ) / 4 := by
  cases b <;> simp

private theorem trackBExpectedRegret_joint :
    PolyJointRelabelExpectedRegretInvariant trackBDelayedRegretSpec
      stochasticDraftCandidate.seeded := by
  intro π σ secret h hMin
  dsimp only [trackBDelayedRegretSpec, polyDelayedTwoPhaseClass]
  rw [skewedBoolDist_expect]
  dsimp only [stochasticDraftCandidate]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [draftLearner_delayed_joint_solves π σ secret]
  exact quarter_mul_bool_le _

private theorem trackBExpectedRegret_beatsMix {S : Type} (rivalDist : SeedDist S)
    (rival : SeededPolyAgent S draftPolyInterface)
    (hMix : ∀ s ∈ rivalDist.support,
      IsPolyActiveRival .monolithicTrackB
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept)
        (fun a => PolyCodecWithin a 2 2 2 2) 2 1 false
        trackBExpectedRegretSpec.publicSolvers trackBExpectedRegretSpec.constituents
        trackBExpectedRegretSpec.naiveWiring (rival.agent s)) :
    ¬ PolyMeetsExpectedRegret ((trackBDelayedRegretSpec.withDist rivalDist).upTo 6) rival := by
  intro hMet
  rw [polyMeetsExpectedRegret_upTo_iff] at hMet
  have hF := hMet false 6 le_rfl le_rfl
  have hT := hMet true 6 le_rfl le_rfl
  let rF : S → ℚ := fun s =>
    (trackBDelayedRegretSpec.withDist rivalDist).regret false 6
      (polyTraceOf ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world false)
        (rival.agent s)
        ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start false))
  let rT : S → ℚ := fun s =>
    (trackBDelayedRegretSpec.withDist rivalDist).regret true 6
      (polyTraceOf ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world true)
        (rival.agent s)
        ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start true))
  have hPointwise : ∀ s ∈ rivalDist.support, (1 : ℚ) ≤ rF s + rT s := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := delayedTwoPhase_rival_fails (hMix s hs)
    dsimp only [rF, rT, PolyExpectedRegretSpec.withDist, trackBDelayedRegretSpec]
    dsimp only [polyDelayedTwoPhaseHitTask] at hIdxFail
    cases idx
    · have hN : (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world false)
          (rival.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start false) 6).1.2 =
          false := Bool.eq_false_iff.mpr hIdxFail
      rw [hN]
      cases (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world true)
          (rival.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start true) 6).1.2 <;>
        simp [zero_le_one]
    · have hN : (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world true)
          (rival.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start true) 6).1.2 =
          false := Bool.eq_false_iff.mpr hIdxFail
      rw [hN]
      cases (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world false)
          (rival.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start false) 6).1.2 <;>
        simp [zero_le_one]
  have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := by
    calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
      _ ≤ rivalDist.expect (fun s => rF s + rT s) := rivalDist.expect_mono hPointwise
      _ = rivalDist.expect rF + rivalDist.expect rT := rivalDist.expect_add rF rT
      _ ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := add_le_add hF hT
  rw [quarter_add_quarter] at hOneLe
  exact not_lt_of_ge hOneLe half_bounds.2

theorem trackB_expectedRegret_inhabited : trackB_expectedRegret := by
  refine ⟨stochasticDraftCandidate, ?_⟩
  exact
    { frame2 :=
        { cutoffPos := trackBExpectedRegretSpec.cutoffPos
          beforeHorizon := trackBExpectedRegretSpec.beforeHorizon
          horizonActive := trackBExpectedRegretSpec.horizonActive
          candidateMeets := trackBExpectedRegret_joint.toMeets
          candidateWithin := fun b => by
            cases b
            · exact ⟨Unit, boolPairExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
            · exact draftConstWithin2
          beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
            trackBExpectedRegret_beatsMix rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := trackBExpectedRegret_joint
      codecWithin := fun b => by
        cases b
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
        · exact ⟨Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }

private theorem trackBHighProb_joint :
    PolyJointRelabelHighProbInvariant trackBHighProbSpec.spec
      stochasticDraftCandidate.seeded := by
  intro π σ secret
  let w := permutePolyWorld π (relabelPolyWorld σ
    (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
  have hState : ∀ a : PolyAgent draftPolyInterface,
      (polyTraceOf w a (0, false) 6).1 = PolyKernel.stateAt w a (0, false) 6 := fun _ => rfl
  dsimp only [trackBHighProbSpec, PolyHighProbSpec.ofPolyTask, polyDelayedTwoPhaseHitTask,
    polyDelayedTwoPhaseClass]
  have hWin : (polyTraceOf w (stochasticDraftCandidate.seeded.agent false) (0, false) 6).1.2 =
      true := by
    change (polyTraceOf w draftLearner (0, false) 6).1.2 = true
    rw [hState draftLearner]
    exact draftLearner_delayed_joint_solves π σ secret
  by_cases hConst :
      (polyTraceOf w (stochasticDraftCandidate.seeded.agent true) (0, false) 6).1.2 = true
  · rw [skewedBoolDist_failProb_none ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 _
      (not_not.mpr hWin) (not_not.mpr hConst)]
    exact le_of_lt quarter_bounds.1
  · rw [skewedBoolDist_failProb_trueOnly ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 _
      (not_not.mpr hWin) hConst]

theorem trackB_highProb_inhabited : trackB_highProb := by
  refine ⟨stochasticDraftCandidate, ?_⟩
  exact
    { frame2 :=
        { cutoffPos := trackBHighProbSpec.cutoffPos
          beforeHorizon := trackBHighProbSpec.beforeHorizon
          candidateMeets := trackBHighProb_joint.toMeets
          candidateWithin := fun b => by
            cases b
            · exact ⟨Unit, boolPairExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
            · exact draftConstWithin2
          beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet => by
            have hF := hMet false
            have hT := hMet true
            have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := by
              calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
                _ ≤ rivalDist.failProb (fun s =>
                      ¬ (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept).Goal false
                          (polyTraceOf
                            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false)
                            (rival.agent s) (0, false)) ∨
                      ¬ (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept).Goal true
                          (polyTraceOf
                            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true)
                            (rival.agent s) (0, false))) := by
                      refine rivalDist.failProb_mono fun s hs _ => ?_
                      obtain ⟨idx, hIdxFail⟩ := delayedTwoPhase_rival_fails (hMix s hs)
                      cases idx
                      · exact Or.inl hIdxFail
                      · exact Or.inr hIdxFail
                _ ≤ rivalDist.failProb (fun s =>
                      ¬ (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept).Goal false
                          (polyTraceOf
                            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false)
                            (rival.agent s) (0, false))) +
                    rivalDist.failProb (fun s =>
                      ¬ (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept).Goal true
                          (polyTraceOf
                            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true)
                            (rival.agent s) (0, false))) :=
                      rivalDist.failProb_union_le _ _
                _ ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := add_le_add hF hT
            rw [quarter_add_quarter] at hOneLe
            exact not_lt_of_ge hOneLe half_bounds.2
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := trackBHighProb_joint
      codecWithin := fun b => by
        cases b
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
        · exact ⟨Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }

end AcornVerif.Targets.TrackBTargets
