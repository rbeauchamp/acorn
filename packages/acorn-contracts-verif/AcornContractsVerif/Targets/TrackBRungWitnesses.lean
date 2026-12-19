module

public import AcornContractsVerif.Targets.TrackBRung

@[expose] public section

namespace AcornVerif.Targets.TrackBRung
open Acorn Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.CompositionLaws

private theorem polyWorld_step_heq {iface : PolyInterface} {w₁ w₂ : PolyWorld iface} (h : w₁ = w₂) :
    HEq w₁.step w₂.step := by
  cases h
  rfl

private theorem polyLoop_0 {iface : PolyInterface} (w : PolyWorld iface) (a : PolyAgent iface)
    (s : w.State) : PolyKernel.loop w a s 0 = (s, a.initial) := rfl

private theorem polyLoop_step {iface : PolyInterface} {w : PolyWorld iface} {a : PolyAgent iface}
    {s : w.State} {t : ℕ} {p q : w.State × a.Memory}
    (hPrev : PolyKernel.loop w a s t = p) (hStep : PolyKernel.interact w a p = q) :
    PolyKernel.loop w a s (t + 1) = q :=
  (congrArg (PolyKernel.interact w a) hPrev).trans hStep

private theorem polyStateAt_step {iface : PolyInterface} (w : PolyWorld iface)
    (a : PolyAgent iface) (s : w.State) (t : ℕ) :
    PolyKernel.stateAt w a s (t + 1) =
      w.step (PolyKernel.stateAt w a s t) (PolyKernel.actionAt w a s t) := rfl

private theorem polyMemoryAt_step {iface : PolyInterface} (w : PolyWorld iface)
    (a : PolyAgent iface) (s : w.State) (t : ℕ) :
    PolyKernel.memoryAt w a s (t + 1) =
      (a.act (PolyKernel.memoryAt w a s t) (PolyKernel.perceptAt w a s t)).2 := rfl

private theorem polyActionAt_of_loop {iface : PolyInterface} {w : PolyWorld iface}
    {a : PolyAgent iface} {s : w.State} {t : ℕ} {st : w.State} {mem : a.Memory}
    (h : PolyKernel.loop w a s t = (st, mem)) :
    PolyKernel.actionAt w a s t = (a.act mem (w.percept st)).1 := by
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [h]

private theorem actionPerm_two_cases {n : ℕ} (h0 : 0 < n) (h1 : 1 < n) (hn : n = 2)
    (π : ActionPerm n) :
    ((π.invFun ⟨0, h0⟩).val = 0 ∧ (π.invFun ⟨1, h1⟩).val = 1) ∨
    ((π.invFun ⟨0, h0⟩).val = 1 ∧ (π.invFun ⟨1, h1⟩).val = 0) := by
  have hNe : (π.invFun ⟨0, h0⟩).val ≠ (π.invFun ⟨1, h1⟩).val := fun h => by
    have hEq := congrArg π.toFun (Fin.ext h)
    rw [π.right_inv, π.right_inv] at hEq
    exact Nat.zero_ne_one (congrArg Fin.val hEq)
  have hLt0 : (π.invFun ⟨0, h0⟩).val < 2 := hn ▸ (π.invFun ⟨0, h0⟩).isLt
  have hLt1 : (π.invFun ⟨1, h1⟩).val < 2 := hn ▸ (π.invFun ⟨1, h1⟩).isLt
  match hV0 : (π.invFun ⟨0, h0⟩).val, hLt0, hV1 : (π.invFun ⟨1, h1⟩).val, hLt1 with
  | 0, _, 1, _ => exact Or.inl ⟨rfl, rfl⟩
  | 1, _, 0, _ => exact Or.inr ⟨rfl, rfl⟩
  | 0, _, 0, _ => exact False.elim (hNe (hV0.trans hV1.symm))
  | 1, _, 1, _ => exact False.elim (hNe (hV0.trans hV1.symm))
  | _ + 2, h, _, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
  | _, _, _ + 2, h => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))

private theorem if_one_zero_beq_one (b : Bool) :
    ((if b then Binary32.one else Binary32.zero) == Binary32.one) = b := by
  cases b <;> decide

def polyTwoPhaseHitTask {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyTask iface where
  family := polyTwoPhaseClass quiet hit
  horizon := 6
  Goal _ tr := (tr 5).1.2 = true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 5 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    cases first <;> cases second
    · exact holds
    · have hStep : (polyTwoPhaseWorld quiet hit false).step =
          (polyTwoPhaseWorld quiet hit true).step := eq_of_heq (polyWorld_step_heq hw)
      exact Bool.noConfusion (congrArg Prod.snd
        (congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩))
    · have hStep : (polyTwoPhaseWorld quiet hit true).step =
          (polyTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq hw)
      exact Bool.noConfusion (congrArg Prod.snd
        (congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩))
    · exact holds

theorem polyTwoPhaseHitTask_freezes_fails {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (rival : PolyAgent iface) (frozen : PolyFreezesOnClass (polyTwoPhaseClass quiet hit) rival 2) :
    PolyDeterministicFails (polyTwoPhaseHitTask quiet hit) rival := by
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨true, hNe⟩
  obtain ⟨advance, law⟩ := frozen false
  have hEq2 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyTwoPhase_step2_eq quiet hit rival)
  have lawT : ∀ (later : ℕ) (percept : PolyPercept iface),
      (rival.act (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later)
          percept).2 =
        advance (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later) := by
    rw [← hEq2]
    exact law
  have hm4F : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    (PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq law _ _ 2)
  have hm4T : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    ((PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 2)).trans (by rw [← hEq2])
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hAct4 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F, hS4T, hm4F, hm4T]
    rfl
  have hStepF : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val =
        0) := by
    change ((polyTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)).2 = _
    rw [hS4F]
    rfl
  have hStepT : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4).val =
        1) := by
    change ((polyTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)).2 = _
    rw [hS4T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct4] at hTrue
  have h0 : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val = 0 :=
    of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val = 1 :=
    of_decide_eq_true hTrue
  exact Nat.zero_ne_one (h0.symm.trans h1)

theorem polyTwoPhaseHitTask_reactive_fails {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (rival : PolyAgent iface) (react : PolyReactive rival) :
    PolyDeterministicFails (polyTwoPhaseHitTask quiet hit) rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨true, hNe⟩
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hActF : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      rule quiet := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F]
    exact hRule _ quiet
  have hActT : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      rule quiet := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4T]
    exact hRule _ quiet
  have hStepF : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      decide ((rule quiet).val = 0) := by
    change ((polyTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)).2 = _
    rw [hS4F, hActF]
    rfl
  have hStepT : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      decide ((rule quiet).val = 1) := by
    change ((polyTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)).2 = _
    rw [hS4T, hActT]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT] at hTrue
  have h0 : (rule quiet).val = 0 := of_decide_eq_true hFalse
  have h1 : (rule quiet).val = 1 := of_decide_eq_true hTrue
  exact Nat.zero_ne_one (h0.symm.trans h1)

def draftPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

def draftQuietPercept : PolyPercept draftPolyInterface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all draftPolyInterface.maxActions
  reward := .zero
  signals := #v[]

def draftHitPercept : PolyPercept draftPolyInterface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all draftPolyInterface.maxActions
  reward := .one
  signals := #v[]

def draftIsHit (percept : PolyPercept draftPolyInterface) : Bool :=
  percept.reward == .one

def draftConstPolyAgent : PolyAgent draftPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (percept.available.firstLegal, ())
  legal _ percept := percept.available.firstLegal_allowed

theorem draftTwo : 2 ≤ draftPolyInterface.maxActions.word.toNat := by decide

def draftLearner : PolyAgent draftPolyInterface :=
  polyTwoBitLearner draftTwo draftIsHit

def unitExactCodec : ExactCodec Unit Unit where
  format := Format.unit
  exact := Format.unit_exact
  budget :=
    { maxBytes := 0
      encodeWorkBound := 1
      decodeWorkBound := 1
      memoryBoundBytes := 0 }
  encodedBounded u := by
    cases u
    decide
  encodeCosted u := CostedWith.op () (Format.unit.encode u)
  decodeCosted bytes := CostedWith.op () (Format.unit.decode bytes)
  encodeMatches u := CostedWith.op_val () (Format.unit.encode u)
  decodeMatches bytes := CostedWith.op_val () (Format.unit.decode bytes)
  encodeWork κ := κ ()
  decodeWork κ := κ ()
  encodeWithin κ u := CostedWith.op_within () (Format.unit.encode u) κ
  decodeWithin κ bytes := CostedWith.op_within () (Format.unit.decode bytes) κ
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

def boolPairExactCodec : ExactCodec (Bool × Bool) Unit where
  format := Format.bool.pair Format.bool
  exact := Format.pair_exact Format.bool_exact Format.bool_exact
  budget :=
    { maxBytes := 2
      encodeWorkBound := 2
      decodeWorkBound := 2
      memoryBoundBytes := 2 }
  encodedBounded pair := by
    cases pair with
    | mk b1 b2 =>
      change ((Format.bool.pair Format.bool).encode (b1, b2)).length ≤ 2
      cases b1 <;> cases b2 <;> decide
  encodeCosted pair :=
    CostedWith.charge () (CostedWith.op () ((Format.bool.pair Format.bool).encode pair))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.op () ((Format.bool.pair Format.bool).decode bytes))
  encodeMatches pair :=
    (CostedWith.charge_val () _).trans (CostedWith.op_val () _)
  decodeMatches bytes :=
    (CostedWith.charge_val () _).trans (CostedWith.op_val () _)
  encodeWork κ := κ () + κ ()
  decodeWork κ := κ () + κ ()
  encodeWithin κ pair :=
    CostedWith.charge_within (CostedWith.op_within () _ κ)
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.op_within () _ κ)
  encodeUnitBound := by decide
  decodeUnitBound := by decide

private theorem draftLearner_act (mem : Bool × Bool) (p : PolyPercept draftPolyInterface)
    (hAvail : p.available = ActionMask.all draftPolyInterface.maxActions) :
    draftLearner.act mem p =
      (polyBitAct draftTwo mem.2,
        (!mem.1, if mem.1 then (if p.reward == .one then mem.2 else !mem.2) else mem.2)) := by
  unfold draftLearner polyTwoBitLearner draftIsHit
  dsimp only
  rw [hAvail, ActionMask.all_legal]
  simp only [↓reduceIte]

private theorem draft_twoAction_finish
    (π : ActionPerm draftPolyInterface.maxActions.word.toNat) (secret : Bool) :
    let a1 : PolyAction draftPolyInterface := polyBitAct draftTwo true
    decide ((π.invFun (polyBitAct draftTwo
      (decide ((π.invFun a1).val = if secret then 1 else 0)))).val =
      if secret then 1 else 0) = true := by
  intro a1
  have h0 : 0 < draftPolyInterface.maxActions.word.toNat := draftPolyInterface.maxActions.positive
  have h1 : 1 < draftPolyInterface.maxActions.word.toNat := draftTwo
  rcases actionPerm_two_cases h0 h1 rfl π with ⟨h0v, h1v⟩ | ⟨h0v, h1v⟩
  · cases secret
    · have hb : decide ((π.invFun a1).val = 0) = false := by
        change decide ((π.invFun ⟨1, h1⟩).val = 0) = false; rw [h1v]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show decide ((π.invFun (polyBitAct draftTwo true)).val = 0) = false from hb]
      change decide ((π.invFun ⟨0, h0⟩).val = 0) = true; rw [h0v]; rfl
    · have hb : decide ((π.invFun a1).val = 1) = true := by
        change decide ((π.invFun ⟨1, h1⟩).val = 1) = true; rw [h1v]; rfl
      simp only [↓reduceIte]
      rw [show decide ((π.invFun (polyBitAct draftTwo true)).val = 1) = true from hb]
      change decide ((π.invFun ⟨1, h1⟩).val = 1) = true; rw [h1v]; rfl
  · cases secret
    · have hb : decide ((π.invFun a1).val = 0) = true := by
        change decide ((π.invFun ⟨1, h1⟩).val = 0) = true; rw [h1v]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show decide ((π.invFun (polyBitAct draftTwo true)).val = 0) = true from hb]
      change decide ((π.invFun ⟨1, h1⟩).val = 0) = true; rw [h1v]; rfl
    · have hb : decide ((π.invFun a1).val = 1) = false := by
        change decide ((π.invFun ⟨1, h1⟩).val = 1) = false; rw [h1v]; rfl
      simp only [↓reduceIte]
      rw [show decide ((π.invFun (polyBitAct draftTwo true)).val = 1) = false from hb]
      change decide ((π.invFun ⟨0, h0⟩).val = 1) = true; rw [h0v]; rfl

private theorem draftStep_eq (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) (st : ℕ × Bool) (mem : Bool × Bool) :
    PolyKernel.interact
        (permutePolyWorld π (relabelPolyWorld σ
          (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
        draftLearner (st, mem) =
      (if st.1 = 2 ∨ st.1 = 4 then
          (st.1 + 1, decide ((π.invFun (polyBitAct draftTwo mem.2)).val =
            if secret then 1 else 0))
        else (st.1 + 1, false),
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
  have hAct : draftLearner.act mem
      (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept))) =
      (polyBitAct draftTwo mem.2,
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
    have hAv : (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept))).available =
        ActionMask.all draftPolyInterface.maxActions := by
      cases st.2 <;> exact permuteActionMask_all π
    have hRew : ((permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept))).reward == .one) = st.2 := by
      change ((if st.2 then draftHitPercept else draftQuietPercept).reward == .one) = st.2
      cases st.2 <;> decide
    rw [draftLearner_act mem _ hAv, hRew]
  unfold PolyKernel.interact
  change ((permutePolyWorld π (relabelPolyWorld σ
      (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))).step st
      (draftLearner.act mem (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept)))).1,
      (draftLearner.act mem (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept)))).2) = _
  rw [hAct]
  rfl

theorem draftLearner_joint_solves (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) :
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ
        (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 5).2 = true := by
  let w := permutePolyWorld π (relabelPolyWorld σ
    (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
  let a1 : PolyAction draftPolyInterface := polyBitAct draftTwo true
  let b : Bool := decide ((π.invFun a1).val = if secret then 1 else 0)
  have h1 : PolyKernel.loop w draftLearner (0, false) 1 = ((1, false), (true, false)) :=
    polyLoop_step (t := 0) (polyLoop_0 w draftLearner (0, false))
      (draftStep_eq π σ secret (0, false) (false, false))
  have h2 : PolyKernel.loop w draftLearner (0, false) 2 = ((2, false), (false, true)) :=
    polyLoop_step (t := 1) h1 (draftStep_eq π σ secret (1, false) (true, false))
  have h3 : PolyKernel.loop w draftLearner (0, false) 3 = ((3, b), (true, true)) :=
    polyLoop_step (t := 2) h2 (draftStep_eq π σ secret (2, false) (false, true))
  have h4 : PolyKernel.loop w draftLearner (0, false) 4 = ((4, false), (false, b)) :=
    polyLoop_step (t := 3) h3 ((draftStep_eq π σ secret (3, b) (true, true)).trans (by
      cases b <;> rfl))
  have h5 : (PolyKernel.loop w draftLearner (0, false) 5).1.2 =
      decide ((π.invFun (polyBitAct draftTwo b)).val = if secret then 1 else 0) :=
    congrArg (fun p : (ℕ × Bool) × (Bool × Bool) => p.1.2)
      (polyLoop_step (t := 4) h4 (draftStep_eq π σ secret (4, false) (false, b)))
  exact h5.trans (draft_twoAction_finish π secret)

def polyDelayedTwoPhaseWorld {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (secret : Bool) : PolyWorld iface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 2 ∨ state.1 = 5 then
      (state.1 + 1, decide (action.val = if secret then 1 else 0))
    else
      (state.1 + 1, false)
  percept state := if state.2 then hit else quiet

def polyDelayedTwoPhaseClass {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyWorldClass iface where
  Index := Bool
  world := polyDelayedTwoPhaseWorld quiet hit
  start _ := (0, false)

def polyDelayedTwoPhaseHitTask {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyTask iface where
  family := polyDelayedTwoPhaseClass quiet hit
  horizon := 6
  Goal _ tr := (tr 6).1.2 = true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 6 le_rfl]
    exact holds
  sameWorld first second hw _ trace holds := by
    cases first <;> cases second
    · exact holds
    · have hStep : (polyDelayedTwoPhaseWorld quiet hit false).step =
          (polyDelayedTwoPhaseWorld quiet hit true).step := eq_of_heq (polyWorld_step_heq hw)
      exact Bool.noConfusion (congrArg Prod.snd
        (congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩))
    · have hStep : (polyDelayedTwoPhaseWorld quiet hit true).step =
          (polyDelayedTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq hw)
      exact Bool.noConfusion (congrArg Prod.snd
        (congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩))
    · exact holds

private theorem polyDelayedTwoPhase_state_step {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (secret : Bool) (agent : PolyAgent iface) :
    ∀ t, (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := polyDelayedTwoPhase_state_step quiet hit secret agent t
    set st := PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) t
    set act := PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) t
    change (if st.1 = 2 ∨ st.1 = 5 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)).1 = t + 1
    by_cases hc : st.1 = 2 ∨ st.1 = 5
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih

private theorem polyDelayedTwoPhase_step2_eq {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (agent : PolyAgent iface) :
    PolyKernel.loop (polyDelayedTwoPhaseWorld quiet hit false) agent (0, false) 2 =
      PolyKernel.loop (polyDelayedTwoPhaseWorld quiet hit true) agent (0, false) 2 := rfl

private theorem polyDelayedTwoPhaseWorld_step_other {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (secret : Bool) (st : ℕ × Bool)
    (act : PolyAction iface) (h2 : st.1 ≠ 2) (h5 : st.1 ≠ 5) :
    (polyDelayedTwoPhaseWorld quiet hit secret).step st act = (st.1 + 1, false) := by
  simp only [polyDelayedTwoPhaseWorld, h2, h5, or_self, ↓reduceIte]

private theorem polyDelayedTwoPhase_state45 {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (secret : Bool) (agent : PolyAgent iface) :
    PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 4 =
        (4, false) ∧
      PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 5 =
        (5, false) := by
  have h3 := polyDelayedTwoPhase_state_step quiet hit secret agent 3
  have h4 := polyDelayedTwoPhase_state_step quiet hit secret agent 4
  let w := polyDelayedTwoPhaseWorld quiet hit secret
  have hS3 : w.step (PolyKernel.stateAt w agent (0, false) 3)
      (PolyKernel.actionAt w agent (0, false) 3) = (4, false) :=
    (polyDelayedTwoPhaseWorld_step_other quiet hit secret _ _
      (by rw [h3]; decide) (by rw [h3]; decide)).trans (by rw [h3])
  have hS4 : w.step (PolyKernel.stateAt w agent (0, false) 4)
      (PolyKernel.actionAt w agent (0, false) 4) = (5, false) :=
    (polyDelayedTwoPhaseWorld_step_other quiet hit secret _ _
      (by rw [h4]; decide) (by rw [h4]; decide)).trans (by rw [h4])
  exact ⟨(polyStateAt_step w agent (0, false) 3).trans hS3,
    (polyStateAt_step w agent (0, false) 4).trans hS4⟩

theorem polyDelayedTwoPhaseHitTask_freezesWindow_fails {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (rival : PolyAgent iface) {w : ℕ} (hw : w ≤ 1)
    (frozen : PolyFreezesWithWindowOnClass (polyDelayedTwoPhaseClass quiet hit) rival 2 w) :
    PolyDeterministicFails (polyDelayedTwoPhaseHitTask quiet hit) rival := by
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 6).2 = true := Classical.byContradiction fun hNe => hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival
      (0, false) 6).2 = true := Classical.byContradiction fun hNe => hAll ⟨true, hNe⟩
  have hEq2 : PolyKernel.memoryAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyDelayedTwoPhase_step2_eq quiet hit rival)
  have hS4F := (polyDelayedTwoPhase_state45 quiet hit false rival).1
  have hS5F := (polyDelayedTwoPhase_state45 quiet hit false rival).2
  have hS4T := (polyDelayedTwoPhase_state45 quiet hit true rival).1
  have hS5T := (polyDelayedTwoPhase_state45 quiet hit true rival).2
  have hAct5 : PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5 =
      PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5 := by
    refine (frozen false).actionAt_eq_of_recent_eq (later := 3) hEq2 fun k hle hwin => ?_
    have h2 : 2 ≤ k := Nat.le_of_succ_le_succ (Nat.le_trans hwin (Nat.add_le_add_left hw k))
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · change (polyDelayedTwoPhaseWorld quiet hit false).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5) =
        (polyDelayedTwoPhaseWorld quiet hit true).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5)
      rw [hS5F, hS5T]
      rfl
    · have hk2 : k = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) h2
      subst hk2
      change (polyDelayedTwoPhaseWorld quiet hit false).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 4) =
        (polyDelayedTwoPhaseWorld quiet hit true).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 4)
      rw [hS4F, hS4T]
      rfl
  have hStepF : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 6).2 =
      decide ((PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival
        (0, false) 5).val = 0) := by
    change ((polyDelayedTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5)
      (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5)).2 = _
    rw [hS5F]
    rfl
  have hStepT : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival
      (0, false) 6).2 =
      decide ((PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit true) rival
        (0, false) 5).val = 1) := by
    change ((polyDelayedTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5)
      (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5)).2 = _
    rw [hS5T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct5] at hTrue
  have h0 : (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 5).val = 0 := of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 5).val = 1 := of_decide_eq_true hTrue
  exact Nat.zero_ne_one (h0.symm.trans h1)

private theorem draftDelayedStep_eq (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) (st : ℕ × Bool) (mem : Bool × Bool) :
    PolyKernel.interact
        (permutePolyWorld π (relabelPolyWorld σ
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
        draftLearner (st, mem) =
      (if st.1 = 2 ∨ st.1 = 5 then
          (st.1 + 1, decide ((π.invFun (polyBitAct draftTwo mem.2)).val =
            if secret then 1 else 0))
        else (st.1 + 1, false),
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
  have hAct : draftLearner.act mem
      (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept))) =
      (polyBitAct draftTwo mem.2,
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
    have hAv : (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept))).available =
        ActionMask.all draftPolyInterface.maxActions := by
      cases st.2 <;> exact permuteActionMask_all π
    have hRew : ((permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept))).reward == .one) = st.2 := by
      change ((if st.2 then draftHitPercept else draftQuietPercept).reward == .one) = st.2
      cases st.2 <;> decide
    rw [draftLearner_act mem _ hAv, hRew]
  unfold PolyKernel.interact
  change ((permutePolyWorld π (relabelPolyWorld σ
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))).step st
      (draftLearner.act mem (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept)))).1,
      (draftLearner.act mem (permutePolyPercept π (relabelPolyPercept σ
        (if st.2 then draftHitPercept else draftQuietPercept)))).2) = _
  rw [hAct]
  rfl

theorem draftLearner_delayed_joint_solves (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) :
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 6).2 = true := by
  let w := permutePolyWorld π (relabelPolyWorld σ
    (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
  let a1 : PolyAction draftPolyInterface := polyBitAct draftTwo true
  let b : Bool := decide ((π.invFun a1).val = if secret then 1 else 0)
  have h1 : PolyKernel.loop w draftLearner (0, false) 1 = ((1, false), (true, false)) :=
    polyLoop_step (t := 0) (polyLoop_0 w draftLearner (0, false))
      (draftDelayedStep_eq π σ secret (0, false) (false, false))
  have h2 : PolyKernel.loop w draftLearner (0, false) 2 = ((2, false), (false, true)) :=
    polyLoop_step (t := 1) h1 (draftDelayedStep_eq π σ secret (1, false) (true, false))
  have h3 : PolyKernel.loop w draftLearner (0, false) 3 = ((3, b), (true, true)) :=
    polyLoop_step (t := 2) h2 (draftDelayedStep_eq π σ secret (2, false) (false, true))
  have h4 : PolyKernel.loop w draftLearner (0, false) 4 = ((4, false), (false, b)) :=
    polyLoop_step (t := 3) h3 ((draftDelayedStep_eq π σ secret (3, b) (true, true)).trans (by
      cases b <;> rfl))
  have h5 : PolyKernel.loop w draftLearner (0, false) 5 = ((5, false), (true, b)) :=
    polyLoop_step (t := 4) h4 (draftDelayedStep_eq π σ secret (4, false) (false, b))
  have h6 : (PolyKernel.loop w draftLearner (0, false) 6).1.2 =
      decide ((π.invFun (polyBitAct draftTwo b)).val = if secret then 1 else 0) :=
    congrArg (fun p : (ℕ × Bool) × (Bool × Bool) => p.1.2)
      (polyLoop_step (t := 5) h5 (draftDelayedStep_eq π σ secret (5, false) (true, b)))
  exact h6.trans (draft_twoAction_finish π secret)

private abbrev draftWithin : PolyAgent draftPolyInterface → Prop :=
  fun agent => PolyCodecWithin agent 2 2 2 2

private theorem draftConstWithin : draftWithin draftConstPolyAgent :=
  ⟨Unit, unitExactCodec, Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩

private theorem draftLearnerWithin : draftWithin draftLearner :=
  ⟨Unit, boolPairExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private noncomputable abbrev draftPublicSolvers :
    PolyPublicSolverClass draftPolyInterface draftWithin where
  Params := Unit
  Admissible _ := True
  nonempty := ⟨(), trivial⟩
  solver _ := draftConstPolyAgent
  within _ _ := draftConstWithin

private noncomputable abbrev draftEmptyConstituents :
    PolyUncomposedConstituents draftPolyInterface where
  ConstituentId := Empty
  agent e := nomatch e

private noncomputable abbrev draftNaiveWiring :
    PolySoundNaiveWiring draftPolyInterface draftWithin draftEmptyConstituents where
  Params := Unit
  Admissible _ := True
  nonempty := ⟨(), trivial⟩
  members _ := []
  wire _ _ := draftConstPolyAgent
  within _ _ := draftConstWithin

theorem inhabited_draft :
    ∃ (spec : TrackBRungSpec Unit draftPolyInterface)
      (candidate : TrackBCandidate Unit draftPolyInterface),
      TrackBRungStatement spec candidate :=
  let spec : TrackBRungSpec Unit draftPolyInterface :=
    { scope := .monolithicTrackB
      task := polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept
      maxBytes := 2
      maxEncodeWork := 2
      maxDecodeWork := 2
      maxMemoryBytes := 2
      maxWorkPerStep := 1
      cutoff := 2
      freezeWindow := 1
      cutoffPos := Nat.zero_lt_two
      beforeHorizon := by decide
      requirePerceiving := false
      publicSolvers := draftPublicSolvers
      constituents := draftEmptyConstituents
      naiveWiring := draftNaiveWiring }
  let candidate : TrackBCandidate Unit draftPolyInterface :=
    { seeded := ⟨fun _ => draftLearner⟩
      costSite := Unit
      codec := fun _ => boolPairExactCodec
      actCosted := fun _ mem percept => CostedWith.op () (draftLearner.act mem percept)
      actMatches := fun _ mem percept => CostedWith.op_val () (draftLearner.act mem percept)
      stepWork := fun _ κ => κ ()
      stepWithin := fun _ κ mem percept =>
        CostedWith.op_within () (draftLearner.act mem percept) κ }
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hMeets : PolyDeterministicMeets spec.task candidate.seeded := fun _ secret => by
    have hId := draftLearner_delayed_joint_solves
      (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
      (PolyObsRelabel.id draftPolyInterface) secret
    have hL1 := loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 6
    have hL2 := loop_relabelPolyWorld_id
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftLearner (0, false) 6
    dsimp only [PolyKernel.stateAt] at hId
    rw [hL1, hL2] at hId
    dsimp only [spec, candidate, polyDelayedTwoPhaseHitTask, polyDelayedTwoPhaseClass, polyTraceOf,
      PolyKernel.stateAt]
    exact hId
  ⟨spec, candidate,
    { frame2 :=
        { cutoffPos := spec.cutoffPos
          beforeHorizon := spec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ => draftLearnerWithin
          beatsExperienceFree := fun rival free =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
              (w := 0) (Nat.zero_le 1)
              (free.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          beatsReactive := fun rival react =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
              (w := 0) (Nat.zero_le 1)
              (react.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
          beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
              (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
              ((polyFreezeWindowAt_freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) t w rival
                postPolicy postPolicyLegal).mono_time ht)
          beatsPublicSolver := fun _ _ =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
              draftConstPolyAgent (w := 0) (Nat.zero_le 1)
              (hConstFree.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := fun secret π σ _ =>
        draftLearner_delayed_joint_solves π σ secret
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }⟩

def perceivingPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

theorem perceivingHasTok : 1 ≤ perceivingPolyInterface.maxTokens := by decide

theorem perceivingTwoEq : perceivingPolyInterface.maxActions.word.toNat = 2 := by decide

theorem perceivingTwo : 2 ≤ perceivingPolyInterface.maxActions.word.toNat := by decide

def perceivingTok0 : Features.SensorWord := ⟨0, 0⟩

def perceivingTok1 : Features.SensorWord := ⟨0, 1⟩

theorem perceivingToks_ne : perceivingTok0 ≠ perceivingTok1 := by decide

def polyCueMatchClass : PolyWorldClass perceivingPolyInterface where
  Index := Bool × Bool
  world idx := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2
  start _ := (0, false)

def polyCueMatchTask : PolyTask perceivingPolyInterface where
  family := polyCueMatchClass
  horizon := 4
  Goal idx tr :=
    (tr 3).1.2 = true ∧
    (tr 2).2.val = if (if idx.2 then idx.1 else !idx.1) then 1 else 0
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 3 (by decide), ← hEq 2 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    rcases first with ⟨s1, q1⟩
    rcases second with ⟨s2, q2⟩
    have hStep : (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s1 q1).step =
        (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s2 q2).step :=
      eq_of_heq (polyWorld_step_heq hw)
    cases s1 <;> cases s2
    · cases q1 <;> cases q2
      · exact holds
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩))
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩))
      · exact holds
    · exact Bool.noConfusion
        (congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩))
    · exact Bool.noConfusion
        (congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩))
    · cases q1 <;> cases q2
      · exact holds
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩))
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩))
      · exact holds

theorem polyCueMatchTask_freezes_fails (rival : PolyAgent perceivingPolyInterface)
    (frozen : PolyFreezesOnClass polyCueMatchClass rival 1) :
    PolyDeterministicFails polyCueMatchTask rival := by
  by_contra hAll
  let wF := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  obtain ⟨advance, law⟩ := frozen (false, true)
  have hEq1 : PolyKernel.memoryAt wF rival s0F 1 = PolyKernel.memoryAt wT rival s0T 1 := rfl
  have lawT : ∀ (later : ℕ) (percept : PolyPercept perceivingPolyInterface),
      (rival.act (Kernel.advanced advance (PolyKernel.memoryAt wT rival s0T 1) later)
          percept).2 =
        advance (Kernel.advanced advance (PolyKernel.memoryAt wT rival s0T 1) later) := by
    rw [← hEq1]
    exact law
  have hm2F : PolyKernel.memoryAt wF rival s0F 2 =
      Kernel.advanced advance (PolyKernel.memoryAt wF rival s0F 1) 1 :=
    (PolyKernel.memoryAt_add wF rival s0F 1 1).trans (PolyFreezesFrom.memoryAt_eq law _ _ 1)
  have hm2T : PolyKernel.memoryAt wT rival s0T 2 =
      Kernel.advanced advance (PolyKernel.memoryAt wF rival s0F 1) 1 :=
    ((PolyKernel.memoryAt_add wT rival s0T 1 1).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 1)).trans (by rw [← hEq1])
  have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := rfl
  have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := rfl
  have hAct2 : PolyKernel.actionAt wF rival s0F 2 = PolyKernel.actionAt wT rival s0T 2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F, hS2T, hm2F, hm2T]
    rfl
  have hStepF : (PolyKernel.stateAt wF rival s0F 3).2 =
      decide ((PolyKernel.actionAt wF rival s0F 2).val = 0) := by
    rw [polyStateAt_step (t := 2), hS2F]
    rfl
  have hStepT : (PolyKernel.stateAt wT rival s0T 3).2 =
      decide ((PolyKernel.actionAt wT rival s0T 2).val = 1) := by
    rw [polyStateAt_step (t := 2), hS2T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct2] at hTrue
  exact Nat.zero_ne_one ((of_decide_eq_true hFalse).symm.trans (of_decide_eq_true hTrue))

theorem polyCueMatchTask_reactive_fails (rival : PolyAgent perceivingPolyInterface)
    (react : PolyReactive rival) :
    PolyDeterministicFails polyCueMatchTask rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  let wF := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := rfl
  have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := rfl
  let p2 := mkTokenPercept perceivingHasTok perceivingTok0 .zero
  have hActF : PolyKernel.actionAt wF rival s0F 2 = rule p2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F]
    exact hRule _ p2
  have hActT : PolyKernel.actionAt wT rival s0T 2 = rule p2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2T]
    exact hRule _ p2
  have hStepF : (PolyKernel.stateAt wF rival s0F 3).2 = decide ((rule p2).val = 0) := by
    rw [polyStateAt_step (t := 2), hS2F, hActF]
    rfl
  have hStepT : (PolyKernel.stateAt wT rival s0T 3).2 = decide ((rule p2).val = 1) := by
    rw [polyStateAt_step (t := 2), hS2T, hActT]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT] at hTrue
  exact Nat.zero_ne_one ((of_decide_eq_true hFalse).symm.trans (of_decide_eq_true hTrue))

theorem polyCueMatchTask_rewardOnly_fails (rival : PolyAgent perceivingPolyInterface)
    (blind : PolyRunsAsRewardOnly polyCueMatchClass rival) :
    PolyDeterministicFails polyCueMatchTask rival := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hSep := (polyCueMatchLearner_perceiving_obsRelabelInvariant perceivingTwo
    perceivingHasTok perceivingTok0 perceivingTok1 perceivingToks_ne).2.2 shadow hDriven
  obtain ⟨q, hShadowFail⟩ := hSep
  refine ⟨(false, q), fun hMet => ?_⟩
  have hEq := (hTrace (false, q) 3).1
  exact hShadowFail (hEq ▸ hMet.1)

def cueMatchMemExactCodec : ExactCodec (Fin 3 × Bool × Option Features.SensorWord) Unit where
  format := (Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)
  exact := Format.pair_exact (Format.fin_exact 1 3 (by decide))
    (Format.pair_exact Format.bool_exact (Format.option_exact sensorWordFormat_exact))
  budget :=
    { maxBytes := 19
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := 19 }
  encodedBounded mem := by
    rcases mem with ⟨phase, good, seen⟩
    have hFinLen : ((Format.fin 1 3).encode phase).length = 1 :=
      encodeNat_length 1 phase.val
    have hBoolLen : (Format.bool.encode good).length = 1 := by
      cases good <;> rfl
    have hOptLen : (sensorWordFormat.option.encode seen).length ≤ 17 := by
      cases seen with
      | none => exact Nat.le_of_lt (by decide)
      | some w =>
        change 1 + (sensorWordFormat.encode w).length ≤ 17
        rw [sensorWordFormat_length]
    simp only [Format.pair, List.length_append, hFinLen, hBoolLen]
    exact Nat.add_le_add_left (Nat.add_le_add_left hOptLen 1) 1
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)).decode bytes)))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  encodeWork κ := κ () + (κ () + κ ())
  decodeWork κ := κ () + (κ () + κ ())
  encodeWithin κ mem :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  encodeUnitBound := by decide
  decodeUnitBound := by decide

def perceivingConstAgent0 : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (chooseLegal percept.available ⟨0, by decide⟩, ())
  legal _ percept := chooseLegal_allowed percept.available _

def perceivingRewardOneAgent : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept :=
    (chooseLegal percept.available
      (if percept.reward == .one then ⟨1, by decide⟩ else ⟨0, by decide⟩), ())
  legal _ percept := chooseLegal_allowed percept.available _

def perceivingConstituents : PolyUncomposedConstituents perceivingPolyInterface where
  ConstituentId := Bool
  agent b := if b then perceivingRewardOneAgent else perceivingConstAgent0

theorem perceivingConstituents_memInvariant
    (c : perceivingConstituents.ConstituentId) :
    ∀ m p, ((perceivingConstituents.agent c).act m p).2 = m := by
  cases c <;> intro ⟨⟩ _ <;> rfl

private theorem perceivingConstituents_experienceFree
    (c : perceivingConstituents.ConstituentId) :
    PolyExperienceFree (perceivingConstituents.agent c) :=
  ⟨id, perceivingConstituents_memInvariant c⟩

def polyDelayedCueMatchWorld {iface : PolyInterface} (hasTok : 1 ≤ iface.maxTokens)
    (w0 w1 : Features.SensorWord) (secret queryIsFirst : Bool) : PolyWorld iface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 0 then
      (1, decide (action.val = if secret then 1 else 0))
    else if state.1 = 3 then
      (4, decide (action.val = if (if queryIsFirst then secret else !secret) then 1 else 0))
    else
      (state.1 + 1, false)
  percept state :=
    if state.1 = 0 then mkTokenPercept hasTok w0 .zero
    else if state.1 = 1 then mkTokenPercept hasTok w0 (if state.2 then .one else .zero)
    else if state.1 = 2 then mkTokenPercept hasTok w0 .zero
    else if state.1 = 3 then mkTokenPercept hasTok (if queryIsFirst then w0 else w1) .zero
    else mkTokenPercept hasTok w0 .zero

def polyDelayedCueMatchClass : PolyWorldClass perceivingPolyInterface where
  Index := Bool × Bool
  world idx := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2
  start _ := (0, false)

def polyDelayedCueMatchTask : PolyTask perceivingPolyInterface where
  family := polyDelayedCueMatchClass
  horizon := 4
  Goal idx tr :=
    (tr 4).1.2 = true ∧
    (tr 3).2.val = if (if idx.2 then idx.1 else !idx.1) then 1 else 0
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 4 le_rfl, ← hEq 3 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    rcases first with ⟨s1, q1⟩
    rcases second with ⟨s2, q2⟩
    have hStep :
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s1 q1).step =
          (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s2 q2).step :=
      eq_of_heq (polyWorld_step_heq hw)
    cases s1 <;> cases s2
    · cases q1 <;> cases q2
      · exact holds
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩))
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩))
      · exact holds
    · exact Bool.noConfusion
        (congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩))
    · exact Bool.noConfusion
        (congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩))
    · cases q1 <;> cases q2
      · exact holds
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩))
      · exact Bool.noConfusion
          (congrArg Prod.snd (congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩))
      · exact holds

private theorem polyDelayedCueMatchWorld_states (secret queryIsFirst : Bool)
    (a : PolyAgent perceivingPolyInterface) :
    let w := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
      secret queryIsFirst
    let s0 : w.State := (0, false)
    PolyKernel.stateAt w a s0 2 = (2, false) ∧
      PolyKernel.stateAt w a s0 3 = (3, false) ∧
      (PolyKernel.stateAt w a s0 4).2 =
        decide ((PolyKernel.actionAt w a s0 3).val =
          if (if queryIsFirst then secret else !secret) then 1 else 0) := by
  intro w s0
  have hS2 : PolyKernel.stateAt w a s0 2 = (2, false) := by
    rw [polyStateAt_step (t := 1)]
    rfl
  have hS3 : PolyKernel.stateAt w a s0 3 = (3, false) := by
    rw [polyStateAt_step (t := 2), hS2]
    rfl
  have hS4 : (PolyKernel.stateAt w a s0 4).2 =
      decide ((PolyKernel.actionAt w a s0 3).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0) := by
    rw [polyStateAt_step (t := 3), hS3]
    rfl
  exact ⟨hS2, hS3, hS4⟩

theorem polyDelayedCueMatchTask_freezesWindow_fails (rival : PolyAgent perceivingPolyInterface)
    {w : ℕ} (hw : w ≤ 1)
    (frozen : PolyFreezesWithWindowOnClass polyDelayedCueMatchClass rival 1 w) :
    PolyDeterministicFails polyDelayedCueMatchTask rival := by
  by_contra hAll
  let wF := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 4).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 4).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  have hEq1 : PolyKernel.memoryAt wF rival s0F 1 = PolyKernel.memoryAt wT rival s0T 1 := rfl
  obtain ⟨hS2F, hS3F, hStepF⟩ := polyDelayedCueMatchWorld_states false true rival
  obtain ⟨hS2T, hS3T, hStepT⟩ := polyDelayedCueMatchWorld_states true true rival
  have hAct3 : PolyKernel.actionAt wF rival s0F 3 = PolyKernel.actionAt wT rival s0T 3 := by
    refine (frozen (false, true)).actionAt_eq_of_recent_eq (later := 2) hEq1 fun k hle hwin => ?_
    match k with
    | 0 =>
      exact False.elim (Nat.not_lt.mpr hw
        (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.zero_add w ▸ hwin)))
    | 1 =>
      change wF.percept (PolyKernel.stateAt wF rival s0F 2) =
        wT.percept (PolyKernel.stateAt wT rival s0T 2)
      rw [hS2F, hS2T]
      rfl
    | 2 =>
      change wF.percept (PolyKernel.stateAt wF rival s0F 3) =
        wT.percept (PolyKernel.stateAt wT rival s0T 3)
      rw [hS3F, hS3T]
      rfl
    | _ + 3 =>
      exact False.elim (Nat.not_lt.mpr hle
        (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 _)))
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct3] at hTrue
  exact Nat.zero_ne_one ((of_decide_eq_true hFalse).symm.trans (of_decide_eq_true hTrue))

theorem polyDelayedCueMatchTask_rewardOnly_fails (rival : PolyAgent perceivingPolyInterface)
    (blind : PolyRunsAsRewardOnly polyDelayedCueMatchClass rival) :
    PolyDeterministicFails polyDelayedCueMatchTask rival := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  let wT := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wF := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false false
  let s0T : wT.State := (0, false)
  let s0F : wF.State := (0, false)
  have hA0 : PolyKernel.actionAt wT shadow s0T 0 = PolyKernel.actionAt wF shadow s0F 0 := by
    rw [PolyKernel.actionAt_response wT shadow s0T 0, PolyKernel.actionAt_response wF shadow s0F 0]
    refine hDriven _ _ 0 fun k hk => ?_
    cases Nat.le_zero.mp hk
    exact ⟨rfl, rfl, rfl⟩
  have hS1Eq : PolyKernel.stateAt wF shadow s0F 1 =
      (1, decide ((PolyKernel.actionAt wF shadow s0F 0).val = 0)) := rfl
  have hS1 : PolyKernel.stateAt wT shadow s0T 1 = PolyKernel.stateAt wF shadow s0F 1 := by
    change (1, decide ((PolyKernel.actionAt wT shadow s0T 0).val = 0)) =
      (1, decide ((PolyKernel.actionAt wF shadow s0F 0).val = 0))
    rw [hA0]
  obtain ⟨hS2T, hS3T, hS4T⟩ := polyDelayedCueMatchWorld_states false true shadow
  obtain ⟨hS2F, hS3F, hS4F⟩ := polyDelayedCueMatchWorld_states false false shadow
  have hA3 : PolyKernel.actionAt wT shadow s0T 3 = PolyKernel.actionAt wF shadow s0F 3 := by
    rw [PolyKernel.actionAt_response wT shadow s0T 3, PolyKernel.actionAt_response wF shadow s0F 3]
    refine hDriven _ _ 3 fun k hk => ?_
    match k with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 =>
      unfold PolyKernel.perceptAt
      rw [hS1, hS1Eq]
      cases decide ((PolyKernel.actionAt wF shadow s0F 0).val = 0) <;> exact ⟨rfl, rfl, rfl⟩
    | 2 =>
      unfold PolyKernel.perceptAt
      rw [hS2T, hS2F]
      exact ⟨rfl, rfl, rfl⟩
    | 3 =>
      unfold PolyKernel.perceptAt
      rw [hS3T, hS3F]
      exact ⟨rfl, rfl, rfl⟩
    | _ + 4 =>
      exact False.elim (Nat.not_lt.mpr hk
        (Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_left 4 _)))
  by_cases hAct0 : (PolyKernel.actionAt wT shadow s0T 3).val = 0
  · refine ⟨(false, false), fun hMet => ?_⟩
    have hEq := (hTrace (false, false) 4).1
    have hSh : (PolyKernel.stateAt wF shadow s0F 4).2 = true := hEq ▸ hMet.1
    rw [hS4F, ← hA3, hAct0] at hSh
    exact Bool.noConfusion hSh
  · refine ⟨(false, true), fun hMet => ?_⟩
    have hEq := (hTrace (false, true) 4).1
    have hSh : (PolyKernel.stateAt wT shadow s0T 4).2 = true := hEq ▸ hMet.1
    rw [hS4T] at hSh
    exact hAct0 (of_decide_eq_true hSh)

private theorem polyCueMatchLearner_act_init (p : PolyPercept perceivingPolyInterface) :
    (polyCueMatchLearner perceivingTwo).act (polyCueMatchLearner perceivingTwo).initial p =
      (chooseLegal p.available ⟨0, by decide⟩,
        ((⟨1, by decide⟩ : Fin 3), false, p.obs.tokens.head?)) := rfl

private theorem polyCueMatchLearner_act1 (b : Bool) (tok : Option Features.SensorWord)
    (p : PolyPercept perceivingPolyInterface) :
    (polyCueMatchLearner perceivingTwo).act ((⟨1, by decide⟩ : Fin 3), b, tok) p =
      (chooseLegal p.available ⟨0, by decide⟩,
        ((⟨2, by decide⟩ : Fin 3), !(p.reward == .one), tok)) := rfl

private theorem polyCueMatchLearner_act2 (b : Bool) (tok : Option Features.SensorWord)
    (p : PolyPercept perceivingPolyInterface) :
    (polyCueMatchLearner perceivingTwo).act ((⟨2, by decide⟩ : Fin 3), b, tok) p =
      (chooseLegal p.available
          (if (if p.obs.tokens.head? == tok then b else !b) then ⟨1, perceivingTwo⟩
            else ⟨0, by decide⟩),
        ((⟨2, by decide⟩ : Fin 3), b, tok)) := rfl

private theorem delayed_twoAction_finish
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (secret queryIsFirst : Bool) :
    let a0 : PolyAction perceivingPolyInterface :=
      ⟨0, perceivingPolyInterface.maxActions.positive⟩
    let a1 : PolyAction perceivingPolyInterface := ⟨1, perceivingTwo⟩
    let b1 : Bool := decide ((π.invFun a0).val = if secret then 1 else 0)
    let act : PolyAction perceivingPolyInterface :=
      if (if queryIsFirst then !b1 else b1) then a1 else a0
    decide ((π.invFun act).val = if (if queryIsFirst then secret else !secret) then 1 else 0) =
        true ∧
      (π.invFun act).val = if (if queryIsFirst then secret else !secret) then 1 else 0 := by
  intro a0 a1 b1 act
  have h0 : 0 < perceivingPolyInterface.maxActions.word.toNat :=
    perceivingPolyInterface.maxActions.positive
  have h1 : 1 < perceivingPolyInterface.maxActions.word.toNat := perceivingTwo
  rcases actionPerm_two_cases h0 h1 rfl π with ⟨h0v, h1v⟩ | ⟨h0v, h1v⟩
  · have hVal : (π.invFun act).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0 := by
      cases secret <;> cases queryIsFirst <;>
        simp only [act, b1, a0, a1, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true] <;>
        rw [h0v] <;>
        first
        | (change (π.invFun ⟨0, h0⟩).val = _; exact h0v)
        | (change (π.invFun ⟨1, h1⟩).val = _; exact h1v)
    exact ⟨decide_eq_true hVal, hVal⟩
  · have hVal : (π.invFun act).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0 := by
      cases secret <;> cases queryIsFirst <;>
        simp only [act, b1, a0, a1, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true] <;>
        rw [h0v] <;>
        first
        | (change (π.invFun ⟨0, h0⟩).val = _; exact h0v)
        | (change (π.invFun ⟨1, h1⟩).val = _; exact h1v)
    exact ⟨decide_eq_true hVal, hVal⟩

theorem polyCueMatchLearner_delayed_joint_solves (secret queryIsFirst : Bool)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    let world' := permutePolyWorld π (relabelPolyWorld σ
      (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst))
    (PolyKernel.stateAt world' (polyCueMatchLearner perceivingTwo) (0, false) 4).2 = true ∧
      (π.invFun (PolyKernel.actionAt world' (polyCueMatchLearner perceivingTwo) (0, false) 3)).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0 := by
  let world' := permutePolyWorld π (relabelPolyWorld σ
    (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst))
  let a0 : PolyAction perceivingPolyInterface := ⟨0, by decide⟩
  let a1 : PolyAction perceivingPolyInterface := ⟨1, perceivingTwo⟩
  let b1 : Bool := decide ((π.invFun a0).val = if secret then 1 else 0)
  let w0Rel := relabelSensorWord σ perceivingTok0
  let w1Rel := relabelSensorWord σ perceivingTok1
  let act3 : PolyAction perceivingPolyInterface :=
    if (if queryIsFirst then !b1 else b1) then a1 else a0
  have hMask : permuteActionMask π (ActionMask.all perceivingPolyInterface.maxActions) =
      ActionMask.all perceivingPolyInterface.maxActions := permuteActionMask_all π
  have hBeqNe : (some w1Rel == some w0Rel) = false := by
    rw [beq_eq_false_iff_ne]
    intro hSome
    exact perceivingToks_ne (relabelSensorWord_injective σ (Option.some.inj hSome)).symm
  have hL1 : PolyKernel.loop world' (polyCueMatchLearner perceivingTwo) (0, false) 1 =
      ((1, b1), ((⟨1, by decide⟩ : Fin 3), false, some w0Rel)) :=
    polyLoop_step (t := 0) (polyLoop_0 world' (polyCueMatchLearner perceivingTwo) (0, false)) (by
      have hA : (polyCueMatchLearner perceivingTwo).act
          (polyCueMatchLearner perceivingTwo).initial (world'.percept (0, false)) =
          (a0, ((⟨1, by decide⟩ : Fin 3), false, some w0Rel)) := by
        rw [polyCueMatchLearner_act_init]
        have hAv : (world'.percept (0, false)).available =
            ActionMask.all perceivingPolyInterface.maxActions := hMask
        have hHead : (world'.percept (0, false)).obs.tokens.head? = some w0Rel :=
          congrArg List.head? (relabelTokens_singleton σ perceivingTok0)
        rw [hAv, chooseLegal_all, hHead]
      unfold PolyKernel.interact
      rw [hA]
      rfl)
  have hL2 : PolyKernel.loop world' (polyCueMatchLearner perceivingTwo) (0, false) 2 =
      ((2, false), ((⟨2, by decide⟩ : Fin 3), !b1, some w0Rel)) :=
    polyLoop_step (t := 1) hL1 (by
      have hA : (polyCueMatchLearner perceivingTwo).act
          ((⟨1, by decide⟩ : Fin 3), false, some w0Rel) (world'.percept (1, b1)) =
          (a0, ((⟨2, by decide⟩ : Fin 3), !b1, some w0Rel)) := by
        rw [polyCueMatchLearner_act1]
        have hAv : (world'.percept (1, b1)).available =
            ActionMask.all perceivingPolyInterface.maxActions := hMask
        have hRew : ((world'.percept (1, b1)).reward == .one) = b1 := if_one_zero_beq_one b1
        rw [hAv, chooseLegal_all, hRew]
      unfold PolyKernel.interact
      rw [hA]
      rfl)
  have hL3 : PolyKernel.loop world' (polyCueMatchLearner perceivingTwo) (0, false) 3 =
      ((3, false), ((⟨2, by decide⟩ : Fin 3), !b1, some w0Rel)) :=
    polyLoop_step (t := 2) hL2 (by
      unfold PolyKernel.interact
      rw [polyCueMatchLearner_act2]
      rfl)
  have hAct3 : PolyKernel.actionAt world' (polyCueMatchLearner perceivingTwo) (0, false) 3 = act3 :=
    (polyActionAt_of_loop hL3).trans (by
      rw [polyCueMatchLearner_act2]
      have hAv : (world'.percept (3, false)).available =
          ActionMask.all perceivingPolyInterface.maxActions := hMask
      have hHead : (world'.percept (3, false)).obs.tokens.head? =
          some (if queryIsFirst then w0Rel else w1Rel) := by
        cases queryIsFirst
        · exact congrArg List.head? (relabelTokens_singleton σ perceivingTok1)
        · exact congrArg List.head? (relabelTokens_singleton σ perceivingTok0)
      have hMatch :
          (some (if queryIsFirst then w0Rel else w1Rel) == some w0Rel) = queryIsFirst := by
        cases queryIsFirst
        · exact hBeqNe
        · exact beq_self_eq_true _
      rw [hAv, chooseLegal_all, hHead, hMatch, Bool.not_not])
  have hS4 : (PolyKernel.stateAt world' (polyCueMatchLearner perceivingTwo) (0, false) 4).2 =
      decide ((π.invFun act3).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0) :=
    (congrArg Prod.snd
      (polyStateAt_step world' (polyCueMatchLearner perceivingTwo) (0, false) 3)).trans (by
        rw [show PolyKernel.stateAt world' (polyCueMatchLearner perceivingTwo) (0, false) 3 =
          (3, false) from congrArg Prod.fst hL3, hAct3]
        rfl)
  dsimp only
  rw [hS4, hAct3]
  exact delayed_twoAction_finish π secret queryIsFirst

private theorem perceivingConstituents_delayed_fail_trueTrue
    (c : perceivingConstituents.ConstituentId) :
    ¬ polyDelayedCueMatchTask.Goal (true, true)
      (polyTraceOf (polyDelayedCueMatchClass.world (true, true))
        (perceivingConstituents.agent c) (polyDelayedCueMatchClass.start (true, true))) := by
  let w := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  cases c
  · intro hMet
    have hS4 := (polyDelayedCueMatchWorld_states true true perceivingConstAgent0).2.2
    have hA3 : PolyKernel.actionAt w perceivingConstAgent0 (0, false) 3 = ⟨0, by decide⟩ :=
      chooseLegal_all (iface := perceivingPolyInterface) ⟨0, by decide⟩
    have hState : (PolyKernel.stateAt w perceivingConstAgent0 (0, false) 4).2 = true := hMet.1
    rw [hS4, hA3] at hState
    exact Bool.noConfusion hState
  · intro hMet
    have hZeroNeOne : (Binary32.zero == Binary32.one) = false := by decide
    obtain ⟨_, hS3, hS4⟩ := polyDelayedCueMatchWorld_states true true perceivingRewardOneAgent
    have hA3 : PolyKernel.actionAt w perceivingRewardOneAgent (0, false) 3 = ⟨0, by decide⟩ := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS3]
      change chooseLegal (ActionMask.all perceivingPolyInterface.maxActions)
        (if Binary32.zero == Binary32.one then ⟨1, by decide⟩ else ⟨0, by decide⟩) = _
      rw [chooseLegal_all, hZeroNeOne]
      rfl
    have hState : (PolyKernel.stateAt w perceivingRewardOneAgent (0, false) 4).2 = true := hMet.1
    rw [hS4, hA3] at hState
    exact Bool.noConfusion hState

private theorem perceivingConstituents_delayed_action1_ne :
    PolyKernel.actionAt (polyDelayedCueMatchClass.world (false, true))
        (perceivingConstituents.agent false) (polyDelayedCueMatchClass.start (false, true)) 1 ≠
      PolyKernel.actionAt (polyDelayedCueMatchClass.world (false, true))
        (perceivingConstituents.agent true) (polyDelayedCueMatchClass.start (false, true)) 1 := by
  let w := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  have hZeroNeOne : (Binary32.zero == Binary32.one) = false := by decide
  have hOneEqOne : (Binary32.one == Binary32.one) = true := by decide
  have hL : PolyKernel.actionAt w perceivingConstAgent0 (0, false) 1 = ⟨0, by decide⟩ :=
    chooseLegal_all (iface := perceivingPolyInterface) ⟨0, by decide⟩
  have hR0 : PolyKernel.actionAt w perceivingRewardOneAgent (0, false) 0 = ⟨0, by decide⟩ := by
    change chooseLegal (ActionMask.all perceivingPolyInterface.maxActions)
      (if Binary32.zero == Binary32.one then ⟨1, by decide⟩ else ⟨0, by decide⟩) = _
    rw [chooseLegal_all, hZeroNeOne]
    rfl
  have hS1R : PolyKernel.stateAt w perceivingRewardOneAgent (0, false) 1 = (1, true) :=
    (polyStateAt_step w perceivingRewardOneAgent (0, false) 0).trans (by rw [hR0]; rfl)
  have hR : PolyKernel.actionAt w perceivingRewardOneAgent (0, false) 1 = ⟨1, by decide⟩ := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS1R]
    change chooseLegal (ActionMask.all perceivingPolyInterface.maxActions)
      (if Binary32.one == Binary32.one then ⟨1, by decide⟩ else ⟨0, by decide⟩) = _
    rw [chooseLegal_all, hOneEqOne]
    rfl
  intro hEq
  change PolyKernel.actionAt w perceivingConstAgent0 (0, false) 1 =
    PolyKernel.actionAt w perceivingRewardOneAgent (0, false) 1 at hEq
  rw [hL, hR] at hEq
  exact Nat.zero_ne_one (congrArg Fin.val hEq)

private theorem perceivingConstituents_delayed_traces_ne :
    polyTraceOf (polyDelayedCueMatchClass.world (false, true))
        (perceivingConstituents.agent false) (polyDelayedCueMatchClass.start (false, true)) ≠
      polyTraceOf (polyDelayedCueMatchClass.world (false, true))
        (perceivingConstituents.agent true) (polyDelayedCueMatchClass.start (false, true)) :=
  fun hEq => perceivingConstituents_delayed_action1_ne (congrArg (fun tr => (tr 1).2) hEq)

private def polyPairToggleWiring {iface : PolyInterface} (a0 a1 : PolyAgent iface) :
    PolyAgent iface where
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

private theorem polyPairToggleWiring_driven {iface : PolyInterface} (a0 a1 : PolyAgent iface)
    (ps : ℕ → PolyPercept iface) : ∀ t : ℕ,
    PolyKernel.driven (polyPairToggleWiring a0 a1) ps t =
      (decide (t % 2 = 1), PolyKernel.driven a0 ps t, PolyKernel.driven a1 ps t)
  | 0 => rfl
  | t + 1 => by
    have ih := polyPairToggleWiring_driven a0 a1 ps t
    change
      ((polyPairToggleWiring a0 a1).act (PolyKernel.driven (polyPairToggleWiring a0 a1) ps t)
        (ps t)).2 = _
    rw [ih]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    change (!decide (t % 2 = 1)) = decide ((t + 1) % 2 = 1)
    rw [Nat.add_mod]
    match hMod : t % 2, Nat.mod_lt t (by decide : 0 < 2) with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, h => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))

private theorem polyPairToggleWiring_response_congr {iface : PolyInterface}
    {a0 a1 b0 b1 : PolyAgent iface}
    (h0 : PolyAgentsResponseEquiv a0 b0) (h1 : PolyAgentsResponseEquiv a1 b1) :
    PolyAgentsResponseEquiv (polyPairToggleWiring a0 a1) (polyPairToggleWiring b0 b1) := by
  intro ps t
  change
    ((polyPairToggleWiring a0 a1).act (PolyKernel.driven (polyPairToggleWiring a0 a1) ps t)
      (ps t)).1 =
    ((polyPairToggleWiring b0 b1).act (PolyKernel.driven (polyPairToggleWiring b0 b1) ps t)
      (ps t)).1
  rw [polyPairToggleWiring_driven a0 a1 ps t, polyPairToggleWiring_driven b0 b1 ps t]
  dsimp only [polyPairToggleWiring]
  cases decide (t % 2 = 1)
  · exact h0 ps t
  · exact h1 ps t

private theorem polyPairToggleWiring_experienceFree {iface : PolyInterface}
    {a0 a1 : PolyAgent iface} (h0 : PolyExperienceFree a0) (h1 : PolyExperienceFree a1) :
    PolyExperienceFree (polyPairToggleWiring a0 a1) := by
  obtain ⟨adv0, law0⟩ := h0
  obtain ⟨adv1, law1⟩ := h1
  refine ⟨fun mem => (!mem.1, adv0 mem.2.1, adv1 mem.2.2), fun mem percept => ?_⟩
  change (!mem.1, (a0.act mem.2.1 percept).2, (a1.act mem.2.2 percept).2) = _
  rw [law0 mem.2.1 percept, law1 mem.2.2 percept]

private def boolUnitUnitExactCodec : ExactCodec (Bool × Unit × Unit) Unit where
  format := Format.bool.pair (Format.unit.pair Format.unit)
  exact :=
    Format.pair_exact Format.bool_exact (Format.pair_exact Format.unit_exact Format.unit_exact)
  budget :=
    { maxBytes := 1
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := 1 }
  encodedBounded mem := by
    rcases mem with ⟨b1, ⟨⟩, ⟨⟩⟩
    change ((Format.bool.pair (Format.unit.pair Format.unit)).encode (b1, (), ())).length ≤ 1
    cases b1 <;> decide
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () ((Format.bool.pair (Format.unit.pair Format.unit)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () ((Format.bool.pair (Format.unit.pair Format.unit)).decode bytes)))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  encodeWork κ := κ () + (κ () + κ ())
  decodeWork κ := κ () + (κ () + κ ())
  encodeWithin κ mem :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  encodeUnitBound := by decide
  decodeUnitBound := by decide

private def delayedPerceivingSpec : TrackBRungSpec Unit perceivingPolyInterface where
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
        polyPairToggleWiring (f false (List.Mem.head _))
          (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ =>
        ⟨Unit, boolUnitUnitExactCodec, by decide, by decide, by decide, by decide, le_rfl⟩ }

private def delayedPerceivingCandidate : TrackBCandidate Unit perceivingPolyInterface where
  seeded := ⟨fun _ => polyCueMatchLearner perceivingTwo⟩
  costSite := Unit
  codec := fun _ => cueMatchMemExactCodec
  actCosted := fun _ mem percept =>
    CostedWith.charge () (CostedWith.op () ((polyCueMatchLearner perceivingTwo).act mem percept))
  actMatches := fun _ mem percept =>
    (CostedWith.charge_val () _).trans
      (CostedWith.op_val () ((polyCueMatchLearner perceivingTwo).act mem percept))
  stepWork := fun _ κ => κ () + κ ()
  stepWithin := fun _ κ mem percept =>
    CostedWith.charge_within
      (CostedWith.op_within () ((polyCueMatchLearner perceivingTwo).act mem percept) κ)

private def perceivingConstAgent1 : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (chooseLegal percept.available ⟨1, by decide⟩, ())
  legal _ percept := chooseLegal_allowed percept.available _

private theorem delayedPerceiving_statement :
    TrackBRungStatement delayedPerceivingSpec delayedPerceivingCandidate :=
  let learner := polyCueMatchLearner perceivingTwo
  have hLearnerWithin : delayedPerceivingSpec.Within learner :=
    ⟨Unit, cueMatchMemExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hAlt1Within : delayedPerceivingSpec.Within perceivingConstAgent1 :=
    ⟨Unit, unitExactCodec, Nat.zero_le _, by decide, by decide, Nat.zero_le _, le_rfl⟩
  have hJoint : ∀ index : delayedPerceivingSpec.task.family.Index,
      PolyJointRelabelTraceInvariant (delayedPerceivingSpec.task.family.world index)
        (delayedPerceivingSpec.task.family.start index) (delayedPerceivingSpec.task.Goal index)
        delayedPerceivingCandidate.seeded.agent :=
    fun index π σ _ => polyCueMatchLearner_delayed_joint_solves index.1 index.2 π σ
  have hMeets : PolyDeterministicMeets delayedPerceivingSpec.task
      delayedPerceivingCandidate.seeded := fun _ index => by
    rcases index with ⟨secret, queryIsFirst⟩
    let w := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
      secret queryIsFirst
    let wId := permutePolyWorld (ActionPerm.id perceivingPolyInterface.maxActions.word.toNat)
      (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface) w)
    have hId := polyCueMatchLearner_delayed_joint_solves secret queryIsFirst
      (ActionPerm.id perceivingPolyInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingPolyInterface)
    have hL : PolyKernel.loop wId learner (0, false) 4 = PolyKernel.loop w learner (0, false) 4 :=
      (loop_permutePolyWorld_id
        (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface) w) learner (0, false) 4).trans
        (loop_relabelPolyWorld_id w learner (0, false) 4)
    have hA : PolyKernel.actionAt wId learner (0, false) 3 =
        PolyKernel.actionAt w learner (0, false) 3 :=
      (actionAt_permutePolyWorld_id
        (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface) w) learner (0, false) 3).trans
        (actionAt_relabelPolyWorld_id w learner (0, false) 3)
    have hS : (PolyKernel.stateAt wId learner (0, false) 4).2 =
        (PolyKernel.stateAt w learner (0, false) 4).2 :=
      congrArg (fun p => p.1.2) hL
    have hGoal1 : (PolyKernel.stateAt w learner (0, false) 4).2 = true := hS.symm.trans hId.1
    have hGoal2 : (PolyKernel.actionAt w learner (0, false) 3).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0 :=
      (congrArg Fin.val hA).symm.trans hId.2
    exact ⟨hGoal1, hGoal2⟩
  { frame2 :=
      { cutoffPos := delayedPerceivingSpec.cutoffPos
        beforeHorizon := delayedPerceivingSpec.beforeHorizon
        candidateMeets := hMeets
        candidateWithin := fun _ => hLearnerWithin
        beatsExperienceFree := fun rival free =>
          polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (Nat.zero_le 1)
            (free.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
        beatsReactive := fun rival react =>
          polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (Nat.zero_le 1)
            (react.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
        beatsRewardOnly := fun _ rival blind =>
          polyDelayedCueMatchTask_rewardOnly_fails rival blind
        beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
          polyDelayedCueMatchTask_freezesWindow_fails
            (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
            ((polyFreezeWindowAt_freezesWithWindowOnClass polyDelayedCueMatchClass t w rival
              postPolicy postPolicyLegal).mono_time ht)
        beatsPublicSolver := fun _ _ =>
          ⟨(true, true), perceivingConstituents_delayed_fail_trueTrue false⟩
        constituentsDistinct := fun _ =>
          ⟨false, true, Bool.noConfusion, (false, true), 1, by decide,
            Or.inr perceivingConstituents_delayed_action1_ne⟩
        naiveWiringCovers := fun _ =>
          ⟨(), trivial,
            fun f g hEq => polyPairToggleWiring_response_congr (hEq false (List.Mem.head _))
              (hEq true (List.Mem.tail _ (List.Mem.head _))),
            false, List.Mem.head _, true,
            List.Mem.tail _ (List.Mem.head _), Bool.noConfusion,
            ⟨(false, true), 1, by decide, Or.inr perceivingConstituents_delayed_action1_ne⟩,
            ⟨perceivingConstAgent1, hAlt1Within, (true, true), 0, Nat.zero_le 4, Or.inr fun hEq =>
              by
                have hSubF := polySubstConstituent_self (constituents := perceivingConstituents)
                  [false, true] false perceivingConstAgent1 (List.Mem.head _)
                have hSubT := polySubstConstituent_ne (constituents := perceivingConstituents)
                  [false, true] (Bool.noConfusion : true ≠ false) perceivingConstAgent1
                  (List.Mem.tail _ (List.Mem.head _))
                dsimp only [delayedPerceivingSpec, polyDelayedCueMatchTask,
                  polyDelayedCueMatchClass, PolySoundNaiveWiring.wired] at hEq
                rw [hSubF, hSubT] at hEq
                have hL : PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
                    (polyPairToggleWiring perceivingConstAgent1
                      (perceivingConstituents.agent true))
                    (0, false) 0 = ⟨1, Nat.one_lt_two⟩ :=
                  chooseLegal_all (iface := perceivingPolyInterface) ⟨1, Nat.one_lt_two⟩
                have hR : PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
                    (polyPairToggleWiring (perceivingConstituents.agent false)
                      (perceivingConstituents.agent true))
                    (0, false) 0 = ⟨0, Nat.zero_lt_two⟩ :=
                  chooseLegal_all (iface := perceivingPolyInterface) ⟨0, Nat.zero_lt_two⟩
                exact Nat.zero_ne_one (congrArg Fin.val (hR.symm.trans (hEq.trans hL)))⟩,
            ⟨perceivingConstAgent1, hAlt1Within, (true, true), 1, by decide, Or.inr fun hEq =>
              by
                have hZeroNeOne : (Binary32.zero == Binary32.one) = false := by decide
                have hSubF := polySubstConstituent_ne (constituents := perceivingConstituents)
                  [false, true] (Bool.noConfusion : false ≠ true) perceivingConstAgent1
                  (List.Mem.head _)
                have hSubT := polySubstConstituent_self (constituents := perceivingConstituents)
                  [false, true] true perceivingConstAgent1 (List.Mem.tail _ (List.Mem.head _))
                dsimp only [delayedPerceivingSpec, polyDelayedCueMatchTask,
                  polyDelayedCueMatchClass, PolySoundNaiveWiring.wired] at hEq
                rw [hSubF, hSubT] at hEq
                let wTT := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
                  true true
                let agL := polyPairToggleWiring (perceivingConstituents.agent false)
                  perceivingConstAgent1
                let agR := polyPairToggleWiring (perceivingConstituents.agent false)
                  (perceivingConstituents.agent true)
                have hC : chooseLegal (ActionMask.all perceivingPolyInterface.maxActions)
                    ⟨0, Nat.zero_lt_two⟩ = ⟨0, Nat.zero_lt_two⟩ := chooseLegal_all _
                have hL1 : PolyKernel.loop wTT agL (0, false) 1 = ((1, false), (true, (), ())) :=
                  polyLoop_step (t := 0) (polyLoop_0 wTT agL (0, false)) (by
                    unfold PolyKernel.interact
                    change (wTT.step (0, false)
                      (chooseLegal (ActionMask.all perceivingPolyInterface.maxActions)
                        ⟨0, Nat.zero_lt_two⟩), (true, (), ())) = _
                    rw [hC]; rfl)
                have hR1 : PolyKernel.loop wTT agR (0, false) 1 = ((1, false), (true, (), ())) :=
                  polyLoop_step (t := 0) (polyLoop_0 wTT agR (0, false)) (by
                    unfold PolyKernel.interact
                    change (wTT.step (0, false)
                      (chooseLegal (ActionMask.all perceivingPolyInterface.maxActions)
                        ⟨0, Nat.zero_lt_two⟩), (true, (), ())) = _
                    rw [hC]; rfl)
                have hActL : PolyKernel.actionAt wTT agL (0, false) 1 = ⟨1, Nat.one_lt_two⟩ :=
                  (polyActionAt_of_loop hL1).trans
                    (chooseLegal_all (iface := perceivingPolyInterface) ⟨1, Nat.one_lt_two⟩)
                have hActR : PolyKernel.actionAt wTT agR (0, false) 1 = ⟨0, Nat.zero_lt_two⟩ :=
                  (polyActionAt_of_loop hR1).trans (by
                    change chooseLegal (ActionMask.all perceivingPolyInterface.maxActions)
                      (if Binary32.zero == Binary32.one then ⟨1, Nat.one_lt_two⟩
                        else ⟨0, Nat.zero_lt_two⟩) = _
                    rw [chooseLegal_all, hZeroNeOne]; rfl)
                exact Nat.zero_ne_one (congrArg Fin.val (hActR.symm.trans (hEq.trans hActL)))⟩⟩
        constituentsFail := fun _ c =>
          ⟨(true, true), perceivingConstituents_delayed_fail_trueTrue c⟩
        naiveWiringFails := fun _ _ _ =>
          polyDelayedCueMatchTask_freezesWindow_fails _ (w := 0) (Nat.zero_le 1)
            ((polyPairToggleWiring_experienceFree (perceivingConstituents_experienceFree false)
              (perceivingConstituents_experienceFree true)).freezesWithWindowOnClass
              polyDelayedCueMatchClass 1 0)
        beatsUncoupledRouter := fun _ rival hRouter =>
          polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (Nat.zero_le 1)
            ((hRouter.experienceFree
              perceivingConstituents_memInvariant).freezesWithWindowOnClass
              polyDelayedCueMatchClass 1 0)
        nonDecomposable := fun _ ⟨cover, hCover⟩ =>
          perceivingConstituents_delayed_fail_trueTrue (cover (true, true)) (hCover (true, true))
        nonFactorized := fun _ hSplit =>
          Nonempty.elim hSplit fun split =>
            Exists.elim
              (polyDelayedCueMatchTask_freezesWindow_fails split.parallelProduct (w := 0)
                (Nat.zero_le 1)
                ((split.parallelProduct_experienceFree fun j =>
                  perceivingConstituents_experienceFree (split.member j)).freezesWithWindowOnClass
                  polyDelayedCueMatchClass 1 0))
              fun idx hFail => hFail (split.parallelProduct_meets idx) }
    jointRelabelInvariant := hJoint
    codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    stepWorkWithin := fun _ => le_rfl }

theorem inhabited_compositional_perceiving_draft :
    ∃ (spec : TrackBRungSpec Unit perceivingPolyInterface)
      (candidate : TrackBCandidate Unit perceivingPolyInterface)
      (idx : spec.task.family.Index)
      (c₀ c₁ : spec.constituents.ConstituentId),
      spec.scope = .compositional ∧
      spec.requirePerceiving = true ∧
      TrackBRungStatement spec candidate ∧
      polyTraceOf (spec.task.family.world idx) (spec.constituents.agent c₀)
          (spec.task.family.start idx) ≠
        polyTraceOf (spec.task.family.world idx) (spec.constituents.agent c₁)
          (spec.task.family.start idx) :=
  ⟨delayedPerceivingSpec, delayedPerceivingCandidate, (false, true), false, true, rfl, rfl,
    delayedPerceiving_statement, perceivingConstituents_delayed_traces_ne⟩

theorem inhabited_slidingWindow_refuses_oneStepWindow :
    ∃ (spec : TrackBRungSpec Unit perceivingPolyInterface)
      (candidate : TrackBCandidate Unit perceivingPolyInterface),
      spec.scope = .compositional ∧
      spec.requirePerceiving = true ∧
      1 ≤ spec.freezeWindow ∧
      TrackBRungStatement spec candidate ∧
      ∀ (choose : Option (PolyPercept perceivingPolyInterface) →
          PolyPercept perceivingPolyInterface → PolyAction perceivingPolyInterface)
        (chooseLegal : ∀ prev curr, PolyAction.Legal curr.available (choose prev curr)),
        PolyDeterministicFails spec.task (polyOneStepWindowAgent choose chooseLegal) :=
  ⟨delayedPerceivingSpec, delayedPerceivingCandidate, rfl, rfl, le_rfl,
    delayedPerceiving_statement,
    fun choose chooseLegal =>
      polyDelayedCueMatchTask_freezesWindow_fails (polyOneStepWindowAgent choose chooseLegal) le_rfl
        (polyOneStepWindowAgent_freezesWithWindowOnClass polyDelayedCueMatchClass
          choose chooseLegal 1)⟩

private theorem delayedTwoPhase_activeRival_detFail
    {scope : Frame2Scope} {Within : PolyAgent draftPolyInterface → Prop}
    {publicSolvers : PolyPublicSolverClass draftPolyInterface Within}
    {constituents : PolyUncomposedConstituents draftPolyInterface}
    {naiveWiring : PolySoundNaiveWiring draftPolyInterface Within constituents}
    {rival : PolyAgent draftPolyInterface}
    (hRiv : IsPolyActiveRival scope (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept)
      Within 2 1 false publicSolvers constituents naiveWiring rival)
    (hPub : ∀ p, publicSolvers.Admissible p →
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (publicSolvers.solver p))
    (hConst : scope = .compositional → ∀ c : constituents.ConstituentId,
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (constituents.agent c))
    (hNaive : scope = .compositional → ∀ p, naiveWiring.Admissible p →
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (naiveWiring.wired p))
    (hRouter : scope = .compositional → ∀ r, IsPolyConstituentUncoupledRouter constituents r →
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) r) :
    PolyDeterministicFails
      (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ |
      ⟨base, _, t, ht, w, hw, postPolicy, postPolicyLegal, rfl⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩ | ⟨hScope, hR⟩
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
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm
  · exact hRouter hScope rival hR

private def draftStochasticCandidate : TrackBCandidate Bool draftPolyInterface where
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

private theorem draftLearner_delayed_unpermuted_solves (secret : Bool) :
    (PolyKernel.stateAt
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftLearner (0, false) 6).2 = true := by
  have hId := draftLearner_delayed_joint_solves
    (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
    (PolyObsRelabel.id draftPolyInterface) secret
  have hL1 := loop_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
    draftLearner (0, false) 6
  have hL2 := loop_relabelPolyWorld_id
    (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
    draftLearner (0, false) 6
  change (PolyKernel.loop
    (permutePolyWorld (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
      (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
    draftLearner (0, false) 6).1.2 = true at hId
  rw [hL1, hL2] at hId
  exact hId

private theorem quarter_mul_bool_le_quarter : ∀ b : Bool,
    (1 - (1 : ℚ) / 4) * 0 + (1 : ℚ) / 4 * (if b then (0 : ℚ) else 1) ≤ (1 : ℚ) / 4
  | true => by
    change (1 - (1 : ℚ) / 4) * 0 + (1 : ℚ) / 4 * 0 ≤ (1 : ℚ) / 4
    rw [mul_zero, mul_zero, add_zero]
    exact le_of_lt quarter_bounds.1
  | false => by
    change (1 - (1 : ℚ) / 4) * 0 + (1 : ℚ) / 4 * 1 ≤ (1 : ℚ) / 4
    rw [mul_zero, zero_add, mul_one]

private def draftDelayedRegretSpec :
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
    · have hStep : (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false).step =
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true).step :=
        eq_of_heq (polyWorld_step_heq hw)
      exact Bool.noConfusion (congrArg Prod.snd
        (congrFun (congrFun hStep (2, false)) ⟨0, draftPolyInterface.maxActions.positive⟩))
    · have hStep : (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true).step =
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false).step :=
        eq_of_heq (polyWorld_step_heq hw)
      exact Bool.noConfusion (congrArg Prod.snd
        (congrFun (congrFun hStep (2, false)) ⟨0, draftPolyInterface.maxActions.positive⟩))
    · rfl

private theorem draftStochastic_joint_expectedRegret :
    PolyJointRelabelExpectedRegretInvariant draftDelayedRegretSpec
      draftStochasticCandidate.seeded := by
  intro π σ secret h hMin
  dsimp only [draftDelayedRegretSpec, polyDelayedTwoPhaseClass, polyTraceOf]
  rw [skewedBoolDist_expect]
  have hWin := draftLearner_delayed_joint_solves π σ secret
  change (1 - (1 : ℚ) / 4) *
      (if (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
          draftLearner (0, false) 6).2 then (0 : ℚ) else 1) +
      (1 : ℚ) / 4 *
      (if (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
          draftConstPolyAgent (0, false) 6).2 then (0 : ℚ) else 1) ≤ (1 : ℚ) / 4
  rw [hWin]
  exact quarter_mul_bool_le_quarter _

private theorem draftDelayedRegret_notMeets_of_detFail
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed draftPolyInterface)
    (hFail : ∀ seed ∈ rivalDist.support,
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((draftDelayedRegretSpec.withDist rivalDist).upTo 6) rival := by
  intro hMet
  rw [polyMeetsExpectedRegret_upTo_iff] at hMet
  let rF : RivalSeed → ℚ := fun s =>
    if (polyTraceOf
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false)
      (rival.agent s) (0, false) 6).1.2 then 0 else 1
  let rT : RivalSeed → ℚ := fun s =>
    if (polyTraceOf
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true)
      (rival.agent s) (0, false) 6).1.2 then 0 else 1
  have hF := hMet false 6 le_rfl le_rfl
  have hT := hMet true 6 le_rfl le_rfl
  dsimp only [PolyExpectedRegretSpec.withDist, draftDelayedRegretSpec,
    polyDelayedTwoPhaseClass] at hF hT
  have hF' : rivalDist.expect rF ≤ (1 : ℚ) / 4 := hF
  have hT' : rivalDist.expect rT ≤ (1 : ℚ) / 4 := hT
  have hPointwise : ∀ s ∈ rivalDist.support, (1 : ℚ) ≤ rF s + rT s := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := hFail s hs
    cases idx
    · have hN : (polyTraceOf
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false)
          (rival.agent s) (0, false) 6).1.2 = false :=
        Bool.eq_false_iff.mpr hIdxFail
      dsimp only [rF, rT]
      rw [hN]
      cases (polyTraceOf
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true)
          (rival.agent s) (0, false) 6).1.2
      · change (1 : ℚ) ≤ 1 + 1
        exact le_add_of_nonneg_right zero_le_one
      · change (1 : ℚ) ≤ 1 + 0
        rw [add_zero]
    · have hN : (polyTraceOf
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true)
          (rival.agent s) (0, false) 6).1.2 = false :=
        Bool.eq_false_iff.mpr hIdxFail
      dsimp only [rF, rT]
      rw [hN]
      cases (polyTraceOf
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false)
          (rival.agent s) (0, false) 6).1.2
      · change (1 : ℚ) ≤ 1 + 1
        exact le_add_of_nonneg_left zero_le_one
      · change (1 : ℚ) ≤ 0 + 1
        rw [zero_add]
  have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 :=
    le_trans (le_of_eq (rivalDist.expect_const 1).symm)
      (le_trans (rivalDist.expect_mono hPointwise)
        (le_trans (le_of_eq (rivalDist.expect_add rF rT)) (add_le_add hF' hT')))
  rw [quarter_add_quarter] at hOneLe
  exact not_lt_of_ge hOneLe half_bounds.2

private theorem draftStochastic_pos_expectedRegret (secret : Bool)
    (hSecretFail : ¬ (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept).Goal secret
      (polyTraceOf (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
        draftConstPolyAgent (0, false))) :
    0 < draftDelayedRegretSpec.dist.expect (fun s =>
      draftDelayedRegretSpec.regret secret 6
        (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world secret)
          (draftStochasticCandidate.seeded.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start secret))) := by
  dsimp only [draftDelayedRegretSpec, polyDelayedTwoPhaseClass, polyTraceOf]
  rw [skewedBoolDist_expect]
  have hWin := draftLearner_delayed_unpermuted_solves secret
  have hFail : (PolyKernel.stateAt
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftConstPolyAgent (0, false) 6).2 = false :=
    Bool.eq_false_iff.mpr hSecretFail
  change 0 < (1 - (1 : ℚ) / 4) *
      (if (PolyKernel.stateAt
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
          draftLearner (0, false) 6).2 then (0 : ℚ) else 1) +
      (1 : ℚ) / 4 *
      (if (PolyKernel.stateAt
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
          draftConstPolyAgent (0, false) 6).2 then (0 : ℚ) else 1)
  rw [hWin, hFail]
  simp only [↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, mul_one]
  exact quarter_bounds.1

theorem inhabited_expectedRegret_draft :
    ∃ (rspec : TrackBExpectedRegretSpec Bool draftPolyInterface)
      (candidate : TrackBCandidate Bool draftPolyInterface),
      TrackBExpectedRegretStatement rspec candidate ∧
      ∃ i : rspec.family.Index,
        0 < rspec.spec.dist.expect (fun s =>
          rspec.spec.regret i rspec.maxHorizon
            (polyTraceOf (rspec.family.world i) (candidate.seeded.agent s)
              (rspec.family.start i))) :=
  let rspec : TrackBExpectedRegretSpec Bool draftPolyInterface :=
    { scope := .monolithicTrackB
      family := polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept
      spec := draftDelayedRegretSpec
      maxHorizon := 6
      maxBytes := 2
      maxEncodeWork := 2
      maxDecodeWork := 2
      maxMemoryBytes := 2
      maxWorkPerStep := 1
      cutoff := 2
      freezeWindow := 1
      cutoffPos := Nat.zero_lt_two
      beforeHorizon := by decide
      horizonActive := le_rfl
      requirePerceiving := false
      publicSolvers := draftPublicSolvers
      constituents := draftEmptyConstituents
      naiveWiring := draftNaiveWiring }
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hConstDetFail : PolyDeterministicFails
      (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) draftConstPolyAgent :=
    polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
      draftConstPolyAgent (w := 0) (Nat.zero_le 1)
      (hConstFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  Exists.elim hConstDetFail fun secret hSecretFail =>
    ⟨rspec, draftStochasticCandidate,
      { frame2 :=
          { cutoffPos := rspec.cutoffPos
            beforeHorizon := rspec.beforeHorizon
            horizonActive := rspec.horizonActive
            candidateMeets := draftStochastic_joint_expectedRegret.toMeets
            candidateWithin := fun | false => draftLearnerWithin | true => draftConstWithin
            beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
              draftDelayedRegret_notMeets_of_detFail _ rivalDist rival fun seed hs =>
                delayedTwoPhase_activeRival_detFail (hMix seed hs)
                  (fun _ _ => ⟨secret, hSecretFail⟩)
                  (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
                  (fun h => Frame2Scope.noConfusion h)
            constituentsDistinct := fun h => Frame2Scope.noConfusion h
            naiveWiringCovers := fun h => Frame2Scope.noConfusion h
            nonDecomposable := fun h => Frame2Scope.noConfusion h
            nonFactorized := fun h => Frame2Scope.noConfusion h }
        jointRelabelInvariant := draftStochastic_joint_expectedRegret
        codecWithin := fun
          | false => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
          | true => ⟨Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
        stepWorkWithin := fun _ => le_rfl },
      ⟨secret, draftStochastic_pos_expectedRegret secret hSecretFail⟩⟩

theorem inhabited_highProb_draft :
    ∃ (hspec : TrackBHighProbSpec Bool draftPolyInterface)
      (candidate : TrackBCandidate Bool draftPolyInterface),
      TrackBHighProbStatement hspec candidate ∧
      ∃ i : hspec.family.Index,
        0 < hspec.spec.dist.failProb (fun s =>
          ¬ hspec.spec.Goal i
            (polyTraceOf (hspec.family.world i) (candidate.seeded.agent s)
              (hspec.family.start i))) :=
  let d := skewedBoolDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2
  let task := polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept
  let hpSpec := PolyHighProbSpec.ofPolyTask task d ((1 : ℚ) / 4)
    quarter_bounds.1 quarter_bounds.2.2
  let hspec : TrackBHighProbSpec Bool draftPolyInterface :=
    { scope := .monolithicTrackB
      family := polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept
      spec := hpSpec
      maxBytes := 2
      maxEncodeWork := 2
      maxDecodeWork := 2
      maxMemoryBytes := 2
      maxWorkPerStep := 1
      cutoff := 2
      freezeWindow := 1
      cutoffPos := Nat.zero_lt_two
      beforeHorizon := by decide
      requirePerceiving := false
      publicSolvers := draftPublicSolvers
      constituents := draftEmptyConstituents
      naiveWiring := draftNaiveWiring }
  have hJoint : PolyJointRelabelHighProbInvariant hspec.spec draftStochasticCandidate.seeded :=
    fun π σ secret => by
      change d.failProb (fun b =>
        ¬ (PolyKernel.stateAt
            (permutePolyWorld π (relabelPolyWorld σ
              (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
            (draftStochasticCandidate.seeded.agent b) (0, false) 6).2 = true) ≤ (1 : ℚ) / 4
      have hWin := draftLearner_delayed_joint_solves π σ secret
      by_cases hConst : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
          draftConstPolyAgent (0, false) 6).2 = true
      · rw [skewedBoolDist_failProb_none ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 _
          (not_not.mpr hWin) (not_not.mpr hConst)]
        exact le_of_lt quarter_bounds.1
      · rw [skewedBoolDist_failProb_trueOnly ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 _
          (not_not.mpr hWin) hConst]
  have hNotMeetsOfDetFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed draftPolyInterface),
      (∀ seed ∈ rivalDist.support, PolyDeterministicFails task (rival.agent seed)) →
      ¬ PolyMeetsHighProb (hpSpec.withDist rivalDist) rival :=
    fun _ rivalDist rival hFail hMet =>
      let pF : _ → Prop := fun s =>
        ¬ task.Goal false
          (polyTraceOf (task.family.world false) (rival.agent s) (task.family.start false))
      let pT : _ → Prop := fun s =>
        ¬ task.Goal true
          (polyTraceOf (task.family.world true) (rival.agent s) (task.family.start true))
      have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 :=
        le_trans (le_of_eq rivalDist.failProb_univ.symm)
          (le_trans
            (rivalDist.failProb_mono fun s hs _ =>
              Exists.elim (hFail s hs) fun idx hIdxFail =>
                match idx, hIdxFail with
                | false, h => Or.inl h
                | true, h => Or.inr h)
            (le_trans (rivalDist.failProb_union_le pF pT)
              (add_le_add (hMet false) (hMet true))))
      not_lt_of_ge (quarter_add_quarter ▸ hOneLe) half_bounds.2
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hConstDetFail : PolyDeterministicFails task draftConstPolyAgent :=
    polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
      draftConstPolyAgent (w := 0) (Nat.zero_le 1)
      (hConstFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  ⟨hspec, draftStochasticCandidate,
    { frame2 :=
        { cutoffPos := hspec.cutoffPos
          beforeHorizon := hspec.beforeHorizon
          candidateMeets := hJoint.toMeets
          candidateWithin := fun | false => draftLearnerWithin | true => draftConstWithin
          beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
            hNotMeetsOfDetFail _ rivalDist rival fun seed hs =>
              delayedTwoPhase_activeRival_detFail (hMix seed hs)
                (fun _ _ => hConstDetFail)
                (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
                (fun h => Frame2Scope.noConfusion h)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun
        | false => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
        | true => ⟨Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl },
    Exists.elim hConstDetFail fun secret hSecretFail =>
      ⟨secret,
        (skewedBoolDist_failProb_trueOnly ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2
          (fun b => ¬ (PolyKernel.stateAt
            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
            (draftStochasticCandidate.seeded.agent b) (0, false) 6).2 = true)
          (not_not.mpr (draftLearner_delayed_unpermuted_solves secret))
          hSecretFail).symm ▸ quarter_bounds.1⟩⟩

private theorem polyCodecWithin_oneByte_embed_fin256 {iface : PolyInterface}
    {agent : PolyAgent iface} {maxEnc maxDec maxMem : Nat}
    (hOne : PolyCodecWithin agent 1 maxEnc maxDec maxMem) :
    Nonempty (agent.Memory ↪ Fin 256) := by
  rcases hOne with ⟨_, codec, hBytes, _, _, _, _⟩
  have hRt : ∀ (a : agent.Memory) (suffix : List UInt8),
      codec.format.decode (codec.format.encode a ++ suffix) = some (a, suffix) := by
    intro a suffix
    have h := ExactCodec.roundtrip_exact codec a suffix
    rwa [codec.encodeMatches, codec.decodeMatches] at h
  by_cases hEmpty : ∃ x : agent.Memory, codec.format.encode x = []
  · obtain ⟨x0, hx0⟩ := hEmpty
    have hSub : ∀ x y : agent.Memory, x = y := fun x y => by
      have hRx := hRt x0 (codec.format.encode x)
      have hRy := hRt x []
      rw [hx0, List.nil_append] at hRx
      rw [List.append_nil] at hRy
      have hxEq : x0 = x := congrArg Prod.fst (Option.some.inj (hRx.symm.trans hRy))
      have hRx2 := hRt x0 (codec.format.encode y)
      have hRy2 := hRt y []
      rw [hx0, List.nil_append] at hRx2
      rw [List.append_nil] at hRy2
      have hyEq : x0 = y := congrArg Prod.fst (Option.some.inj (hRx2.symm.trans hRy2))
      exact hxEq.symm.trans hyEq
    exact ⟨⟨fun _ => ⟨0, by decide⟩, fun x y _ => hSub x y⟩⟩
  · have hLen1 : ∀ x : agent.Memory, ∃ b : UInt8, codec.format.encode x = [b] := fun x => by
      have hLe : (codec.format.encode x).length ≤ 1 := Nat.le_trans (codec.encodedBounded x) hBytes
      cases hList : codec.format.encode x with
      | nil => exact False.elim (hEmpty ⟨x, hList⟩)
      | cons b rest =>
        cases rest with
        | nil => exact ⟨b, rfl⟩
        | cons _ _ =>
          rw [hList] at hLe
          exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLe))
    let enc : agent.Memory → Fin 256 := fun x =>
      let b := Classical.choose (hLen1 x)
      ⟨b.toNat, b.toBitVec.isLt⟩
    refine ⟨⟨enc, fun x y hEq => ?_⟩⟩
    have hNatEq : (Classical.choose (hLen1 x)).toNat = (Classical.choose (hLen1 y)).toNat :=
      congrArg Fin.val hEq
    have hByteEq : Classical.choose (hLen1 x) = Classical.choose (hLen1 y) :=
      UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNatEq)
    have hEncEq : codec.format.encode x = codec.format.encode y := by
      rw [Classical.choose_spec (hLen1 x), Classical.choose_spec (hLen1 y), hByteEq]
    have hRx := hRt x []
    have hRy := hRt y []
    rw [hEncEq] at hRx
    exact congrArg Prod.fst (Option.some.inj (hRx.symm.trans hRy))

private theorem fin_surjective_of_injective {n : ℕ} {f : Fin n → Fin n}
    (hInj : Function.Injective f) : Function.Surjective f := by
  intro y
  let g : ℕ → ℕ := fun k => if h : k < n then (f ⟨k, h⟩).val else 0
  let S : Finset ℕ := (Finset.range n).image g
  have hSub : S ⊆ Finset.range n := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hkLt : k < n := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by simp only [g, hkLt, ↓reduceDIte]; exact (f ⟨k, hkLt⟩).isLt)
  have hInjOn : Set.InjOn g (Finset.range n) := by
    intro k1 hk1 k2 hk2 hEq
    have h1 : k1 < n := Finset.mem_range.mp hk1
    have h2 : k2 < n := Finset.mem_range.mp hk2
    simp only [g, h1, h2, ↓reduceDIte] at hEq
    exact congrArg Fin.val (hInj (Fin.ext hEq))
  have hCard : (Finset.range n).card ≤ S.card := by
    rw [Finset.card_image_of_injOn hInjOn]
  have hEqSet : S = Finset.range n := Finset.eq_of_subset_of_card_le hSub hCard
  have hyMem : y.val ∈ S := hEqSet.symm ▸ Finset.mem_range.mpr y.isLt
  rcases Finset.mem_image.mp hyMem with ⟨k, hk, hgk⟩
  have hkLt : k < n := Finset.mem_range.mp hk
  simp only [g, hkLt, ↓reduceDIte] at hgk
  exact ⟨⟨k, hkLt⟩, Fin.ext hgk⟩

def oneBytePiface : PolyInterface where
  maxActions := ⟨256, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

private def oneByteFin256Codec : ExactCodec (Fin 256) Unit where
  format := Format.fin 1 256
  exact := Format.fin_exact 1 256 (by decide)
  budget :=
    { maxBytes := 1
      encodeWorkBound := 1
      decodeWorkBound := 1
      memoryBoundBytes := 1 }
  encodedBounded x := le_of_eq (by
    simp only [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length])
  encodeCosted x := CostedWith.op () ((Format.fin 1 256).encode x)
  decodeCosted bytes := CostedWith.op () ((Format.fin 1 256).decode bytes)
  encodeMatches x := CostedWith.op_val () ((Format.fin 1 256).encode x)
  decodeMatches bytes := CostedWith.op_val () ((Format.fin 1 256).decode bytes)
  encodeWork κ := κ ()
  decodeWork κ := κ ()
  encodeWithin κ x := CostedWith.op_within () ((Format.fin 1 256).encode x) κ
  decodeWithin κ bytes := CostedWith.op_within () ((Format.fin 1 256).decode bytes) κ
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

theorem trackB_oneByte_zeroPostCutoff_refuted_by_polyFreezeAt :
    ∃ (task : PolyTask oneBytePiface) (learner : PolyAgent oneBytePiface),
      2 < task.horizon ∧
      PolyCodecWithin learner 1 1 1 1 ∧
      PolyDeterministicMeets task ⟨fun _ : Unit => learner⟩ ∧
      (∀ rival, PolyExperienceFree rival → PolyDeterministicFails task rival) ∧
      (∀ rival, PolyReactive rival → PolyDeterministicFails task rival) ∧
      (∀ (rival : PolyAgent oneBytePiface) (maxEnc maxDec maxMem : Nat),
        PolyCodecWithin rival 1 maxEnc maxDec maxMem →
        PolyFreezesWithWindowOnClass task.family rival 2 0 →
        PolyDeterministicFails task rival) ∧
      PolyMeetsSingle task (polyFreezeAt 2 learner) ∧
      ∀ (spec : TrackBRungSpec Unit oneBytePiface)
        (candidate : TrackBCandidate Unit oneBytePiface),
        spec.task = task →
        spec.cutoff = 2 →
        1 ≤ spec.maxBytes →
        1 ≤ spec.maxEncodeWork →
        1 ≤ spec.maxDecodeWork →
        1 ≤ spec.maxMemoryBytes →
        ¬ TrackBRungStatement spec candidate :=
  let cuePercept : Fin 256 → PolyPercept oneBytePiface := fun i =>
    { obs := ⟨[⟨0, i.val.toUInt64⟩], le_rfl, #v[], #v[]⟩
      available := ActionMask.all oneBytePiface.maxActions
      reward := .zero
      signals := #v[] }
  let quietPercept : PolyPercept oneBytePiface :=
    { obs := ⟨[⟨1, 0⟩], le_rfl, #v[], #v[]⟩
      available := ActionMask.all oneBytePiface.maxActions
      reward := .zero
      signals := #v[] }
  let world : Fin 256 → PolyWorld oneBytePiface := fun i =>
    { State := ℕ
      step t _ := t + 1
      percept t := if t = 0 then cuePercept i else quietPercept }
  have hUInt64Val : ∀ i : Fin 256, i.val.toUInt64.toNat = i.val := fun i =>
    Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by decide : 256 < UInt64.size))
  have hWorldIdxEq : ∀ {a b : Fin 256}, world a = world b → a = b := fun {a b} hw =>
    let hP := congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.2) 0
    let hVal : a.val.toUInt64 = b.val.toUInt64 :=
      congrArg Features.SensorWord.value
        (List.cons.inj (congrArg (fun p : PolyPercept oneBytePiface => p.obs.tokens) hP)).1
    Fin.ext ((hUInt64Val a).symm.trans ((congrArg UInt64.toNat hVal).trans (hUInt64Val b)))
  let task : PolyTask oneBytePiface :=
    { family := ⟨Fin 256, world, fun _ => 0⟩
      horizon := 3
      Goal i tr := (tr 2).2 = i
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 2 (Nat.le_succ 2)]; exact h
      sameWorld _ _ hw _ _ h := by have hEq := hWorldIdxEq hw; subst hEq; exact h }
  let learner : PolyAgent oneBytePiface :=
    { Memory := Fin 256
      initial := ⟨0, Nat.zero_lt_succ 255⟩
      act mem p :=
        let nextMem : Fin 256 :=
          match p.obs.tokens with
          | w :: _ =>
            if w.channel == 0 then
              if h : w.value.toNat < 256 then ⟨w.value.toNat, h⟩ else mem
            else mem
          | [] => mem
        (chooseLegal p.available mem, nextMem)
      legal _ p := chooseLegal_allowed p.available _ }
  have hWorldState : ∀ (i : Fin 256) (ag : PolyAgent oneBytePiface) (t : ℕ),
      PolyKernel.stateAt (world i) ag 0 t = t := fun i ag t => by
    induction t with
    | zero => rfl
    | succ t ih => exact (polyStateAt_step (world i) ag 0 t).trans (congrArg Nat.succ ih)
  have hLearnerStep0 : ∀ i : Fin 256, PolyKernel.loop (world i) learner 0 1 = (1, i) := fun i =>
    polyLoop_step (t := 0) (polyLoop_0 (world i) learner 0) (by
      have hVal := hUInt64Val i
      have hLt : i.val.toUInt64.toNat < 256 := hVal.symm ▸ i.isLt
      change (1, if h : i.val.toUInt64.toNat < 256 then ⟨i.val.toUInt64.toNat, h⟩
        else ⟨0, Nat.zero_lt_succ 255⟩) = (1, i)
      rw [dite_eq_left hLt]
      exact Prod.ext rfl (Fin.ext hVal))
  have hLearnerMeets : PolyMeetsSingle task learner := fun i =>
    (polyActionAt_of_loop (polyLoop_step (t := 1) (hLearnerStep0 i) rfl)).trans
      (chooseLegal_all (iface := oneBytePiface) i)
  have hFreezeMeets : PolyMeetsSingle task (polyFreezeAt 2 learner) := fun i =>
    (congrArg (fun tr => (tr 2).2)
      (polyFreezeAt_trace_eq_polyFreezeWindowAt (world i) 0 2 learner)).trans
      ((polyActionAt_of_loop (polyFreezeWindowAt_loop_le (world i) 0 2 0 learner
        (fun mem _ _ curr => (learner.act mem curr).1)
        (fun mem _ _ curr => learner.legal mem curr) le_rfl)).trans (hLearnerMeets i))
  have hFrozen0Fail : ∀ rival,
      PolyFreezesWithWindowFrom rival rival.initial 0 →
      PolyDeterministicFails task rival := fun rival hFroz =>
    Classical.byContradiction fun hNoFail => by
      have h0 : PolyKernel.actionAt (world ⟨0, Nat.zero_lt_succ 255⟩) rival 0 2 =
          ⟨0, Nat.zero_lt_succ 255⟩ :=
        Classical.byContradiction fun h => hNoFail ⟨⟨0, Nat.zero_lt_succ 255⟩, h⟩
      have h1 : PolyKernel.actionAt (world ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 254)⟩)
          rival 0 2 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 254)⟩ :=
        Classical.byContradiction fun h =>
          hNoFail ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 254)⟩, h⟩
      have hRespEq :
          PolyKernel.response (rival.resume rival.initial)
            (PolyKernel.perceptAt (world ⟨0, Nat.zero_lt_succ 255⟩) rival 0) 2 =
          PolyKernel.response (rival.resume rival.initial)
            (PolyKernel.perceptAt (world ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 254)⟩) rival 0)
            2 := by
        refine (polyFreezesWithWindowFrom_iff_recentAgree.mp hFroz) _ _ 2 fun k hle hwin => ?_
        have hk2 : k = 2 := Nat.le_antisymm hle hwin
        subst hk2
        unfold PolyKernel.perceptAt
        rw [hWorldState ⟨0, Nat.zero_lt_succ 255⟩ rival 2,
          hWorldState ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 254)⟩ rival 2]
        rfl
      have hActEq :=
        (PolyKernel.actionAt_response (world ⟨0, Nat.zero_lt_succ 255⟩) rival 0 2).trans
          (hRespEq.trans
            (PolyKernel.actionAt_response
              (world ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 254)⟩) rival 0 2).symm)
      rw [h0, h1] at hActEq
      exact Nat.zero_ne_one (congrArg Fin.val hActEq)
  have hOneByteInternalFail : ∀ (rival : PolyAgent oneBytePiface) (maxEnc maxDec maxMem : Nat),
      PolyCodecWithin rival 1 maxEnc maxDec maxMem →
      PolyFreezesWithWindowOnClass task.family rival 2 0 →
      PolyDeterministicFails task rival := fun rival _ _ _ hCod hFroz =>
    Classical.byContradiction fun hNoFail => by
      have hAll : ∀ i : Fin 256, PolyKernel.actionAt (world i) rival 0 2 = i := fun i =>
        Classical.byContradiction fun h => hNoFail ⟨i, h⟩
      have hMemInj :
          Function.Injective (fun i : Fin 256 => PolyKernel.memoryAt (world i) rival 0 2) :=
        fun i1 i2 hEq => by
          have hActEq : PolyKernel.actionAt (world i1) rival 0 2 =
              PolyKernel.actionAt (world i2) rival 0 2 := by
            dsimp only at hEq
            unfold PolyKernel.actionAt PolyKernel.perceptAt
            rw [hEq, hWorldState i1 rival 2, hWorldState i2 rival 2]
            rfl
          rw [hAll i1, hAll i2] at hActEq
          exact hActEq
      obtain ⟨⟨enc, hEncInj⟩⟩ := polyCodecWithin_oneByte_embed_fin256 hCod
      obtain ⟨i0, hi0⟩ := fin_surjective_of_injective (fun _ _ h => hMemInj (hEncInj h))
        (enc rival.initial)
      exact hNoFail (hFrozen0Fail rival ((hEncInj hi0) ▸ hFroz i0))
  ⟨task, learner, Nat.lt_succ_self 2,
    ⟨Unit, oneByteFin256Codec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    fun _ => hLearnerMeets,
    fun rival hFree =>
      hFrozen0Fail rival (hFree.freezesWithWindowOnClass task.family 0 0 ⟨0, Nat.zero_lt_succ 255⟩),
    fun rival hReact =>
      hFrozen0Fail rival
        (hReact.freezesWithWindowOnClass task.family 0 0 ⟨0, Nat.zero_lt_succ 255⟩),
    hOneByteInternalFail, hFreezeMeets,
    fun spec _ hTask hCut hB hE hD hM holds =>
      TrackBRungStatement.impossible_of_bounded_freezeAt_solver learner
        ⟨Unit, oneByteFin256Codec, hB, hE, hD, hM, le_rfl⟩
        (by rw [hTask, hCut]; exact hFreezeMeets) holds⟩

private def trackBPacTrapLen (δ : ℚ) : ℕ :=
  Nat.log 2 δ.den + 1

private theorem trackBPacTrapLen_pos (δ : ℚ) : 0 < trackBPacTrapLen δ :=
  Nat.succ_pos _

private theorem inv_two_pow_trackBPacTrapLen_le {δ : ℚ} (hPos : 0 < δ) :
    (1 : ℚ) / ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ) ≤ δ :=
  let hDenLt := Nat.lt_pow_succ_log_self Nat.one_lt_two δ.den
  let hDenPosQ : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos'.mpr δ.den_pos
  let hPowPosQ : (0 : ℚ) < ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_pos'.mpr (Nat.two_pow_pos _)
  let hOneLeNum : (1 : ℚ) ≤ (δ.num : ℚ) := by
    have h1 : (1 : ℤ) ≤ δ.num := Int.add_one_le_iff.mpr (Rat.num_pos.mpr hPos)
    exact_mod_cast h1
  let hStep1 : (1 : ℚ) / ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ) ≤ (1 : ℚ) / (δ.den : ℚ) := by
    rw [div_le_div_iff₀ hPowPosQ hDenPosQ, one_mul, one_mul]
    exact Nat.cast_le.mpr (Nat.le_of_lt hDenLt)
  le_trans hStep1
    (le_trans (div_le_div_of_nonneg_right hOneLeNum (le_of_lt hDenPosQ))
      (le_of_eq (Rat.num_div_den δ)))

private theorem trackBTestBit_xor_iff_eq {k a b : ℕ} (ha : a < 2 ^ k) (flip : Bool) :
    (∀ j < k, (if flip then !(a.testBit j) else a.testBit j) = b.testBit j) ↔
      a = if flip then (b % 2 ^ k) ^^^ (2 ^ k - 1) else b % 2 ^ k := by
  have hModLt : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
  have hMaskLt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one
  have hXorLt : (b % 2 ^ k) ^^^ (2 ^ k - 1) < 2 ^ k := Nat.xor_lt_two_pow hModLt hMaskLt
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hBits
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < k
      · rw [hBits j hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      · have hGe : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hGe),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hModLt hGe)]
    · intro hEq j hj
      rw [hEq, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · simp only [↓reduceIte]
    constructor
    · intro hBits
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < k
      · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
          decide_eq_true hj, Bool.true_and, Bool.xor_true]
        have hJ := hBits j hj
        rw [← hJ]
        cases a.testBit j <;> rfl
      · have hGe : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hGe),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hXorLt hGe)]
    · intro hEq j hj
      rw [hEq, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, Bool.true_and, Bool.xor_true, Bool.not_not]

private def trackBPacBitsNat (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * trackBPacBitsNat (fun j => f (j + 1)) n + if f 0 then 1 else 0

private theorem trackBPacBitsNat_testBit (f : ℕ → Bool) :
    ∀ (n j : ℕ), j < n → (trackBPacBitsNat f n).testBit j = f j
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | n + 1, 0, _ => by
    cases h0 : f 0
    · simp only [trackBPacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_zero, Nat.mul_mod_right]
      rfl
    · simp only [trackBPacBitsNat, h0, ↓reduceIte, Nat.testBit_zero, Nat.mul_add_mod]
      rfl
  | n + 1, j + 1, hj => by
    cases h0 : f 0
    · simp only [trackBPacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact trackBPacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)
    · simp only [trackBPacBitsNat, h0, ↓reduceIte, Nat.testBit_succ,
        Nat.mul_add_div (by decide : 0 < 2)]
      exact trackBPacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)

private def trackBPacQuiet : PolyPercept perceivingPolyInterface :=
  mkTokenPercept perceivingHasTok perceivingTok0 .zero

private def trackBPacHit : PolyPercept perceivingPolyInterface :=
  mkTokenPercept perceivingHasTok perceivingTok1 .zero

private def trackBPacTrapWorld (idx : Option ℕ × ℕ) : PolyWorld perceivingPolyInterface where
  State := ℕ × Bool
  step s a := (s.1 + 1, s.2 && decide ((a.val == 1) = idx.2.testBit s.1))
  percept s := if idx.1 = some s.1 then trackBPacHit else trackBPacQuiet

private def trackBPacTrapClass : PolyWorldClass perceivingPolyInterface where
  Index := Option ℕ × ℕ
  world idx := trackBPacTrapWorld idx
  start _ := (0, true)

private theorem trackBPacTrapWorld_state_fst (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface)
    (agent : PolyAgent perceivingPolyInterface) : ∀ t : ℕ,
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      agent (0, true) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      agent (0, true) t).1 + 1 = t + 1
    rw [trackBPacTrapWorld_state_fst idx π σ agent t]

private theorem trackBPacTrapWorld_percept_eq (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface)
    (agent : PolyAgent perceivingPolyInterface) (t : ℕ) :
    PolyKernel.perceptAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      agent (0, true) t =
      permutePolyPercept π (relabelPolyPercept σ
        (if idx.1 = some t then trackBPacHit else trackBPacQuiet)) := by
  change permutePolyPercept π (relabelPolyPercept σ
    (if idx.1 = some (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
        agent (0, true) t).1
      then trackBPacHit else trackBPacQuiet)) = _
  rw [trackBPacTrapWorld_state_fst idx π σ agent t]

private def trackBPacTrapLearner (k : ℕ) (seed : Fin (2 ^ k)) :
    PolyAgent perceivingPolyInterface where
  Memory := Fin (k + 4) × Bool × Option Features.SensorWord
  initial := (⟨0, Nat.zero_lt_succ _⟩, false, none)
  act m percept :=
    let step := m.1
    let flag := m.2.1
    let prevTok := m.2.2
    let nextStep : Fin (k + 4) :=
      if h : step.val + 1 < k + 4 then ⟨step.val + 1, h⟩ else step
    let tok := percept.obs.tokens.head?
    let nextFlag : Bool :=
      if step.val = k + 1 then tok != prevTok
      else if step.val = k + 2 then flag && (tok != prevTok)
      else flag
    let nextTok : Option Features.SensorWord :=
      if step.val = k ∨ step.val = k + 1 then tok else prevTok
    let chosen : PolyAction perceivingPolyInterface :=
      if step.val < k then
        ⟨if seed.val.testBit step.val then 1 else 0,
          by cases seed.val.testBit step.val <;> decide⟩
      else if step.val = k + 3 then
        ⟨if flag then 1 else 0, by cases flag <;> decide⟩
      else ⟨0, by decide⟩
    (chooseLegal percept.available chosen, (nextStep, nextFlag, nextTok))
  legal _ percept := chooseLegal_allowed percept.available _

private def trackBPacTrapCodec (k : ℕ) :
    ExactCodec (Fin (k + 4) × Bool × Option Features.SensorWord) Unit where
  format := (Format.fin (k + 4) (k + 4)).pair (Format.bool.pair sensorWordFormat.option)
  exact := Format.pair_exact
    (Format.fin_exact (k + 4) (k + 4)
      (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left (by decide : 2 ≤ 256) (k + 4)))))
    (Format.pair_exact Format.bool_exact (Format.option_exact sensorWordFormat_exact))
  budget :=
    { maxBytes := k + 22
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := k + 22 }
  encodedBounded mem := by
    rcases mem with ⟨step, flag, tok⟩
    have hFinLen : ((Format.fin (k + 4) (k + 4)).encode step).length = k + 4 := by
      simp only [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length]
    have hBoolLen : (Format.bool.encode flag).length = 1 := by
      cases flag <;> rfl
    have hOptLen : (sensorWordFormat.option.encode tok).length ≤ 17 := by
      cases tok with
      | none => exact Nat.le_of_lt (by decide)
      | some w =>
        change 1 + (sensorWordFormat.encode w).length ≤ 17
        rw [sensorWordFormat_length]
    simp only [Format.pair, List.length_append, hFinLen, hBoolLen]
    exact Nat.add_le_add_left (Nat.add_le_add_left hOptLen 1) (k + 4)
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin (k + 4) (k + 4)).pair
          (Format.bool.pair sensorWordFormat.option)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin (k + 4) (k + 4)).pair
          (Format.bool.pair sensorWordFormat.option)).decode bytes)))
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
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

private theorem trackBPacTrapLearner_act_fst (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).1 =
      chooseLegal percept.available
        (if m.1.val < k then
          ⟨if seed.val.testBit m.1.val then 1 else 0,
            by cases seed.val.testBit m.1.val <;> decide⟩
        else if m.1.val = k + 3 then
          ⟨if m.2.1 then 1 else 0, by cases m.2.1 <;> decide⟩
        else ⟨0, by decide⟩) :=
  rfl

private theorem trackBPacTrapLearner_act_step (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).2.1 =
      if h : m.1.val + 1 < k + 4 then ⟨m.1.val + 1, h⟩ else m.1 :=
  rfl

private theorem trackBPacTrapLearner_act_flag (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).2.2.1 =
      if m.1.val = k + 1 then percept.obs.tokens.head? != m.2.2
      else if m.1.val = k + 2 then m.2.1 && (percept.obs.tokens.head? != m.2.2)
      else m.2.1 :=
  rfl

private theorem trackBPacTrapLearner_act_tok (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).2.2.2 =
      if m.1.val = k ∨ m.1.val = k + 1 then percept.obs.tokens.head? else m.2.2 :=
  rfl

private theorem trackBPacTrapLearner_step (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) : ∀ (t : ℕ) (ht : t ≤ k + 3),
    (PolyKernel.memoryAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) t).1 = ⟨t, Nat.lt_succ_of_le ht⟩
  | 0, _ => rfl
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
    let s0 : w.State := (0, true)
    have ih := trackBPacTrapLearner_step k seed idx π σ t (Nat.le_of_succ_le ht)
    refine Eq.trans (trackBPacTrapLearner_act_step k seed
      (PolyKernel.memoryAt w (trackBPacTrapLearner k seed) s0 t)
      (PolyKernel.perceptAt w (trackBPacTrapLearner k seed) s0 t)) ?_
    rw [ih]
    exact dite_eq_left (Nat.lt_succ_of_le ht)

private theorem trackBPacTrapWorld_state_fst_plain (idx : Option ℕ × ℕ)
    (agent : PolyAgent perceivingPolyInterface) : ∀ t : ℕ,
    (PolyKernel.stateAt (trackBPacTrapWorld idx) agent (0, true) t).1 = t
  | 0 => rfl
  | t + 1 =>
    (congrArg Prod.fst (polyStateAt_step (trackBPacTrapWorld idx) agent (0, true) t)).trans
      (congrArg Nat.succ (trackBPacTrapWorld_state_fst_plain idx agent t))

private theorem trackBPacTrapWorld_percept_eq_plain (idx : Option ℕ × ℕ)
    (agent : PolyAgent perceivingPolyInterface) (t : ℕ) :
    PolyKernel.perceptAt (trackBPacTrapWorld idx) agent (0, true) t =
      if idx.1 = some t then trackBPacHit else trackBPacQuiet := by
  unfold PolyKernel.perceptAt
  change (if idx.1 = some (PolyKernel.stateAt (trackBPacTrapWorld idx) agent (0, true) t).1
    then trackBPacHit else trackBPacQuiet) = _
  rw [trackBPacTrapWorld_state_fst_plain idx agent t]

private theorem trackBPacTrapLearner_flag_at_horizon (k : ℕ) (seed : Fin (2 ^ k))
    (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    (PolyKernel.memoryAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) (k + 3)).2.1 =
      decide (idx.1 = some (k + 1)) := by
  let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
  let s0 : w.State := (0, true)
  let a := trackBPacTrapLearner k seed
  let tokOf : ℕ → Option Features.SensorWord := fun t =>
    some (relabelSensorWord σ (if idx.1 = some t then perceivingTok1 else perceivingTok0))
  have hHeadAt : ∀ t, (PolyKernel.perceptAt w a s0 t).obs.tokens.head? = tokOf t := by
    intro t
    change (PolyKernel.perceptAt w a (0, true) t).obs.tokens.head? = tokOf t
    rw [trackBPacTrapWorld_percept_eq]
    by_cases hC : idx.1 = some t
    · simp only [hC, ↓reduceIte, tokOf]
      exact congrArg List.head? (relabelTokens_singleton σ perceivingTok1)
    · simp only [hC, ↓reduceIte, tokOf]
      exact congrArg List.head? (relabelTokens_singleton σ perceivingTok0)
  have hKLe3 : k ≤ k + 3 := Nat.le_add_right k 3
  have hK1Le3 : k + 1 ≤ k + 3 := Nat.add_le_add_left (by decide) k
  have hK2Le3 : k + 2 ≤ k + 3 := Nat.add_le_add_left (by decide) k
  have hS0 : (PolyKernel.memoryAt w a s0 k).1 = ⟨k, Nat.lt_succ_of_le hKLe3⟩ :=
    trackBPacTrapLearner_step k seed idx π σ k hKLe3
  have hS1 : (PolyKernel.memoryAt w a s0 (k + 1)).1 = ⟨k + 1, Nat.lt_succ_of_le hK1Le3⟩ :=
    trackBPacTrapLearner_step k seed idx π σ (k + 1) hK1Le3
  have hS2 : (PolyKernel.memoryAt w a s0 (k + 2)).1 = ⟨k + 2, Nat.lt_succ_of_le hK2Le3⟩ :=
    trackBPacTrapLearner_step k seed idx π σ (k + 2) hK2Le3
  have hTokK1 : (PolyKernel.memoryAt w a s0 (k + 1)).2.2 = tokOf k := by
    refine Eq.trans (trackBPacTrapLearner_act_tok k seed
      (PolyKernel.memoryAt w a s0 k) (PolyKernel.perceptAt w a s0 k)) ?_
    rw [hS0, hHeadAt k]
    exact ite_eq_left (Or.inl rfl)
  have hFlagK2 : (PolyKernel.memoryAt w a s0 (k + 2)).2.1 = (tokOf (k + 1) != tokOf k) := by
    refine Eq.trans (trackBPacTrapLearner_act_flag k seed
      (PolyKernel.memoryAt w a s0 (k + 1)) (PolyKernel.perceptAt w a s0 (k + 1))) ?_
    rw [hS1, hTokK1, hHeadAt (k + 1)]
    exact ite_eq_left rfl
  have hTokK2 : (PolyKernel.memoryAt w a s0 (k + 2)).2.2 = tokOf (k + 1) := by
    refine Eq.trans (trackBPacTrapLearner_act_tok k seed
      (PolyKernel.memoryAt w a s0 (k + 1)) (PolyKernel.perceptAt w a s0 (k + 1))) ?_
    rw [hS1, hHeadAt (k + 1)]
    exact ite_eq_left (Or.inr rfl)
  have hK2NeK1 : k + 2 ≠ k + 1 := Nat.ne_of_gt (Nat.lt_succ_self (k + 1))
  have hFlagK3 : (PolyKernel.memoryAt w a s0 (k + 3)).2.1 =
      ((tokOf (k + 1) != tokOf k) && (tokOf (k + 2) != tokOf (k + 1))) := by
    refine Eq.trans (trackBPacTrapLearner_act_flag k seed
      (PolyKernel.memoryAt w a s0 (k + 2)) (PolyKernel.perceptAt w a s0 (k + 2))) ?_
    rw [hS2, hFlagK2, hTokK2, hHeadAt (k + 2)]
    simp only [hK2NeK1, ↓reduceIte]
  change (PolyKernel.memoryAt w a s0 (k + 3)).2.1 = decide (idx.1 = some (k + 1))
  rw [hFlagK3]
  have hRelNe : relabelSensorWord σ perceivingTok1 ≠ relabelSensorWord σ perceivingTok0 :=
    fun hEq => perceivingToks_ne (relabelSensorWord_injective σ hEq).symm
  have hNe10 : (some (relabelSensorWord σ perceivingTok1) !=
      some (relabelSensorWord σ perceivingTok0)) = true := by
    rw [bne_iff_ne]
    exact fun h => hRelNe (Option.some.inj h)
  have hNe01 : (some (relabelSensorWord σ perceivingTok0) !=
      some (relabelSensorWord σ perceivingTok1)) = true := by
    rw [bne_iff_ne]
    exact fun h => hRelNe (Option.some.inj h).symm
  by_cases h1 : idx.1 = some (k + 1)
  · have h0 : some (k + 1) ≠ some k := fun hEq =>
      Nat.ne_of_gt (Nat.lt_succ_self k) (Option.some.inj hEq)
    have h2 : some (k + 1) ≠ some (k + 2) := fun hEq =>
      Nat.ne_of_lt (Nat.lt_succ_self (k + 1)) (Option.some.inj hEq)
    dsimp only [tokOf]
    rw [h1]
    simp only [h0, h2, ↓reduceIte, hNe10, hNe01, Bool.and_self, decide_true]
  · by_cases h0 : idx.1 = some k
    · have h2 : idx.1 ≠ some (k + 2) := fun hEq =>
        Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
          (Option.some.inj (h0.symm.trans hEq))
      simp only [tokOf, h1, h2, ↓reduceIte, bne_self_eq_false, Bool.and_false, decide_false]
    · simp only [tokOf, h1, h0, ↓reduceIte, bne_self_eq_false, Bool.false_and, decide_false]

private theorem trackBPacTrapLearner_action_eq (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    (∀ t < k,
      PolyKernel.actionAt
        (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
        (trackBPacTrapLearner k seed) (0, true) t =
        ⟨if seed.val.testBit t then 1 else 0, by cases seed.val.testBit t <;> decide⟩) ∧
    PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) k = ⟨0, by decide⟩ ∧
    PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) (k + 3) =
      ⟨if decide (idx.1 = some (k + 1)) then 1 else 0,
        by cases decide (idx.1 = some (k + 1)) <;> decide⟩ := by
  let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
  let s0 : w.State := (0, true)
  let a := trackBPacTrapLearner k seed
  have hAvail : ∀ t, (PolyKernel.perceptAt w a s0 t).available =
      ActionMask.all perceivingPolyInterface.maxActions := by
    intro t
    change (PolyKernel.perceptAt w a (0, true) t).available = _
    rw [trackBPacTrapWorld_percept_eq]
    by_cases hC : idx.1 = some t
    · simp only [hC, ↓reduceIte]; exact permuteActionMask_all π
    · simp only [hC, ↓reduceIte]; exact permuteActionMask_all π
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hSt : (PolyKernel.memoryAt w a s0 t).1 =
        ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_add_right k 4)⟩ :=
      trackBPacTrapLearner_step k seed idx π σ t
        (Nat.le_trans (Nat.le_of_lt ht) (Nat.le_add_right k 3))
    refine Eq.trans (trackBPacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 t) (PolyKernel.perceptAt w a s0 t)) ?_
    rw [hSt, hAvail t, chooseLegal_all]
    exact ite_eq_left ht
  · have hSt : (PolyKernel.memoryAt w a s0 k).1 =
        ⟨k, Nat.lt_add_of_pos_right (by decide : 0 < 4)⟩ :=
      trackBPacTrapLearner_step k seed idx π σ k (Nat.le_add_right k 3)
    refine Eq.trans (trackBPacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 k) (PolyKernel.perceptAt w a s0 k)) ?_
    rw [hSt, hAvail k, chooseLegal_all]
    have hNe3 : k ≠ k + 3 := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3))
    simp only [Nat.lt_irrefl, hNe3, ↓reduceIte]
  · have hSt : (PolyKernel.memoryAt w a s0 (k + 3)).1 = ⟨k + 3, Nat.lt_succ_self (k + 3)⟩ :=
      trackBPacTrapLearner_step k seed idx π σ (k + 3) le_rfl
    have hFl : (PolyKernel.memoryAt w a s0 (k + 3)).2.1 = decide (idx.1 = some (k + 1)) :=
      trackBPacTrapLearner_flag_at_horizon k seed idx π σ
    refine Eq.trans (trackBPacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 (k + 3)) (PolyKernel.perceptAt w a s0 (k + 3))) ?_
    rw [hSt, hFl, hAvail (k + 3), chooseLegal_all]
    have hNotLt : ¬ k + 3 < k := Nat.not_lt.mpr (Nat.le_add_right k 3)
    simp only [hNotLt, ↓reduceIte]

private theorem trackBPacTrapLearner_trapState (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) (flip : Bool)
    (hFlip0 : (π.invFun ⟨0, by decide⟩).val = if flip then 1 else 0)
    (hFlip1 : (π.invFun ⟨1, by decide⟩).val = if flip then 0 else 1) :
    ∀ (t : ℕ) (_ht : t ≤ k),
      (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
        (trackBPacTrapLearner k seed) (0, true) t).2 = true ↔
      ∀ j < t, (if flip then !(seed.val.testBit j) else seed.val.testBit j) = idx.2.testBit j
  | 0, _ => by
    constructor
    · intro _ j hj
      exact False.elim (Nat.not_lt_zero j hj)
    · intro _
      rfl
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
    let a := trackBPacTrapLearner k seed
    have ih := trackBPacTrapLearner_trapState k seed idx π σ flip hFlip0 hFlip1 t
      (Nat.le_of_succ_le ht)
    have hFst := trackBPacTrapWorld_state_fst idx π σ a t
    have hAct := (trackBPacTrapLearner_action_eq k seed idx π σ).1 t ht
    rw [show (PolyKernel.stateAt w a (0, true) (t + 1)).2 =
      ((PolyKernel.stateAt w a (0, true) t).2 &&
        decide (((π.invFun (PolyKernel.actionAt w a (0, true) t)).val == 1) =
          idx.2.testBit (PolyKernel.stateAt w a (0, true) t).1)) from
      congrArg Prod.snd (polyStateAt_step w a (0, true) t)]
    rw [hAct, hFst, Bool.and_eq_true, ih, decide_eq_true_eq]
    have hBitVal :
        ((π.invFun ⟨if seed.val.testBit t then 1 else 0,
            by cases seed.val.testBit t <;> decide⟩).val == 1) =
          if flip then !(seed.val.testBit t) else seed.val.testBit t := by
      cases hb : seed.val.testBit t <;> cases flip
      · simp only [Bool.false_eq_true, ↓reduceIte] at hFlip0 ⊢
        rw [hFlip0]; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hFlip0 ⊢
        rw [hFlip0]; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hFlip1 ⊢
        rw [hFlip1]; rfl
      · simp only [↓reduceIte, Bool.not_true] at hFlip1 ⊢
        rw [hFlip1]; rfl
    rw [hBitVal]
    constructor
    · rintro ⟨hPrev, hCurr⟩ j hj
      by_cases hEq : j = t
      · rw [hEq]
        exact hCurr
      · exact hPrev j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hEq)
    · intro hAll
      exact ⟨fun j hj => hAll j (Nat.lt_trans hj (Nat.lt_succ_self t)), hAll t (Nat.lt_succ_self t)⟩

theorem inhabited_pacHighProb_draft :
    ∃ (pspec : TrackBPacHighProbSpec perceivingPolyInterface)
      (candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) perceivingPolyInterface),
      pspec.requirePerceiving = true ∧
      TrackBPacHighProbStatement pspec candidate ∧
      (∀ N : ℕ, ∃ δ : ℚ, 0 < δ ∧ δ ≤ pspec.maxFailBound ∧ N ≤ pspec.horizon δ) ∧
      (∀ (δ : ℚ), 0 < δ → δ ≤ pspec.maxFailBound → ∀ (det : PolyAgent perceivingPolyInterface),
        ∃ i : pspec.family.Index,
          ¬ pspec.Goal δ i
            (polyTraceOf (pspec.family.world i) det (pspec.family.start i))) :=
  let horizon : ℚ → ℕ := fun δ => trackBPacTrapLen δ + 3
  let Seed : ℚ → Type := fun δ => Fin (2 ^ trackBPacTrapLen δ)
  let dist : ∀ δ, 0 < δ → δ ≤ (1 : ℚ) / 4 → SeedDist (Seed δ) :=
    fun δ _ _ => uniformFinDist (2 ^ trackBPacTrapLen δ) (Nat.two_pow_pos (trackBPacTrapLen δ))
  let Goal : (δ : ℚ) → (index : trackBPacTrapClass.Index) →
      (ℕ → (trackBPacTrapClass.world index).State × PolyAction perceivingPolyInterface) → Prop :=
    fun δ idx tr =>
      (tr (trackBPacTrapLen δ)).1.2 = false ∧
      ((tr (trackBPacTrapLen δ + 3)).2 = (tr (trackBPacTrapLen δ)).2 ↔
        idx.1 ≠ some (trackBPacTrapLen δ + 1))
  have hWorldInj : ∀ {i₁ i₂ : Option ℕ × ℕ},
      trackBPacTrapWorld i₁ = trackBPacTrapWorld i₂ → i₁ = i₂ := fun {i₁ i₂} hw => by
    rcases i₁ with ⟨c1, tr1⟩
    rcases i₂ with ⟨c2, tr2⟩
    have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
    have hPercept := eq_of_heq (PolyWorld.mk.inj hw).2.2
    have hTrEq : tr1 = tr2 := Nat.eq_of_testBit_eq fun t => by
      have hEv := congrArg Prod.snd (congrFun (congrFun hStep (t, true)) ⟨1, Nat.one_lt_two⟩)
      change (true && decide (true = tr1.testBit t)) =
        (true && decide (true = tr2.testBit t)) at hEv
      cases hb1 : tr1.testBit t <;> cases hb2 : tr2.testBit t
      · rfl
      · rw [hb1, hb2] at hEv; exact Bool.noConfusion hEv
      · rw [hb1, hb2] at hEv; exact Bool.noConfusion hEv
      · rfl
    have hTokEq : ∀ t, (if c1 = some t then perceivingTok1 else perceivingTok0) =
        (if c2 = some t then perceivingTok1 else perceivingTok0) := fun t => by
      have hP := congrArg (fun p : PolyPercept perceivingPolyInterface => p.obs.tokens)
        (congrFun hPercept (t, true))
      change (if c1 = some t then trackBPacHit else trackBPacQuiet).obs.tokens =
        (if c2 = some t then trackBPacHit else trackBPacQuiet).obs.tokens at hP
      by_cases h1 : c1 = some t <;> by_cases h2 : c2 = some t
      · rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_left h1, ite_eq_right h2] at hP ⊢; exact (List.cons.inj hP).1
      · rw [ite_eq_right h1, ite_eq_left h2] at hP ⊢; exact (List.cons.inj hP).1
      · rw [ite_eq_right h1, ite_eq_right h2]
    have hCEq : c1 = c2 := by
      cases c1 with
      | none =>
        cases c2 with
        | none => rfl
        | some b =>
          have hEv := hTokEq b
          rw [ite_eq_right (fun h => by cases h), ite_eq_left rfl] at hEv
          exact False.elim (perceivingToks_ne hEv)
      | some a =>
        cases c2 with
        | none =>
          have hEv := hTokEq a
          rw [ite_eq_left rfl, ite_eq_right (fun h => by cases h)] at hEv
          exact False.elim (perceivingToks_ne hEv.symm)
        | some b =>
          by_cases hab : a = b
          · rw [hab]
          · have hEv := hTokEq a
            rw [ite_eq_left rfl, ite_eq_right (fun h => hab (Option.some.inj h).symm)] at hEv
            exact False.elim (perceivingToks_ne hEv.symm)
    exact Prod.ext hCEq hTrEq
  let Within : ℚ → PolyAgent perceivingPolyInterface → Prop := fun δ a =>
    PolyCodecWithin a (trackBPacTrapLen δ + 22) 3 3 (trackBPacTrapLen δ + 22)
  have hConstWithin : ∀ δ, Within δ perceivingConstAgent0 := fun δ =>
    ⟨Unit, unitExactCodec, Nat.zero_le _, by decide, by decide, Nat.zero_le _, le_rfl⟩
  let publicSolvers : (δ : ℚ) → PolyPublicSolverClass perceivingPolyInterface (Within δ) :=
    fun δ =>
      { Params := Unit
        Admissible := fun _ => True
        nonempty := ⟨(), trivial⟩
        solver := fun _ => perceivingConstAgent0
        within := fun _ _ => hConstWithin δ }
  let constituents : PolyUncomposedConstituents perceivingPolyInterface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring :
      (δ : ℚ) → PolySoundNaiveWiring perceivingPolyInterface (Within δ) constituents := fun δ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => perceivingConstAgent0
      within := fun _ _ => hConstWithin δ }
  let pspec : TrackBPacHighProbSpec perceivingPolyInterface :=
    { scope := .monolithicTrackB
      family := trackBPacTrapClass
      horizon := horizon
      Goal := Goal
      withinHorizon := fun δ _ tr₁ tr₂ hEq hG => by
        dsimp only [Goal, horizon] at hEq hG ⊢
        rw [← hEq (trackBPacTrapLen δ) (Nat.le_add_right _ 3),
          ← hEq (trackBPacTrapLen δ + 3) le_rfl]
        exact hG
      sameWorld := fun _ _ _ hw _ _ hG => by have hEq := hWorldInj hw; subst hEq; exact hG
      maxFailBound := (1 : ℚ) / 4
      maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      Seed := Seed
      dist := dist
      maxBytes := fun δ => trackBPacTrapLen δ + 22
      maxEncodeWork := fun _ => 3
      maxDecodeWork := fun _ => 3
      maxMemoryBytes := fun δ => trackBPacTrapLen δ + 22
      maxWorkPerStep := fun _ => 1
      cutoff := trackBPacTrapLen
      freezeWindow := fun _ => 0
      cutoffPos := fun δ _ _ => trackBPacTrapLen_pos δ
      beforeHorizon := fun δ _ _ => Nat.lt_add_of_pos_right (by decide : 0 < 3)
      requirePerceiving := true
      publicSolvers := publicSolvers
      constituents := constituents
      naiveWiring := naiveWiring }
  let candidate : ∀ δ, TrackBCandidate (Seed δ) perceivingPolyInterface := fun δ =>
    { seeded := ⟨fun s => trackBPacTrapLearner (trackBPacTrapLen δ) s⟩
      costSite := Unit
      codec := fun _ => trackBPacTrapCodec (trackBPacTrapLen δ)
      actCosted := fun s mem percept =>
        CostedWith.op () ((trackBPacTrapLearner (trackBPacTrapLen δ) s).act mem percept)
      actMatches := fun s mem percept =>
        CostedWith.op_val () ((trackBPacTrapLearner (trackBPacTrapLen δ) s).act mem percept)
      stepWork := fun _ κ => κ ()
      stepWithin := fun s κ mem percept =>
        CostedWith.op_within ()
          ((trackBPacTrapLearner (trackBPacTrapLen δ) s).act mem percept) κ }
  have hConstFree : PolyExperienceFree perceivingConstAgent0 := ⟨id, fun _ _ => rfl⟩
  have hJointFailIff : ∀ (δ : ℚ)
      (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
      (σ : PolyObsRelabel perceivingPolyInterface) (idx : Option ℕ × ℕ) (flip : Bool),
      (π.invFun ⟨0, Nat.zero_lt_two⟩).val = (if flip then 1 else 0) →
      (π.invFun ⟨1, Nat.one_lt_two⟩).val = (if flip then 0 else 1) →
      ∀ (s : Seed δ),
        ¬ Goal δ idx (fun t =>
          (PolyKernel.stateAt
              (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
              ((candidate δ).seeded.agent s) (0, true) t,
           π.invFun (PolyKernel.actionAt
              (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
              ((candidate δ).seeded.agent s) (0, true) t))) ↔
        s = ⟨if flip then (idx.2 % 2 ^ trackBPacTrapLen δ) ^^^ (2 ^ trackBPacTrapLen δ - 1)
              else idx.2 % 2 ^ trackBPacTrapLen δ,
            by
              cases flip
              · exact Nat.mod_lt _ (Nat.two_pow_pos _)
              · exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
                  (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩ :=
    fun δ π σ idx flip hF0 hF1 s =>
      let k := trackBPacTrapLen δ
      let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
      have hActs := trackBPacTrapLearner_action_eq k s idx π σ
      have hReadIff :
          (π.invFun (PolyKernel.actionAt w (trackBPacTrapLearner k s) (0, true) (k + 3)) =
            π.invFun (PolyKernel.actionAt w (trackBPacTrapLearner k s) (0, true) k)) ↔
          idx.1 ≠ some (k + 1) := by
        rw [hActs.2.1, hActs.2.2]
        have hInj : ∀ x y, π.invFun x = π.invFun y ↔ x = y := fun x y =>
          ⟨fun h => (π.right_inv x).symm.trans ((congrArg π.toFun h).trans (π.right_inv y)),
           fun h => congrArg π.invFun h⟩
        rw [hInj]
        by_cases hC : idx.1 = some (k + 1)
        · rw [decide_eq_true hC]
          exact ⟨fun h => False.elim (Nat.one_ne_zero (congrArg Fin.val h)),
            fun h => False.elim (h hC)⟩
        · rw [decide_eq_false hC]
          exact ⟨fun _ => hC, fun _ => rfl⟩
      have hTrap := trackBPacTrapLearner_trapState k s idx π σ flip hF0 hF1 k le_rfl
      have hXor := trackBTestBit_xor_iff_eq (k := k) (b := idx.2) s.isLt flip
      ⟨fun hFail =>
        Fin.ext (hXor.mp (hTrap.mp (match hB : (PolyKernel.stateAt w
            (trackBPacTrapLearner k s) (0, true) k).2 with
          | false => False.elim (hFail ⟨hB, hReadIff⟩)
          | true => rfl))),
       fun hEq hMet => Bool.noConfusion ((hTrap.mpr (hXor.mpr (congrArg Fin.val hEq))).symm.trans
         hMet.1)⟩
  have hRivalFailsPair : ∀ (δ : ℚ) (rival : PolyAgent perceivingPolyInterface),
      IsPolyActiveRival .monolithicTrackB trackBPacTrapClass (Within δ) (trackBPacTrapLen δ)
        0 true (publicSolvers δ) constituents (naiveWiring δ) rival →
      ¬ Goal δ (none, 0) (polyTraceOf (trackBPacTrapWorld (none, 0)) rival (0, true)) ∨
      ¬ Goal δ (some (trackBPacTrapLen δ + 1), 0)
          (polyTraceOf (trackBPacTrapWorld (some (trackBPacTrapLen δ + 1), 0)) rival (0, true)) :=
    fun δ rival hRiv => by
      let k := trackBPacTrapLen δ
      let w0 := trackBPacTrapWorld (none, 0)
      let w1 := trackBPacTrapWorld (some (k + 1), 0)
      have hNoneNe : ∀ n : ℕ, (none : Option ℕ) ≠ some n := fun _ h => by cases h
      have hPer0 : ∀ t, PolyKernel.perceptAt w0 rival (0, true) t = trackBPacQuiet := fun t =>
        (trackBPacTrapWorld_percept_eq_plain (none, 0) rival t).trans (ite_eq_right (hNoneNe t))
      have hPer1 : ∀ t, t ≠ k + 1 → PolyKernel.perceptAt w1 rival (0, true) t = trackBPacQuiet :=
        fun t hne =>
          (trackBPacTrapWorld_percept_eq_plain (some (k + 1), 0) rival t).trans
            (ite_eq_right fun h => hne (Option.some.inj h).symm)
      have hBothActEqFails :
          PolyKernel.actionAt w0 rival (0, true) k = PolyKernel.actionAt w1 rival (0, true) k →
          PolyKernel.actionAt w0 rival (0, true) (k + 3) =
            PolyKernel.actionAt w1 rival (0, true) (k + 3) →
          ¬ Goal δ (none, 0) (polyTraceOf w0 rival (0, true)) ∨
          ¬ Goal δ (some (k + 1), 0) (polyTraceOf w1 rival (0, true)) := fun hEqK hEqH =>
        if h0 : Goal δ (none, 0) (polyTraceOf w0 rival (0, true)) then
          Or.inr fun h1 => h1.2.mp (hEqH.symm.trans ((h0.2.mpr (hNoneNe _)).trans hEqK)) rfl
        else Or.inl h0
      have hFreeEq : ∀ (a : PolyAgent perceivingPolyInterface), PolyExperienceFree a →
          PolyKernel.actionAt w0 a (0, true) k = PolyKernel.actionAt w1 a (0, true) k ∧
          PolyKernel.actionAt w0 a (0, true) (k + 3) = PolyKernel.actionAt w1 a (0, true) (k + 3) :=
        fun a hFree => Exists.elim hFree fun adv hLaw => by
          have hMemEq : ∀ t,
              PolyKernel.memoryAt w0 a (0, true) t = PolyKernel.memoryAt w1 a (0, true) t := by
            intro t
            induction t with
            | zero => rfl
            | succ t ih =>
              exact (polyMemoryAt_step w0 a (0, true) t).trans
                ((hLaw _ _).trans ((congrArg adv ih).trans
                  ((hLaw _ _).symm.trans (polyMemoryAt_step w1 a (0, true) t).symm)))
          have hNeK : some (k + 1) ≠ some k := fun h =>
            Nat.ne_of_gt (Nat.lt_succ_self k) (Option.some.inj h)
          have hNeH : some (k + 1) ≠ some (k + 3) := fun h =>
            Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 3) k) (Option.some.inj h)
          constructor
          · unfold PolyKernel.actionAt
            rw [hMemEq k, trackBPacTrapWorld_percept_eq_plain, trackBPacTrapWorld_percept_eq_plain,
              ite_eq_right (hNoneNe k), ite_eq_right hNeK]
          · unfold PolyKernel.actionAt
            rw [hMemEq (k + 3), trackBPacTrapWorld_percept_eq_plain,
              trackBPacTrapWorld_percept_eq_plain,
              ite_eq_right (hNoneNe (k + 3)), ite_eq_right hNeH]
      have hMemEqUpToK : ∀ t, t ≤ k →
          PolyKernel.memoryAt w0 rival (0, true) t = PolyKernel.memoryAt w1 rival (0, true) t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          have hMid :
              (rival.act (PolyKernel.memoryAt w0 rival (0, true) t)
                  (PolyKernel.perceptAt w0 rival (0, true) t)).2 =
                (rival.act (PolyKernel.memoryAt w1 rival (0, true) t)
                  (PolyKernel.perceptAt w1 rival (0, true) t)).2 := by
            rw [ih (Nat.le_of_succ_le ht), hPer0 t,
              hPer1 t (Nat.ne_of_lt (Nat.lt_trans ht (Nat.lt_succ_self k)))]
          exact (polyMemoryAt_step w0 rival (0, true) t).trans
            (hMid.trans (polyMemoryAt_step w1 rival (0, true) t).symm)
      have hActKEq :
          PolyKernel.actionAt w0 rival (0, true) k = PolyKernel.actionAt w1 rival (0, true) k := by
        unfold PolyKernel.actionAt
        rw [hMemEqUpToK k le_rfl, hPer0 k, hPer1 k (Nat.ne_of_lt (Nat.lt_succ_self k))]
      have hK3NeK1 : k + 3 ≠ k + 1 :=
        Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 1 < 3) k)
      rcases hRiv with hFree | ⟨rule, hReact⟩ | ⟨_, shadow, hDriven, hTr⟩ | hExt |
          ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
      · exact hBothActEqFails (hFreeEq rival hFree).1 (hFreeEq rival hFree).2
      · refine hBothActEqFails hActKEq ?_
        unfold PolyKernel.actionAt
        rw [hReact, hReact, hPer0 (k + 3), hPer1 (k + 3) hK3NeK1]
      · refine hBothActEqFails hActKEq ?_
        have hEqShadow :
            PolyKernel.actionAt w0 shadow (0, true) (k + 3) =
              PolyKernel.actionAt w1 shadow (0, true) (k + 3) := by
          let s00 : w0.State := (0, true)
          let s01 : w1.State := (0, true)
          change PolyKernel.actionAt w0 shadow s00 (k + 3) =
            PolyKernel.actionAt w1 shadow s01 (k + 3)
          rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
          refine hDriven _ _ (k + 3) fun t _ => ?_
          change (PolyKernel.perceptAt w0 shadow (0, true) t).reward =
              (PolyKernel.perceptAt w1 shadow (0, true) t).reward ∧
            (PolyKernel.perceptAt w0 shadow (0, true) t).available =
              (PolyKernel.perceptAt w1 shadow (0, true) t).available ∧
            (PolyKernel.perceptAt w0 shadow (0, true) t).signals =
              (PolyKernel.perceptAt w1 shadow (0, true) t).signals
          rw [trackBPacTrapWorld_percept_eq_plain, trackBPacTrapWorld_percept_eq_plain]
          by_cases hC : some (k + 1) = some t
          · rw [ite_eq_right (hNoneNe t), ite_eq_left hC]; exact ⟨rfl, rfl, rfl⟩
          · rw [ite_eq_right (hNoneNe t), ite_eq_right hC]; exact ⟨rfl, rfl, rfl⟩
        exact (hTr (none, 0) (k + 3)).2.trans
          (hEqShadow.trans (hTr (some (k + 1), 0) (k + 3)).2.symm)
      · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithWindowOnClass trackBPacTrapClass
        have hW0 : w = 0 := Nat.eq_zero_of_le_zero hw
        subst hW0
        refine hBothActEqFails hActKEq ?_
        refine (hFroz (none, 0)).actionAt_eq_of_recent_eq (later := 3) (hMemEqUpToK k le_rfl)
          fun j hle hwin => ?_
        have hj : j = 3 := Nat.le_antisymm hle hwin
        subst hj
        change PolyKernel.perceptAt w0 rival (0, true) (k + 3) =
          PolyKernel.perceptAt w1 rival (0, true) (k + 3)
        rw [hPer0 (k + 3), hPer1 (k + 3) hK3NeK1]
      · exact hBothActEqFails (hFreeEq perceivingConstAgent0 hConstFree).1
          (hFreeEq perceivingConstAgent0 hConstFree).2
      · exact Frame2Scope.noConfusion hScope
      · exact Frame2Scope.noConfusion hScope
      · exact Frame2Scope.noConfusion hScope
  have hAtDelta : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound),
      TrackBHighProbStatement (pspec.atDelta δ hPos hLe) (candidate δ) := fun δ hPos hLe =>
    have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
    have hJoint : PolyJointRelabelHighProbInvariant (pspec.highProbSpec δ hPos hLe)
        (candidate δ).seeded := fun π σ idx => by
      dsimp only [TrackBPacHighProbSpec.highProbSpec, pspec, dist, trackBPacTrapClass]
      rcases actionPerm_two_cases Nat.zero_lt_two perceivingTwo rfl π with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (trackBPacTrapLen δ))
          ⟨idx.2 % 2 ^ trackBPacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ _
          (hJointFailIff δ π σ idx false h0 h1)]
        exact inv_two_pow_trackBPacTrapLen_le hPos
      · rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (trackBPacTrapLen δ))
          ⟨(idx.2 % 2 ^ trackBPacTrapLen δ) ^^^ (2 ^ trackBPacTrapLen δ - 1),
            Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
              (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩ _
          (hJointFailIff δ π σ idx true h0 h1)]
        exact inv_two_pow_trackBPacTrapLen_le hPos
    { frame2 :=
        { cutoffPos := pspec.cutoffPos δ hPos hLe
          beforeHorizon := pspec.beforeHorizon δ hPos hLe
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨Unit, trackBPacTrapCodec (trackBPacTrapLen δ),
              le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
          beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet =>
            let p0 : _ → Prop := fun s =>
              ¬ Goal δ (none, 0)
                (polyTraceOf (trackBPacTrapWorld (none, 0)) (rival.agent s) (0, true))
            let p1 : _ → Prop := fun s =>
              ¬ Goal δ (some (trackBPacTrapLen δ + 1), 0)
                (polyTraceOf (trackBPacTrapWorld (some (trackBPacTrapLen δ + 1), 0))
                  (rival.agent s) (0, true))
            have hOneLe : (1 : ℚ) ≤ δ + δ :=
              le_trans (le_of_eq rivalDist.failProb_univ.symm)
                (le_trans
                  (rivalDist.failProb_mono fun s hs _ =>
                    hRivalFailsPair δ (rival.agent s) (hMix s hs))
                  (le_trans (rivalDist.failProb_union_le p0 p1)
                    (add_le_add (hMet (none, 0)) (hMet (some (trackBPacTrapLen δ + 1), 0)))))
            not_lt_of_ge hOneLe (add_halves (1 : ℚ) ▸ add_lt_add hLtHalf hLtHalf)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }
  ⟨pspec, candidate, rfl, TrackBPacHighProbStatement.ofAtDelta hAtDelta,
    fun N =>
      let q : ℕ := 2 ^ (N + 2)
      let hQPosN : 0 < q := Nat.two_pow_pos (N + 2)
      let δ : ℚ := ⟨1, q, Nat.ne_of_gt hQPosN, Nat.coprime_one_left q⟩
      have hDeltaEq : δ = (1 : ℚ) / (q : ℚ) :=
        (Rat.num_div_den δ).symm.trans (congrArg (· / (q : ℚ)) Int.cast_one)
      have hQPos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos'.mpr hQPosN
      have hFourLeQ : (4 : ℚ) ≤ (q : ℚ) :=
        (Nat.cast_ofNat (n := 4) (R := ℚ)).symm ▸
          Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 2 N))
      ⟨δ, hDeltaEq ▸ div_pos zero_lt_one hQPos,
        hDeltaEq.symm ▸ (div_le_iff₀ hQPos).mpr
          (le_trans (le_of_eq (div_mul_cancel₀ (1 : ℚ) (by decide : (4 : ℚ) ≠ 0)).symm)
            (mul_le_mul_of_nonneg_left hFourLeQ (le_of_lt quarter_bounds.1))),
        by
          change N ≤ Nat.log 2 q + 1 + 3
          rw [Nat.log_pow Nat.one_lt_two (N + 2)]
          exact Nat.le_trans (Nat.le_add_right N 2) (Nat.le_add_right (N + 2) 4)⟩,
    fun δ _ _ det =>
      let k := trackBPacTrapLen δ
      let bad : ℕ := trackBPacBitsNat
        (fun j => (PolyKernel.actionAt (trackBPacTrapWorld (none, 0)) det (0, true) j).val == 1) k
      ⟨(none, bad), fun hMet => by
        have hMemEq : ∀ t,
            PolyKernel.memoryAt (trackBPacTrapWorld (none, bad)) det (0, true) t =
              PolyKernel.memoryAt (trackBPacTrapWorld (none, 0)) det (0, true) t := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have hMid :
                (det.act (PolyKernel.memoryAt (trackBPacTrapWorld (none, bad)) det (0, true) t)
                    (PolyKernel.perceptAt (trackBPacTrapWorld (none, bad)) det (0, true) t)).2 =
                  (det.act (PolyKernel.memoryAt (trackBPacTrapWorld (none, 0)) det (0, true) t)
                    (PolyKernel.perceptAt (trackBPacTrapWorld (none, 0)) det (0, true) t)).2 := by
              rw [ih, trackBPacTrapWorld_percept_eq_plain, trackBPacTrapWorld_percept_eq_plain]
            exact (polyMemoryAt_step (trackBPacTrapWorld (none, bad)) det (0, true) t).trans
              (hMid.trans (polyMemoryAt_step (trackBPacTrapWorld (none, 0)) det (0, true) t).symm)
        have hActEq : ∀ t,
            PolyKernel.actionAt (trackBPacTrapWorld (none, bad)) det (0, true) t =
              PolyKernel.actionAt (trackBPacTrapWorld (none, 0)) det (0, true) t := fun t => by
          unfold PolyKernel.actionAt
          rw [hMemEq t, trackBPacTrapWorld_percept_eq_plain, trackBPacTrapWorld_percept_eq_plain]
        have hTrapTrue : ∀ t, t ≤ k →
            (PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true) t).2 = true := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t ih =>
            rw [show (PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true)
                (t + 1)).2 =
              ((PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true) t).2 &&
                decide (((PolyKernel.actionAt (trackBPacTrapWorld (none, bad))
                    det (0, true) t).val == 1)
                  = bad.testBit
                    (PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true) t).1)) from
              congrArg Prod.snd (polyStateAt_step (trackBPacTrapWorld (none, bad)) det (0, true) t)]
            rw [ih (Nat.le_of_succ_le ht), trackBPacTrapWorld_state_fst_plain, hActEq t,
              trackBPacBitsNat_testBit _ k t ht]
            exact (Bool.true_and _).trans (decide_eq_true rfl)
        exact Bool.noConfusion ((hTrapTrue k le_rfl).symm.trans hMet.1)⟩⟩

end AcornVerif.Targets.TrackBRung
