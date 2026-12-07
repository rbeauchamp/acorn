module

public import AcornContractsVerif.Frame2
public import AcornContractsVerif.PolyKernel

@[expose] public section

namespace AcornVerif.NonInterference
open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Frame2

structure ActionPerm (n : ℕ) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a

namespace ActionPerm

def id (n : ℕ) : ActionPerm n where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

def symm {n : ℕ} (π : ActionPerm n) : ActionPerm n where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

def comp {n : ℕ} (second first : ActionPerm n) : ActionPerm n where
  toFun a := second.toFun (first.toFun a)
  invFun a := first.invFun (second.invFun a)
  left_inv a := by rw [second.left_inv, first.left_inv]
  right_inv a := by rw [first.right_inv, second.right_inv]

theorem injective {n : ℕ} (π : ActionPerm n) {a b : Fin n} (h : π.toFun a = π.toFun b) :
    a = b := by
  have hInv := congrArg π.invFun h
  rwa [π.left_inv, π.left_inv] at hInv

def swapFun {n : ℕ} (i j a : Fin n) : Fin n :=
  if a = i then j else if a = j then i else a

theorem swapFun_involutive {n : ℕ} (i j a : Fin n) :
    swapFun i j (swapFun i j a) = a := by
  unfold swapFun
  by_cases hi : a = i
  · subst hi
    rw [ite_eq_left rfl]
    by_cases hij : j = a
    · subst hij; rw [ite_eq_left rfl]
    · rw [ite_eq_right hij, ite_eq_left rfl]
  · rw [ite_eq_right hi]
    by_cases hj : a = j
    · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right hi, ite_eq_right hj]

def swap {n : ℕ} (i j : Fin n) : ActionPerm n where
  toFun := swapFun i j
  invFun := swapFun i j
  left_inv := swapFun_involutive i j
  right_inv := swapFun_involutive i j

end ActionPerm

structure Bijection (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Bijection

def id (α : Type) : Bijection α where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def symm {α : Type} (b : Bijection α) : Bijection α where
  toFun := b.invFun
  invFun := b.toFun
  left_inv := b.right_inv
  right_inv := b.left_inv

def comp {α : Type} (second first : Bijection α) : Bijection α where
  toFun x := second.toFun (first.toFun x)
  invFun x := first.invFun (second.invFun x)
  left_inv x := by rw [second.left_inv, first.left_inv]
  right_inv x := by rw [first.right_inv, second.right_inv]

theorem injective {α : Type} (b : Bijection α) {x y : α} (h : b.toFun x = b.toFun y) :
    x = y := by
  have hInv := congrArg b.invFun h
  rwa [b.left_inv, b.left_inv] at hInv

def swapFun {α : Type} [DecidableEq α] (x y z : α) : α :=
  if z = x then y else if z = y then x else z

theorem swapFun_involutive {α : Type} [DecidableEq α] (x y z : α) :
    swapFun x y (swapFun x y z) = z := by
  unfold swapFun
  by_cases hx : z = x
  · subst hx
    rw [ite_eq_left rfl]
    by_cases hxy : y = z
    · subst hxy; rw [ite_eq_left rfl]
    · rw [ite_eq_right hxy, ite_eq_left rfl]
  · rw [ite_eq_right hx]
    by_cases hy : z = y
    · subst hy; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right hy]

def swap {α : Type} [DecidableEq α] (x y : α) : Bijection α where
  toFun := swapFun x y
  invFun := swapFun x y
  left_inv := swapFun_involutive x y
  right_inv := swapFun_involutive x y

end Bijection

structure SeedBijection (Seed : Type) where
  toFun : Seed → Seed
  invFun : Seed → Seed
  left_inv : ∀ s, invFun (toFun s) = s
  right_inv : ∀ s, toFun (invFun s) = s

def SeedBijection.toEquiv {Seed : Type} (ρ : SeedBijection Seed) : Seed ≃ Seed where
  toFun := ρ.toFun
  invFun := ρ.invFun
  left_inv := ρ.left_inv
  right_inv := ρ.right_inv

def chooseLegal {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (desired : PolyAction iface) : PolyAction iface :=
  if mask.allowed[desired] = true then desired else mask.firstLegal

theorem chooseLegal_allowed {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (desired : PolyAction iface) :
    PolyAction.Legal mask (chooseLegal mask desired) := by
  unfold chooseLegal PolyAction.Legal
  by_cases h : mask.allowed[desired] = true
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact mask.firstLegal_allowed

theorem chooseLegal_all {iface : PolyInterface} (desired : PolyAction iface) :
    chooseLegal (ActionMask.all iface.maxActions) desired = desired :=
  ite_eq_left (ActionMask.all_legal desired)

def permuteWorld {iface : Interface} (π : ActionPerm iface.actions.word.toNat)
    (world : Kernel.World iface) : Kernel.World iface where
  State := world.State
  step state action := world.step state (π.invFun action)
  percept := world.percept

def permuteActionMask {maxActions : Word.Count} (π : ActionPerm maxActions.word.toNat)
    (mask : ActionMask maxActions) : ActionMask maxActions where
  allowed := Vector.ofFn fun a => mask.allowed[π.invFun a]
  nonempty := by
    obtain ⟨a, ha⟩ := mask.nonempty
    refine ⟨π.toFun a, ?_⟩
    simpa [π.left_inv] using ha

theorem permuteActionMask_legal_iff {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) :
    PolyAction.Legal (permuteActionMask π mask) a ↔ PolyAction.Legal mask (π.invFun a) := by
  change (Vector.ofFn fun a => mask.allowed[π.invFun a])[a.val] = true ↔
    mask.allowed[π.invFun a] = true
  rw [Vector.getElem_ofFn]

theorem permuteActionMask_id {maxActions : Word.Count} (mask : ActionMask maxActions) :
    permuteActionMask (ActionPerm.id maxActions.word.toNat) mask = mask := by
  cases mask with
  | mk allowed nonempty =>
    have hEq :
        (permuteActionMask (ActionPerm.id maxActions.word.toNat) ⟨allowed, nonempty⟩).allowed =
          allowed := Vector.ext fun _ hi => Vector.getElem_ofFn hi
    cases h : permuteActionMask (ActionPerm.id maxActions.word.toNat) ⟨allowed, nonempty⟩
    rw [h] at hEq
    cases hEq; rfl

theorem permuteActionMask_all {maxActions : Word.Count} (π : ActionPerm maxActions.word.toNat) :
    permuteActionMask π (ActionMask.all maxActions) = ActionMask.all maxActions := by
  have hEq : (permuteActionMask π (ActionMask.all maxActions)).allowed =
      Vector.replicate maxActions.word.toNat true :=
    Vector.ext fun i hi => by
      change (Vector.ofFn fun a =>
          (Vector.replicate maxActions.word.toNat true)[π.invFun a])[i] =
        (Vector.replicate maxActions.word.toNat true)[i]
      rw [Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate, Vector.getElem_replicate]
  cases h : permuteActionMask π (ActionMask.all maxActions)
  rw [h] at hEq
  cases hEq; rfl

def permutePolyPercept {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (percept : PolyPercept iface) :
    PolyPercept iface where
  obs := percept.obs
  available := permuteActionMask π percept.available
  reward := percept.reward
  signals := percept.signals

theorem permutePolyPercept_id {iface : PolyInterface} (percept : PolyPercept iface) :
    permutePolyPercept (ActionPerm.id iface.maxActions.word.toNat) percept = percept := by
  cases percept
  unfold permutePolyPercept
  dsimp only
  rw [permuteActionMask_id]

def permutePolyWorld {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (world : PolyWorld iface) :
    PolyWorld iface where
  State := world.State
  step state action := world.step state (π.invFun action)
  percept state := permutePolyPercept π (world.percept state)

theorem loop_permutePolyWorld_id {iface : PolyInterface} (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.loop (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world)
        agent start t =
      PolyKernel.loop world agent start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change PolyKernel.interact
        (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world) agent
        (PolyKernel.loop (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world)
          agent start t) =
      PolyKernel.interact world agent (PolyKernel.loop world agent start t)
    rw [ih]
    generalize PolyKernel.loop world agent start t = pair
    simp only [PolyKernel.interact, permutePolyWorld, permutePolyPercept_id]
    rfl

theorem actionAt_permutePolyWorld_id {iface : PolyInterface} (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.actionAt (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world)
        agent start t =
      PolyKernel.actionAt world agent start t := by
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [loop_permutePolyWorld_id]
  simp only [permutePolyWorld, permutePolyPercept_id]

def PermInvariantGoal {Seed : Type} [Nonempty Seed] {iface : Interface}
    (world : Kernel.World iface) (start : world.State)
    (goal : (ℕ → world.State) → Prop) (seeded : Seed → Kernel.Agent iface) : Prop :=
  ∀ (π : ActionPerm iface.actions.word.toNat) (seed : Seed),
    goal (Kernel.stateAt (permuteWorld π world) (seeded seed) start)

def SeededActionEquivariant {Seed : Type} [Nonempty Seed] {iface : Interface}
    (seeded : Seed → Kernel.Agent iface) : Prop :=
  ∀ π : ActionPerm iface.actions.word.toNat,
    ∃ ρ : SeedBijection Seed, ∀ (seed : Seed) (world : Kernel.World iface)
      (start : world.State) (time : ℕ),
      Kernel.stateAt (permuteWorld π world) (seeded (ρ.toFun seed)) start time =
        Kernel.stateAt world (seeded seed) start time ∧
      Kernel.actionAt (permuteWorld π world) (seeded (ρ.toFun seed)) start time =
        π.toFun (Kernel.actionAt world (seeded seed) start time)

theorem SeededActionEquivariant.preserves_allSeed_goal {Seed : Type} [Nonempty Seed]
    {iface : Interface} {seeded : Seed → Kernel.Agent iface}
    (equiv : SeededActionEquivariant seeded)
    (world : Kernel.World iface) (start : world.State) (goal : (ℕ → world.State) → Prop)
    (meets : ∀ seed, goal (Kernel.stateAt world (seeded seed) start)) :
    PermInvariantGoal world start goal seeded := by
  intro π seed
  obtain ⟨ρ, hLaw⟩ := equiv π
  have hTraj : Kernel.stateAt (permuteWorld π world) (seeded seed) start =
      Kernel.stateAt world (seeded (ρ.invFun seed)) start := by
    funext time
    have hEq := (hLaw (ρ.invFun seed) world start time).1
    rwa [ρ.right_inv] at hEq
  rw [hTraj]
  exact meets (ρ.invFun seed)

theorem SeededActionEquivariant.preserves_fintype_sum {Seed : Type} [Nonempty Seed] [Fintype Seed]
    {iface : Interface} {seeded : Seed → Kernel.Agent iface}
    (equiv : SeededActionEquivariant seeded)
    (world : Kernel.World iface) (start : world.State)
    (score : (ℕ → world.State) → ℚ) (π : ActionPerm iface.actions.word.toNat) :
    (∑ seed : Seed, score (Kernel.stateAt (permuteWorld π world) (seeded seed) start)) =
      (∑ seed : Seed, score (Kernel.stateAt world (seeded seed) start)) := by
  obtain ⟨ρ, hLaw⟩ := equiv π
  refine Fintype.sum_equiv ρ.toEquiv.symm _ _ fun seed => ?_
  have hTraj : Kernel.stateAt (permuteWorld π world) (seeded seed) start =
      Kernel.stateAt world (seeded (ρ.invFun seed)) start := by
    funext time
    have hEq := (hLaw (ρ.invFun seed) world start time).1
    rwa [ρ.right_inv] at hEq
  rw [hTraj]
  rfl

def PolyPermInvariantGoal {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (world : PolyWorld iface) (start : world.State)
    (goal : (ℕ → world.State) → Prop) (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ (π : ActionPerm iface.maxActions.word.toNat) (seed : Seed),
    goal (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start)

def PolyPermInvariantTraceGoal {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (world : PolyWorld iface) (start : world.State)
    (goal : (ℕ → world.State × PolyAction iface) → Prop)
    (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ (π : ActionPerm iface.maxActions.word.toNat) (seed : Seed),
    goal (fun t =>
      (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t,
       π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t)))

def PolySeededActionEquivariant {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ π : ActionPerm iface.maxActions.word.toNat,
    ∃ ρ : SeedBijection Seed, ∀ (seed : Seed) (world : PolyWorld iface)
      (start : world.State) (time : ℕ),
      PolyKernel.stateAt (permutePolyWorld π world) (seeded (ρ.toFun seed)) start time =
        PolyKernel.stateAt world (seeded seed) start time ∧
      PolyKernel.actionAt (permutePolyWorld π world) (seeded (ρ.toFun seed)) start time =
        π.toFun (PolyKernel.actionAt world (seeded seed) start time)

theorem PolySeededActionEquivariant.preserves_allSeed_goal {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeededActionEquivariant seeded)
    (world : PolyWorld iface) (start : world.State) (goal : (ℕ → world.State) → Prop)
    (meets : ∀ seed, goal (PolyKernel.stateAt world (seeded seed) start)) :
    PolyPermInvariantGoal world start goal seeded := by
  intro π seed
  obtain ⟨ρ, hLaw⟩ := equiv π
  have hTraj : PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start =
      PolyKernel.stateAt world (seeded (ρ.invFun seed)) start := by
    funext time
    have hEq := (hLaw (ρ.invFun seed) world start time).1
    rwa [ρ.right_inv] at hEq
  rw [hTraj]
  exact meets (ρ.invFun seed)

theorem PolySeededActionEquivariant.preserves_allSeed_traceGoal {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeededActionEquivariant seeded)
    (world : PolyWorld iface) (start : world.State)
    (goal : (ℕ → world.State × PolyAction iface) → Prop)
    (meets : ∀ seed, goal (fun t =>
      (PolyKernel.stateAt world (seeded seed) start t,
       PolyKernel.actionAt world (seeded seed) start t))) :
    PolyPermInvariantTraceGoal world start goal seeded := by
  intro π seed
  obtain ⟨ρ, hLaw⟩ := equiv π
  have hTraj :
      (fun t =>
        (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t,
         π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t))) =
      (fun t =>
        (PolyKernel.stateAt world (seeded (ρ.invFun seed)) start t,
         PolyKernel.actionAt world (seeded (ρ.invFun seed)) start t)) := by
    funext time
    have hPair := hLaw (ρ.invFun seed) world start time
    rw [ρ.right_inv] at hPair
    apply Prod.ext hPair.1
    rw [hPair.2, π.left_inv]
  exact hTraj.symm ▸ meets (ρ.invFun seed)

theorem PolySeededActionEquivariant.preserves_fintype_sum {Seed : Type} [Nonempty Seed]
    [Fintype Seed] {iface : PolyInterface} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeededActionEquivariant seeded)
    (world : PolyWorld iface) (start : world.State)
    (score : (ℕ → world.State) → ℚ) (π : ActionPerm iface.maxActions.word.toNat) :
    (∑ seed : Seed, score (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start)) =
      (∑ seed : Seed, score (PolyKernel.stateAt world (seeded seed) start)) := by
  obtain ⟨ρ, hLaw⟩ := equiv π
  refine Fintype.sum_equiv ρ.toEquiv.symm _ _ fun seed => ?_
  have hTraj : PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start =
      PolyKernel.stateAt world (seeded (ρ.invFun seed)) start := by
    funext time
    have hEq := (hLaw (ρ.invFun seed) world start time).1
    rwa [ρ.right_inv] at hEq
  exact congrArg score hTraj

theorem PolySeededActionEquivariant.preserves_fintype_trace_sum {Seed : Type} [Nonempty Seed]
    [Fintype Seed] {iface : PolyInterface} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeededActionEquivariant seeded)
    (world : PolyWorld iface) (start : world.State)
    (score : (ℕ → world.State × PolyAction iface) → ℚ)
    (π : ActionPerm iface.maxActions.word.toNat) :
    (∑ seed : Seed, score (fun t =>
        (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t,
         π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t)))) =
      (∑ seed : Seed, score (fun t =>
        (PolyKernel.stateAt world (seeded seed) start t,
         PolyKernel.actionAt world (seeded seed) start t))) := by
  obtain ⟨ρ, hLaw⟩ := equiv π
  refine Fintype.sum_equiv ρ.toEquiv.symm _ _ fun seed => ?_
  have hTraj :
      (fun t =>
        (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t,
         π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t))) =
      (fun t =>
        (PolyKernel.stateAt world (seeded (ρ.invFun seed)) start t,
         PolyKernel.actionAt world (seeded (ρ.invFun seed)) start t)) := by
    funext time
    have hPair := hLaw (ρ.invFun seed) world start time
    rw [ρ.right_inv] at hPair
    apply Prod.ext hPair.1
    rw [hPair.2, π.left_inv]
  exact congrArg score hTraj

def constZeroAgent (iface : Interface) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ _ := (⟨0, iface.actions.positive⟩, ())

def singleActionGoalWorld {iface : Interface} (target : Act iface) (shown : Percept iface) :
    Kernel.World iface where
  State := Bool
  step state action := state || decide (action = target)
  percept _ := shown

theorem constZeroAgent_fails_permInvariant {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (shown : Percept iface) :
    ¬ PermInvariantGoal
        (singleActionGoalWorld (iface := iface) ⟨0, iface.actions.positive⟩ shown)
        false (fun tr => tr 1 = true) (fun _ : Unit => constZeroAgent iface) := by
  intro inv
  let i0 : Act iface := ⟨0, iface.actions.positive⟩
  let i1 : Act iface := ⟨1, two⟩
  have hMet := inv (ActionPerm.swap i0 i1) ()
  have hNe : i1 ≠ i0 := fun same => Nat.one_ne_zero (congrArg Fin.val same)
  have hSwap0 : (ActionPerm.swap i0 i1).invFun i0 = i1 := by
    dsimp only [ActionPerm.swap, ActionPerm.swapFun]
    exact ite_eq_left rfl
  change (false || decide ((ActionPerm.swap i0 i1).invFun i0 = i0)) = true at hMet
  rw [hSwap0, decide_eq_false hNe] at hMet
  exact Bool.noConfusion hMet

def equiToggleLearner {iface : Interface} (two : iface.actions.word.toNat = 2)
    (isHit : Percept iface → Bool) (seed : Fin 2) : Kernel.Agent iface where
  Memory := Bool × Act iface
  initial := (false, ⟨seed.val, by omega⟩)
  act memory percept :=
    let nextAct : Act iface :=
      if memory.1 then
        if isHit percept then memory.2
        else if memory.2.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      else memory.2
    (nextAct, (true, nextAct))

private theorem fin2_other_eq {n : ℕ} (h2 : n = 2) {x y : Fin n} (hne : x ≠ y) :
    x = if y.val = 0 then ⟨1, h2 ▸ Nat.one_lt_two⟩ else ⟨0, h2 ▸ Nat.zero_lt_two⟩ := by
  subst h2
  rcases x with ⟨xv, hx⟩
  rcases y with ⟨yv, hy⟩
  match xv, hx, yv, hy with
  | 0, _, 0, _ => exact False.elim (hne rfl)
  | 0, _, 1, _ => rfl
  | 1, _, 0, _ => rfl
  | 1, _, 1, _ => exact False.elim (hne rfl)

theorem equiToggle_perm_other {n : ℕ} (h2 : n = 2) (π : ActionPerm n) (a : Fin n) :
    π.toFun (if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩) =
      if (π.toFun a).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  have hOtherNe : (if a.val = 0 then (⟨1, h2 ▸ Nat.one_lt_two⟩ : Fin n)
      else ⟨0, h2 ▸ Nat.zero_lt_two⟩) ≠ a := by
    subst h2
    rcases a with ⟨av, ha⟩
    match av, ha with
    | 0, _ => intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
    | 1, _ => intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have hNe : π.toFun (if a.val = 0 then ⟨1, h2 ▸ Nat.one_lt_two⟩ else ⟨0, h2 ▸ Nat.zero_lt_two⟩) ≠
      π.toFun a := fun hEq => hOtherNe (π.injective hEq)
  exact fin2_other_eq h2 hNe

theorem equiToggleLearner_equivariant {iface : Interface}
    (two : iface.actions.word.toNat = 2) (isHit : Percept iface → Bool) :
    SeededActionEquivariant (equiToggleLearner two isHit) := fun π =>
  let ρ : SeedBijection (Fin 2) :=
    { toFun s := ⟨(π.toFun ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩).val,
        Nat.lt_of_lt_of_eq (π.toFun _).isLt two⟩
      invFun s := ⟨(π.invFun ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩).val,
        Nat.lt_of_lt_of_eq (π.invFun _).isLt two⟩
      left_inv s := Fin.ext (congrArg (fun x : Act iface => x.val)
        (π.left_inv ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩))
      right_inv s := Fin.ext (congrArg (fun x : Act iface => x.val)
        (π.right_inv ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩)) }
  have hStep : ∀ (seed : Fin 2) (flag : Bool) (act : Act iface) (percept : Percept iface),
      (equiToggleLearner two isHit (ρ.toFun seed)).act (flag, π.toFun act) percept =
        (π.toFun ((equiToggleLearner two isHit seed).act (flag, act) percept).1,
          (true, π.toFun ((equiToggleLearner two isHit seed).act (flag, act) percept).1)) :=
    fun _ flag act percept => by
      cases flag with
      | false => rfl
      | true =>
        dsimp only [equiToggleLearner]
        cases isHit percept with
        | true => rfl
        | false =>
          have hEq := (equiToggle_perm_other two π act).symm
          exact Prod.ext hEq (Prod.ext rfl hEq)
  ⟨ρ, fun seed world start time => by
    have hLoop : ∀ t,
        (Kernel.loop (permuteWorld π world)
            (equiToggleLearner two isHit (ρ.toFun seed)) start t).1 =
          (Kernel.loop world (equiToggleLearner two isHit seed) start t).1 ∧
        (Kernel.loop (permuteWorld π world)
            (equiToggleLearner two isHit (ρ.toFun seed)) start t).2 =
          ((Kernel.loop world (equiToggleLearner two isHit seed) start t).2.1,
            π.toFun (Kernel.loop world (equiToggleLearner two isHit seed) start t).2.2) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, Prod.ext rfl (Fin.ext rfl)⟩
      | succ t ih =>
        obtain ⟨hState, hMem⟩ := ih
        set p := Kernel.loop world (equiToggleLearner two isHit seed) start t
        have hNext := hStep seed p.2.1 p.2.2 (world.percept p.1)
        constructor
        · change (permuteWorld π world).step
              (Kernel.loop (permuteWorld π world) (equiToggleLearner two isHit (ρ.toFun seed))
                start t).1
              ((equiToggleLearner two isHit (ρ.toFun seed)).act
                (Kernel.loop (permuteWorld π world) (equiToggleLearner two isHit (ρ.toFun seed))
                  start t).2
                (world.percept (Kernel.loop (permuteWorld π world)
                  (equiToggleLearner two isHit (ρ.toFun seed)) start t).1)).1 =
            world.step p.1 ((equiToggleLearner two isHit seed).act p.2 (world.percept p.1)).1
          rw [hState, hMem]
          change world.step p.1 (π.invFun ((equiToggleLearner two isHit (ρ.toFun seed)).act
            (p.2.1, π.toFun p.2.2) (world.percept p.1)).1) = _
          rw [hNext]
          dsimp only
          rw [π.left_inv]
          rfl
        · change ((equiToggleLearner two isHit (ρ.toFun seed)).act
              (Kernel.loop (permuteWorld π world) (equiToggleLearner two isHit (ρ.toFun seed))
                start t).2
              (world.percept (Kernel.loop (permuteWorld π world)
                (equiToggleLearner two isHit (ρ.toFun seed)) start t).1)).2 =
            (((equiToggleLearner two isHit seed).act p.2 (world.percept p.1)).2.1,
              π.toFun ((equiToggleLearner two isHit seed).act p.2 (world.percept p.1)).2.2)
          rw [hState, hMem]
          change ((equiToggleLearner two isHit (ρ.toFun seed)).act
            (p.2.1, π.toFun p.2.2) (world.percept p.1)).2 = _
          rw [hNext]
          rfl
    obtain ⟨hState, hMem⟩ := hLoop time
    refine ⟨hState, ?_⟩
    unfold Kernel.actionAt Kernel.memoryAt Kernel.perceptAt Kernel.stateAt
    rw [hState, hMem]
    set p := Kernel.loop world (equiToggleLearner two isHit seed) start time
    exact congrArg Prod.fst (hStep seed p.2.1 p.2.2 (world.percept p.1))⟩

def polyEquiToggleLearner {iface : PolyInterface} (two : iface.maxActions.word.toNat = 2)
    (isHit : PolyPercept iface → Bool) (seed : Fin 2) : PolyAgent iface where
  Memory := Bool × PolyAction iface
  initial := (false, ⟨seed.val, by omega⟩)
  act memory percept :=
    let desired : PolyAction iface :=
      if memory.1 then
        if isHit percept then memory.2
        else if memory.2.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      else memory.2
    let chosen : PolyAction iface := chooseLegal percept.available desired
    (chosen, (true, chosen))
  legal _ percept := chooseLegal_allowed percept.available _

private theorem vector_ofFn_getElem_fin {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

private theorem polyLoop_0 {iface : PolyInterface} (w : PolyWorld iface) (a : PolyAgent iface)
    (s : w.State) : PolyKernel.loop w a s 0 = (s, a.initial) := rfl

private theorem polyLoop_step {iface : PolyInterface} {w : PolyWorld iface} {a : PolyAgent iface}
    {s : w.State} {t : ℕ} {p q : w.State × a.Memory}
    (hPrev : PolyKernel.loop w a s t = p) (hStep : PolyKernel.interact w a p = q) :
    PolyKernel.loop w a s (t + 1) = q :=
  (congrArg (PolyKernel.interact w a) hPrev).trans hStep

private theorem polyActionAt_of_loop {iface : PolyInterface} {w : PolyWorld iface}
    {a : PolyAgent iface} {s : w.State} {t : ℕ} {st : w.State} {m : a.Memory}
    {act : PolyAction iface}
    (hLoop : PolyKernel.loop w a s t = (st, m))
    (hAct : (a.act m (w.percept st)).1 = act) :
    PolyKernel.actionAt w a s t = act := by
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [hLoop]
  exact hAct

private theorem polyStateAt_step {iface : PolyInterface} {w : PolyWorld iface}
    {a : PolyAgent iface} {s : w.State} {t : ℕ} {st : w.State} {m : a.Memory} {st' : w.State}
    (hLoop : PolyKernel.loop w a s t = (st, m))
    (hStep : w.step st (a.act m (w.percept st)).1 = st') :
    PolyKernel.stateAt w a s (t + 1) = st' := by
  unfold PolyKernel.stateAt
  exact (congrArg (fun p => (PolyKernel.interact w a p).1) hLoop).trans hStep

private theorem polyStateAt_permutePolyWorld_id {iface : PolyInterface} (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.stateAt (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world)
        agent start t =
      PolyKernel.stateAt world agent start t :=
  congrArg Prod.fst (loop_permutePolyWorld_id world agent start t)

private theorem polyFirstLegal_eq_other {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) (hNot : mask.allowed[a] ≠ true) :
    mask.firstLegal = if a.val = 0 then ⟨1, two ▸ Nat.one_lt_two⟩ else ⟨0, two ▸ Nat.zero_lt_two⟩ :=
  fin2_other_eq two (fun hEq => hNot (hEq ▸ mask.firstLegal_allowed))

private theorem chooseLegal_permute_two {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (π : ActionPerm iface.maxActions.word.toNat)
    (mask : ActionMask iface.maxActions) (desired : PolyAction iface) :
    chooseLegal (permuteActionMask π mask) (π.toFun desired) =
      π.toFun (chooseLegal mask desired) := by
  unfold chooseLegal
  have hAllow : (permuteActionMask π mask).allowed[π.toFun desired] = mask.allowed[desired] :=
    (vector_ofFn_getElem_fin (fun a => mask.allowed[π.invFun a]) (π.toFun desired)).trans
      (congrArg (fun k => mask.allowed[k]) (π.left_inv desired))
  rw [hAllow]
  by_cases hOk : mask.allowed[desired] = true
  · rw [ite_eq_left hOk, ite_eq_left hOk]
  · rw [ite_eq_right hOk, ite_eq_right hOk]
    have hNotPerm : (permuteActionMask π mask).allowed[π.toFun desired] ≠ true := by
      rwa [hAllow]
    rw [polyFirstLegal_eq_other two (permuteActionMask π mask) (π.toFun desired) hNotPerm,
      polyFirstLegal_eq_other two mask desired hOk]
    exact (equiToggle_perm_other two π desired).symm

theorem polyEquiToggleLearner_equivariant {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (isHit : PolyPercept iface → Bool)
    (hitInv : ∀ π p, isHit (permutePolyPercept π p) = isHit p) :
    PolySeededActionEquivariant (polyEquiToggleLearner two isHit) := fun π =>
  let ρ : SeedBijection (Fin 2) :=
    { toFun s := ⟨(π.toFun ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩).val,
        Nat.lt_of_lt_of_eq (π.toFun _).isLt two⟩
      invFun s := ⟨(π.invFun ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩).val,
        Nat.lt_of_lt_of_eq (π.invFun _).isLt two⟩
      left_inv s := Fin.ext (congrArg (fun x : PolyAction iface => x.val)
        (π.left_inv ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩))
      right_inv s := Fin.ext (congrArg (fun x : PolyAction iface => x.val)
        (π.right_inv ⟨s.val, Nat.lt_of_lt_of_eq s.isLt two.symm⟩)) }
  have hActStep : ∀ (seed : Fin 2) (flag : Bool) (act : PolyAction iface)
      (percept : PolyPercept iface),
      (polyEquiToggleLearner two isHit (ρ.toFun seed)).act (flag, π.toFun act)
          (permutePolyPercept π percept) =
        (π.toFun ((polyEquiToggleLearner two isHit seed).act (flag, act) percept).1,
          (true, π.toFun ((polyEquiToggleLearner two isHit seed).act (flag, act) percept).1)) :=
    fun _ flag act percept => by
      let desired : PolyAction iface :=
        if flag then
          if isHit percept then act
          else if act.val = 0 then ⟨1, two ▸ Nat.one_lt_two⟩ else ⟨0, two ▸ Nat.zero_lt_two⟩
        else act
      have hDes :
          (if flag then
              if isHit (permutePolyPercept π percept) then π.toFun act
              else if (π.toFun act).val = 0 then ⟨1, two ▸ Nat.one_lt_two⟩
                else ⟨0, two ▸ Nat.zero_lt_two⟩
            else π.toFun act) = π.toFun desired := by
        dsimp only [desired]
        rw [hitInv π percept]
        cases flag with
        | false => rfl
        | true =>
          cases isHit percept with
          | true => rfl
          | false => exact (equiToggle_perm_other two π act).symm
      have hCh : chooseLegal (permuteActionMask π percept.available)
            (if flag then
                if isHit (permutePolyPercept π percept) then π.toFun act
                else if (π.toFun act).val = 0 then ⟨1, two ▸ Nat.one_lt_two⟩
                  else ⟨0, two ▸ Nat.zero_lt_two⟩
              else π.toFun act) =
          π.toFun (chooseLegal percept.available desired) := by
        rw [hDes]
        exact chooseLegal_permute_two two π percept.available desired
      change (chooseLegal (permuteActionMask π percept.available) _,
          (true, chooseLegal (permuteActionMask π percept.available) _)) =
        (π.toFun (chooseLegal percept.available desired),
          (true, π.toFun (chooseLegal percept.available desired)))
      rw [hCh]
  ⟨ρ, fun seed world start time => by
    have hLoop : ∀ t,
        (PolyKernel.loop (permutePolyWorld π world)
            (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).1 =
          (PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start t).1 ∧
        (PolyKernel.loop (permutePolyWorld π world)
            (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).2 =
          ((PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start t).2.1,
            π.toFun
              (PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start t).2.2) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, Prod.ext rfl (Fin.ext rfl)⟩
      | succ t ih =>
        obtain ⟨hState, hMem⟩ := ih
        set p := PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start t
        have hNext := hActStep seed p.2.1 p.2.2 (world.percept p.1)
        constructor
        · change (permutePolyWorld π world).step
              (PolyKernel.loop (permutePolyWorld π world)
                (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).1
              ((polyEquiToggleLearner two isHit (ρ.toFun seed)).act
                (PolyKernel.loop (permutePolyWorld π world)
                  (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).2
                (permutePolyPercept π (world.percept (PolyKernel.loop (permutePolyWorld π world)
                  (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).1))).1 =
            world.step p.1 ((polyEquiToggleLearner two isHit seed).act p.2 (world.percept p.1)).1
          rw [hState, hMem]
          change world.step p.1 (π.invFun ((polyEquiToggleLearner two isHit (ρ.toFun seed)).act
            (p.2.1, π.toFun p.2.2) (permutePolyPercept π (world.percept p.1))).1) = _
          rw [hNext]
          dsimp only
          rw [π.left_inv]
          rfl
        · change ((polyEquiToggleLearner two isHit (ρ.toFun seed)).act
              (PolyKernel.loop (permutePolyWorld π world)
                (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).2
              (permutePolyPercept π (world.percept (PolyKernel.loop (permutePolyWorld π world)
                (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).1))).2 =
            (((polyEquiToggleLearner two isHit seed).act p.2 (world.percept p.1)).2.1,
              π.toFun ((polyEquiToggleLearner two isHit seed).act p.2 (world.percept p.1)).2.2)
          rw [hState, hMem]
          change ((polyEquiToggleLearner two isHit (ρ.toFun seed)).act
            (p.2.1, π.toFun p.2.2) (permutePolyPercept π (world.percept p.1))).2 = _
          rw [hNext]
          rfl
    obtain ⟨hState, hMem⟩ := hLoop time
    refine ⟨hState, ?_⟩
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hState, hMem]
    set p := PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start time
    exact congrArg Prod.fst (hActStep seed p.2.1 p.2.2 (world.percept p.1))⟩

structure ObsBijection (iface : Interface) where
  toFun : Percept iface → Percept iface
  invFun : Percept iface → Percept iface
  left_inv : ∀ p, invFun (toFun p) = p
  right_inv : ∀ p, toFun (invFun p) = p
  preservesReward : ∀ p, (toFun p).reward = p.reward

def relabelWorld {iface : Interface} (σ : ObsBijection iface) (world : Kernel.World iface) :
    Kernel.World iface where
  State := world.State
  step := world.step
  percept state := σ.toFun (world.percept state)

def ObsRelabelInvariant {Seed : Type} [Nonempty Seed] {iface : Interface}
    (world : Kernel.World iface) (start : world.State)
    (goal : (ℕ → world.State) → Prop) (seeded : Seed → Kernel.Agent iface) : Prop :=
  ∀ (σ : ObsBijection iface) (seed : Seed),
    goal (Kernel.stateAt (relabelWorld σ world) (seeded seed) start)

def hardcodedCueAgent {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (readCue : Percept iface → Bool) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ percept := (if readCue percept then ⟨1, two⟩ else ⟨0, iface.actions.positive⟩, ())

def swapPercepts {iface : Interface} [DecidableEq (Percept iface)]
    (p0 p1 : Percept iface) (sameRew : p0.reward = p1.reward) : ObsBijection iface where
  toFun p := if p = p0 then p1 else if p = p1 then p0 else p
  invFun p := if p = p0 then p1 else if p = p1 then p0 else p
  left_inv p := Bijection.swapFun_involutive p0 p1 p
  right_inv p := Bijection.swapFun_involutive p0 p1 p
  preservesReward p := by
    by_cases h0 : p = p0
    · subst h0; rw [ite_eq_left rfl]; exact sameRew.symm
    · rw [ite_eq_right h0]
      by_cases h1 : p = p1
      · subst h1; rw [ite_eq_left rfl]; exact sameRew
      · rw [ite_eq_right h1]

theorem hardcodedCue_fails_obsRelabelInvariant {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat)
    (p0 p1 : Percept iface) (sameRew : p0.reward = p1.reward)
    (readCue : Percept iface → Bool)
    (h0 : readCue p0 = false) (h1 : readCue p1 = true) :
    Kernel.stateAt
        (singleActionGoalWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0)
        (hardcodedCueAgent two readCue) false 1 = true ∧
      ¬ ObsRelabelInvariant
        (singleActionGoalWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0)
        false (fun tr => tr 1 = true) (fun _ : Unit => hardcodedCueAgent two readCue) := by
  classical
  constructor
  · change (false || decide ((if readCue p0 then (⟨1, two⟩ : Act iface) else
      ⟨0, iface.actions.positive⟩) = ⟨0, iface.actions.positive⟩)) = true
    rw [h0]; rfl
  · intro inv
    have hMet := inv (swapPercepts p0 p1 sameRew) ()
    change (false || decide ((if readCue (if p0 = p0 then p1 else if p0 = p1 then p0 else p0) then
        (⟨1, two⟩ : Act iface) else ⟨0, iface.actions.positive⟩) =
        ⟨0, iface.actions.positive⟩)) = true at hMet
    have hNe : (⟨1, two⟩ : Act iface) ≠ ⟨0, iface.actions.positive⟩ := fun same =>
      Nat.one_ne_zero (congrArg Fin.val same)
    rw [ite_eq_left rfl, h1] at hMet
    change (false || decide ((⟨1, two⟩ : Act iface) = ⟨0, iface.actions.positive⟩)) = true at hMet
    rw [decide_eq_false hNe] at hMet
    exact Bool.noConfusion hMet

def rewardedTargetWorld {iface : Interface} (target : Act iface)
    (quiet hit : Percept iface) : Kernel.World iface where
  State := Bool
  step _ action := decide (action = target)
  percept state := if state then hit else quiet

theorem equiToggleLearner_relabel_loop_eq {iface : Interface}
    (two : iface.actions.word.toNat = 2) (rewardHit : Binary32 → Bool)
    (σ : ObsBijection iface) (world : Kernel.World iface) (start : world.State)
    (seed : Fin 2) (t : ℕ) :
    Kernel.loop (relabelWorld σ world)
        (equiToggleLearner two (fun p => rewardHit p.reward) seed) start t =
      Kernel.loop world
        (equiToggleLearner two (fun p => rewardHit p.reward) seed) start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Kernel.interact (relabelWorld σ world)
        (equiToggleLearner two (fun p => rewardHit p.reward) seed)
        (Kernel.loop (relabelWorld σ world)
          (equiToggleLearner two (fun p => rewardHit p.reward) seed) start t) =
      Kernel.interact world (equiToggleLearner two (fun p => rewardHit p.reward) seed)
        (Kernel.loop world (equiToggleLearner two (fun p => rewardHit p.reward) seed) start t)
    rw [ih]
    generalize Kernel.loop world
      (equiToggleLearner two (fun p => rewardHit p.reward) seed) start t = pair
    simp only [Kernel.interact, relabelWorld, equiToggleLearner, σ.preservesReward]

theorem equiToggleLearner_obsRelabelInvariant {iface : Interface}
    (two : iface.actions.word.toNat = 2)
    (p0 hit : Percept iface) (rewardHit : Binary32 → Bool)
    (hQuiet : rewardHit p0.reward = false) (hHit : rewardHit hit.reward = true) :
    ObsRelabelInvariant
      (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit)
      false (fun tr => tr 2 = true ∧ tr 3 = true)
      (equiToggleLearner two (fun p => rewardHit p.reward)) := by
  intro σ seed
  let a0 : Act iface := ⟨0, iface.actions.positive⟩
  let a1 : Act iface := ⟨1, two ▸ Nat.one_lt_two⟩
  let w : Kernel.World iface := rewardedTargetWorld (iface := iface) a0 p0 hit
  rcases seed with ⟨v, hv⟩
  have hS2 : Kernel.stateAt (relabelWorld σ w)
      (equiToggleLearner two (fun p => rewardHit p.reward) ⟨v, hv⟩) false 2 =
      Kernel.stateAt w (equiToggleLearner two (fun p => rewardHit p.reward) ⟨v, hv⟩) false 2 :=
    congrArg Prod.fst (equiToggleLearner_relabel_loop_eq two rewardHit σ w false ⟨v, hv⟩ 2)
  have hS3 : Kernel.stateAt (relabelWorld σ w)
      (equiToggleLearner two (fun p => rewardHit p.reward) ⟨v, hv⟩) false 3 =
      Kernel.stateAt w (equiToggleLearner two (fun p => rewardHit p.reward) ⟨v, hv⟩) false 3 :=
    congrArg Prod.fst (equiToggleLearner_relabel_loop_eq two rewardHit σ w false ⟨v, hv⟩ 3)
  change Kernel.stateAt (relabelWorld σ w)
      (equiToggleLearner two (fun p => rewardHit p.reward) ⟨v, hv⟩) false 2 = true ∧
    Kernel.stateAt (relabelWorld σ w)
      (equiToggleLearner two (fun p => rewardHit p.reward) ⟨v, hv⟩) false 3 = true
  rw [hS2, hS3]
  have hStepHit : ∀ s : Fin 2,
      Kernel.interact w (equiToggleLearner two (fun p => rewardHit p.reward) s)
        (true, (true, a0)) = (true, (true, a0)) := fun _ => by
    change (decide ((if rewardHit hit.reward then a0 else _) = a0),
      (true, if rewardHit hit.reward then a0 else _)) = (true, (true, a0))
    rw [hHit]
    rfl
  match v, hv with
  | 0, _ =>
    let ag := equiToggleLearner two (fun p => rewardHit p.reward) ⟨0, Nat.zero_lt_two⟩
    have hL1 : Kernel.loop w ag false 1 = (true, (true, a0)) := rfl
    have hL2 : Kernel.loop w ag false 2 = (true, (true, a0)) := by
      change Kernel.interact w ag (Kernel.loop w ag false 1) = _
      rw [hL1]
      exact hStepHit _
    have hL3 : Kernel.loop w ag false 3 = (true, (true, a0)) := by
      change Kernel.interact w ag (Kernel.loop w ag false 2) = _
      rw [hL2]
      exact hStepHit _
    exact ⟨congrArg Prod.fst hL2, congrArg Prod.fst hL3⟩
  | 1, _ =>
    let ag := equiToggleLearner two (fun p => rewardHit p.reward) ⟨1, Nat.one_lt_two⟩
    have hNe : a1 ≠ a0 := fun same => Nat.one_ne_zero (congrArg Fin.val same)
    have hDecNe : decide (a1 = a0) = false := decide_eq_false hNe
    have hL1 : Kernel.loop w ag false 1 = (false, (true, a1)) := by
      change (decide (a1 = a0), (true, a1)) = (false, (true, a1))
      rw [hDecNe]
    have hL2 : Kernel.loop w ag false 2 = (true, (true, a0)) := by
      change Kernel.interact w ag (Kernel.loop w ag false 1) = _
      rw [hL1]
      change (decide ((if rewardHit p0.reward then a1 else a0) = a0),
        (true, if rewardHit p0.reward then a1 else a0)) = (true, (true, a0))
      rw [hQuiet]
      rfl
    have hL3 : Kernel.loop w ag false 3 = (true, (true, a0)) := by
      change Kernel.interact w ag (Kernel.loop w ag false 2) = _
      rw [hL2]
      exact hStepHit _
    exact ⟨congrArg Prod.fst hL2, congrArg Prod.fst hL3⟩

theorem hardcodedCue_fails_rewardedTarget_obsRelabelInvariant {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat)
    (p0 p1 hit : Percept iface) (sameRew : p0.reward = p1.reward)
    (readCue : Percept iface → Bool)
    (h0 : readCue p0 = false) (h1 : readCue p1 = true) (hHit : readCue hit = false) :
    (Kernel.stateAt
        (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit)
        (hardcodedCueAgent two readCue) false 2 = true ∧
      Kernel.stateAt
        (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit)
        (hardcodedCueAgent two readCue) false 3 = true) ∧
      ¬ ObsRelabelInvariant
        (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit)
        false (fun tr => tr 2 = true ∧ tr 3 = true)
        (fun _ : Unit => hardcodedCueAgent two readCue) := by
  classical
  let a0 : Act iface := ⟨0, iface.actions.positive⟩
  let a1 : Act iface := ⟨1, two⟩
  let ag := hardcodedCueAgent two readCue
  let w := rewardedTargetWorld (iface := iface) a0 p0 hit
  have hNe : a1 ≠ a0 := fun same => Nat.one_ne_zero (congrArg Fin.val same)
  constructor
  · have hL1 : Kernel.loop w ag false 1 = (true, ()) := by
      change (decide ((if readCue p0 then a1 else a0) = a0), ()) = (true, ())
      rw [h0]; rfl
    have hL2 : Kernel.loop w ag false 2 = (true, ()) := by
      change Kernel.interact w ag (Kernel.loop w ag false 1) = (true, ())
      rw [hL1]
      change (decide ((if readCue hit then a1 else a0) = a0), ()) = (true, ())
      rw [hHit]; rfl
    have hL3 : Kernel.loop w ag false 3 = (true, ()) := by
      change Kernel.interact w ag (Kernel.loop w ag false 2) = (true, ())
      rw [hL2]
      change (decide ((if readCue hit then a1 else a0) = a0), ()) = (true, ())
      rw [hHit]; rfl
    exact ⟨congrArg Prod.fst hL2, congrArg Prod.fst hL3⟩
  · intro inv
    let wS := relabelWorld (swapPercepts p0 p1 sameRew) w
    have hMet : (Kernel.loop wS ag false 2).1 = true := (inv (swapPercepts p0 p1 sameRew) ()).1
    have hS0 : (swapPercepts p0 p1 sameRew).toFun p0 = p1 := ite_eq_left rfl
    have hL1 : Kernel.loop wS ag false 1 = (false, ()) := by
      change (decide ((if readCue ((swapPercepts p0 p1 sameRew).toFun p0) then a1 else a0) = a0),
        ()) = (false, ())
      rw [hS0, h1]; change (decide (a1 = a0), ()) = (false, ()); rw [decide_eq_false hNe]
    have hL2 : Kernel.loop wS ag false 2 = (false, ()) := by
      change Kernel.interact wS ag (Kernel.loop wS ag false 1) = (false, ())
      rw [hL1]
      change (decide ((if readCue ((swapPercepts p0 p1 sameRew).toFun p0) then a1 else a0) = a0),
        ()) = (false, ())
      rw [hS0, h1]; change (decide (a1 = a0), ()) = (false, ()); rw [decide_eq_false hNe]
    exact Bool.noConfusion ((congrArg Prod.fst hL2).symm.trans hMet)

def permuteList {α : Type} {n : ℕ} (π : ActionPerm n) (xs : List α) (hLen : xs.length = n) :
    List α :=
  List.ofFn fun i : Fin n => xs[(π.invFun i).val]'(hLen.symm ▸ (π.invFun i).isLt)

theorem permuteList_length {α : Type} {n : ℕ} (π : ActionPerm n) (xs : List α)
    (hLen : xs.length = n) :
    (permuteList π xs hLen).length = n := by
  unfold permuteList
  exact List.length_ofFn

theorem permuteList_id {α : Type} (xs : List α) :
    permuteList (ActionPerm.id xs.length) xs rfl = xs :=
  List.ext_getElem (permuteList_length _ _ rfl) fun _ hi _ =>
    List.getElem_ofFn (h := hi)

theorem permuteList_singleton {α : Type} (π : ActionPerm 1) (x : α) :
    permuteList π [x] rfl = [x] := by
  apply List.ext_getElem
  · exact permuteList_length π [x] rfl
  · intro i hi _
    rw [permuteList_length] at hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    have hInv0 : (π.invFun ⟨0, Nat.zero_lt_one⟩).val = 0 :=
      Nat.lt_one_iff.mp (π.invFun ⟨0, Nat.zero_lt_one⟩).isLt
    simp only [permuteList, List.getElem_ofFn, hInv0]

theorem permuteList_map {α β : Type} {n : ℕ} (π : ActionPerm n) (f : α → β) (xs : List α)
    (hLen : xs.length = n) :
    (permuteList π xs hLen).map f =
      permuteList π (xs.map f) (by rw [List.length_map, hLen]) := by
  apply List.ext_getElem
  · rw [List.length_map, permuteList_length, permuteList_length]
  · intro i hi _
    simp only [permuteList, List.getElem_map, List.getElem_ofFn]

theorem permuteList_symm_left {α : Type} {n : ℕ} (π : ActionPerm n) (xs : List α)
    (hLen : xs.length = n) :
    permuteList π.symm (permuteList π xs hLen) (permuteList_length π xs hLen) = xs := by
  apply List.ext_getElem
  · rw [permuteList_length, hLen]
  · intro i hi hxi
    have hin : i < n := hLen ▸ hxi
    simp only [permuteList, List.getElem_ofFn]
    have hEq : (π.invFun (π.symm.invFun ⟨i, hin⟩)).val = i :=
      congrArg Fin.val (π.left_inv ⟨i, hin⟩)
    simp only [hEq]

theorem permuteList_symm_right {α : Type} {n : ℕ} (π : ActionPerm n) (xs : List α)
    (hLen : xs.length = n) :
    permuteList π (permuteList π.symm xs hLen) (permuteList_length π.symm xs hLen) = xs := by
  apply List.ext_getElem
  · rw [permuteList_length, hLen]
  · intro i hi hxi
    have hin : i < n := hLen ▸ hxi
    simp only [permuteList, List.getElem_ofFn]
    have hEq : (π.symm.invFun (π.invFun ⟨i, hin⟩)).val = i :=
      congrArg Fin.val (π.right_inv ⟨i, hin⟩)
    simp only [hEq]

theorem mem_permuteList_iff {α : Type} {n : ℕ} (π : ActionPerm n) (xs : List α)
    (hLen : xs.length = n) (x : α) :
    x ∈ permuteList π xs hLen ↔ x ∈ xs := by
  unfold permuteList
  rw [List.mem_ofFn, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(π.invFun i).val, hLen.symm ▸ (π.invFun i).isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hkn : k < n := hLen ▸ hk
    refine ⟨π.toFun ⟨k, hkn⟩, ?_⟩
    have hEq : (π.invFun (π.toFun ⟨k, hkn⟩)).val = k := congrArg Fin.val (π.left_inv ⟨k, hkn⟩)
    simp only [hEq]

theorem permuteList_pair_swap {α : Type} (x y : α) :
    permuteList (ActionPerm.swap ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩) [x, y] rfl =
      [y, x] := by
  apply List.ext_getElem
  · exact permuteList_length _ [x, y] rfl
  · intro i hi _
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

structure PolyObsRelabel (iface : PolyInterface) where
  channelPerm : Bijection UInt64
  valuePerm : UInt64 → Bijection UInt64
  tokenPerm : (n : ℕ) → ActionPerm n
  scalarPerm : ActionPerm iface.maxScalars
  signalPerm : ActionPerm iface.signalCount

namespace PolyObsRelabel

def id (iface : PolyInterface) : PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.id UInt64
  tokenPerm n := ActionPerm.id n
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.id iface.signalCount

def symm {iface : PolyInterface} (σ : PolyObsRelabel iface) : PolyObsRelabel iface where
  channelPerm := σ.channelPerm.symm
  valuePerm c := (σ.valuePerm (σ.channelPerm.invFun c)).symm
  tokenPerm n := (σ.tokenPerm n).symm
  scalarPerm := σ.scalarPerm.symm
  signalPerm := σ.signalPerm.symm

def comp {iface : PolyInterface} (second first : PolyObsRelabel iface) : PolyObsRelabel iface where
  channelPerm := second.channelPerm.comp first.channelPerm
  valuePerm c := (second.valuePerm (first.channelPerm.toFun c)).comp (first.valuePerm c)
  tokenPerm n := (second.tokenPerm n).comp (first.tokenPerm n)
  scalarPerm := second.scalarPerm.comp first.scalarPerm
  signalPerm := second.signalPerm.comp first.signalPerm

def swapTokenValues (iface : PolyInterface) (v0 v1 : UInt64) : PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.swap v0 v1
  tokenPerm n := ActionPerm.id n
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.id iface.signalCount

def swapTokenChannels (iface : PolyInterface) (c0 c1 : UInt64) : PolyObsRelabel iface where
  channelPerm := Bijection.swap c0 c1
  valuePerm _ := Bijection.id UInt64
  tokenPerm n := ActionPerm.id n
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.id iface.signalCount

def swapTokenPair (iface : PolyInterface) : PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.id UInt64
  tokenPerm n :=
    match n with
    | 2 => ActionPerm.swap ⟨0, by decide⟩ ⟨1, by decide⟩
    | m => ActionPerm.id m
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.id iface.signalCount

def swapScalarSlots (iface : PolyInterface) (i j : Fin iface.maxScalars) :
    PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.id UInt64
  tokenPerm n := ActionPerm.id n
  scalarPerm := ActionPerm.swap i j
  signalPerm := ActionPerm.id iface.signalCount

def swapSignalSlots (iface : PolyInterface) (i j : Fin iface.signalCount) :
    PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.id UInt64
  tokenPerm n := ActionPerm.id n
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.swap i j

end PolyObsRelabel

def relabelSensorWord {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (word : Features.SensorWord) : Features.SensorWord where
  channel := σ.channelPerm.toFun word.channel
  value := (σ.valuePerm word.channel).toFun word.value

theorem relabelSensorWord_injective {iface : PolyInterface} (σ : PolyObsRelabel iface)
    {w₁ w₂ : Features.SensorWord} (h : relabelSensorWord σ w₁ = relabelSensorWord σ w₂) :
    w₁ = w₂ := by
  cases w₁ with
  | mk c₁ v₁ =>
    cases w₂ with
    | mk c₂ v₂ =>
      have hc : σ.channelPerm.toFun c₁ = σ.channelPerm.toFun c₂ :=
        congrArg Features.SensorWord.channel h
      have hce : c₁ = c₂ := σ.channelPerm.injective hc
      subst hce
      have hv : (σ.valuePerm c₁).toFun v₁ = (σ.valuePerm c₁).toFun v₂ :=
        congrArg Features.SensorWord.value h
      have hve : v₁ = v₂ := (σ.valuePerm c₁).injective hv
      subst hve
      rfl

theorem relabelSensorWord_id {iface : PolyInterface} (word : Features.SensorWord) :
    relabelSensorWord (PolyObsRelabel.id iface) word = word := by
  cases word
  rfl

theorem relabelSensorWord_symm_left {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (word : Features.SensorWord) :
    relabelSensorWord σ.symm (relabelSensorWord σ word) = word := by
  cases word with
  | mk c v =>
    unfold relabelSensorWord PolyObsRelabel.symm Bijection.symm
    dsimp only
    rw [σ.channelPerm.left_inv, (σ.valuePerm c).left_inv]

theorem relabelSensorWord_symm_right {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (word : Features.SensorWord) :
    relabelSensorWord σ (relabelSensorWord σ.symm word) = word := by
  cases word with
  | mk c v =>
    unfold relabelSensorWord PolyObsRelabel.symm Bijection.symm
    dsimp only
    rw [σ.channelPerm.right_inv, (σ.valuePerm (σ.channelPerm.invFun c)).right_inv]

def relabelTokens {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) : List Features.SensorWord :=
  permuteList (σ.tokenPerm tokens.length) (tokens.map (relabelSensorWord σ)) (List.length_map ..)

theorem relabelTokens_length {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) :
    (relabelTokens σ tokens).length = tokens.length :=
  permuteList_length _ _ _

theorem relabelTokens_eq_of_length {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) {m : ℕ} (h : tokens.length = m) :
    relabelTokens σ tokens =
      permuteList (σ.tokenPerm m) (tokens.map (relabelSensorWord σ))
        (by rw [List.length_map, h]) := by
  subst h
  rfl

theorem relabelTokens_id {iface : PolyInterface} (tokens : List Features.SensorWord) :
    relabelTokens (PolyObsRelabel.id iface) tokens = tokens := by
  unfold relabelTokens
  apply List.ext_getElem
  · rw [permuteList_length]
  · intro i hi _
    simp only [permuteList, List.getElem_ofFn, List.getElem_map, relabelSensorWord_id]
    rfl

theorem relabelTokens_singleton {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (w : Features.SensorWord) :
    relabelTokens σ [w] = [relabelSensorWord σ w] := by
  unfold relabelTokens
  exact permuteList_singleton (σ.tokenPerm 1) (relabelSensorWord σ w)

theorem relabelTokens_symm_left {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) :
    relabelTokens σ.symm (relabelTokens σ tokens) = tokens := by
  rw [relabelTokens_eq_of_length σ.symm (relabelTokens σ tokens) (relabelTokens_length σ tokens)]
  unfold relabelTokens
  have hPerm : σ.symm.tokenPerm tokens.length = (σ.tokenPerm tokens.length).symm := rfl
  rw [← permuteList_map (hLen := permuteList_length _ _ _), hPerm, permuteList_symm_left]
  clear hPerm
  induction tokens with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, relabelSensorWord_symm_left, ih]

theorem relabelTokens_symm_right {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) :
    relabelTokens σ (relabelTokens σ.symm tokens) = tokens := by
  rw [relabelTokens_eq_of_length σ (relabelTokens σ.symm tokens)
    (relabelTokens_length σ.symm tokens)]
  unfold relabelTokens
  have hPerm : σ.symm.tokenPerm tokens.length = (σ.tokenPerm tokens.length).symm := rfl
  rw [← permuteList_map (hLen := permuteList_length _ _ _), hPerm, permuteList_symm_right]
  clear hPerm
  induction tokens with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, relabelSensorWord_symm_right, ih]

theorem mem_relabelTokens_iff {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) (w : Features.SensorWord) :
    w ∈ relabelTokens σ tokens ↔ ∃ w' ∈ tokens, relabelSensorWord σ w' = w := by
  unfold relabelTokens
  rw [mem_permuteList_iff, List.mem_map]

theorem relabelSensorWord_mem_relabelTokens_iff {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) (w : Features.SensorWord) :
    relabelSensorWord σ w ∈ relabelTokens σ tokens ↔ w ∈ tokens := by
  rw [mem_relabelTokens_iff]
  constructor
  · rintro ⟨w', hw', hEq⟩
    exact (relabelSensorWord_injective σ hEq) ▸ hw'
  · intro hw
    exact ⟨w, hw, rfl⟩

def relabelStructuredObs {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (obs : StructuredObs iface.maxTokens iface.maxScalars) :
    StructuredObs iface.maxTokens iface.maxScalars where
  tokens := relabelTokens σ obs.tokens
  tokensBounded := by
    rw [relabelTokens_length]
    exact obs.tokensBounded
  scalars := Vector.ofFn fun i => obs.scalars[σ.scalarPerm.invFun i]
  scalarMask := Vector.ofFn fun i => obs.scalarMask[σ.scalarPerm.invFun i]

def relabelPolyPercept {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (percept : PolyPercept iface) : PolyPercept iface where
  obs := relabelStructuredObs σ percept.obs
  available := percept.available
  reward := percept.reward
  signals := Vector.ofFn fun i => percept.signals[σ.signalPerm.invFun i]

private theorem vector_ofFn_getElem_id {α : Type} {n : ℕ} (v : Vector α n) :
    (Vector.ofFn fun i : Fin n => v[(ActionPerm.id n).invFun i]) = v :=
  Vector.ext fun _ hi => Vector.getElem_ofFn hi

private theorem vector_ofFn_perm_left {α : Type} {n : ℕ} (π : ActionPerm n) (v : Vector α n) :
    (Vector.ofFn fun i : Fin n =>
      (Vector.ofFn fun j : Fin n => v[π.invFun j])[π.symm.invFun i]) = v :=
  Vector.ext fun i hi =>
    (Vector.getElem_ofFn hi).trans
      ((vector_ofFn_getElem_fin (fun j : Fin n => v[π.invFun j]) (π.symm.invFun ⟨i, hi⟩)).trans
        (congrArg (fun k : Fin n => v[k]) (π.left_inv ⟨i, hi⟩)))

private theorem vector_ofFn_perm_right {α : Type} {n : ℕ} (π : ActionPerm n) (v : Vector α n) :
    (Vector.ofFn fun i : Fin n =>
      (Vector.ofFn fun j : Fin n => v[π.symm.invFun j])[π.invFun i]) = v :=
  Vector.ext fun i hi =>
    (Vector.getElem_ofFn hi).trans
      ((vector_ofFn_getElem_fin (fun j : Fin n => v[π.symm.invFun j]) (π.invFun ⟨i, hi⟩)).trans
        (congrArg (fun k : Fin n => v[k]) (π.right_inv ⟨i, hi⟩)))

private theorem structuredObs_ext {m s : ℕ} {a b : StructuredObs m s}
    (ht : a.tokens = b.tokens) (hs : a.scalars = b.scalars) (hm : a.scalarMask = b.scalarMask) :
    a = b := by
  cases a; cases b; cases ht; cases hs; cases hm; rfl

private theorem polyPercept_ext {iface : PolyInterface} {a b : PolyPercept iface}
    (ho : a.obs = b.obs) (ha : a.available = b.available) (hr : a.reward = b.reward)
    (hs : a.signals = b.signals) : a = b := by
  cases a; cases b; cases ho; cases ha; cases hr; cases hs; rfl

theorem relabelPolyPercept_id {iface : PolyInterface} (percept : PolyPercept iface) :
    relabelPolyPercept (PolyObsRelabel.id iface) percept = percept :=
  polyPercept_ext
    (structuredObs_ext (relabelTokens_id percept.obs.tokens)
      (vector_ofFn_getElem_id percept.obs.scalars)
      (vector_ofFn_getElem_id percept.obs.scalarMask))
    rfl rfl (vector_ofFn_getElem_id percept.signals)

theorem relabelPolyPercept_symm_left {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (percept : PolyPercept iface) :
    relabelPolyPercept σ.symm (relabelPolyPercept σ percept) = percept :=
  polyPercept_ext
    (structuredObs_ext (relabelTokens_symm_left σ percept.obs.tokens)
      (vector_ofFn_perm_left σ.scalarPerm percept.obs.scalars)
      (vector_ofFn_perm_left σ.scalarPerm percept.obs.scalarMask))
    rfl rfl (vector_ofFn_perm_left σ.signalPerm percept.signals)

theorem relabelPolyPercept_symm_right {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (percept : PolyPercept iface) :
    relabelPolyPercept σ (relabelPolyPercept σ.symm percept) = percept :=
  polyPercept_ext
    (structuredObs_ext (relabelTokens_symm_right σ percept.obs.tokens)
      (vector_ofFn_perm_right σ.scalarPerm percept.obs.scalars)
      (vector_ofFn_perm_right σ.scalarPerm percept.obs.scalarMask))
    rfl rfl (vector_ofFn_perm_right σ.signalPerm percept.signals)

theorem permutePolyPercept_relabel_comm {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface)
    (percept : PolyPercept iface) :
    permutePolyPercept π (relabelPolyPercept σ percept) =
      relabelPolyPercept σ (permutePolyPercept π percept) := rfl

def relabelPolyWorld {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (world : PolyWorld iface) : PolyWorld iface where
  State := world.State
  step := world.step
  percept state := relabelPolyPercept σ (world.percept state)

theorem loop_relabelPolyWorld_id {iface : PolyInterface} (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.loop (relabelPolyWorld (PolyObsRelabel.id iface) world) agent start t =
      PolyKernel.loop world agent start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change PolyKernel.interact (relabelPolyWorld (PolyObsRelabel.id iface) world) agent
        (PolyKernel.loop (relabelPolyWorld (PolyObsRelabel.id iface) world) agent start t) =
      PolyKernel.interact world agent (PolyKernel.loop world agent start t)
    rw [ih]
    generalize PolyKernel.loop world agent start t = pair
    simp only [PolyKernel.interact, relabelPolyWorld, relabelPolyPercept_id]

theorem actionAt_relabelPolyWorld_id {iface : PolyInterface} (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.actionAt (relabelPolyWorld (PolyObsRelabel.id iface) world) agent start t =
      PolyKernel.actionAt world agent start t := by
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [loop_relabelPolyWorld_id]
  simp only [relabelPolyWorld, relabelPolyPercept_id]

theorem loop_permute_relabelPolyWorld_id {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.loop (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world))
        agent start t =
      PolyKernel.loop (permutePolyWorld π world) agent start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change PolyKernel.interact
        (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world)) agent
        (PolyKernel.loop (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world))
          agent start t) =
      PolyKernel.interact (permutePolyWorld π world) agent
        (PolyKernel.loop (permutePolyWorld π world) agent start t)
    rw [ih]
    generalize PolyKernel.loop (permutePolyWorld π world) agent start t = pair
    simp only [PolyKernel.interact, permutePolyWorld, relabelPolyWorld, relabelPolyPercept_id]

theorem actionAt_permute_relabelPolyWorld_id {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.actionAt (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world))
        agent start t =
      PolyKernel.actionAt (permutePolyWorld π world) agent start t := by
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [loop_permute_relabelPolyWorld_id]
  simp only [permutePolyWorld, relabelPolyWorld, relabelPolyPercept_id]

theorem permutePolyWorld_relabel_comm {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface)
    (world : PolyWorld iface) :
    permutePolyWorld π (relabelPolyWorld σ world) =
      relabelPolyWorld σ (permutePolyWorld π world) := rfl

def PolyObsRelabelInvariant {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (world : PolyWorld iface) (start : world.State)
    (goal : (ℕ → world.State) → Prop) (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ (σ : PolyObsRelabel iface) (seed : Seed),
    goal (PolyKernel.stateAt (relabelPolyWorld σ world) (seeded seed) start)

def PolyObsRelabelTraceInvariant {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (world : PolyWorld iface) (start : world.State)
    (goal : (ℕ → world.State × PolyAction iface) → Prop)
    (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ (σ : PolyObsRelabel iface) (seed : Seed),
    goal (fun t =>
      (PolyKernel.stateAt (relabelPolyWorld σ world) (seeded seed) start t,
       PolyKernel.actionAt (relabelPolyWorld σ world) (seeded seed) start t))

def PolyJointRelabelTraceInvariant {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (world : PolyWorld iface) (start : world.State)
    (goal : (ℕ → world.State × PolyAction iface) → Prop)
    (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface) (seed : Seed),
    goal (fun t =>
      (PolyKernel.stateAt (permutePolyWorld π (relabelPolyWorld σ world)) (seeded seed) start t,
       π.invFun (PolyKernel.actionAt (permutePolyWorld π (relabelPolyWorld σ world))
         (seeded seed) start t)))

theorem PolyJointRelabelTraceInvariant.toActionPerm {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {world : PolyWorld iface} {start : world.State}
    {goal : (ℕ → world.State × PolyAction iface) → Prop} {seeded : Seed → PolyAgent iface}
    (hJoint : PolyJointRelabelTraceInvariant world start goal seeded) :
    PolyPermInvariantTraceGoal world start goal seeded := by
  intro π seed
  have h := hJoint π (PolyObsRelabel.id iface) seed
  have hEq :
      (fun t =>
        (PolyKernel.stateAt (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world))
            (seeded seed) start t,
         π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world))
            (seeded seed) start t))) =
      (fun t =>
        (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t,
         π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t))) := by
    funext t
    have hS :
        PolyKernel.stateAt (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world))
          (seeded seed) start t =
        PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t :=
      congrArg Prod.fst (loop_permute_relabelPolyWorld_id π world (seeded seed) start t)
    have hA :
        π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld (PolyObsRelabel.id iface) world))
          (seeded seed) start t) =
        π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t) :=
      congrArg π.invFun (actionAt_permute_relabelPolyWorld_id π world (seeded seed) start t)
    exact Prod.ext hS hA
  exact hEq ▸ h

theorem PolyJointRelabelTraceInvariant.toObsRelabel {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {world : PolyWorld iface} {start : world.State}
    {goal : (ℕ → world.State × PolyAction iface) → Prop} {seeded : Seed → PolyAgent iface}
    (hJoint : PolyJointRelabelTraceInvariant world start goal seeded) :
    PolyObsRelabelTraceInvariant world start goal seeded := by
  intro σ seed
  have h := hJoint (ActionPerm.id iface.maxActions.word.toNat) σ seed
  have hEq :
      (fun t =>
        (PolyKernel.stateAt
            (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
              (relabelPolyWorld σ world))
            (seeded seed) start t,
         (ActionPerm.id iface.maxActions.word.toNat).invFun (PolyKernel.actionAt
            (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
              (relabelPolyWorld σ world))
            (seeded seed) start t))) =
      (fun t =>
        (PolyKernel.stateAt (relabelPolyWorld σ world) (seeded seed) start t,
         PolyKernel.actionAt (relabelPolyWorld σ world) (seeded seed) start t)) := by
    funext t
    have hS :
        PolyKernel.stateAt
          (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
            (relabelPolyWorld σ world))
          (seeded seed) start t =
        PolyKernel.stateAt (relabelPolyWorld σ world) (seeded seed) start t :=
      congrArg Prod.fst (loop_permutePolyWorld_id (relabelPolyWorld σ world) (seeded seed) start t)
    have hA :
        (ActionPerm.id iface.maxActions.word.toNat).invFun (PolyKernel.actionAt
          (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
            (relabelPolyWorld σ world))
          (seeded seed) start t) =
        PolyKernel.actionAt (relabelPolyWorld σ world) (seeded seed) start t :=
      actionAt_permutePolyWorld_id (relabelPolyWorld σ world) (seeded seed) start t
    exact Prod.ext hS hA
  exact hEq ▸ h

def polyHardcodedCueAgent {iface : PolyInterface} (two : 2 ≤ iface.maxActions.word.toNat)
    (readCue : PolyPercept iface → Bool) : PolyAgent iface where
  Memory := Unit
  initial := ()
  act _ percept :=
    let desired : PolyAction iface := if readCue percept then ⟨1, two⟩ else ⟨0, by omega⟩
    (chooseLegal percept.available desired, ())
  legal _ percept := chooseLegal_allowed percept.available _

def polySingleActionGoalWorld {iface : PolyInterface} (target : PolyAction iface)
    (shown : PolyPercept iface) : PolyWorld iface where
  State := Bool
  step state action := state || decide (action = target)
  percept _ := shown

theorem polyHardcodedCue_fails_obsRelabelInvariant {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (p0 : PolyPercept iface) (p0All : p0.available = ActionMask.all iface.maxActions)
    (σ : PolyObsRelabel iface) (readCue : PolyPercept iface → Bool)
    (h0 : readCue p0 = false) (h1 : readCue (relabelPolyPercept σ p0) = true) :
    PolyKernel.stateAt
        (polySingleActionGoalWorld (iface := iface) ⟨0, iface.maxActions.positive⟩ p0)
        (polyHardcodedCueAgent two readCue) false 1 = true ∧
      ¬ PolyObsRelabelInvariant
        (polySingleActionGoalWorld (iface := iface) ⟨0, iface.maxActions.positive⟩ p0)
        false (fun tr => tr 1 = true) (fun _ : Unit => polyHardcodedCueAgent two readCue) := by
  have hNe : (⟨1, two⟩ : PolyAction iface) ≠ ⟨0, iface.maxActions.positive⟩ := fun same =>
    Nat.one_ne_zero (congrArg Fin.val same)
  constructor
  · change (false || decide (chooseLegal p0.available
        (if readCue p0 then (⟨1, two⟩ : PolyAction iface) else ⟨0, iface.maxActions.positive⟩) =
        ⟨0, iface.maxActions.positive⟩)) = true
    rw [p0All, chooseLegal_all, h0]; rfl
  · intro inv
    have hMet := inv σ ()
    change (false || decide (chooseLegal (relabelPolyPercept σ p0).available
        (if readCue (relabelPolyPercept σ p0) then (⟨1, two⟩ : PolyAction iface)
          else ⟨0, iface.maxActions.positive⟩) =
        ⟨0, iface.maxActions.positive⟩)) = true at hMet
    have hAvail : (relabelPolyPercept σ p0).available = ActionMask.all iface.maxActions := p0All
    rw [hAvail, chooseLegal_all, h1] at hMet
    change (false || decide ((⟨1, two⟩ : PolyAction iface) = ⟨0, iface.maxActions.positive⟩)) =
      true at hMet
    rw [decide_eq_false hNe] at hMet
    exact Bool.noConfusion hMet

def unitScalarZero : UnitScalar where
  value := .zero
  legal := by decide

def mkTokenPercept {iface : PolyInterface} (hasTok : 1 ≤ iface.maxTokens)
    (word : Features.SensorWord) (rew : Binary32) : PolyPercept iface where
  obs :=
    { tokens := [word]
      tokensBounded := hasTok
      scalars := Vector.replicate iface.maxScalars unitScalarZero
      scalarMask := Vector.replicate iface.maxScalars false }
  available := ActionMask.all iface.maxActions
  reward := rew
  signals := Vector.replicate iface.signalCount .zero

theorem polyHardcodedTokenValue_fails_obsRelabelInvariant {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (hasTok : 1 ≤ iface.maxTokens) :
    let p0 := mkTokenPercept hasTok ⟨0, 0⟩ .zero
    let readCue : PolyPercept iface → Bool := fun p =>
      match p.obs.tokens with
      | w :: _ => w.value == 1
      | [] => false
    PolyKernel.stateAt
        (polySingleActionGoalWorld (iface := iface) ⟨0, iface.maxActions.positive⟩ p0)
        (polyHardcodedCueAgent two readCue) false 1 = true ∧
      ¬ PolyObsRelabelInvariant
        (polySingleActionGoalWorld (iface := iface) ⟨0, iface.maxActions.positive⟩ p0)
        false (fun tr => tr 1 = true) (fun _ : Unit => polyHardcodedCueAgent two readCue) := by
  refine polyHardcodedCue_fails_obsRelabelInvariant two (mkTokenPercept hasTok ⟨0, 0⟩ .zero) rfl
    (PolyObsRelabel.swapTokenValues iface 0 1) _ rfl ?_
  change (match relabelTokens (PolyObsRelabel.swapTokenValues iface 0 1) [⟨0, 0⟩] with
    | w :: _ => w.value == 1 | [] => false) = true
  rw [relabelTokens_singleton]
  exact (by decide :
    ((if (0 : UInt64) = 0 then (1 : UInt64) else if (0 : UInt64) = 1 then 0 else 0) == 1) = true)

def polyCueMatchWorld {iface : PolyInterface} (hasTok : 1 ≤ iface.maxTokens)
    (w0 w1 : Features.SensorWord) (secret queryIsFirst : Bool) : PolyWorld iface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 0 then
      (1, decide (action.val = if secret then 1 else 0))
    else if state.1 = 2 then
      (3, decide (action.val = if (if queryIsFirst then secret else !secret) then 1 else 0))
    else
      (state.1 + 1, false)
  percept state :=
    if state.1 = 0 then mkTokenPercept hasTok w0 .zero
    else if state.1 = 1 then mkTokenPercept hasTok w0 (if state.2 then .one else .zero)
    else if state.1 = 2 then mkTokenPercept hasTok (if queryIsFirst then w0 else w1) .zero
    else mkTokenPercept hasTok w0 .zero

def polyCueMatchLearner {iface : PolyInterface} (two : 2 ≤ iface.maxActions.word.toNat) :
    PolyAgent iface where
  Memory := Fin 3 × Bool × Option Features.SensorWord
  initial := (⟨0, by decide⟩, false, none)
  act memory percept :=
    let desired : Bool → PolyAction iface := fun bit =>
      if bit then ⟨1, two⟩ else ⟨0, by omega⟩
    match memory.1.val with
    | 0 => (chooseLegal percept.available (desired false),
        (⟨1, by decide⟩, false, percept.obs.tokens.head?))
    | 1 => (chooseLegal percept.available (desired false),
        (⟨2, by decide⟩, !(percept.reward == .one), memory.2.2))
    | _ =>
      let sameTok := percept.obs.tokens.head? == memory.2.2
      let targetBit := if sameTok then memory.2.1 else !memory.2.1
      (chooseLegal percept.available (desired targetBit),
        (⟨2, by decide⟩, memory.2.1, memory.2.2))
  legal memory percept := by
    dsimp only
    split
    · exact chooseLegal_allowed percept.available _
    · exact chooseLegal_allowed percept.available _
    · exact chooseLegal_allowed percept.available _

private theorem if_one_zero_beq_one (b : Bool) :
    ((if b then Binary32.one else Binary32.zero) == Binary32.one) = b := by
  cases b <;> decide

private theorem twoAction_joint_finish {n : ℕ} (h2 : n = 2) (π : ActionPerm n)
    (secret queryIsFirst : Bool) :
    let a0 : Fin n := ⟨0, h2 ▸ Nat.zero_lt_two⟩
    let a1 : Fin n := ⟨1, h2 ▸ Nat.one_lt_two⟩
    let b1 : Bool := decide ((π.invFun a0).val = if secret then 1 else 0)
    let act2 : Fin n := if (if queryIsFirst then !b1 else b1) then a1 else a0
    decide ((π.invFun act2).val =
      if (if queryIsFirst then secret else !secret) then 1 else 0) = true ∧
    (π.invFun act2).val = if (if queryIsFirst then secret else !secret) then 1 else 0 := by
  subst h2
  let a0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
  let a1 : Fin 2 := ⟨1, Nat.one_lt_two⟩
  have hNe : π.invFun a0 ≠ π.invFun a1 := fun hEq => by
    have hEq' := congrArg π.toFun hEq
    rw [π.right_inv, π.right_inv] at hEq'
    exact Nat.zero_ne_one (congrArg Fin.val hEq')
  have h1 := fin2_other_eq rfl hNe.symm
  dsimp only
  match h0 : π.invFun ⟨0, Nat.zero_lt_two⟩ with
  | ⟨0, _⟩ =>
    have h1v : π.invFun ⟨1, Nat.one_lt_two⟩ = ⟨1, Nat.one_lt_two⟩ := by
      dsimp only [a0, a1] at h1
      rw [h0] at h1
      exact h1
    cases secret <;> cases queryIsFirst <;>
      first
      | (change decide ((π.invFun ⟨0, Nat.zero_lt_two⟩).val = _) = true ∧
          (π.invFun ⟨0, Nat.zero_lt_two⟩).val = _; rw [h0]; exact ⟨rfl, rfl⟩)
      | (change decide ((π.invFun ⟨1, Nat.one_lt_two⟩).val = _) = true ∧
          (π.invFun ⟨1, Nat.one_lt_two⟩).val = _; rw [h1v]; exact ⟨rfl, rfl⟩)
  | ⟨1, _⟩ =>
    have h1v : π.invFun ⟨1, Nat.one_lt_two⟩ = ⟨0, Nat.zero_lt_two⟩ := by
      dsimp only [a0, a1] at h1
      rw [h0] at h1
      exact h1
    cases secret <;> cases queryIsFirst <;>
      first
      | (change decide ((π.invFun ⟨0, Nat.zero_lt_two⟩).val = _) = true ∧
          (π.invFun ⟨0, Nat.zero_lt_two⟩).val = _; rw [h0]; exact ⟨rfl, rfl⟩)
      | (change decide ((π.invFun ⟨1, Nat.one_lt_two⟩).val = _) = true ∧
          (π.invFun ⟨1, Nat.one_lt_two⟩).val = _; rw [h1v]; exact ⟨rfl, rfl⟩)

private theorem polyCueMatchLearner_act_init {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (p : PolyPercept iface) :
    (polyCueMatchLearner two).act (polyCueMatchLearner two).initial p =
      (chooseLegal p.available ⟨0, iface.maxActions.positive⟩,
        ((⟨1, by decide⟩ : Fin 3), false, p.obs.tokens.head?)) := rfl

private theorem polyCueMatchLearner_act1 {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Bool) (tok : Option Features.SensorWord)
    (p : PolyPercept iface) :
    (polyCueMatchLearner two).act ((⟨1, by decide⟩ : Fin 3), b, tok) p =
      (chooseLegal p.available ⟨0, iface.maxActions.positive⟩,
        ((⟨2, by decide⟩ : Fin 3), !(p.reward == .one), tok)) := rfl

private theorem polyCueMatchLearner_act2 {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Bool) (tok : Option Features.SensorWord)
    (p : PolyPercept iface) :
    (polyCueMatchLearner two).act ((⟨2, by decide⟩ : Fin 3), b, tok) p =
      (chooseLegal p.available
          (if (if p.obs.tokens.head? == tok then b else !b) then ⟨1, two⟩
            else ⟨0, iface.maxActions.positive⟩),
        ((⟨2, by decide⟩ : Fin 3), b, tok)) := rfl

private theorem polyCueMatch_joint_eval {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (hasTok : 1 ≤ iface.maxTokens)
    (w0 w1 : Features.SensorWord) (hNe : w0 ≠ w1) (secret queryIsFirst : Bool)
    (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface) :
    let world' := permutePolyWorld π
      (relabelPolyWorld σ (polyCueMatchWorld hasTok w0 w1 secret queryIsFirst))
    let a0 : PolyAction iface := ⟨0, iface.maxActions.positive⟩
    let a1 : PolyAction iface := ⟨1, two⟩
    let b1 : Bool := decide ((π.invFun a0).val = if secret then 1 else 0)
    let act2 : PolyAction iface := if (if queryIsFirst then !b1 else b1) then a1 else a0
    PolyKernel.actionAt world' (polyCueMatchLearner two) (0, false) 2 = act2 ∧
      (PolyKernel.stateAt world' (polyCueMatchLearner two) (0, false) 3).2 =
        decide ((π.invFun act2).val = if (if queryIsFirst then secret else !secret) then 1 else 0)
    :=
  let world' := permutePolyWorld π
    (relabelPolyWorld σ (polyCueMatchWorld hasTok w0 w1 secret queryIsFirst))
  let a0 : PolyAction iface := ⟨0, iface.maxActions.positive⟩
  let a1 : PolyAction iface := ⟨1, two⟩
  let b1 : Bool := decide ((π.invFun a0).val = if secret then 1 else 0)
  let act2 : PolyAction iface := if (if queryIsFirst then !b1 else b1) then a1 else a0
  have hMask : permuteActionMask π (ActionMask.all iface.maxActions) =
      ActionMask.all iface.maxActions := permuteActionMask_all π
  have hL1 : PolyKernel.loop world' (polyCueMatchLearner two) (0, false) 1 =
      ((1, b1), ((⟨1, by decide⟩ : Fin 3), false, some (relabelSensorWord σ w0))) :=
    polyLoop_step (t := 0) (polyLoop_0 world' (polyCueMatchLearner two) (0, false)) (by
      have hA : (polyCueMatchLearner two).act (polyCueMatchLearner two).initial
            (world'.percept (0, false)) =
          (a0, ((⟨1, by decide⟩ : Fin 3), false, some (relabelSensorWord σ w0))) := by
        rw [polyCueMatchLearner_act_init]
        have hAv : (world'.percept (0, false)).available = ActionMask.all iface.maxActions := hMask
        have hTk : (world'.percept (0, false)).obs.tokens.head? =
            some (relabelSensorWord σ w0) := congrArg List.head? (relabelTokens_singleton σ w0)
        rw [hAv, chooseLegal_all, hTk]
      dsimp only [PolyKernel.interact]
      rw [hA]
      rfl)
  have hL2 : PolyKernel.loop world' (polyCueMatchLearner two) (0, false) 2 =
      ((2, false), ((⟨2, by decide⟩ : Fin 3), !b1, some (relabelSensorWord σ w0))) :=
    polyLoop_step (t := 1) hL1 (by
      have hA : (polyCueMatchLearner two).act
            ((⟨1, by decide⟩ : Fin 3), false, some (relabelSensorWord σ w0))
            (world'.percept (1, b1)) =
          (a0, ((⟨2, by decide⟩ : Fin 3), !b1, some (relabelSensorWord σ w0))) := by
        rw [polyCueMatchLearner_act1]
        have hAv : (world'.percept (1, b1)).available = ActionMask.all iface.maxActions := hMask
        have hRew : (world'.percept (1, b1)).reward = if b1 then .one else .zero := rfl
        rw [hAv, chooseLegal_all, hRew, if_one_zero_beq_one]
      dsimp only [PolyKernel.interact]
      rw [hA]
      rfl)
  have hAct2Raw : ((polyCueMatchLearner two).act
        ((⟨2, by decide⟩ : Fin 3), !b1, some (relabelSensorWord σ w0))
        (world'.percept (2, false))).1 = act2 := by
    rw [polyCueMatchLearner_act2]
    have hAv : (world'.percept (2, false)).available = ActionMask.all iface.maxActions := hMask
    rw [hAv, chooseLegal_all]
    dsimp only [act2]
    cases queryIsFirst
    · have hTk : (world'.percept (2, false)).obs.tokens.head? = some (relabelSensorWord σ w1) :=
        congrArg List.head? (relabelTokens_singleton σ w1)
      have hBeqNe : (some (relabelSensorWord σ w1) == some (relabelSensorWord σ w0)) = false :=
        beq_eq_false_iff_ne.mpr fun hSome =>
          hNe (relabelSensorWord_injective σ (Option.some.inj hSome)).symm
      rw [hTk, hBeqNe, Bool.not_not]
    · have hTk : (world'.percept (2, false)).obs.tokens.head? = some (relabelSensorWord σ w0) :=
        congrArg List.head? (relabelTokens_singleton σ w0)
      have hBeqEq : (some (relabelSensorWord σ w0) == some (relabelSensorWord σ w0)) = true :=
        beq_self_eq_true _
      rw [hTk, hBeqEq]
      rfl
  ⟨polyActionAt_of_loop hL2 hAct2Raw,
    congrArg Prod.snd (polyStateAt_step (t := 2)
      (st' := (3, decide ((π.invFun act2).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0)))
      hL2 (by rw [hAct2Raw]; rfl))⟩

theorem polyCueMatchLearner_relabel_solves {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (hasTok : 1 ≤ iface.maxTokens)
    (w0 w1 : Features.SensorWord) (hNe : w0 ≠ w1)
    (secret queryIsFirst : Bool) (σ : PolyObsRelabel iface) :
    (PolyKernel.stateAt
        (relabelPolyWorld σ (polyCueMatchWorld hasTok w0 w1 secret queryIsFirst))
        (polyCueMatchLearner two) (0, false) 3).2 = true ∧
      (PolyKernel.actionAt
        (relabelPolyWorld σ (polyCueMatchWorld hasTok w0 w1 secret queryIsFirst))
        (polyCueMatchLearner two) (0, false) 2).val =
          if (if queryIsFirst then secret else !secret) then 1 else 0 := by
  let wR := relabelPolyWorld σ (polyCueMatchWorld hasTok w0 w1 secret queryIsFirst)
  have hEval := polyCueMatch_joint_eval two hasTok w0 w1 hNe secret queryIsFirst
    (ActionPerm.id iface.maxActions.word.toNat) σ
  dsimp only at hEval
  rw [← polyStateAt_permutePolyWorld_id wR (polyCueMatchLearner two) (0, false) 3,
    ← actionAt_permutePolyWorld_id wR (polyCueMatchLearner two) (0, false) 2,
    hEval.2, hEval.1]
  dsimp only [ActionPerm.id]
  cases secret <;> cases queryIsFirst <;> exact ⟨rfl, rfl⟩

theorem polyCueMatchLearner_joint_solves {iface : PolyInterface}
    (twoEq : iface.maxActions.word.toNat = 2) (hasTok : 1 ≤ iface.maxTokens)
    (w0 w1 : Features.SensorWord) (hNe : w0 ≠ w1)
    (secret queryIsFirst : Bool)
    (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface) :
    let two : 2 ≤ iface.maxActions.word.toNat := by omega
    let world' := permutePolyWorld π
      (relabelPolyWorld σ (polyCueMatchWorld hasTok w0 w1 secret queryIsFirst))
    (PolyKernel.stateAt world' (polyCueMatchLearner two) (0, false) 3).2 = true ∧
      (π.invFun (PolyKernel.actionAt world' (polyCueMatchLearner two) (0, false) 2)).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0 := by
  have two : 2 ≤ iface.maxActions.word.toNat := twoEq ▸ Nat.le_refl 2
  have hEval := polyCueMatch_joint_eval two hasTok w0 w1 hNe secret queryIsFirst π σ
  dsimp only at hEval ⊢
  rw [hEval.2, hEval.1]
  exact twoAction_joint_finish twoEq π secret queryIsFirst

theorem polyCueMatchLearner_perceiving_obsRelabelInvariant {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (hasTok : 1 ≤ iface.maxTokens)
    (w0 w1 : Features.SensorWord) (hNe : w0 ≠ w1) :
    (∀ secret queryIsFirst,
      PolyObsRelabelInvariant (polyCueMatchWorld hasTok w0 w1 secret queryIsFirst)
        (0, false) (fun tr => (tr 3).2 = true) (fun _ : Unit => polyCueMatchLearner two)) ∧
    PolyKernel.actionAt (polyCueMatchWorld hasTok w0 w1 false true)
        (polyCueMatchLearner two) (0, false) 2 ≠
      PolyKernel.actionAt (polyCueMatchWorld hasTok w0 w1 false false)
        (polyCueMatchLearner two) (0, false) 2 ∧
    (∀ rival : PolyAgent iface,
      (∀ (first second : ℕ → PolyPercept iface) (t : ℕ),
        (∀ k, k ≤ t →
          (first k).reward = (second k).reward ∧
          (first k).available = (second k).available ∧
          (first k).signals = (second k).signals) →
        PolyKernel.response rival first t = PolyKernel.response rival second t) →
      ∃ queryIsFirst : Bool,
        (PolyKernel.stateAt (polyCueMatchWorld hasTok w0 w1 false queryIsFirst)
          rival (0, false) 3).2 ≠ true) :=
  ⟨fun secret queryIsFirst σ _ =>
      (polyCueMatchLearner_relabel_solves two hasTok w0 w1 hNe secret queryIsFirst σ).1,
    fun hEq =>
      have hT :=
        (congrArg Fin.val (actionAt_relabelPolyWorld_id
          (polyCueMatchWorld hasTok w0 w1 false true)
          (polyCueMatchLearner two) (0, false) 2)).symm.trans
          (polyCueMatchLearner_relabel_solves two hasTok w0 w1 hNe false true
            (PolyObsRelabel.id iface)).2
      have hF :=
        (congrArg Fin.val (actionAt_relabelPolyWorld_id
          (polyCueMatchWorld hasTok w0 w1 false false)
          (polyCueMatchLearner two) (0, false) 2)).symm.trans
          (polyCueMatchLearner_relabel_solves two hasTok w0 w1 hNe false false
            (PolyObsRelabel.id iface)).2
      Nat.zero_ne_one (hT.symm.trans ((congrArg Fin.val hEq).trans hF)),
    fun rival hObsBlind =>
      let wT := polyCueMatchWorld hasTok w0 w1 false true
      let wF := polyCueMatchWorld hasTok w0 w1 false false
      let s0T : wT.State := (0, false)
      let s0F : wF.State := (0, false)
      have hA0 : PolyKernel.actionAt wT rival s0T 0 = PolyKernel.actionAt wF rival s0F 0 := by
        rw [PolyKernel.actionAt_response wT rival s0T 0,
          PolyKernel.actionAt_response wF rival s0F 0]
        refine hObsBlind _ _ 0 fun k hk => ?_
        cases Nat.le_zero.mp hk
        exact ⟨rfl, rfl, rfl⟩
      have hS1Eq : PolyKernel.stateAt wF rival s0F 1 =
          (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0)) := rfl
      have hS1 : PolyKernel.stateAt wT rival s0T 1 = PolyKernel.stateAt wF rival s0F 1 := by
        change (1, decide ((PolyKernel.actionAt wT rival s0T 0).val = 0)) =
          (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0))
        rw [hA0]
      have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := by
        change wT.step (PolyKernel.stateAt wT rival s0T 1) (PolyKernel.actionAt wT rival s0T 1) = _
        rw [hS1, hS1Eq]; rfl
      have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := by
        change wF.step (PolyKernel.stateAt wF rival s0F 1) (PolyKernel.actionAt wF rival s0F 1) = _
        rw [hS1Eq]; rfl
      have hA2 : PolyKernel.actionAt wT rival s0T 2 = PolyKernel.actionAt wF rival s0F 2 := by
        rw [PolyKernel.actionAt_response wT rival s0T 2,
          PolyKernel.actionAt_response wF rival s0F 2]
        refine hObsBlind _ _ 2 fun k hk => ?_
        match k with
        | 0 => exact ⟨rfl, rfl, rfl⟩
        | 1 =>
          unfold PolyKernel.perceptAt
          rw [hS1, hS1Eq]
          cases decide ((PolyKernel.actionAt wF rival s0F 0).val = 0) <;> exact ⟨rfl, rfl, rfl⟩
        | 2 =>
          unfold PolyKernel.perceptAt
          rw [hS2T, hS2F]; exact ⟨rfl, rfl, rfl⟩
        | _ + 3 => exact False.elim (Nat.not_lt_of_ge hk (Nat.le_add_left 3 _))
      have hS3T : (PolyKernel.stateAt wT rival s0T 3).2 =
          decide ((PolyKernel.actionAt wT rival s0T 2).val = 0) := by
        change (wT.step (PolyKernel.stateAt wT rival s0T 2)
          (PolyKernel.actionAt wT rival s0T 2)).2 = _
        rw [hS2T]; rfl
      have hS3F : (PolyKernel.stateAt wF rival s0F 3).2 =
          decide ((PolyKernel.actionAt wF rival s0F 2).val = 1) := by
        change (wF.step (PolyKernel.stateAt wF rival s0F 2)
          (PolyKernel.actionAt wF rival s0F 2)).2 = _
        rw [hS2F]; rfl
      if hAct0 : (PolyKernel.actionAt wT rival s0T 2).val = 0 then
        ⟨false, by
          change (PolyKernel.stateAt wF rival s0F 3).2 ≠ true
          rw [hS3F, ← hA2, hAct0]; exact Bool.noConfusion⟩
      else
        ⟨true, by
          change (PolyKernel.stateAt wT rival s0T 3).2 ≠ true
          rw [hS3T]; exact fun h => hAct0 (of_decide_eq_true h)⟩⟩

def mkTwoTokenPercept {iface : PolyInterface} (hasTwo : 2 ≤ iface.maxTokens)
    (wA wB : Features.SensorWord) (rew : Binary32) : PolyPercept iface where
  obs :=
    { tokens := [wA, wB]
      tokensBounded := hasTwo
      scalars := Vector.replicate iface.maxScalars unitScalarZero
      scalarMask := Vector.replicate iface.maxScalars false }
  available := ActionMask.all iface.maxActions
  reward := rew
  signals := Vector.replicate iface.signalCount .zero

def polyTwoTokenCueWorld {iface : PolyInterface} (hasTwo : 2 ≤ iface.maxTokens)
    (w0 w1 wDist : Features.SensorWord) (secret queryIsFirst : Bool) : PolyWorld iface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 0 then
      (1, decide (action.val = if secret then 1 else 0))
    else if state.1 = 2 then
      (3, decide (action.val = if (if queryIsFirst then secret else !secret) then 1 else 0))
    else
      (state.1 + 1, false)
  percept state :=
    if state.1 = 0 then mkTwoTokenPercept hasTwo w0 wDist .zero
    else if state.1 = 1 then mkTwoTokenPercept hasTwo w0 wDist (if state.2 then .one else .zero)
    else if state.1 = 2 then mkTwoTokenPercept hasTwo (if queryIsFirst then w0 else w1) wDist .zero
    else mkTwoTokenPercept hasTwo w0 wDist .zero

def tokenListMatchesBag (stored curr : List Features.SensorWord) : Bool :=
  stored.all (fun w => curr.any (fun w' => decide (w' = w)))

theorem tokenListMatchesBag_eq_true (stored curr : List Features.SensorWord) :
    tokenListMatchesBag stored curr = true ↔ ∀ w ∈ stored, w ∈ curr := by
  unfold tokenListMatchesBag
  rw [List.all_eq_true]
  exact ⟨fun h w hw =>
      let ⟨w', hw', hEq⟩ := List.any_eq_true.mp (h w hw)
      (of_decide_eq_true hEq) ▸ hw',
    fun h w hw => List.any_eq_true.mpr ⟨w, h w hw, decide_eq_true rfl⟩⟩

theorem tokenListMatchesBag_relabel_same {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) :
    tokenListMatchesBag (relabelTokens σ tokens) (relabelTokens σ tokens) = true :=
  (tokenListMatchesBag_eq_true _ _).mpr fun _ hw => hw

theorem tokenListMatchesBag_relabel_diff_two {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (w0 w1 wDist : Features.SensorWord) (hNe01 : w0 ≠ w1) (hNe0D : w0 ≠ wDist) :
    tokenListMatchesBag (relabelTokens σ [w0, wDist]) (relabelTokens σ [w1, wDist]) = false := by
  cases h : tokenListMatchesBag (relabelTokens σ [w0, wDist]) (relabelTokens σ [w1, wDist])
  · rfl
  · exfalso
    have hSub := (tokenListMatchesBag_eq_true _ _).mp h
    have hIn0 : relabelSensorWord σ w0 ∈ relabelTokens σ [w0, wDist] :=
      (relabelSensorWord_mem_relabelTokens_iff σ [w0, wDist] w0).mpr (List.Mem.head _)
    have hMem : w0 ∈ [w1, wDist] :=
      (relabelSensorWord_mem_relabelTokens_iff σ [w1, wDist] w0).mp (hSub _ hIn0)
    rcases List.mem_cons.mp hMem with hEq1 | hTail
    · exact hNe01 hEq1
    · exact hNe0D (List.mem_singleton.mp hTail)

def polyTokenSetMatchLearner {iface : PolyInterface} (two : 2 ≤ iface.maxActions.word.toNat) :
    PolyAgent iface where
  Memory := Fin 3 × Bool × List Features.SensorWord
  initial := (⟨0, by decide⟩, false, [])
  act memory percept :=
    let desired : Bool → PolyAction iface := fun bit =>
      if bit then ⟨1, two⟩ else ⟨0, by omega⟩
    match memory.1.val with
    | 0 => (chooseLegal percept.available (desired false),
        (⟨1, by decide⟩, false, percept.obs.tokens))
    | 1 => (chooseLegal percept.available (desired false),
        (⟨2, by decide⟩, !(percept.reward == .one), memory.2.2))
    | _ =>
      let sameBag := tokenListMatchesBag memory.2.2 percept.obs.tokens
      let targetBit := if sameBag then memory.2.1 else !memory.2.1
      (chooseLegal percept.available (desired targetBit),
        (⟨2, by decide⟩, memory.2.1, memory.2.2))
  legal memory percept := by
    dsimp only
    split
    · exact chooseLegal_allowed percept.available _
    · exact chooseLegal_allowed percept.available _
    · exact chooseLegal_allowed percept.available _

private theorem polyTokenSetMatchLearner_act_init {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (p : PolyPercept iface) :
    (polyTokenSetMatchLearner two).act (polyTokenSetMatchLearner two).initial p =
      (chooseLegal p.available ⟨0, iface.maxActions.positive⟩,
        ((⟨1, by decide⟩ : Fin 3), false, p.obs.tokens)) := rfl

private theorem polyTokenSetMatchLearner_act1 {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Bool) (toks : List Features.SensorWord)
    (p : PolyPercept iface) :
    (polyTokenSetMatchLearner two).act ((⟨1, by decide⟩ : Fin 3), b, toks) p =
      (chooseLegal p.available ⟨0, iface.maxActions.positive⟩,
        ((⟨2, by decide⟩ : Fin 3), !(p.reward == .one), toks)) := rfl

private theorem polyTokenSetMatchLearner_act2 {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Bool) (toks : List Features.SensorWord)
    (p : PolyPercept iface) :
    (polyTokenSetMatchLearner two).act ((⟨2, by decide⟩ : Fin 3), b, toks) p =
      (chooseLegal p.available
          (if (if tokenListMatchesBag toks p.obs.tokens then b else !b) then ⟨1, two⟩
            else ⟨0, iface.maxActions.positive⟩),
        ((⟨2, by decide⟩ : Fin 3), b, toks)) := rfl

theorem polyTokenSetMatchLearner_joint_solves {iface : PolyInterface}
    (twoEq : iface.maxActions.word.toNat = 2) (hasTwo : 2 ≤ iface.maxTokens)
    (w0 w1 wDist : Features.SensorWord) (hNe01 : w0 ≠ w1) (hNe0D : w0 ≠ wDist)
    (secret queryIsFirst : Bool)
    (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface) :
    let two : 2 ≤ iface.maxActions.word.toNat := by omega
    let world' := permutePolyWorld π
      (relabelPolyWorld σ (polyTwoTokenCueWorld hasTwo w0 w1 wDist secret queryIsFirst))
    (PolyKernel.stateAt world' (polyTokenSetMatchLearner two) (0, false) 3).2 = true ∧
      (π.invFun (PolyKernel.actionAt world' (polyTokenSetMatchLearner two) (0, false) 2)).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0 := by
  have two : 2 ≤ iface.maxActions.word.toNat := twoEq ▸ Nat.le_refl 2
  let world' := permutePolyWorld π
    (relabelPolyWorld σ (polyTwoTokenCueWorld hasTwo w0 w1 wDist secret queryIsFirst))
  let a0 : PolyAction iface := ⟨0, iface.maxActions.positive⟩
  let a1 : PolyAction iface := ⟨1, two⟩
  let b1 : Bool := decide ((π.invFun a0).val = if secret then 1 else 0)
  let act2 : PolyAction iface := if (if queryIsFirst then !b1 else b1) then a1 else a0
  have hMask : permuteActionMask π (ActionMask.all iface.maxActions) =
      ActionMask.all iface.maxActions := permuteActionMask_all π
  have hL1 : PolyKernel.loop world' (polyTokenSetMatchLearner two) (0, false) 1 =
      ((1, b1), ((⟨1, by decide⟩ : Fin 3), false, relabelTokens σ [w0, wDist])) :=
    polyLoop_step (t := 0) (polyLoop_0 world' (polyTokenSetMatchLearner two) (0, false)) (by
      have hA : (polyTokenSetMatchLearner two).act (polyTokenSetMatchLearner two).initial
            (world'.percept (0, false)) =
          (a0, ((⟨1, by decide⟩ : Fin 3), false, relabelTokens σ [w0, wDist])) := by
        rw [polyTokenSetMatchLearner_act_init]
        have hAv : (world'.percept (0, false)).available = ActionMask.all iface.maxActions := hMask
        rw [hAv, chooseLegal_all]
        rfl
      dsimp only [PolyKernel.interact]
      rw [hA]
      rfl)
  have hL2 : PolyKernel.loop world' (polyTokenSetMatchLearner two) (0, false) 2 =
      ((2, false), ((⟨2, by decide⟩ : Fin 3), !b1, relabelTokens σ [w0, wDist])) :=
    polyLoop_step (t := 1) hL1 (by
      have hA : (polyTokenSetMatchLearner two).act
            ((⟨1, by decide⟩ : Fin 3), false, relabelTokens σ [w0, wDist])
            (world'.percept (1, b1)) =
          (a0, ((⟨2, by decide⟩ : Fin 3), !b1, relabelTokens σ [w0, wDist])) := by
        rw [polyTokenSetMatchLearner_act1]
        have hAv : (world'.percept (1, b1)).available = ActionMask.all iface.maxActions := hMask
        have hRew : (world'.percept (1, b1)).reward = if b1 then .one else .zero := rfl
        rw [hAv, chooseLegal_all, hRew, if_one_zero_beq_one]
      dsimp only [PolyKernel.interact]
      rw [hA]
      rfl)
  have hAct2Raw : ((polyTokenSetMatchLearner two).act
        ((⟨2, by decide⟩ : Fin 3), !b1, relabelTokens σ [w0, wDist])
        (world'.percept (2, false))).1 = act2 := by
    rw [polyTokenSetMatchLearner_act2]
    have hAv : (world'.percept (2, false)).available = ActionMask.all iface.maxActions := hMask
    rw [hAv, chooseLegal_all]
    dsimp only [act2]
    cases queryIsFirst
    · have hTk : (world'.percept (2, false)).obs.tokens = relabelTokens σ [w1, wDist] := rfl
      rw [hTk, tokenListMatchesBag_relabel_diff_two σ w0 w1 wDist hNe01 hNe0D, Bool.not_not]
    · have hTk : (world'.percept (2, false)).obs.tokens = relabelTokens σ [w0, wDist] := rfl
      rw [hTk, tokenListMatchesBag_relabel_same σ [w0, wDist]]
      rfl
  have hAct2 : PolyKernel.actionAt world' (polyTokenSetMatchLearner two) (0, false) 2 = act2 :=
    polyActionAt_of_loop hL2 hAct2Raw
  have hSt3 : (PolyKernel.stateAt world' (polyTokenSetMatchLearner two) (0, false) 3).2 =
      decide ((π.invFun act2).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0) :=
    congrArg Prod.snd (polyStateAt_step (t := 2)
      (st' := (3, decide ((π.invFun act2).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0)))
      hL2 (by rw [hAct2Raw]; rfl))
  dsimp only
  rw [hSt3, hAct2]
  exact twoAction_joint_finish twoEq π secret queryIsFirst

theorem polyTwoTokenDistractor_refutes_headLearner_and_passes_setLearner {iface : PolyInterface}
    (twoEq : iface.maxActions.word.toNat = 2) (hasTwo : 2 ≤ iface.maxTokens)
    (w0 w1 wDist : Features.SensorWord) (hNe01 : w0 ≠ w1) (hNe0D : w0 ≠ wDist) :
    let two : 2 ≤ iface.maxActions.word.toNat := by omega
    let goal : Bool → Bool → (ℕ → (ℕ × Bool) × PolyAction iface) → Prop :=
      fun secret queryIsFirst tr =>
        (tr 3).1.2 = true ∧
        (tr 2).2.val = if (if queryIsFirst then secret else !secret) then 1 else 0
    (∀ secret queryIsFirst,
      goal secret queryIsFirst
        (polyTraceOf (polyTwoTokenCueWorld hasTwo w0 w1 wDist secret queryIsFirst)
          (polyCueMatchLearner two) (0, false))) ∧
    ¬ PolyObsRelabelTraceInvariant
        (polyTwoTokenCueWorld hasTwo w0 w1 wDist false false) (0, false)
        (goal false false) (fun _ : Unit => polyCueMatchLearner two) ∧
    ¬ PolyJointRelabelTraceInvariant
        (polyTwoTokenCueWorld hasTwo w0 w1 wDist false false) (0, false)
        (goal false false) (fun _ : Unit => polyCueMatchLearner two) ∧
    (∀ secret queryIsFirst,
      PolyJointRelabelTraceInvariant
        (polyTwoTokenCueWorld hasTwo w0 w1 wDist secret queryIsFirst) (0, false)
        (goal secret queryIsFirst) (fun _ : Unit => polyTokenSetMatchLearner two)) :=
  let two : 2 ≤ iface.maxActions.word.toNat := twoEq ▸ Nat.le_refl 2
  let a0 : PolyAction iface := ⟨0, iface.maxActions.positive⟩
  let a1 : PolyAction iface := ⟨1, two⟩
  have hBeqNe : (some w1 == some w0) = false :=
    beq_eq_false_iff_ne.mpr fun hSome => hNe01 (Option.some.inj hSome).symm
  have hSwapPair : ∀ x y : Features.SensorWord,
      relabelTokens (PolyObsRelabel.swapTokenPair iface) [x, y] = [y, x] := fun x y => by
    cases x; cases y; exact permuteList_pair_swap _ _
  have hHeadFailsObs :
      ¬ PolyObsRelabelTraceInvariant
          (polyTwoTokenCueWorld hasTwo w0 w1 wDist false false) (0, false)
          (fun tr => (tr 3).1.2 = true ∧ (tr 2).2.val = 1)
          (fun _ : Unit => polyCueMatchLearner two) := fun hInv =>
    let wS := relabelPolyWorld (PolyObsRelabel.swapTokenPair iface)
      (polyTwoTokenCueWorld hasTwo w0 w1 wDist false false)
    have hL1 : PolyKernel.loop wS (polyCueMatchLearner two) (0, false) 1 =
        ((1, true), ((⟨1, by decide⟩ : Fin 3), false, some wDist)) :=
      polyLoop_step (t := 0) (polyLoop_0 wS (polyCueMatchLearner two) (0, false)) (by
        have hA : (polyCueMatchLearner two).act (polyCueMatchLearner two).initial
              (wS.percept (0, false)) =
            (a0, ((⟨1, by decide⟩ : Fin 3), false, some wDist)) := by
          rw [polyCueMatchLearner_act_init]
          have hAv : (wS.percept (0, false)).available = ActionMask.all iface.maxActions := rfl
          have hTk : (wS.percept (0, false)).obs.tokens.head? = some wDist :=
            congrArg List.head? (hSwapPair w0 wDist)
          rw [hAv, chooseLegal_all, hTk]
        dsimp only [PolyKernel.interact]; rw [hA]; rfl)
    have hL2 : PolyKernel.loop wS (polyCueMatchLearner two) (0, false) 2 =
        ((2, false), ((⟨2, by decide⟩ : Fin 3), false, some wDist)) :=
      polyLoop_step (t := 1) hL1 (by
        have hA : (polyCueMatchLearner two).act
              ((⟨1, by decide⟩ : Fin 3), false, some wDist) (wS.percept (1, true)) =
            (a0, ((⟨2, by decide⟩ : Fin 3), false, some wDist)) := by
          rw [polyCueMatchLearner_act1]
          have hAv : (wS.percept (1, true)).available = ActionMask.all iface.maxActions := rfl
          have hRew : (wS.percept (1, true)).reward = .one := rfl
          rw [hAv, chooseLegal_all, hRew]; rfl
        dsimp only [PolyKernel.interact]; rw [hA]; rfl)
    have hAct2Raw : ((polyCueMatchLearner two).act
          ((⟨2, by decide⟩ : Fin 3), false, some wDist) (wS.percept (2, false))).1 = a0 := by
      rw [polyCueMatchLearner_act2]
      have hAv : (wS.percept (2, false)).available = ActionMask.all iface.maxActions := rfl
      have hTk : (wS.percept (2, false)).obs.tokens.head? = some wDist :=
        congrArg List.head? (hSwapPair w1 wDist)
      rw [hAv, chooseLegal_all, hTk, beq_self_eq_true]; rfl
    have hS3 : (PolyKernel.stateAt wS (polyCueMatchLearner two) (0, false) 3).2 = false :=
      congrArg Prod.snd (polyStateAt_step (t := 2) (st' := (3, false)) hL2 (by rw [hAct2Raw]; rfl))
    Bool.noConfusion (hS3.symm.trans (hInv (PolyObsRelabel.swapTokenPair iface) ()).1)
  ⟨fun secret queryIsFirst => by
    let w := polyTwoTokenCueWorld hasTwo w0 w1 wDist secret queryIsFirst
    have hL1 : PolyKernel.loop w (polyCueMatchLearner two) (0, false) 1 =
        ((1, !secret), ((⟨1, by decide⟩ : Fin 3), false, some w0)) :=
      polyLoop_step (t := 0) (polyLoop_0 w (polyCueMatchLearner two) (0, false)) (by
        have hA : (polyCueMatchLearner two).act (polyCueMatchLearner two).initial
              (w.percept (0, false)) =
            (a0, ((⟨1, by decide⟩ : Fin 3), false, some w0)) := by
          rw [polyCueMatchLearner_act_init]
          have hAv : (w.percept (0, false)).available = ActionMask.all iface.maxActions := rfl
          rw [hAv, chooseLegal_all]; rfl
        dsimp only [PolyKernel.interact]; rw [hA]; cases secret <;> rfl)
    have hL2 : PolyKernel.loop w (polyCueMatchLearner two) (0, false) 2 =
        ((2, false), ((⟨2, by decide⟩ : Fin 3), secret, some w0)) :=
      polyLoop_step (t := 1) hL1 (by
        have hA : (polyCueMatchLearner two).act
              ((⟨1, by decide⟩ : Fin 3), false, some w0) (w.percept (1, !secret)) =
            (a0, ((⟨2, by decide⟩ : Fin 3), secret, some w0)) := by
          rw [polyCueMatchLearner_act1]
          have hAv : (w.percept (1, !secret)).available = ActionMask.all iface.maxActions := rfl
          have hRew : (w.percept (1, !secret)).reward = if !secret then .one else .zero := rfl
          rw [hAv, chooseLegal_all, hRew, if_one_zero_beq_one, Bool.not_not]
        dsimp only [PolyKernel.interact]; rw [hA]; rfl)
    have hAct2Raw : ((polyCueMatchLearner two).act
          ((⟨2, by decide⟩ : Fin 3), secret, some w0) (w.percept (2, false))).1 =
        if (if queryIsFirst then secret else !secret) then a1 else a0 := by
      rw [polyCueMatchLearner_act2]
      have hAv : (w.percept (2, false)).available = ActionMask.all iface.maxActions := rfl
      rw [hAv, chooseLegal_all]
      cases queryIsFirst
      · have hTk : (w.percept (2, false)).obs.tokens.head? = some w1 := rfl
        rw [hTk, hBeqNe]
      · have hTk : (w.percept (2, false)).obs.tokens.head? = some w0 := rfl
        rw [hTk, beq_self_eq_true]
    have hAct2 : PolyKernel.actionAt w (polyCueMatchLearner two) (0, false) 2 =
        if (if queryIsFirst then secret else !secret) then a1 else a0 :=
      polyActionAt_of_loop hL2 hAct2Raw
    have hS3 : (PolyKernel.stateAt w (polyCueMatchLearner two) (0, false) 3).2 = true :=
      congrArg Prod.snd (polyStateAt_step (t := 2) (st' := (3, true)) hL2 (by
        rw [hAct2Raw]; cases queryIsFirst <;> cases secret <;> rfl))
    dsimp only [polyTraceOf]
    refine ⟨hS3, ?_⟩
    rw [hAct2]; cases queryIsFirst <;> cases secret <;> rfl,
    hHeadFailsObs,
    fun hJoint => hHeadFailsObs hJoint.toObsRelabel,
    fun secret queryIsFirst π σ _ =>
      polyTokenSetMatchLearner_joint_solves twoEq hasTwo w0 w1 wDist hNe01 hNe0D
        secret queryIsFirst π σ⟩

def SeedDistActionEquivariant {Seed : Type} {iface : Interface}
    (dist : SeedDist Seed) (seeded : Seed → Kernel.Agent iface) : Prop :=
  ∀ π : ActionPerm iface.actions.word.toNat,
    ∃ ρ : SeedBijection Seed,
      (∀ s, ρ.toFun s ∈ dist.support ↔ s ∈ dist.support) ∧
      (∀ s ∈ dist.support, dist.weight (ρ.toFun s) = dist.weight s) ∧
      ∀ (seed : Seed) (world : Kernel.World iface) (start : world.State) (time : ℕ),
        Kernel.stateAt (permuteWorld π world) (seeded (ρ.toFun seed)) start time =
          Kernel.stateAt world (seeded seed) start time ∧
        Kernel.actionAt (permuteWorld π world) (seeded (ρ.toFun seed)) start time =
          π.toFun (Kernel.actionAt world (seeded seed) start time)

theorem SeedDistActionEquivariant.preserves_trace_expect {Seed : Type} {iface : Interface}
    {dist : SeedDist Seed} {seeded : Seed → Kernel.Agent iface}
    (equiv : SeedDistActionEquivariant dist seeded)
    (world : Kernel.World iface) (start : world.State)
    (score : (ℕ → world.State × Kernel.Act iface) → ℚ)
    (π : ActionPerm iface.actions.word.toNat) :
    dist.expect (fun seed => score (fun t =>
      (Kernel.stateAt (permuteWorld π world) (seeded seed) start t,
       π.invFun (Kernel.actionAt (permuteWorld π world) (seeded seed) start t)))) =
      dist.expect (fun seed => score (traceOf world (seeded seed) start)) := by
  obtain ⟨ρ, hSupp, hWeight, hLaw⟩ := equiv π
  unfold SeedDist.expect
  symm
  refine Finset.sum_bij (fun s _ => ρ.toFun s)
    (fun s hs => (hSupp s).mpr hs)
    (fun s₁ _ s₂ _ hEq => by
      have h := congrArg ρ.invFun hEq
      rwa [ρ.left_inv, ρ.left_inv] at h)
    (fun b hb => ⟨ρ.invFun b, (hSupp (ρ.invFun b)).mp (by rwa [ρ.right_inv]), ρ.right_inv b⟩)
    (fun s hs => ?_)
  have hTraj :
      (fun t =>
        (Kernel.stateAt (permuteWorld π world) (seeded (ρ.toFun s)) start t,
         π.invFun (Kernel.actionAt (permuteWorld π world) (seeded (ρ.toFun s)) start t))) =
      traceOf world (seeded s) start := by
    funext t
    have hPair := hLaw s world start t
    apply Prod.ext hPair.1
    rw [hPair.2, π.left_inv]
    rfl
  rw [hWeight s hs]
  exact congrArg (dist.weight s * score ·) hTraj.symm

theorem SeedDistActionEquivariant.preserves_state_expect {Seed : Type} {iface : Interface}
    {dist : SeedDist Seed} {seeded : Seed → Kernel.Agent iface}
    (equiv : SeedDistActionEquivariant dist seeded)
    (world : Kernel.World iface) (start : world.State)
    (score : (ℕ → world.State) → ℚ)
    (π : ActionPerm iface.actions.word.toNat) :
    dist.expect (fun seed => score (Kernel.stateAt (permuteWorld π world) (seeded seed) start)) =
      dist.expect (fun seed => score (Kernel.stateAt world (seeded seed) start)) :=
  equiv.preserves_trace_expect world start (fun tr => score (fun t => (tr t).1)) π

theorem SeedDistActionEquivariant.preserves_trace_failProb {Seed : Type} {iface : Interface}
    {dist : SeedDist Seed} {seeded : Seed → Kernel.Agent iface}
    (equiv : SeedDistActionEquivariant dist seeded)
    (world : Kernel.World iface) (start : world.State)
    (Bad : (ℕ → world.State × Kernel.Act iface) → Prop)
    (π : ActionPerm iface.actions.word.toNat) :
    dist.failProb (fun seed => Bad (fun t =>
      (Kernel.stateAt (permuteWorld π world) (seeded seed) start t,
       π.invFun (Kernel.actionAt (permuteWorld π world) (seeded seed) start t)))) =
      dist.failProb (fun seed => Bad (traceOf world (seeded seed) start)) := by
  rw [dist.failProb_eq_expect_indicator, dist.failProb_eq_expect_indicator]
  exact equiv.preserves_trace_expect world start
    (fun tr => letI := Classical.propDecidable; if Bad tr then 1 else 0) π

theorem SeedDistActionEquivariant.preserves_state_failProb {Seed : Type} {iface : Interface}
    {dist : SeedDist Seed} {seeded : Seed → Kernel.Agent iface}
    (equiv : SeedDistActionEquivariant dist seeded)
    (world : Kernel.World iface) (start : world.State)
    (Bad : (ℕ → world.State) → Prop)
    (π : ActionPerm iface.actions.word.toNat) :
    dist.failProb (fun seed => Bad (Kernel.stateAt (permuteWorld π world) (seeded seed) start)) =
      dist.failProb (fun seed => Bad (Kernel.stateAt world (seeded seed) start)) :=
  equiv.preserves_trace_failProb world start (fun tr => Bad (fun t => (tr t).1)) π

def PolySeedDistActionEquivariant {Seed : Type} {iface : PolyInterface}
    (dist : SeedDist Seed) (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ π : ActionPerm iface.maxActions.word.toNat,
    ∃ ρ : SeedBijection Seed,
      (∀ s, ρ.toFun s ∈ dist.support ↔ s ∈ dist.support) ∧
      (∀ s ∈ dist.support, dist.weight (ρ.toFun s) = dist.weight s) ∧
      ∀ (seed : Seed) (world : PolyWorld iface) (start : world.State) (time : ℕ),
        PolyKernel.stateAt (permutePolyWorld π world) (seeded (ρ.toFun seed)) start time =
          PolyKernel.stateAt world (seeded seed) start time ∧
        PolyKernel.actionAt (permutePolyWorld π world) (seeded (ρ.toFun seed)) start time =
          π.toFun (PolyKernel.actionAt world (seeded seed) start time)

theorem PolySeedDistActionEquivariant.preserves_trace_expect {Seed : Type} {iface : PolyInterface}
    {dist : SeedDist Seed} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeedDistActionEquivariant dist seeded)
    (world : PolyWorld iface) (start : world.State)
    (score : (ℕ → world.State × PolyAction iface) → ℚ)
    (π : ActionPerm iface.maxActions.word.toNat) :
    dist.expect (fun seed => score (fun t =>
      (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t,
       π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t)))) =
      dist.expect (fun seed => score (polyTraceOf world (seeded seed) start)) := by
  obtain ⟨ρ, hSupp, hWeight, hLaw⟩ := equiv π
  unfold SeedDist.expect
  symm
  refine Finset.sum_bij (fun s _ => ρ.toFun s)
    (fun s hs => (hSupp s).mpr hs)
    (fun s₁ _ s₂ _ hEq => by
      have h := congrArg ρ.invFun hEq
      rwa [ρ.left_inv, ρ.left_inv] at h)
    (fun b hb => ⟨ρ.invFun b, (hSupp (ρ.invFun b)).mp (by rwa [ρ.right_inv]), ρ.right_inv b⟩)
    (fun s hs => ?_)
  have hTraj :
      (fun t =>
        (PolyKernel.stateAt (permutePolyWorld π world) (seeded (ρ.toFun s)) start t,
         π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded (ρ.toFun s)) start t))) =
      polyTraceOf world (seeded s) start := by
    funext t
    have hPair := hLaw s world start t
    apply Prod.ext hPair.1
    rw [hPair.2, π.left_inv]
    rfl
  rw [hWeight s hs]
  exact congrArg (dist.weight s * score ·) hTraj.symm

theorem PolySeedDistActionEquivariant.preserves_state_expect {Seed : Type} {iface : PolyInterface}
    {dist : SeedDist Seed} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeedDistActionEquivariant dist seeded)
    (world : PolyWorld iface) (start : world.State)
    (score : (ℕ → world.State) → ℚ)
    (π : ActionPerm iface.maxActions.word.toNat) :
    dist.expect (fun seed =>
        score (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start)) =
      dist.expect (fun seed => score (PolyKernel.stateAt world (seeded seed) start)) :=
  equiv.preserves_trace_expect world start (fun tr => score (fun t => (tr t).1)) π

theorem PolySeedDistActionEquivariant.preserves_trace_failProb {Seed : Type}
    {iface : PolyInterface} {dist : SeedDist Seed} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeedDistActionEquivariant dist seeded)
    (world : PolyWorld iface) (start : world.State)
    (Bad : (ℕ → world.State × PolyAction iface) → Prop)
    (π : ActionPerm iface.maxActions.word.toNat) :
    dist.failProb (fun seed => Bad (fun t =>
      (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start t,
       π.invFun (PolyKernel.actionAt (permutePolyWorld π world) (seeded seed) start t)))) =
      dist.failProb (fun seed => Bad (polyTraceOf world (seeded seed) start)) := by
  rw [dist.failProb_eq_expect_indicator, dist.failProb_eq_expect_indicator]
  exact equiv.preserves_trace_expect world start
    (fun tr => letI := Classical.propDecidable; if Bad tr then 1 else 0) π

theorem PolySeedDistActionEquivariant.preserves_state_failProb {Seed : Type}
    {iface : PolyInterface} {dist : SeedDist Seed} {seeded : Seed → PolyAgent iface}
    (equiv : PolySeedDistActionEquivariant dist seeded)
    (world : PolyWorld iface) (start : world.State)
    (Bad : (ℕ → world.State) → Prop)
    (π : ActionPerm iface.maxActions.word.toNat) :
    dist.failProb (fun seed =>
        Bad (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start)) =
      dist.failProb (fun seed => Bad (PolyKernel.stateAt world (seeded seed) start)) :=
  equiv.preserves_trace_failProb world start (fun tr => Bad (fun t => (tr t).1)) π

def uniformFin2Dist : SeedDist (Fin 2) where
  support := {⟨0, by decide⟩, ⟨1, by decide⟩}
  weight _ := (1 : ℚ) / 2
  nonneg _ _ := le_of_lt half_bounds.1
  sum_one := by
    have hNe : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    rw [Finset.sum_pair hNe, ← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)]

def skewedFin2Dist : SeedDist (Fin 2) where
  support := {⟨0, by decide⟩, ⟨1, by decide⟩}
  weight s := if s.val = 0 then (99 : ℚ) / 100 else (1 : ℚ) / 100
  nonneg s _ := by
    have h100 : (0 : ℚ) < 100 := by
      rw [← Nat.cast_ofNat (n := 100) (R := ℚ)]
      exact Nat.cast_pos.mpr (by decide)
    have h99 : (0 : ℚ) ≤ 99 := by
      rw [← Nat.cast_ofNat (n := 99) (R := ℚ)]
      exact Nat.cast_nonneg 99
    rcases s with ⟨sv, hs⟩
    match sv, hs with
    | 0, _ => exact div_nonneg h99 (le_of_lt h100)
    | 1, _ => exact div_nonneg zero_le_one (le_of_lt h100)
  sum_one := by
    have hNe : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    have h100Pos : (0 : ℚ) < 100 := by
      rw [← Nat.cast_ofNat (n := 100) (R := ℚ)]
      exact Nat.cast_pos.mpr (by decide)
    have h99Add1 : (99 : ℚ) + 1 = 100 := by
      rw [← Nat.cast_ofNat (n := 99) (R := ℚ), ← Nat.cast_ofNat (n := 100) (R := ℚ),
        ← Nat.cast_one, ← Nat.cast_add]
    rw [Finset.sum_pair hNe]
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [← add_div, h99Add1, div_self (ne_of_gt h100Pos)]

private theorem fin2_mem_support : ∀ s : Fin 2, s ∈ uniformFin2Dist.support
  | ⟨0, _⟩ => Finset.mem_insert_self _ _
  | ⟨1, _⟩ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem equiToggleLearner_seedDistEquivariant_uniform {iface : Interface}
    (two : iface.actions.word.toNat = 2) (isHit : Percept iface → Bool) :
    SeedDistActionEquivariant uniformFin2Dist (equiToggleLearner two isHit) := fun π =>
  Exists.elim (equiToggleLearner_equivariant two isHit π) fun ρ hLaw =>
    ⟨ρ, fun s => ⟨fun _ => fin2_mem_support s, fun _ => fin2_mem_support (ρ.toFun s)⟩,
      fun _ _ => rfl, hLaw⟩

theorem polyEquiToggleLearner_seedDistEquivariant_uniform {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (isHit : PolyPercept iface → Bool)
    (hitInv : ∀ π p, isHit (permutePolyPercept π p) = isHit p) :
    PolySeedDistActionEquivariant uniformFin2Dist (polyEquiToggleLearner two isHit) := fun π =>
  Exists.elim (polyEquiToggleLearner_equivariant two isHit hitInv π) fun ρ hLaw =>
    ⟨ρ, fun s => ⟨fun _ => fin2_mem_support s, fun _ => fin2_mem_support (ρ.toFun s)⟩,
      fun _ _ => rfl, hLaw⟩

private theorem skewedFin2_weights_ne :
    skewedFin2Dist.weight ⟨1, by decide⟩ ≠ skewedFin2Dist.weight ⟨0, by decide⟩ := by
  intro hEq
  change (1 : ℚ) / 100 = (99 : ℚ) / 100 at hEq
  have h100Ne : (100 : ℚ) ≠ 0 := by decide
  have hMul := congrArg (fun q : ℚ => q * 100) hEq
  rw [div_mul_cancel₀ _ h100Ne, div_mul_cancel₀ _ h100Ne] at hMul
  exact absurd hMul (by decide)

theorem skewedFin2_equiToggle_fails_seedDistEquivariant {iface : Interface}
    (two : iface.actions.word.toNat = 2) (isHit : Percept iface → Bool) (shown : Percept iface) :
    SeededActionEquivariant (equiToggleLearner two isHit) ∧
      ¬ SeedDistActionEquivariant skewedFin2Dist (equiToggleLearner two isHit) := by
  refine ⟨equiToggleLearner_equivariant two isHit, fun hEqv => ?_⟩
  let i0 : Act iface := ⟨0, iface.actions.positive⟩
  let i1 : Act iface := ⟨1, two ▸ Nat.one_lt_two⟩
  obtain ⟨ρ, _, hWeight, hLaw⟩ := hEqv (ActionPerm.swap i0 i1)
  have hAct0 := (hLaw ⟨0, by decide⟩ (singleActionGoalWorld i0 shown) false 0).2
  have hValEq : (ρ.toFun ⟨0, by decide⟩).val = 1 := by
    have hSwap : (ActionPerm.swap i0 i1).toFun i0 = i1 := by
      dsimp only [ActionPerm.swap, ActionPerm.swapFun]
      exact ite_eq_left rfl
    have hVal := congrArg Fin.val hAct0
    change (ρ.toFun ⟨0, by decide⟩).val = ((ActionPerm.swap i0 i1).toFun i0).val at hVal
    rw [hSwap] at hVal
    exact hVal
  have hRho0 : ρ.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext hValEq
  have hMem0 : (⟨0, by decide⟩ : Fin 2) ∈ skewedFin2Dist.support :=
    Finset.mem_insert_self _ _
  have hW := hWeight ⟨0, by decide⟩ hMem0
  rw [hRho0] at hW
  exact skewedFin2_weights_ne hW

theorem polySkewedFin2_equiToggle_fails_seedDistEquivariant {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (isHit : PolyPercept iface → Bool)
    (hitInv : ∀ π p, isHit (permutePolyPercept π p) = isHit p) :
    PolySeededActionEquivariant (polyEquiToggleLearner two isHit) ∧
      ¬ PolySeedDistActionEquivariant skewedFin2Dist (polyEquiToggleLearner two isHit) := by
  refine ⟨polyEquiToggleLearner_equivariant two isHit hitInv, fun hEqv => ?_⟩
  let i0 : PolyAction iface := ⟨0, iface.maxActions.positive⟩
  let i1 : PolyAction iface := ⟨1, two ▸ Nat.one_lt_two⟩
  let shown : PolyPercept iface :=
    { obs :=
        { tokens := []
          tokensBounded := Nat.zero_le _
          scalars := Vector.replicate iface.maxScalars unitScalarZero
          scalarMask := Vector.replicate iface.maxScalars false }
      available := ActionMask.all iface.maxActions
      reward := .zero
      signals := Vector.replicate iface.signalCount .zero }
  obtain ⟨ρ, _, hWeight, hLaw⟩ := hEqv (ActionPerm.swap i0 i1)
  have hAct0 := (hLaw ⟨0, by decide⟩ (polySingleActionGoalWorld i0 shown) false 0).2
  have hValEq : (ρ.toFun ⟨0, by decide⟩).val = 1 := by
    have hSwap : (ActionPerm.swap i0 i1).toFun i0 = i1 := by
      dsimp only [ActionPerm.swap, ActionPerm.swapFun]
      exact ite_eq_left rfl
    have hMask : permuteActionMask (ActionPerm.swap i0 i1) (ActionMask.all iface.maxActions) =
        ActionMask.all iface.maxActions := permuteActionMask_all _
    have hVal := congrArg Fin.val hAct0
    change (chooseLegal
        (permuteActionMask (ActionPerm.swap i0 i1) (ActionMask.all iface.maxActions))
        ⟨(ρ.toFun ⟨0, by decide⟩).val, _⟩).val =
      ((ActionPerm.swap i0 i1).toFun (chooseLegal (ActionMask.all iface.maxActions) i0)).val at hVal
    rw [hMask, chooseLegal_all, chooseLegal_all, hSwap] at hVal
    exact hVal
  have hRho0 : ρ.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext hValEq
  have hMem0 : (⟨0, by decide⟩ : Fin 2) ∈ skewedFin2Dist.support :=
    Finset.mem_insert_self _ _
  have hW := hWeight ⟨0, by decide⟩ hMem0
  rw [hRho0] at hW
  exact skewedFin2_weights_ne hW

def PolyJointRelabelExpectedRegretInvariant {Seed : Type} {iface : PolyInterface}
    {family : PolyWorldClass iface} (spec : PolyExpectedRegretSpec Seed iface family)
    (candidate : SeededPolyAgent Seed iface) : Prop :=
  ∀ (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface)
    (index : family.Index) (horizon : ℕ),
    spec.minHorizon ≤ horizon →
    spec.dist.expect (fun seed =>
      spec.regret index horizon (fun t =>
        (PolyKernel.stateAt
            (permutePolyWorld π (relabelPolyWorld σ (family.world index)))
            (candidate.agent seed) (family.start index) t,
         π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (family.world index)))
            (candidate.agent seed) (family.start index) t)))) ≤
      spec.bound horizon

def PolyJointRelabelHighProbInvariant {Seed : Type} {iface : PolyInterface}
    {family : PolyWorldClass iface} (spec : PolyHighProbSpec Seed iface family)
    (candidate : SeededPolyAgent Seed iface) : Prop :=
  ∀ (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface)
    (index : family.Index),
    spec.dist.failProb (fun seed =>
      ¬ spec.Goal index (fun t =>
        (PolyKernel.stateAt
            (permutePolyWorld π (relabelPolyWorld σ (family.world index)))
            (candidate.agent seed) (family.start index) t,
         π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (family.world index)))
            (candidate.agent seed) (family.start index) t)))) ≤
      spec.failBound

private theorem polyTrace_permute_relabel_id {iface : PolyInterface} (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) :
    (fun t =>
      (PolyKernel.stateAt
          (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
            (relabelPolyWorld (PolyObsRelabel.id iface) world))
          agent start t,
       (ActionPerm.id iface.maxActions.word.toNat).invFun (PolyKernel.actionAt
          (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
            (relabelPolyWorld (PolyObsRelabel.id iface) world))
          agent start t))) =
    polyTraceOf world agent start := by
  funext t
  have hL1 := loop_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id iface) world) agent start t
  have hL2 := loop_relabelPolyWorld_id world agent start t
  have hA1 := actionAt_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id iface) world) agent start t
  have hA2 := actionAt_relabelPolyWorld_id world agent start t
  exact Prod.ext ((congrArg Prod.fst hL1).trans (congrArg Prod.fst hL2)) (hA1.trans hA2)

theorem PolyJointRelabelExpectedRegretInvariant.toMeets {Seed : Type} {iface : PolyInterface}
    {family : PolyWorldClass iface} {spec : PolyExpectedRegretSpec Seed iface family}
    {candidate : SeededPolyAgent Seed iface}
    (hJoint : PolyJointRelabelExpectedRegretInvariant spec candidate) :
    PolyMeetsExpectedRegret spec candidate := by
  intro index horizon hMin
  have h := hJoint (ActionPerm.id iface.maxActions.word.toNat) (PolyObsRelabel.id iface)
    index horizon hMin
  have hEq :
      (fun seed =>
        spec.regret index horizon (fun t =>
          (PolyKernel.stateAt
              (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
                (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index)))
              (candidate.agent seed) (family.start index) t,
           (ActionPerm.id iface.maxActions.word.toNat).invFun (PolyKernel.actionAt
              (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
                (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index)))
              (candidate.agent seed) (family.start index) t)))) =
      (fun seed =>
        spec.regret index horizon
          (polyTraceOf (family.world index) (candidate.agent seed) (family.start index))) :=
    funext fun seed => congrArg (spec.regret index horizon)
      (polyTrace_permute_relabel_id (family.world index) (candidate.agent seed)
        (family.start index))
  exact hEq ▸ h

theorem PolyJointRelabelHighProbInvariant.toMeets {Seed : Type} {iface : PolyInterface}
    {family : PolyWorldClass iface} {spec : PolyHighProbSpec Seed iface family}
    {candidate : SeededPolyAgent Seed iface}
    (hJoint : PolyJointRelabelHighProbInvariant spec candidate) :
    PolyMeetsHighProb spec candidate := by
  intro index
  have h := hJoint (ActionPerm.id iface.maxActions.word.toNat) (PolyObsRelabel.id iface) index
  have hEq :
      (fun seed =>
        ¬ spec.Goal index (fun t =>
          (PolyKernel.stateAt
              (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
                (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index)))
              (candidate.agent seed) (family.start index) t,
           (ActionPerm.id iface.maxActions.word.toNat).invFun (PolyKernel.actionAt
              (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat)
                (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index)))
              (candidate.agent seed) (family.start index) t)))) =
      (fun seed =>
        ¬ spec.Goal index
          (polyTraceOf (family.world index) (candidate.agent seed) (family.start index))) :=
    funext fun seed => congrArg (fun tr => ¬ spec.Goal index tr)
      (polyTrace_permute_relabel_id (family.world index) (candidate.agent seed)
        (family.start index))
  exact hEq ▸ h

theorem PolySeedDistActionEquivariant.toJointRelabelExpectedRegret {Seed : Type}
    {iface : PolyInterface} {family : PolyWorldClass iface}
    {spec : PolyExpectedRegretSpec Seed iface family}
    {candidate : SeededPolyAgent Seed iface}
    (equiv : PolySeedDistActionEquivariant spec.dist candidate.agent)
    (hObs : ∀ (σ : PolyObsRelabel iface) (index : family.Index) (horizon : ℕ),
      spec.minHorizon ≤ horizon →
      spec.dist.expect (fun seed =>
        spec.regret index horizon
          (polyTraceOf (relabelPolyWorld σ (family.world index))
            (candidate.agent seed) (family.start index))) ≤
        spec.bound horizon) :
    PolyJointRelabelExpectedRegretInvariant spec candidate := fun π σ index horizon hMin =>
  (equiv.preserves_trace_expect (relabelPolyWorld σ (family.world index))
    (family.start index) (spec.regret index horizon) π).trans_le
    (hObs σ index horizon hMin)

theorem PolySeedDistActionEquivariant.toJointRelabelHighProb {Seed : Type}
    {iface : PolyInterface} {family : PolyWorldClass iface}
    {spec : PolyHighProbSpec Seed iface family}
    {candidate : SeededPolyAgent Seed iface}
    (equiv : PolySeedDistActionEquivariant spec.dist candidate.agent)
    (hObs : ∀ (σ : PolyObsRelabel iface) (index : family.Index),
      spec.dist.failProb (fun seed =>
        ¬ spec.Goal index
          (polyTraceOf (relabelPolyWorld σ (family.world index))
            (candidate.agent seed) (family.start index))) ≤
        spec.failBound) :
    PolyJointRelabelHighProbInvariant spec candidate := fun π σ index =>
  (equiv.preserves_trace_failProb (relabelPolyWorld σ (family.world index))
    (family.start index) (fun tr => ¬ spec.Goal index tr) π).trans_le
    (hObs σ index)

end AcornVerif.NonInterference
