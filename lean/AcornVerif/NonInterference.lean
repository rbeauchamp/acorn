module

public import AcornVerif.PolyKernel
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace AcornVerif.NonInterference
open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.PolyKernel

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
    by_cases hij : j = a
    · subst hij; simp
    · simp [hij]
  · by_cases hj : a = j
    · subst hj
      simp [hi]
    · simp [hi, hj]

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
    by_cases hxy : y = z
    · subst hxy; simp
    · simp [hxy]
  · by_cases hy : z = y
    · subst hy
      simp [hx]
    · simp [hx, hy]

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
  · simp [h]
  · simp [h, mask.firstLegal_allowed]

theorem chooseLegal_all {iface : PolyInterface} (desired : PolyAction iface) :
    chooseLegal (ActionMask.all iface.maxActions) desired = desired := by
  unfold chooseLegal
  have hAll : (ActionMask.all iface.maxActions).allowed[desired] = true :=
    ActionMask.all_legal desired
  simp [hAll]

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
  simp [PolyAction.Legal, permuteActionMask]

theorem permuteActionMask_id {maxActions : Word.Count} (mask : ActionMask maxActions) :
    permuteActionMask (ActionPerm.id maxActions.word.toNat) mask = mask := by
  cases mask with
  | mk allowed nonempty =>
    cases h : permuteActionMask (ActionPerm.id maxActions.word.toNat) ⟨allowed, nonempty⟩ with
    | mk allowed' _ =>
      have hEq : allowed' = allowed := by
        apply Vector.ext
        intro i hi
        have hGet := congrArg (fun m => m.allowed[i]'hi) h
        simpa [permuteActionMask, ActionPerm.id] using hGet.symm
      subst hEq
      rfl

theorem permuteActionMask_all {maxActions : Word.Count} (π : ActionPerm maxActions.word.toNat) :
    permuteActionMask π (ActionMask.all maxActions) = ActionMask.all maxActions := by
  cases h : permuteActionMask π (ActionMask.all maxActions) with
  | mk allowed _ =>
    have hEq : allowed = Vector.replicate maxActions.word.toNat true := by
      apply Vector.ext
      intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      simpa [permuteActionMask, ActionMask.all] using hGet.symm
    subst hEq
    rfl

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
  simp [permutePolyPercept, permuteActionMask_id]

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
  have hNe : i1 ≠ i0 := by
    intro same
    have hVal := congrArg Fin.val same
    simp [i0, i1] at hVal
  have hSwap0 : (ActionPerm.swap i0 i1).invFun i0 = i1 := by
    simp [ActionPerm.swap, ActionPerm.swapFun]
  change (false || decide ((ActionPerm.swap i0 i1).invFun i0 = i0)) = true at hMet
  rw [hSwap0] at hMet
  simp [hNe] at hMet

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

theorem equiToggle_perm_other {n : ℕ} (h2 : n = 2) (π : ActionPerm n) (a : Fin n) :
    π.toFun (if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩) =
      if (π.toFun a).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  subst h2
  have hNe : π.toFun ⟨0, by decide⟩ ≠ π.toFun ⟨1, by decide⟩ :=
    fun hEq => absurd (π.injective hEq) (by decide)
  have h0 := (π.toFun ⟨0, by decide⟩).isLt
  have h1 := (π.toFun ⟨1, by decide⟩).isLt
  have hValNe : (π.toFun ⟨0, by decide⟩).val ≠ (π.toFun ⟨1, by decide⟩).val :=
    fun h => hNe (Fin.ext h)
  rcases a with ⟨v, hv⟩
  match v with
  | 0 =>
    simp only [↓reduceIte]
    by_cases hz : (π.toFun ⟨0, by decide⟩).val = 0
    · simp only [hz, ↓reduceIte]
      apply Fin.ext
      change (π.toFun ⟨1, by decide⟩).val = 1
      omega
    · simp only [hz, ↓reduceIte]
      apply Fin.ext
      change (π.toFun ⟨1, by decide⟩).val = 0
      omega
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte]
    by_cases hz : (π.toFun ⟨1, by decide⟩).val = 0
    · simp only [hz, ↓reduceIte]
      apply Fin.ext
      change (π.toFun ⟨0, by decide⟩).val = 1
      omega
    · simp only [hz, ↓reduceIte]
      apply Fin.ext
      change (π.toFun ⟨0, by decide⟩).val = 0
      omega
  | _ + 2 => omega

theorem equiToggleLearner_equivariant {iface : Interface}
    (two : iface.actions.word.toNat = 2) (isHit : Percept iface → Bool) :
    SeededActionEquivariant (equiToggleLearner two isHit) := by
  intro π
  let ρ : SeedBijection (Fin 2) :=
    { toFun s := ⟨(π.toFun ⟨s.val, by omega⟩).val, by omega⟩
      invFun s := ⟨(π.invFun ⟨s.val, by omega⟩).val, by omega⟩
      left_inv s := by
        apply Fin.ext
        have h := congrArg Fin.val (π.left_inv ⟨s.val, by omega⟩)
        simpa using h
      right_inv s := by
        apply Fin.ext
        have h := congrArg Fin.val (π.right_inv ⟨s.val, by omega⟩)
        simpa using h }
  refine ⟨ρ, fun seed world start time => ?_⟩
  have hLoop : ∀ t,
      (Kernel.loop (permuteWorld π world) (equiToggleLearner two isHit (ρ.toFun seed)) start t).1 =
        (Kernel.loop world (equiToggleLearner two isHit seed) start t).1 ∧
      (Kernel.loop (permuteWorld π world) (equiToggleLearner two isHit (ρ.toFun seed)) start t).2 =
        ((Kernel.loop world (equiToggleLearner two isHit seed) start t).2.1,
          π.toFun (Kernel.loop world (equiToggleLearner two isHit seed) start t).2.2) := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, ?_⟩
      apply Prod.ext rfl
      apply Fin.ext
      rfl
    | succ t ih =>
      obtain ⟨hState, hMem⟩ := ih
      set p := Kernel.loop world (equiToggleLearner two isHit seed) start t
      have hStep : ∀ (flag : Bool) (act : Act iface) (percept : Percept iface),
          (equiToggleLearner two isHit (ρ.toFun seed)).act (flag, π.toFun act) percept =
            (π.toFun ((equiToggleLearner two isHit seed).act (flag, act) percept).1,
              (true, π.toFun ((equiToggleLearner two isHit seed).act (flag, act) percept).1)) := by
        intro flag act percept
        cases flag with
        | false => rfl
        | true =>
          cases hHit : isHit percept with
          | true => simp [equiToggleLearner, hHit]
          | false =>
            simp only [equiToggleLearner, hHit, ↓reduceIte, Bool.false_eq_true]
            exact Prod.ext (equiToggle_perm_other two π act).symm
              (Prod.ext rfl (equiToggle_perm_other two π act).symm)
      have hNext := hStep p.2.1 p.2.2 (world.percept p.1)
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
        cases hF : p.2.1 <;> simp [equiToggleLearner, hF]
  obtain ⟨hState, hMem⟩ := hLoop time
  refine ⟨hState, ?_⟩
  unfold Kernel.actionAt Kernel.memoryAt Kernel.perceptAt Kernel.stateAt
  rw [hState, hMem]
  set p := Kernel.loop world (equiToggleLearner two isHit seed) start time
  cases hFlag : p.2.1 with
  | false => simp [equiToggleLearner, hFlag, permuteWorld]
  | true =>
    cases hHit : isHit (world.percept p.1) with
    | true => simp [equiToggleLearner, hFlag, hHit, permuteWorld]
    | false =>
      simp only [equiToggleLearner, hFlag, hHit, permuteWorld, ↓reduceIte, Bool.false_eq_true]
      exact (equiToggle_perm_other two π p.2.2).symm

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

private theorem polyFirstLegal_eq_other {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) (hNot : mask.allowed[a] ≠ true) :
    mask.firstLegal = if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  have hLeg := mask.firstLegal_allowed
  have hNe : mask.firstLegal ≠ a := fun hEq => hNot (hEq ▸ hLeg)
  have hValNe : mask.firstLegal.val ≠ a.val := fun h => hNe (Fin.ext h)
  have hFLt : mask.firstLegal.val < 2 := by omega
  have hALt : a.val < 2 := by omega
  by_cases ha : a.val = 0
  · simp only [ha, ↓reduceIte]
    apply Fin.ext
    dsimp only
    omega
  · simp only [ha, ↓reduceIte]
    apply Fin.ext
    dsimp only
    omega

private theorem chooseLegal_permute_two {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (π : ActionPerm iface.maxActions.word.toNat)
    (mask : ActionMask iface.maxActions) (desired : PolyAction iface) :
    chooseLegal (permuteActionMask π mask) (π.toFun desired) =
      π.toFun (chooseLegal mask desired) := by
  unfold chooseLegal
  have hAllow : (permuteActionMask π mask).allowed[π.toFun desired] = mask.allowed[desired] := by
    simp [permuteActionMask, π.left_inv]
  rw [hAllow]
  by_cases hOk : mask.allowed[desired] = true
  · simp [hOk]
  · simp only [hOk]
    have hNotPerm : (permuteActionMask π mask).allowed[π.toFun desired] ≠ true := by
      rwa [hAllow]
    have hF1 := polyFirstLegal_eq_other two (permuteActionMask π mask) (π.toFun desired) hNotPerm
    have hF2 := polyFirstLegal_eq_other two mask desired hOk
    rw [hF1, hF2]
    exact (equiToggle_perm_other two π desired).symm

theorem polyEquiToggleLearner_equivariant {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (isHit : PolyPercept iface → Bool)
    (hitInv : ∀ π p, isHit (permutePolyPercept π p) = isHit p) :
    PolySeededActionEquivariant (polyEquiToggleLearner two isHit) := by
  intro π
  let ρ : SeedBijection (Fin 2) :=
    { toFun s := ⟨(π.toFun ⟨s.val, by omega⟩).val, by omega⟩
      invFun s := ⟨(π.invFun ⟨s.val, by omega⟩).val, by omega⟩
      left_inv s := by
        apply Fin.ext
        have h := congrArg Fin.val (π.left_inv ⟨s.val, by omega⟩)
        simpa using h
      right_inv s := by
        apply Fin.ext
        have h := congrArg Fin.val (π.right_inv ⟨s.val, by omega⟩)
        simpa using h }
  have hActStep : ∀ (seed : Fin 2) (flag : Bool) (act : PolyAction iface)
      (percept : PolyPercept iface),
      (polyEquiToggleLearner two isHit (ρ.toFun seed)).act (flag, π.toFun act)
          (permutePolyPercept π percept) =
        (π.toFun ((polyEquiToggleLearner two isHit seed).act (flag, act) percept).1,
          (true, π.toFun ((polyEquiToggleLearner two isHit seed).act (flag, act) percept).1)) := by
    intro seed flag act percept
    let desired : PolyAction iface :=
      if flag then
        if isHit percept then act
        else if act.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      else act
    have hDes :
        (if flag then
            if isHit (permutePolyPercept π percept) then π.toFun act
            else if (π.toFun act).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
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
              else if (π.toFun act).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            else π.toFun act) =
        π.toFun (chooseLegal percept.available desired) := by
      rw [hDes]
      exact chooseLegal_permute_two two π percept.available desired
    change (chooseLegal (permuteActionMask π percept.available) _,
        (true, chooseLegal (permuteActionMask π percept.available) _)) =
      (π.toFun (chooseLegal percept.available desired),
        (true, π.toFun (chooseLegal percept.available desired)))
    rw [hCh]
  refine ⟨ρ, fun seed world start time => ?_⟩
  have hLoop : ∀ t,
      (PolyKernel.loop (permutePolyWorld π world)
          (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).1 =
        (PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start t).1 ∧
      (PolyKernel.loop (permutePolyWorld π world)
          (polyEquiToggleLearner two isHit (ρ.toFun seed)) start t).2 =
        ((PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start t).2.1,
          π.toFun (PolyKernel.loop world (polyEquiToggleLearner two isHit seed) start t).2.2) := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, ?_⟩
      apply Prod.ext rfl
      apply Fin.ext
      rfl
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
  exact congrArg Prod.fst (hActStep seed p.2.1 p.2.2 (world.percept p.1))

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
  left_inv p := by
    by_cases h0 : p = p0
    · subst h0
      by_cases h1 : p1 = p
      · subst h1; simp
      · simp [h1]
    · by_cases h1 : p = p1
      · subst h1; simp [h0]
      · simp [h0, h1]
  right_inv p := by
    by_cases h0 : p = p0
    · subst h0
      by_cases h1 : p1 = p
      · subst h1; simp
      · simp [h1]
    · by_cases h1 : p = p1
      · subst h1; simp [h0]
      · simp [h0, h1]
  preservesReward p := by
    by_cases h0 : p = p0
    · subst h0; simp [sameRew]
    · by_cases h1 : p = p1
      · subst h1; simp [h0, sameRew]
      · simp [h0, h1]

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
    simp [h0]
  · intro inv
    have hMet := inv (swapPercepts p0 p1 sameRew) ()
    change (false || decide ((if readCue (if p0 = p0 then p1 else if p0 = p1 then p0 else p0) then
        (⟨1, two⟩ : Act iface) else ⟨0, iface.actions.positive⟩) =
        ⟨0, iface.actions.positive⟩)) = true at hMet
    have hNe : (⟨1, two⟩ : Act iface) ≠ ⟨0, iface.actions.positive⟩ := by
      intro same
      have hVal := congrArg Fin.val same
      simp at hVal
    simp [h1, hNe] at hMet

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
  have hS2 : Kernel.stateAt
      (relabelWorld σ (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit))
      (equiToggleLearner two (fun p => rewardHit p.reward) seed) false 2 =
      Kernel.stateAt (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit)
        (equiToggleLearner two (fun p => rewardHit p.reward) seed) false 2 :=
    congrArg Prod.fst (equiToggleLearner_relabel_loop_eq two rewardHit σ _ false seed 2)
  have hS3 : Kernel.stateAt
      (relabelWorld σ (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit))
      (equiToggleLearner two (fun p => rewardHit p.reward) seed) false 3 =
      Kernel.stateAt (rewardedTargetWorld (iface := iface) ⟨0, iface.actions.positive⟩ p0 hit)
        (equiToggleLearner two (fun p => rewardHit p.reward) seed) false 3 :=
    congrArg Prod.fst (equiToggleLearner_relabel_loop_eq two rewardHit σ _ false seed 3)
  rw [hS2, hS3]
  have hNe : (⟨1, by omega⟩ : Act iface) ≠ ⟨0, iface.actions.positive⟩ := by
    intro same
    have hVal := congrArg Fin.val same
    simp at hVal
  rcases seed with ⟨v, hv⟩
  match v with
  | 0 =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, rewardedTargetWorld,
      equiToggleLearner, hHit]
  | 1 =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, rewardedTargetWorld,
      equiToggleLearner, hQuiet, hHit, hNe]
  | _ + 2 => omega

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
  have hNe : (⟨1, two⟩ : Act iface) ≠ ⟨0, iface.actions.positive⟩ := by
    intro same
    have hVal := congrArg Fin.val same
    simp at hVal
  constructor
  · simp [Kernel.stateAt, Kernel.loop, Kernel.interact, rewardedTargetWorld,
      hardcodedCueAgent, h0, hHit]
  · intro inv
    have hMet := (inv (swapPercepts p0 p1 sameRew) ()).1
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, relabelWorld, rewardedTargetWorld,
      swapPercepts, hardcodedCueAgent, h1, hNe] at hMet

structure PolyObsRelabel (iface : PolyInterface) where
  channelPerm : Bijection UInt64
  valuePerm : UInt64 → Bijection UInt64
  scalarPerm : ActionPerm iface.maxScalars
  signalPerm : ActionPerm iface.signalCount

namespace PolyObsRelabel

def id (iface : PolyInterface) : PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.id UInt64
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.id iface.signalCount

def symm {iface : PolyInterface} (σ : PolyObsRelabel iface) : PolyObsRelabel iface where
  channelPerm := σ.channelPerm.symm
  valuePerm c := (σ.valuePerm (σ.channelPerm.invFun c)).symm
  scalarPerm := σ.scalarPerm.symm
  signalPerm := σ.signalPerm.symm

def comp {iface : PolyInterface} (second first : PolyObsRelabel iface) : PolyObsRelabel iface where
  channelPerm := second.channelPerm.comp first.channelPerm
  valuePerm c := (second.valuePerm (first.channelPerm.toFun c)).comp (first.valuePerm c)
  scalarPerm := second.scalarPerm.comp first.scalarPerm
  signalPerm := second.signalPerm.comp first.signalPerm

def swapTokenValues (iface : PolyInterface) (v0 v1 : UInt64) : PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.swap v0 v1
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.id iface.signalCount

def swapTokenChannels (iface : PolyInterface) (c0 c1 : UInt64) : PolyObsRelabel iface where
  channelPerm := Bijection.swap c0 c1
  valuePerm _ := Bijection.id UInt64
  scalarPerm := ActionPerm.id iface.maxScalars
  signalPerm := ActionPerm.id iface.signalCount

def swapScalarSlots (iface : PolyInterface) (i j : Fin iface.maxScalars) :
    PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.id UInt64
  scalarPerm := ActionPerm.swap i j
  signalPerm := ActionPerm.id iface.signalCount

def swapSignalSlots (iface : PolyInterface) (i j : Fin iface.signalCount) :
    PolyObsRelabel iface where
  channelPerm := Bijection.id UInt64
  valuePerm _ := Bijection.id UInt64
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
    simp [relabelSensorWord, PolyObsRelabel.symm, Bijection.symm, σ.channelPerm.left_inv,
      (σ.valuePerm c).left_inv]

theorem relabelSensorWord_symm_right {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (word : Features.SensorWord) :
    relabelSensorWord σ (relabelSensorWord σ.symm word) = word := by
  cases word with
  | mk c v =>
    simp [relabelSensorWord, PolyObsRelabel.symm, Bijection.symm, σ.channelPerm.right_inv,
      (σ.valuePerm (σ.channelPerm.invFun c)).right_inv]

private theorem map_relabelSensorWord_id {iface : PolyInterface}
    (tokens : List Features.SensorWord) :
    tokens.map (relabelSensorWord (PolyObsRelabel.id iface)) = tokens := by
  induction tokens with
  | nil => rfl
  | cons w ws ih =>
    simp [relabelSensorWord_id, ih]

private theorem map_relabelSensorWord_symm_left {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) :
    (tokens.map (relabelSensorWord σ)).map (relabelSensorWord σ.symm) = tokens := by
  induction tokens with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, relabelSensorWord_symm_left, ih]

private theorem map_relabelSensorWord_symm_right {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (tokens : List Features.SensorWord) :
    (tokens.map (relabelSensorWord σ.symm)).map (relabelSensorWord σ) = tokens := by
  induction tokens with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, relabelSensorWord_symm_right, ih]

def relabelStructuredObs {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (obs : StructuredObs iface.maxTokens iface.maxScalars) :
    StructuredObs iface.maxTokens iface.maxScalars where
  tokens := obs.tokens.map (relabelSensorWord σ)
  tokensBounded := by
    rw [List.length_map]
    exact obs.tokensBounded
  scalars := Vector.ofFn fun i => obs.scalars[σ.scalarPerm.invFun i]
  scalarMask := Vector.ofFn fun i => obs.scalarMask[σ.scalarPerm.invFun i]

def relabelPolyPercept {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (percept : PolyPercept iface) : PolyPercept iface where
  obs := relabelStructuredObs σ percept.obs
  available := percept.available
  reward := percept.reward
  signals := Vector.ofFn fun i => percept.signals[σ.signalPerm.invFun i]

theorem relabelPolyPercept_id {iface : PolyInterface} (percept : PolyPercept iface) :
    relabelPolyPercept (PolyObsRelabel.id iface) percept = percept := by
  cases percept with
  | mk obs available reward signals =>
    cases obs with
    | mk tokens tokensBounded scalars scalarMask =>
      have hTok := map_relabelSensorWord_id (iface := iface) tokens
      have hSc : (Vector.ofFn fun i : Fin iface.maxScalars =>
          scalars[(PolyObsRelabel.id iface).scalarPerm.invFun i]) = scalars := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.id, ActionPerm.id]
      have hMask : (Vector.ofFn fun i : Fin iface.maxScalars =>
          scalarMask[(PolyObsRelabel.id iface).scalarPerm.invFun i]) = scalarMask := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.id, ActionPerm.id]
      have hSig : (Vector.ofFn fun i : Fin iface.signalCount =>
          signals[(PolyObsRelabel.id iface).signalPerm.invFun i]) = signals := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.id, ActionPerm.id]
      simp only [relabelPolyPercept, relabelStructuredObs, hTok, hSc, hMask, hSig]

theorem relabelPolyPercept_symm_left {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (percept : PolyPercept iface) :
    relabelPolyPercept σ.symm (relabelPolyPercept σ percept) = percept := by
  cases percept with
  | mk obs available reward signals =>
    cases obs with
    | mk tokens tokensBounded scalars scalarMask =>
      have hTok := map_relabelSensorWord_symm_left σ tokens
      have hSc : (Vector.ofFn fun i : Fin iface.maxScalars =>
          (Vector.ofFn fun j : Fin iface.maxScalars =>
            scalars[σ.scalarPerm.invFun j])[σ.symm.scalarPerm.invFun i]) = scalars := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.symm, ActionPerm.symm, σ.scalarPerm.left_inv]
      have hMask : (Vector.ofFn fun i : Fin iface.maxScalars =>
          (Vector.ofFn fun j : Fin iface.maxScalars =>
            scalarMask[σ.scalarPerm.invFun j])[σ.symm.scalarPerm.invFun i]) = scalarMask := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.symm, ActionPerm.symm, σ.scalarPerm.left_inv]
      have hSig : (Vector.ofFn fun i : Fin iface.signalCount =>
          (Vector.ofFn fun j : Fin iface.signalCount =>
            signals[σ.signalPerm.invFun j])[σ.symm.signalPerm.invFun i]) = signals := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.symm, ActionPerm.symm, σ.signalPerm.left_inv]
      simp only [relabelPolyPercept, relabelStructuredObs, hTok, hSc, hMask, hSig]

theorem relabelPolyPercept_symm_right {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (percept : PolyPercept iface) :
    relabelPolyPercept σ (relabelPolyPercept σ.symm percept) = percept := by
  cases percept with
  | mk obs available reward signals =>
    cases obs with
    | mk tokens tokensBounded scalars scalarMask =>
      have hTok := map_relabelSensorWord_symm_right σ tokens
      have hSc : (Vector.ofFn fun i : Fin iface.maxScalars =>
          (Vector.ofFn fun j : Fin iface.maxScalars =>
            scalars[σ.symm.scalarPerm.invFun j])[σ.scalarPerm.invFun i]) = scalars := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.symm, ActionPerm.symm, σ.scalarPerm.right_inv]
      have hMask : (Vector.ofFn fun i : Fin iface.maxScalars =>
          (Vector.ofFn fun j : Fin iface.maxScalars =>
            scalarMask[σ.symm.scalarPerm.invFun j])[σ.scalarPerm.invFun i]) = scalarMask := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.symm, ActionPerm.symm, σ.scalarPerm.right_inv]
      have hSig : (Vector.ofFn fun i : Fin iface.signalCount =>
          (Vector.ofFn fun j : Fin iface.signalCount =>
            signals[σ.symm.signalPerm.invFun j])[σ.signalPerm.invFun i]) = signals := by
        apply Vector.ext
        intro i hi
        simp [PolyObsRelabel.symm, ActionPerm.symm, σ.signalPerm.right_inv]
      simp only [relabelPolyPercept, relabelStructuredObs, hTok, hSc, hMask, hSig]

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
  have hNe : (⟨1, two⟩ : PolyAction iface) ≠ ⟨0, iface.maxActions.positive⟩ := by
    intro same
    have hVal := congrArg Fin.val same
    simp at hVal
  constructor
  · change (false || decide (chooseLegal p0.available
        (if readCue p0 then (⟨1, two⟩ : PolyAction iface) else ⟨0, by omega⟩) =
        ⟨0, iface.maxActions.positive⟩)) = true
    rw [p0All, chooseLegal_all]
    simp [h0]
  · intro inv
    have hMet := inv σ ()
    change (false || decide (chooseLegal (relabelPolyPercept σ p0).available
        (if readCue (relabelPolyPercept σ p0) then (⟨1, two⟩ : PolyAction iface)
          else ⟨0, by omega⟩) =
        ⟨0, iface.maxActions.positive⟩)) = true at hMet
    have hAvail : (relabelPolyPercept σ p0).available = ActionMask.all iface.maxActions := p0All
    rw [hAvail, chooseLegal_all] at hMet
    simp [h1, hNe] at hMet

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
  simp [mkTokenPercept, relabelPolyPercept, relabelStructuredObs, relabelSensorWord,
    PolyObsRelabel.swapTokenValues, Bijection.swap, Bijection.swapFun]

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
  have hRelNe : relabelSensorWord σ w1 ≠ relabelSensorWord σ w0 :=
    fun hEq => hNe (relabelSensorWord_injective σ hEq).symm
  have hBeqNe : (some (relabelSensorWord σ w1) == some (relabelSensorWord σ w0)) = false := by
    rw [beq_eq_false_iff_ne]
    intro hSome
    exact hRelNe (Option.some.inj hSome)
  have hZeroNotOne : (Binary32.zero == Binary32.one) = false := by decide
  cases secret <;> cases queryIsFirst <;>
    simp [PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
      PolyKernel.loop, PolyKernel.interact, relabelPolyWorld, relabelPolyPercept,
      relabelStructuredObs, polyCueMatchWorld, mkTokenPercept, polyCueMatchLearner,
      chooseLegal_all, hBeqNe, hZeroNotOne]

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
  have two : 2 ≤ iface.maxActions.word.toNat := by omega
  let a0 : PolyAction iface := ⟨0, by omega⟩
  let a1 : PolyAction iface := ⟨1, two⟩
  have hBij : ∀ x y : PolyAction iface, π.invFun x = π.invFun y → x = y := by
    intro x y hEq
    have := congrArg π.toFun hEq
    rwa [π.right_inv, π.right_inv] at this
  have hNeA : π.invFun a0 ≠ π.invFun a1 := by
    intro hEq
    have hVal := congrArg Fin.val (hBij a0 a1 hEq)
    simp [a0, a1] at hVal
  have h0Lt : (π.invFun a0).val < 2 := by omega
  have h1Lt : (π.invFun a1).val < 2 := by omega
  have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val := fun h => hNeA (Fin.ext h)
  have hCases :
      ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
      ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
  have hMask : permuteActionMask π (ActionMask.all iface.maxActions) =
      ActionMask.all iface.maxActions := permuteActionMask_all π
  have hRelNe : relabelSensorWord σ w1 ≠ relabelSensorWord σ w0 :=
    fun hEq => hNe (relabelSensorWord_injective σ hEq).symm
  have hBeqNe : (some (relabelSensorWord σ w1) == some (relabelSensorWord σ w0)) = false := by
    rw [beq_eq_false_iff_ne]
    intro hSome
    exact hRelNe (Option.some.inj hSome)
  have hZeroNeOne : Binary32.zero ≠ Binary32.one := by decide
  dsimp only
  rcases hCases with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> cases secret <;> cases queryIsFirst <;>
    simp [PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
      PolyKernel.loop, PolyKernel.interact, permutePolyWorld, permutePolyPercept,
      relabelPolyWorld, relabelPolyPercept, relabelStructuredObs, polyCueMatchWorld,
      mkTokenPercept, polyCueMatchLearner, hMask, chooseLegal_all, hBeqNe, a0, a1]
      at hv0 hv1 ⊢ <;>
    simp [hv0, hv1, hZeroNeOne]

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
          rival (0, false) 3).2 ≠ true) := by
  refine ⟨fun secret queryIsFirst σ _ =>
      (polyCueMatchLearner_relabel_solves two hasTok w0 w1 hNe secret queryIsFirst σ).1,
    ?_, ?_⟩
  · intro hEq
    have hT := (polyCueMatchLearner_relabel_solves two hasTok w0 w1 hNe false true
      (PolyObsRelabel.id iface)).2
    have hF := (polyCueMatchLearner_relabel_solves two hasTok w0 w1 hNe false false
      (PolyObsRelabel.id iface)).2
    have hIdT := actionAt_relabelPolyWorld_id
      (polyCueMatchWorld hasTok w0 w1 false true) (polyCueMatchLearner two) (0, false) 2
    have hIdF := actionAt_relabelPolyWorld_id
      (polyCueMatchWorld hasTok w0 w1 false false) (polyCueMatchLearner two) (0, false) 2
    rw [hIdT] at hT
    rw [hIdF] at hF
    have hVal := congrArg Fin.val hEq
    simp only [hT, hF] at hVal
    contradiction
  · intro rival hObsBlind
    let wT := polyCueMatchWorld hasTok w0 w1 false true
    let wF := polyCueMatchWorld hasTok w0 w1 false false
    let s0T : wT.State := (0, false)
    let s0F : wF.State := (0, false)
    have hA0 : PolyKernel.actionAt wT rival s0T 0 = PolyKernel.actionAt wF rival s0F 0 := by
      rw [PolyKernel.actionAt_response wT rival s0T 0, PolyKernel.actionAt_response wF rival s0F 0]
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
      change wT.step (1, decide ((PolyKernel.actionAt wT rival s0T 0).val = 0))
        (PolyKernel.actionAt wT rival s0T 1) = (2, false)
      rfl
    have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := by
      change wF.step (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0))
        (PolyKernel.actionAt wF rival s0F 1) = (2, false)
      rfl
    have hA2 : PolyKernel.actionAt wT rival s0T 2 = PolyKernel.actionAt wF rival s0F 2 := by
      rw [PolyKernel.actionAt_response wT rival s0T 2, PolyKernel.actionAt_response wF rival s0F 2]
      refine hObsBlind _ _ 2 fun k hk => ?_
      match k with
      | 0 => exact ⟨rfl, rfl, rfl⟩
      | 1 =>
        unfold PolyKernel.perceptAt
        rw [hS1, hS1Eq]
        cases decide ((PolyKernel.actionAt wF rival s0F 0).val = 0) <;>
          simp [wT, wF, polyCueMatchWorld, mkTokenPercept]
      | 2 =>
        unfold PolyKernel.perceptAt
        rw [hS2T, hS2F]
        simp [wT, wF, polyCueMatchWorld, mkTokenPercept]
      | _ + 3 => omega
    have hS3T : (PolyKernel.stateAt wT rival s0T 3).2 =
        decide ((PolyKernel.actionAt wT rival s0T 2).val = 0) := by
      change (wT.step (PolyKernel.stateAt wT rival s0T 2)
        (PolyKernel.actionAt wT rival s0T 2)).2 = _
      rw [hS2T]
      rfl
    have hS3F : (PolyKernel.stateAt wF rival s0F 3).2 =
        decide ((PolyKernel.actionAt wF rival s0F 2).val = 1) := by
      change (wF.step (PolyKernel.stateAt wF rival s0F 2)
        (PolyKernel.actionAt wF rival s0F 2)).2 = _
      rw [hS2F]
      rfl
    by_cases hAct0 : (PolyKernel.actionAt wT rival s0T 2).val = 0
    · refine ⟨false, ?_⟩
      change (PolyKernel.stateAt wF rival s0F 3).2 ≠ true
      rw [hS3F, ← hA2, hAct0]
      decide
    · refine ⟨true, ?_⟩
      change (PolyKernel.stateAt wT rival s0T 3).2 ≠ true
      rw [hS3T]
      simp [hAct0]

end AcornVerif.NonInterference
