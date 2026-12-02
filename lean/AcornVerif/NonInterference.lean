module

public import AcornVerif.Frame2
public import AcornVerif.PolyKernel
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators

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

def permuteList {α : Type} {n : ℕ} (π : ActionPerm n) (xs : List α) (hLen : xs.length = n) :
    List α :=
  List.ofFn fun i : Fin n => xs[(π.invFun i).val]'(hLen.symm ▸ (π.invFun i).isLt)

theorem permuteList_length {α : Type} {n : ℕ} (π : ActionPerm n) (xs : List α)
    (hLen : xs.length = n) :
    (permuteList π xs hLen).length = n := by
  unfold permuteList
  exact List.length_ofFn

theorem permuteList_id {α : Type} (xs : List α) :
    permuteList (ActionPerm.id xs.length) xs rfl = xs := by
  apply List.ext_getElem
  · exact permuteList_length _ _ rfl
  · intro i hi _
    simp [permuteList, ActionPerm.id]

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
    simp [hEq]

theorem permuteList_pair_swap {α : Type} (x y : α) :
    permuteList (ActionPerm.swap ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩) [x, y] rfl =
      [y, x] := by
  apply List.ext_getElem
  · exact permuteList_length _ [x, y] rfl
  · intro i hi _
    match i, hi with
    | 0, _ => simp [permuteList, ActionPerm.swap, ActionPerm.swapFun]
    | 1, _ => simp [permuteList, ActionPerm.swap, ActionPerm.swapFun]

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
    simp [relabelSensorWord, PolyObsRelabel.symm, Bijection.symm, σ.channelPerm.left_inv,
      (σ.valuePerm c).left_inv]

theorem relabelSensorWord_symm_right {iface : PolyInterface} (σ : PolyObsRelabel iface)
    (word : Features.SensorWord) :
    relabelSensorWord σ (relabelSensorWord σ.symm word) = word := by
  cases word with
  | mk c v =>
    simp [relabelSensorWord, PolyObsRelabel.symm, Bijection.symm, σ.channelPerm.right_inv,
      (σ.valuePerm (σ.channelPerm.invFun c)).right_inv]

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

theorem relabelPolyPercept_id {iface : PolyInterface} (percept : PolyPercept iface) :
    relabelPolyPercept (PolyObsRelabel.id iface) percept = percept := by
  cases percept with
  | mk obs available reward signals =>
    cases obs with
    | mk tokens tokensBounded scalars scalarMask =>
      have hTok := relabelTokens_id (iface := iface) tokens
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
      have hTok := relabelTokens_symm_left σ tokens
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
      have hTok := relabelTokens_symm_right σ tokens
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
  simp [mkTokenPercept, relabelPolyPercept, relabelStructuredObs, relabelTokens_singleton,
    relabelSensorWord, PolyObsRelabel.swapTokenValues, Bijection.swap, Bijection.swapFun]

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
      relabelStructuredObs, relabelTokens_singleton, polyCueMatchWorld, mkTokenPercept,
      polyCueMatchLearner, chooseLegal_all, hBeqNe, hZeroNotOne]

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
      relabelPolyWorld, relabelPolyPercept, relabelStructuredObs, relabelTokens_singleton,
      polyCueMatchWorld, mkTokenPercept, polyCueMatchLearner, hMask, chooseLegal_all, hBeqNe,
      a0, a1] at hv0 hv1 ⊢ <;>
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
  simp [tokenListMatchesBag, List.all_eq_true, List.any_eq_true]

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
    have hIn1 : relabelSensorWord σ w0 ∈ relabelTokens σ [w1, wDist] := hSub _ hIn0
    have hMem : w0 ∈ [w1, wDist] :=
      (relabelSensorWord_mem_relabelTokens_iff σ [w1, wDist] w0).mp hIn1
    simp [hNe01, hNe0D] at hMem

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
  have hSame := tokenListMatchesBag_relabel_same σ [w0, wDist]
  have hDiff := tokenListMatchesBag_relabel_diff_two σ w0 w1 wDist hNe01 hNe0D
  have hZeroNeOne : Binary32.zero ≠ Binary32.one := by decide
  dsimp only
  rcases hCases with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> cases secret <;> cases queryIsFirst <;>
    simp [PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
      PolyKernel.loop, PolyKernel.interact, permutePolyWorld, permutePolyPercept,
      relabelPolyWorld, relabelPolyPercept, relabelStructuredObs, polyTwoTokenCueWorld,
      mkTwoTokenPercept, polyTokenSetMatchLearner, hMask, chooseLegal_all, hSame, hDiff,
      a0, a1] at hv0 hv1 ⊢ <;>
    simp [hv0, hv1, hZeroNeOne]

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
        (goal secret queryIsFirst) (fun _ : Unit => polyTokenSetMatchLearner two)) := by
  have two : 2 ≤ iface.maxActions.word.toNat := by omega
  have hBeqNe : (some w1 == some w0) = false := by
    rw [beq_eq_false_iff_ne]
    intro hSome
    exact hNe01 (Option.some.inj hSome).symm
  have hZeroNotOne : (Binary32.zero == Binary32.one) = false := by decide
  have hSwapPair : ∀ x y : Features.SensorWord,
      relabelTokens (PolyObsRelabel.swapTokenPair iface) [x, y] = [y, x] := by
    intro x y
    cases x
    cases y
    exact permuteList_pair_swap _ _
  have hHeadFailsObs :
      ¬ PolyObsRelabelTraceInvariant
          (polyTwoTokenCueWorld hasTwo w0 w1 wDist false false) (0, false)
          (fun tr => (tr 3).1.2 = true ∧ (tr 2).2.val = 1)
          (fun _ : Unit => polyCueMatchLearner two) := by
    intro hInv
    have hMet := (hInv (PolyObsRelabel.swapTokenPair iface) ()).1
    simp [PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, relabelPolyWorld,
      relabelPolyPercept, relabelStructuredObs, polyTwoTokenCueWorld, mkTwoTokenPercept,
      polyCueMatchLearner, chooseLegal_all, hSwapPair] at hMet
  refine ⟨fun secret queryIsFirst => ?_, hHeadFailsObs,
    fun hJoint => hHeadFailsObs hJoint.toObsRelabel,
    fun secret queryIsFirst π σ _ =>
      polyTokenSetMatchLearner_joint_solves twoEq hasTwo w0 w1 wDist hNe01 hNe0D
        secret queryIsFirst π σ⟩
  cases secret <;> cases queryIsFirst <;>
    simp [polyTraceOf, PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt,
      PolyKernel.perceptAt, PolyKernel.loop, PolyKernel.interact, polyTwoTokenCueWorld,
      mkTwoTokenPercept, polyCueMatchLearner, chooseLegal_all, hBeqNe, hZeroNotOne]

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

private theorem fin2_mem_support (s : Fin 2) : s ∈ uniformFin2Dist.support := by
  rcases s with ⟨sv, hs⟩
  match sv, hs with
  | 0, _ => simp [uniformFin2Dist]
  | 1, _ => simp [uniformFin2Dist]

theorem equiToggleLearner_seedDistEquivariant_uniform {iface : Interface}
    (two : iface.actions.word.toNat = 2) (isHit : Percept iface → Bool) :
    SeedDistActionEquivariant uniformFin2Dist (equiToggleLearner two isHit) := by
  intro π
  obtain ⟨ρ, hLaw⟩ := equiToggleLearner_equivariant two isHit π
  exact ⟨ρ, fun s => ⟨fun _ => fin2_mem_support s, fun _ => fin2_mem_support (ρ.toFun s)⟩,
    fun _ _ => rfl, hLaw⟩

theorem polyEquiToggleLearner_seedDistEquivariant_uniform {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (isHit : PolyPercept iface → Bool)
    (hitInv : ∀ π p, isHit (permutePolyPercept π p) = isHit p) :
    PolySeedDistActionEquivariant uniformFin2Dist (polyEquiToggleLearner two isHit) := by
  intro π
  obtain ⟨ρ, hLaw⟩ := polyEquiToggleLearner_equivariant two isHit hitInv π
  exact ⟨ρ, fun s => ⟨fun _ => fin2_mem_support s, fun _ => fin2_mem_support (ρ.toFun s)⟩,
    fun _ _ => rfl, hLaw⟩

private theorem skewedFin2_weights_ne :
    skewedFin2Dist.weight ⟨1, by decide⟩ ≠ skewedFin2Dist.weight ⟨0, by decide⟩ := by
  intro hEq
  have h100Pos : (0 : ℚ) < 100 := by
    rw [← Nat.cast_ofNat (n := 100) (R := ℚ)]
    exact Nat.cast_pos.mpr (by decide)
  change (1 : ℚ) / 100 = (99 : ℚ) / 100 at hEq
  have hMul := congrArg (fun q : ℚ => q * 100) hEq
  rw [div_mul_cancel₀ _ (ne_of_gt h100Pos), div_mul_cancel₀ _ (ne_of_gt h100Pos)] at hMul
  simp at hMul

theorem skewedFin2_equiToggle_fails_seedDistEquivariant {iface : Interface}
    (two : iface.actions.word.toNat = 2) (isHit : Percept iface → Bool) (shown : Percept iface) :
    SeededActionEquivariant (equiToggleLearner two isHit) ∧
      ¬ SeedDistActionEquivariant skewedFin2Dist (equiToggleLearner two isHit) := by
  refine ⟨equiToggleLearner_equivariant two isHit, fun hEqv => ?_⟩
  let i0 : Act iface := ⟨0, by omega⟩
  let i1 : Act iface := ⟨1, by omega⟩
  obtain ⟨ρ, _, hWeight, hLaw⟩ := hEqv (ActionPerm.swap i0 i1)
  have hAct0 := (hLaw ⟨0, by decide⟩ (singleActionGoalWorld i0 shown) false 0).2
  have hValEq : (ρ.toFun ⟨0, by decide⟩).val = 1 := by
    have hSwap : (ActionPerm.swap i0 i1).toFun i0 = i1 := by
      simp [ActionPerm.swap, ActionPerm.swapFun]
    have hVal := congrArg Fin.val hAct0
    simpa [Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt, Kernel.stateAt, Kernel.loop,
      equiToggleLearner, hSwap, i0, i1] using hVal
  have hRho0 : ρ.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext hValEq
  have hMem0 : (⟨0, by decide⟩ : Fin 2) ∈ skewedFin2Dist.support := by simp [skewedFin2Dist]
  have hW := hWeight ⟨0, by decide⟩ hMem0
  rw [hRho0] at hW
  exact skewedFin2_weights_ne hW

theorem polySkewedFin2_equiToggle_fails_seedDistEquivariant {iface : PolyInterface}
    (two : iface.maxActions.word.toNat = 2) (isHit : PolyPercept iface → Bool)
    (hitInv : ∀ π p, isHit (permutePolyPercept π p) = isHit p) :
    PolySeededActionEquivariant (polyEquiToggleLearner two isHit) ∧
      ¬ PolySeedDistActionEquivariant skewedFin2Dist (polyEquiToggleLearner two isHit) := by
  refine ⟨polyEquiToggleLearner_equivariant two isHit hitInv, fun hEqv => ?_⟩
  let i0 : PolyAction iface := ⟨0, by omega⟩
  let i1 : PolyAction iface := ⟨1, by omega⟩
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
      simp [ActionPerm.swap, ActionPerm.swapFun]
    have hMask : permuteActionMask (ActionPerm.swap i0 i1) (ActionMask.all iface.maxActions) =
        ActionMask.all iface.maxActions := permuteActionMask_all _
    have hVal := congrArg Fin.val hAct0
    simpa [PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt, PolyKernel.stateAt,
      PolyKernel.loop, permutePolyWorld, permutePolyPercept, polySingleActionGoalWorld,
      polyEquiToggleLearner, shown, hMask, chooseLegal_all, hSwap, i0, i1] using hVal
  have hRho0 : ρ.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext hValEq
  have hMem0 : (⟨0, by decide⟩ : Fin 2) ∈ skewedFin2Dist.support := by simp [skewedFin2Dist]
  have hW := hWeight ⟨0, by decide⟩ hMem0
  rw [hRho0] at hW
  exact skewedFin2_weights_ne hW

def PolyJointRelabelExpectedRegretInvariant {Seed : Type} {iface : PolyInterface}
    {family : PolyWorldClass iface} (spec : PolyExpectedRegretSpec Seed iface family)
    (maxHorizon : ℕ) (candidate : SeededPolyAgent Seed iface) : Prop :=
  ∀ (π : ActionPerm iface.maxActions.word.toNat) (σ : PolyObsRelabel iface)
    (index : family.Index) (horizon : ℕ),
    spec.minHorizon ≤ horizon → horizon ≤ maxHorizon →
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

theorem PolyJointRelabelExpectedRegretInvariant.toMeets {Seed : Type} {iface : PolyInterface}
    {family : PolyWorldClass iface} {spec : PolyExpectedRegretSpec Seed iface family}
    {maxHorizon : ℕ} {candidate : SeededPolyAgent Seed iface}
    (hJoint : PolyJointRelabelExpectedRegretInvariant spec maxHorizon candidate) :
    PolyMeetsExpectedRegret (spec.upTo maxHorizon) candidate := by
  rw [polyMeetsExpectedRegret_upTo_iff]
  intro index horizon hMin hLe
  have h := hJoint (ActionPerm.id iface.maxActions.word.toNat) (PolyObsRelabel.id iface)
    index horizon hMin hLe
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
          (polyTraceOf (family.world index) (candidate.agent seed) (family.start index))) := by
    funext seed
    congr 1
    funext t
    have hL1 := loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index))
      (candidate.agent seed) (family.start index) t
    have hL2 := loop_relabelPolyWorld_id (family.world index)
      (candidate.agent seed) (family.start index) t
    have hA1 := actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index))
      (candidate.agent seed) (family.start index) t
    have hA2 := actionAt_relabelPolyWorld_id (family.world index)
      (candidate.agent seed) (family.start index) t
    exact Prod.ext ((congrArg Prod.fst hL1).trans (congrArg Prod.fst hL2)) (hA1.trans hA2)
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
          (polyTraceOf (family.world index) (candidate.agent seed) (family.start index))) := by
    funext seed
    congr 2
    funext t
    have hL1 := loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index))
      (candidate.agent seed) (family.start index) t
    have hL2 := loop_relabelPolyWorld_id (family.world index)
      (candidate.agent seed) (family.start index) t
    have hA1 := actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id iface) (family.world index))
      (candidate.agent seed) (family.start index) t
    have hA2 := actionAt_relabelPolyWorld_id (family.world index)
      (candidate.agent seed) (family.start index) t
    exact Prod.ext ((congrArg Prod.fst hL1).trans (congrArg Prod.fst hL2)) (hA1.trans hA2)
  exact hEq ▸ h

theorem PolySeedDistActionEquivariant.toJointRelabelExpectedRegret {Seed : Type}
    {iface : PolyInterface} {family : PolyWorldClass iface}
    {spec : PolyExpectedRegretSpec Seed iface family} {maxHorizon : ℕ}
    {candidate : SeededPolyAgent Seed iface}
    (equiv : PolySeedDistActionEquivariant spec.dist candidate.agent)
    (hObs : ∀ (σ : PolyObsRelabel iface) (index : family.Index) (horizon : ℕ),
      spec.minHorizon ≤ horizon → horizon ≤ maxHorizon →
      spec.dist.expect (fun seed =>
        spec.regret index horizon
          (polyTraceOf (relabelPolyWorld σ (family.world index))
            (candidate.agent seed) (family.start index))) ≤
        spec.bound horizon) :
    PolyJointRelabelExpectedRegretInvariant spec maxHorizon candidate := fun π σ index horizon
    hMin hLe =>
  (equiv.preserves_trace_expect (relabelPolyWorld σ (family.world index))
    (family.start index) (spec.regret index horizon) π).trans_le
    (hObs σ index horizon hMin hLe)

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
