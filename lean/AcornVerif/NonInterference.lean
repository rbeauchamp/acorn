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

def permutePolyPercept {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (percept : PolyPercept iface) :
    PolyPercept iface where
  obs := percept.obs
  available := permuteActionMask π percept.available
  reward := percept.reward
  signals := percept.signals

def permutePolyWorld {iface : PolyInterface}
    (π : ActionPerm iface.maxActions.word.toNat) (world : PolyWorld iface) :
    PolyWorld iface where
  State := world.State
  step state action := world.step state (π.invFun action)
  percept state := permutePolyPercept π (world.percept state)

def PermInvariantGoal {Seed : Type} {iface : Interface}
    (world : Kernel.World iface) (start : world.State)
    (goal : (ℕ → world.State) → Prop) (seeded : Seed → Kernel.Agent iface) : Prop :=
  ∀ (π : ActionPerm iface.actions.word.toNat) (seed : Seed),
    goal (Kernel.stateAt (permuteWorld π world) (seeded seed) start)

def SeededActionEquivariant {Seed : Type} {iface : Interface}
    (seeded : Seed → Kernel.Agent iface) : Prop :=
  ∀ π : ActionPerm iface.actions.word.toNat,
    ∃ ρ : SeedBijection Seed, ∀ (seed : Seed) (world : Kernel.World iface)
      (start : world.State) (time : ℕ),
      Kernel.stateAt (permuteWorld π world) (seeded (ρ.toFun seed)) start time =
        Kernel.stateAt world (seeded seed) start time ∧
      Kernel.actionAt (permuteWorld π world) (seeded (ρ.toFun seed)) start time =
        π.toFun (Kernel.actionAt world (seeded seed) start time)

theorem SeededActionEquivariant.preserves_allSeed_goal {Seed : Type} {iface : Interface}
    {seeded : Seed → Kernel.Agent iface} (equiv : SeededActionEquivariant seeded)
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

theorem SeededActionEquivariant.preserves_fintype_sum {Seed : Type} [Fintype Seed]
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

def PolyPermInvariantGoal {Seed : Type} {iface : PolyInterface}
    (world : PolyWorld iface) (start : world.State)
    (goal : (ℕ → world.State) → Prop) (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ (π : ActionPerm iface.maxActions.word.toNat) (seed : Seed),
    goal (PolyKernel.stateAt (permutePolyWorld π world) (seeded seed) start)

def PolySeededActionEquivariant {Seed : Type} {iface : PolyInterface}
    (seeded : Seed → PolyAgent iface) : Prop :=
  ∀ π : ActionPerm iface.maxActions.word.toNat,
    ∃ ρ : SeedBijection Seed, ∀ (seed : Seed) (world : PolyWorld iface)
      (start : world.State) (time : ℕ),
      PolyKernel.stateAt (permutePolyWorld π world) (seeded (ρ.toFun seed)) start time =
        PolyKernel.stateAt world (seeded seed) start time ∧
      PolyKernel.actionAt (permutePolyWorld π world) (seeded (ρ.toFun seed)) start time =
        π.toFun (PolyKernel.actionAt world (seeded seed) start time)

theorem PolySeededActionEquivariant.preserves_allSeed_goal {Seed : Type} {iface : PolyInterface}
    {seeded : Seed → PolyAgent iface} (equiv : PolySeededActionEquivariant seeded)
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
  have hBij : ∀ x y : Fin 2, π.toFun x = π.toFun y → x = y := by
    intro x y hEq
    have := congrArg π.invFun hEq
    rwa [π.left_inv, π.left_inv] at this
  have hNe : π.toFun ⟨0, by decide⟩ ≠ π.toFun ⟨1, by decide⟩ :=
    fun hEq => absurd (hBij _ _ hEq) (by decide)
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

def ObsRelabelInvariant {Seed : Type} {iface : Interface}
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

end AcornVerif.NonInterference
