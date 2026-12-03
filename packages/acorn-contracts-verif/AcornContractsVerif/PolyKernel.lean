module

public import AcornContracts.Poly
public import AcornContractsVerif.Kernel
public import AcornContractsVerif.WorldClass
public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace AcornVerif.PolyKernel
open Acorn Acorn.Poly AcornVerif.Kernel

variable {iface : PolyInterface}

structure PolyWorld (iface : PolyInterface) where
  State : Type
  step : State → PolyAction iface → State
  percept : State → PolyPercept iface

structure PolyAgent (iface : PolyInterface) where
  Memory : Type
  initial : Memory
  act : Memory → PolyPercept iface → PolyAction iface × Memory
  legal : ∀ memory percept, PolyAction.Legal percept.available (act memory percept).1

def PolyAgent.resume (agent : PolyAgent iface) (memory : agent.Memory) : PolyAgent iface where
  Memory := agent.Memory
  initial := memory
  act := agent.act
  legal := agent.legal

def interact (world : PolyWorld iface) (agent : PolyAgent iface)
    (pair : world.State × agent.Memory) : world.State × agent.Memory :=
  let stepped := agent.act pair.2 (world.percept pair.1)
  (world.step pair.1 stepped.1, stepped.2)

def loop (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State) :
    ℕ → world.State × agent.Memory
  | 0 => (start, agent.initial)
  | time + 1 => interact world agent (loop world agent start time)

def stateAt (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (time : ℕ) : world.State :=
  (loop world agent start time).1

def memoryAt (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (time : ℕ) : agent.Memory :=
  (loop world agent start time).2

def perceptAt (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (time : ℕ) : PolyPercept iface :=
  world.percept (stateAt world agent start time)

def actionAt (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (time : ℕ) : PolyAction iface :=
  (agent.act (memoryAt world agent start time) (perceptAt world agent start time)).1

theorem actionAt_legal (world : PolyWorld iface) (agent : PolyAgent iface)
    (start : world.State) (time : ℕ) :
    PolyAction.Legal (perceptAt world agent start time).available
      (actionAt world agent start time) :=
  agent.legal (memoryAt world agent start time) (perceptAt world agent start time)

def path (world : PolyWorld iface) (start : world.State) (actions : ℕ → PolyAction iface) :
    ℕ → world.State
  | 0 => start
  | time + 1 => world.step (path world start actions time) (actions time)

def driven (agent : PolyAgent iface) (percepts : ℕ → PolyPercept iface) : ℕ → agent.Memory
  | 0 => agent.initial
  | time + 1 => (agent.act (driven agent percepts time) (percepts time)).2

def response (agent : PolyAgent iface) (percepts : ℕ → PolyPercept iface) (time : ℕ) :
    PolyAction iface :=
  (agent.act (driven agent percepts time) (percepts time)).1

theorem memory_causal (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (time : ℕ) :
    memoryAt world agent start time =
      (List.range time).foldl
        (fun memory index => (agent.act memory (perceptAt world agent start index)).2)
        agent.initial := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [List.range_succ, List.foldl_append]
    exact congrArg
      (fun memory => (agent.act memory (perceptAt world agent start time)).2) ih

theorem stateAt_eq_path (world : PolyWorld iface) (agent : PolyAgent iface)
    (start : world.State) (time : ℕ) :
    stateAt world agent start time = path world start (actionAt world agent start) time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    exact congrArg (fun state => world.step state (actionAt world agent start time)) ih

theorem path_congr (world : PolyWorld iface) (start : world.State)
    (first second : ℕ → PolyAction iface) (time : ℕ)
    (agree : ∀ index, index < time → first index = second index) :
    path world start first time = path world start second time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    have earlier := ih (fun index before => agree index (Nat.lt_succ_of_lt before))
    have last := agree time (Nat.lt_succ_self time)
    exact (congrArg (fun state => world.step state (first time)) earlier).trans
      (congrArg (fun action => world.step (path world start second time) action) last)

theorem memoryAt_driven (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (time : ℕ) :
    memoryAt world agent start time = driven agent (perceptAt world agent start) time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change (agent.act (memoryAt world agent start time) (perceptAt world agent start time)).2 =
      (agent.act (driven agent (perceptAt world agent start) time)
        (perceptAt world agent start time)).2
    rw [ih]

theorem actionAt_response (world : PolyWorld iface) (agent : PolyAgent iface)
    (start : world.State) (time : ℕ) :
    actionAt world agent start time = response agent (perceptAt world agent start) time := by
  change (agent.act (memoryAt world agent start time) (perceptAt world agent start time)).1 = _
  rw [memoryAt_driven]
  rfl

theorem loop_add (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (first second : ℕ) :
    loop world agent start (first + second) =
      loop world (agent.resume (memoryAt world agent start first))
        (stateAt world agent start first) second := by
  induction second with
  | zero => rfl
  | succ second ih =>
    change interact world agent (loop world agent start (first + second)) =
      interact world (agent.resume (memoryAt world agent start first))
        (loop world (agent.resume (memoryAt world agent start first))
          (stateAt world agent start first) second)
    rw [ih]
    rfl

theorem memoryAt_add (world : PolyWorld iface) (agent : PolyAgent iface) (start : world.State)
    (first second : ℕ) :
    memoryAt world agent start (first + second) =
      memoryAt world (agent.resume (memoryAt world agent start first))
        (stateAt world agent start first) second :=
  congrArg Prod.snd (loop_add world agent start first second)

structure PolyWorldClass (iface : PolyInterface) where
  Index : Type
  world : Index → PolyWorld iface
  start : (index : Index) → (world index).State

def PolyWorld.ofKernel {fixed : Features.Interface} (world : Kernel.World fixed) :
    PolyWorld (PolyInterface.ofFixed fixed) where
  State := world.State
  step := world.step
  percept state := PolyPercept.ofFixed (world.percept state)

def PolyWorldClass.ofKernel {fixed : Features.Interface} (family : Kernel.WorldClass fixed) :
    PolyWorldClass (PolyInterface.ofFixed fixed) where
  Index := family.Index
  world index := PolyWorld.ofKernel (family.world index)
  start := family.start

def PolyAgent.toKernel {fixed : Features.Interface}
    (agent : PolyAgent (PolyInterface.ofFixed fixed)) : Kernel.Agent fixed where
  Memory := agent.Memory
  initial := agent.initial
  act memory percept := agent.act memory (PolyPercept.ofFixed percept)

theorem loop_ofKernel_toKernel {fixed : Features.Interface} (world : Kernel.World fixed)
    (agent : PolyAgent (PolyInterface.ofFixed fixed)) (start : world.State) (time : ℕ) :
    loop (PolyWorld.ofKernel world) agent start time =
      Kernel.loop world agent.toKernel start time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change interact (PolyWorld.ofKernel world) agent
        (loop (PolyWorld.ofKernel world) agent start time) =
      Kernel.interact world agent.toKernel (Kernel.loop world agent.toKernel start time)
    rw [ih]
    rfl

theorem stateAt_ofKernel_toKernel {fixed : Features.Interface} (world : Kernel.World fixed)
    (agent : PolyAgent (PolyInterface.ofFixed fixed)) (start : world.State) (time : ℕ) :
    stateAt (PolyWorld.ofKernel world) agent start time =
      Kernel.stateAt world agent.toKernel start time :=
  congrArg Prod.fst (loop_ofKernel_toKernel world agent start time)

theorem actionAt_ofKernel_toKernel {fixed : Features.Interface} (world : Kernel.World fixed)
    (agent : PolyAgent (PolyInterface.ofFixed fixed)) (start : world.State) (time : ℕ) :
    actionAt (PolyWorld.ofKernel world) agent start time =
      Kernel.actionAt world agent.toKernel start time := by
  unfold actionAt Kernel.actionAt memoryAt perceptAt stateAt
    Kernel.memoryAt Kernel.perceptAt Kernel.stateAt
  rw [loop_ofKernel_toKernel]
  rfl

def PolyAgent.ofKernelWith {fixed : Features.Interface} (agent : Kernel.Agent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed) :
    PolyAgent (PolyInterface.ofFixed fixed) where
  Memory := agent.Memory
  initial := agent.initial
  act memory percept :=
    let res := agent.act memory (retract percept)
    (if percept.available.allowed[res.1] = true then res.1
      else percept.available.firstLegal, res.2)
  legal memory percept := by
    dsimp only [PolyAction.Legal]
    by_cases h : percept.available.allowed[(agent.act memory (retract percept)).1] = true
    · simp only [h, ↓reduceIte]
      exact h
    · simp only [h]
      exact percept.available.firstLegal_allowed

theorem loop_ofKernel_ofKernelWith {fixed : Features.Interface} (world : Kernel.World fixed)
    (agent : Kernel.Agent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    (exact : ∀ state, retract (PolyPercept.ofFixed (world.percept state)) = world.percept state)
    (start : world.State) (time : ℕ) :
    loop (PolyWorld.ofKernel world) (PolyAgent.ofKernelWith agent retract) start time =
      Kernel.loop world agent start time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change interact (PolyWorld.ofKernel world) (PolyAgent.ofKernelWith agent retract)
        (loop (PolyWorld.ofKernel world) (PolyAgent.ofKernelWith agent retract) start time) =
      Kernel.interact world agent (Kernel.loop world agent start time)
    rw [ih]
    generalize Kernel.loop world agent start time = pair
    have hAll :
        (ActionMask.all fixed.actions).allowed[(agent.act pair.2 (world.percept pair.1)).1] =
          true := ActionMask.all_legal (iface := PolyInterface.ofFixed fixed) _
    simp only [interact, Kernel.interact, PolyWorld.ofKernel, PolyAgent.ofKernelWith,
      exact pair.1]
    change (world.step pair.1 (if (ActionMask.all fixed.actions).allowed[(agent.act pair.2
      (world.percept pair.1)).1] = true then (agent.act pair.2 (world.percept pair.1)).1
      else (ActionMask.all fixed.actions).firstLegal),
      (agent.act pair.2 (world.percept pair.1)).2) = _
    simp only [hAll, ↓reduceIte]

theorem stateAt_ofKernel_ofKernelWith {fixed : Features.Interface} (world : Kernel.World fixed)
    (agent : Kernel.Agent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    (exact : ∀ state, retract (PolyPercept.ofFixed (world.percept state)) = world.percept state)
    (start : world.State) (time : ℕ) :
    stateAt (PolyWorld.ofKernel world) (PolyAgent.ofKernelWith agent retract) start time =
      Kernel.stateAt world agent start time :=
  congrArg Prod.fst (loop_ofKernel_ofKernelWith world agent retract exact start time)

theorem actionAt_ofKernel_ofKernelWith {fixed : Features.Interface} (world : Kernel.World fixed)
    (agent : Kernel.Agent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    (exact : ∀ state, retract (PolyPercept.ofFixed (world.percept state)) = world.percept state)
    (start : world.State) (time : ℕ) :
    actionAt (PolyWorld.ofKernel world) (PolyAgent.ofKernelWith agent retract) start time =
      Kernel.actionAt world agent start time := by
  unfold actionAt Kernel.actionAt memoryAt perceptAt stateAt
    Kernel.memoryAt Kernel.perceptAt Kernel.stateAt
  rw [loop_ofKernel_ofKernelWith world agent retract exact start time]
  generalize Kernel.loop world agent start time = pair
  have hAll :
      (ActionMask.all fixed.actions).allowed[(agent.act pair.2 (world.percept pair.1)).1] =
        true := ActionMask.all_legal (iface := PolyInterface.ofFixed fixed) _
  simp only [PolyWorld.ofKernel, PolyAgent.ofKernelWith, exact pair.1]
  change (if (ActionMask.all fixed.actions).allowed[(agent.act pair.2
    (world.percept pair.1)).1] = true then (agent.act pair.2 (world.percept pair.1)).1
    else (ActionMask.all fixed.actions).firstLegal) = _
  simp only [hAll, ↓reduceIte]

end AcornVerif.PolyKernel
