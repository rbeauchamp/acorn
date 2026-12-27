module

public import AcornContractsVerif.Capacity
public import AcornVerif.V2.AgentV2Core

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityMemory

open Acorn Acorn.Checkpoint Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.V2.Agent
open AcornVerif.Kernel
open AcornVerif.V2.AgentV2Core

def byteListCode : List UInt8 → Nat
  | [] => 1
  | b :: rest => b.toNat + 256 * byteListCode rest

theorem byteListCode_pos : ∀ xs : List UInt8, 0 < byteListCode xs
  | [] => Nat.one_pos
  | _ :: rest => by
    have h := byteListCode_pos rest
    simp only [byteListCode]
    omega

theorem byteListCode_injective :
    ∀ xs ys : List UInt8, byteListCode xs = byteListCode ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: rest, h => by
    have hp := byteListCode_pos rest
    simp only [byteListCode] at h
    omega
  | _ :: rest, [], h => by
    have hp := byteListCode_pos rest
    simp only [byteListCode] at h
    omega
  | x :: xs, y :: ys, h => by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simp only [byteListCode] at h
    have hxy : x.toNat = y.toNat := by omega
    have hrest : byteListCode xs = byteListCode ys := by omega
    rw [UInt8.toNat_inj.mp hxy, byteListCode_injective xs ys hrest]

theorem byteListCode_lt : ∀ xs : List UInt8, byteListCode xs < 256 ^ (xs.length + 1)
  | [] => by decide
  | b :: rest => by
    have ih := byteListCode_lt rest
    have hb := b.toNat_lt
    simp only [byteListCode, List.length_cons]
    rw [Nat.pow_succ]
    omega

theorem byteListCode_lt_two_pow (B : Nat) (xs : List UInt8) (hLen : xs.length ≤ B) :
    byteListCode xs < 2 ^ (8 * (B + 1)) := by
  calc byteListCode xs
      < 256 ^ (xs.length + 1) := byteListCode_lt xs
    _ ≤ 256 ^ (B + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hLen)
    _ = 2 ^ (8 * (B + 1)) := (Nat.pow_mul 2 8 (B + 1)).symm

def v2StateMaxBytes (cfg : AgentConfig) : Nat :=
  (stateFormat_boundedExact cfg).bounds.maxBytes

def v2StateBits (cfg : AgentConfig) : Nat :=
  8 * (v2StateMaxBytes cfg + 1)

theorem v2State_encode_injective (cfg : AgentConfig) {s₁ s₂ : State cfg}
    (h : (stateFormat cfg).encode s₁ = (stateFormat cfg).encode s₂) : s₁ = s₂ := by
  have h1 := (stateFormat_boundedExact cfg).exact.lawful s₁ []
  have h2 := (stateFormat_boundedExact cfg).exact.lawful s₂ []
  rw [h, h2] at h1
  exact (congrArg Prod.fst (Option.some.inj h1)).symm

def v2StateEmbedding (cfg : AgentConfig) : State cfg ↪ Fin (2 ^ v2StateBits cfg) where
  toFun s :=
    ⟨byteListCode ((stateFormat cfg).encode s),
      byteListCode_lt_two_pow (v2StateMaxBytes cfg) ((stateFormat cfg).encode s)
        ((stateFormat_boundedExact cfg).encodedBounded s)⟩
  inj' _ _ h :=
    v2State_encode_injective cfg (byteListCode_injective _ _ (Fin.mk.inj h))

theorem v2StateBits_ge_eight (cfg : AgentConfig) : 8 ≤ v2StateBits cfg := by
  unfold v2StateBits
  omega

theorem v2StateBits_ge_ten (cfg : AgentConfig)
    (hPos : 1 ≤ v2StateMaxBytes cfg) : 10 ≤ v2StateBits cfg := by
  unfold v2StateBits
  omega

def StreamMemoryWithin {Obs Act : Type} (bits : Nat)
    (A : AcornVerif.Intent.WorldInterface.Agent Obs Act) : Prop :=
  Nonempty (A.Memory ↪ Fin (2 ^ bits))

theorem v2State_streamMemoryWithin {Obs Act : Type} (cfg : AgentConfig)
    (A : AcornVerif.Intent.WorldInterface.Agent Obs Act) (hMem : A.Memory = State cfg) :
    StreamMemoryWithin (v2StateBits cfg) A :=
  ⟨(Equiv.cast hMem).toEmbedding.trans (v2StateEmbedding cfg)⟩

private theorem streamMemoryWithin_of_bits_ge_eight {Obs Act : Type} (bits : Nat)
    (hBits : 8 ≤ bits) (A : AcornVerif.Intent.WorldInterface.Agent Obs Act)
    (n : Nat) (hN : n ≤ 2 ^ 8) (emb : A.Memory ↪ Fin n) :
    StreamMemoryWithin bits A := by
  have hPow : n ≤ 2 ^ bits := hN.trans (Nat.pow_le_pow_right (by decide) hBits)
  exact Nonempty.intro (emb.trans (Function.Embedding.mk
    (fun x : Fin n => (⟨x.val, Nat.lt_of_lt_of_le x.isLt hPow⟩ : Fin (2 ^ bits)))
    (fun _ _ h => Fin.ext (Fin.mk.inj h))))

theorem streamMemoryWithin_of_le_pow_eight {Obs Act : Type} (cfg : AgentConfig)
    (A : AcornVerif.Intent.WorldInterface.Agent Obs Act)
    (n : Nat) (hN : n ≤ 2 ^ 8) (emb : A.Memory ↪ Fin n) :
    StreamMemoryWithin (v2StateBits cfg) A :=
  streamMemoryWithin_of_bits_ge_eight (v2StateBits cfg) (v2StateBits_ge_eight cfg) A n hN emb

def v2StepWorkBound (w : WireInterface) : Nat :=
  (v2WireFactory.envelope w).maxStepWorkUnits.toNat

theorem v2StepWorkBound_ge (w : WireInterface) : 4096 ≤ v2StepWorkBound w := by
  unfold v2StepWorkBound
  rw [v2Envelope_maxStepWorkUnits_eq w]
  unfold v2StepUnitWorkBound
  omega

theorem v2StateBits_lt_pow36 (cfg : AgentConfig) : v2StateBits cfg + 1 < 2 ^ 36 := by
  have hMax := stateMaxBytes_lt_pow32 cfg
  unfold v2StateBits v2StateMaxBytes
  omega

def v2ResourceBudget (w : WireInterface) : ResourceBudget where
  mutableBits := v2StateBits (AgentConfig.forWire w)
  staticBits := 80
  workPerStep := v2StepWorkBound w

def tenDoorPolyInterface : PolyInterface :=
  ⟨⟨10, by decide⟩, 0, 0, 0⟩

def tenDoorWireInterface : WireInterface :=
  ⟨tenDoorPolyInterface, by decide, by decide, by decide, by decide⟩

abbrev tenDoorCfg : AgentConfig :=
  AgentConfig.forWire tenDoorWireInterface

def tenDoorEmptyObs : StructuredObs 0 0 where
  tokens := []
  tokensBounded := Nat.zero_le 0
  scalars := Vector.replicate 0 ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate 0 false

def tenDoorPolyPercept (reward : Binary32) : PolyPercept tenDoorPolyInterface where
  obs := tenDoorEmptyObs
  available := ActionMask.all tenDoorPolyInterface.maxActions
  reward := reward
  signals := Vector.replicate 0 Binary32.zero

def tenDoorKernelInterface : Interface where
  symbols := ⟨1, by decide, by decide⟩
  signals := []
  actions := ⟨10, by decide⟩
  words := 0
  feedback := 0
  timing := .synchronized

def mkTenDoorPercept (achieved : Bool) (reward : Binary32) :
    Percept tenDoorKernelInterface where
  frame :=
    { words := []
      bounded := Nat.zero_le 0
      clear := fun _ h => nomatch h
      symbols := Vector.replicate 1 0
      signals := .nil
      potentials := Vector.replicate Acorn.FeatureConstants.skillCount false
      achieved := achieved }
  reward := reward

def tenDoorQuietPercept : Percept tenDoorKernelInterface :=
  mkTenDoorPercept false Binary32.zero

def tenDoorHitPercept : Percept tenDoorKernelInterface :=
  mkTenDoorPercept true Binary32.one

def tenDoorKernelPay (p : Percept tenDoorKernelInterface) : ℚ :=
  if p.frame.achieved then 1 else 0

theorem tenDoorKernelPay_quiet : tenDoorKernelPay tenDoorQuietPercept = 0 := rfl

theorem tenDoorKernelPay_hit : tenDoorKernelPay tenDoorHitPercept = 1 := rfl

def v2TenDoorKernelAgent (seed : UInt64) : Kernel.Agent tenDoorKernelInterface where
  Memory := WireState tenDoorWireInterface
  initial := v2WireFactory.init tenDoorWireInterface seed
  act m p :=
    v2WireFactory.step tenDoorWireInterface m (tenDoorPolyPercept p.reward)

private theorem v2State_kernelMemoryWithin {iface : Interface} (cfg : AgentConfig)
    (A : Kernel.Agent iface) (hMem : A.Memory = State cfg) :
    MemoryWithin A (v2StateBits cfg) :=
  ⟨(Equiv.cast hMem).toEmbedding.trans (v2StateEmbedding cfg)⟩

theorem v2TenDoorKernelAgent_memoryWithin (seed : UInt64) :
    MemoryWithin (v2TenDoorKernelAgent seed) (v2StateBits tenDoorCfg) :=
  v2State_kernelMemoryWithin tenDoorCfg (v2TenDoorKernelAgent seed) rfl

private theorem v2StateMaxBytes_pos (cfg : AgentConfig) : 1 ≤ v2StateMaxBytes cfg := by
  have hCore : 1 ≤ (Acorn.Or3.csluOr2Or3StateFormat_boundedExact cfg.wire).bounds.maxBytes := by
    rw [Acorn.Or3.csluOr2Or3StateFormat_maxBytes_eq cfg.wire]
    unfold Acorn.Or3.csluOr2Or3MaxPayloadBytes Acorn.Cslu.csluMaxPayloadBytes
    omega
  have hEq : v2StateMaxBytes cfg =
      (Acorn.Or3.csluOr2Or3StateFormat_boundedExact cfg.wire).bounds.maxBytes +
        (stateSeamFormat_boundedExact cfg).bounds.maxBytes := rfl
  omega

theorem tenDoorCfg_stateMaxBytes_pos : 1 ≤ v2StateMaxBytes tenDoorCfg :=
  v2StateMaxBytes_pos tenDoorCfg

theorem tenDoorCfg_stateBits_ge_ten : 10 ≤ v2StateBits tenDoorCfg :=
  v2StateBits_ge_ten tenDoorCfg tenDoorCfg_stateMaxBytes_pos

structure SlotCodeSpec (interface : Interface) (length N : Nat) where
  lengthPos : 1 ≤ length
  nGeTwo : 2 ≤ N
  quiet : Percept interface
  hit : Percept interface
  isHit : Percept interface → Bool
  isHit_quiet : isHit quiet = false
  isHit_hit : isHit hit = true
  State : Type
  start : State
  stepFn : State → Act interface → State
  timeOf : State → Nat
  timeOf_start : timeOf start = 0
  timeOf_step : ∀ s a, timeOf (stepFn s a) = timeOf s + 1
  codeOf : State → Fin N
  codeAct : Fin N → Nat → Act interface
  codeAct_hits : ∀ c : Fin N,
    codeOf (path ⟨State, stepFn, fun _ => quiet⟩ start (codeAct c) length) = c

namespace SlotCodeSpec

variable {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)

abbrev refWorld : Kernel.World interface where
  State := spec.State
  step := spec.stepFn
  percept := fun _ => spec.quiet

abbrev memberWorld (target : Fin N) : Kernel.World interface where
  State := spec.State
  step := spec.stepFn
  percept := fun s =>
    if spec.timeOf s = length ∧ spec.codeOf s = target then spec.hit else spec.quiet

abbrev worldClass : WorldClass interface where
  Index := Fin N
  world := spec.memberWorld
  start := fun _ => spec.start

def goals : spec.worldClass.Goals :=
  fun target => ⟨fun s => spec.timeOf s = length ∧ spec.codeOf s = target, length⟩

def pay (p : Percept interface) : ℚ :=
  if spec.isHit p then 1 else 0

theorem path_member_eq_ref (target : Fin N) (actions : Nat → Act interface) :
    ∀ t, path (spec.memberWorld target) spec.start actions t =
      path spec.refWorld spec.start actions t
  | 0 => rfl
  | t + 1 => congrArg (fun s => spec.stepFn s (actions t))
      (path_member_eq_ref target actions t)

theorem path_timeOf (actions : Nat → Act interface) :
    ∀ t, spec.timeOf (path spec.refWorld spec.start actions t) = t
  | 0 => spec.timeOf_start
  | t + 1 => by
    change spec.timeOf (spec.stepFn (path spec.refWorld spec.start actions t) (actions t)) = t + 1
    rw [spec.timeOf_step, path_timeOf actions t]

theorem conceals : Conceals spec.worldClass spec.goals spec.refWorld spec.start := by
  intro target actions t hUnmet
  change (if spec.timeOf (path (spec.memberWorld target) spec.start actions t) = length ∧
      spec.codeOf (path (spec.memberWorld target) spec.start actions t) = target
    then spec.hit else spec.quiet) = spec.quiet
  by_cases hHit : spec.timeOf (path (spec.memberWorld target) spec.start actions t) = length ∧
      spec.codeOf (path (spec.memberWorld target) spec.start actions t) = target
  · exfalso
    have ht : t = length := by
      rw [spec.path_member_eq_ref, spec.path_timeOf] at hHit
      exact hHit.1
    exact hUnmet t (by have := spec.lengthPos; omega) le_rfl hHit
  · rw [ite_eq_right hHit]

theorem covered : Covered spec.worldClass (visitGoals spec.goals length) 1 := by
  intro actions solved hEach
  refine Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ => ?_
  obtain ⟨t₁, _, _, hTime₁, hCode₁⟩ := hEach c₁ h₁
  obtain ⟨t₂, _, _, hTime₂, hCode₂⟩ := hEach c₂ h₂
  change spec.timeOf (path (spec.memberWorld c₁) spec.start actions t₁) = length at hTime₁
  change spec.codeOf (path (spec.memberWorld c₁) spec.start actions t₁) = c₁ at hCode₁
  change spec.timeOf (path (spec.memberWorld c₂) spec.start actions t₂) = length at hTime₂
  change spec.codeOf (path (spec.memberWorld c₂) spec.start actions t₂) = c₂ at hCode₂
  rw [spec.path_member_eq_ref, spec.path_timeOf] at hTime₁ hTime₂
  rw [spec.path_member_eq_ref] at hCode₁ hCode₂
  subst hTime₁; subst hTime₂
  exact hCode₁.symm.trans hCode₂

theorem feasible (target : Fin N) :
    Feasible (visitGoals spec.goals length target) (spec.worldClass.start target) := by
  refine ⟨spec.codeAct target, length, spec.lengthPos, le_rfl, ?_⟩
  change spec.timeOf (path (spec.memberWorld target) spec.start (spec.codeAct target) length) =
      length ∧
    spec.codeOf (path (spec.memberWorld target) spec.start (spec.codeAct target) length) = target
  rw [spec.path_member_eq_ref]
  exact ⟨spec.path_timeOf _ length, spec.codeAct_hits target⟩

theorem distinct : DistinctMembers spec.worldClass spec.goals length Finset.univ := by
  intro i _ j _ hne
  refine ⟨spec.codeAct i, length, .inl ⟨spec.lengthPos, le_rfl, fun hiff => hne ?_⟩⟩
  have hi : (spec.goals i).satisfied
      (path (spec.memberWorld i) spec.start (spec.codeAct i) length) := by
    change spec.timeOf (path (spec.memberWorld i) spec.start (spec.codeAct i) length) = length ∧
      spec.codeOf (path (spec.memberWorld i) spec.start (spec.codeAct i) length) = i
    rw [spec.path_member_eq_ref]
    exact ⟨spec.path_timeOf _ length, spec.codeAct_hits i⟩
  have hj := hiff.mp hi
  change spec.timeOf (path (spec.memberWorld j) spec.start (spec.codeAct i) length) = length ∧
    spec.codeOf (path (spec.memberWorld j) spec.start (spec.codeAct i) length) = j at hj
  rw [spec.path_member_eq_ref] at hj
  exact (spec.codeAct_hits i).symm.trans hj.2

def smallShareConcealed (denom : Nat) (hDen : 2 ≤ denom) (hWide : denom ≤ N) :
    SmallShareConcealedClass spec.worldClass spec.goals length 1 denom where
  reference := spec.refWorld
  origin := spec.start
  conceals := spec.conceals
  covered := spec.covered
  feasible := spec.feasible
  members := Finset.univ
  distinct := spec.distinct
  large := by rw [Finset.card_univ, Fintype.card_fin]; omega
  smallShare := by
    refine ⟨hDen, ?_, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]; omega
    · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one]; exact hWide

def feasibleBeyondCapacity (bits margin : Nat) :
    FeasibleBeyondCapacity spec.worldClass spec.goals length (bits + margin) bits margin where
  reference := spec.refWorld
  origin := spec.start
  conceals := spec.conceals
  cover := 1
  covered := spec.covered
  members := Finset.univ
  distinct := spec.distinct
  beyond := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.one_pow, Nat.mul_one]
    calc 2 ^ (bits + margin)
        < 2 ^ (bits + margin + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      _ ≤ N ^ (bits + margin + 1) := Nat.pow_le_pow_left spec.nGeTwo _
  feasible := fun c _ => spec.feasible c

end SlotCodeSpec

def tenDoorSlotSpec : SlotCodeSpec tenDoorKernelInterface 1 10 where
  lengthPos := le_rfl
  nGeTwo := by decide
  quiet := tenDoorQuietPercept
  hit := tenDoorHitPercept
  isHit := fun p => p.frame.achieved
  isHit_quiet := rfl
  isHit_hit := rfl
  State := Nat × Fin 10
  start := (0, ⟨0, by decide⟩)
  stepFn := fun s a => (s.1 + 1, a)
  timeOf := Prod.fst
  timeOf_start := rfl
  timeOf_step := fun _ _ => rfl
  codeOf := Prod.snd
  codeAct := fun c _ => c
  codeAct_hits := fun _ => rfl

def tenDoorKernelClass : WorldClass tenDoorKernelInterface :=
  tenDoorSlotSpec.worldClass

def tenDoorKernelGoals : tenDoorKernelClass.Goals :=
  tenDoorSlotSpec.goals

def tenDoorKernel_smallShare10 :
    ConcealedClass10 tenDoorKernelClass tenDoorKernelGoals 1 1 :=
  tenDoorSlotSpec.smallShareConcealed defaultShareDenom (by decide) (by decide)

def tenDoorKernel_beyondCapacity (margin : Nat) :
    FeasibleBeyondCapacity tenDoorKernelClass tenDoorKernelGoals 1
      (v2StateBits tenDoorCfg + margin) (v2StateBits tenDoorCfg) margin :=
  tenDoorSlotSpec.feasibleBeyondCapacity (v2StateBits tenDoorCfg) margin

theorem v2WireFactory_tenDoor_beyondCapacity_unsolved (seed : UInt64) (margin cycle : Nat) :
    ∃ assignment : Fin (v2StateBits tenDoorCfg + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (tenDoorKernel_beyondCapacity margin).members) ∧
        ¬ ∀ slot, SolvesSlot tenDoorKernelClass tenDoorKernelGoals 1
          (v2StateBits tenDoorCfg + margin) assignment (v2TenDoorKernelAgent seed) cycle slot :=
  (tenDoorKernel_beyondCapacity margin).toBeyondCapacity.unsolved
    (v2TenDoorKernelAgent seed) (v2TenDoorKernelAgent_memoryWithin seed) cycle

theorem v2WireFactory_tenDoor_beyondCapacity_solved_bound (seed : UInt64) (margin cycle : Nat)
    (solved : Finset (Fin (v2StateBits tenDoorCfg + margin + 1) → Fin 10))
    (each : ∀ assignment ∈ solved, ∀ slot,
      SolvesSlot tenDoorKernelClass tenDoorKernelGoals 1
        (v2StateBits tenDoorCfg + margin) assignment (v2TenDoorKernelAgent seed) cycle slot) :
    solved.card ≤ 2 ^ (v2StateBits tenDoorCfg) * 1 ^ (v2StateBits tenDoorCfg + margin + 1) ∧
      2 ^ margin * solved.card < 10 ^ (v2StateBits tenDoorCfg + margin + 1) := by
  have hB := (tenDoorKernel_beyondCapacity margin).toBeyondCapacity.solved_bound
    (v2TenDoorKernelAgent seed) (v2TenDoorKernelAgent_memoryWithin seed) cycle solved each
  have hCard : (tenDoorKernel_beyondCapacity margin).members.card = 10 := by
    change (Finset.univ : Finset (Fin 10)).card = 10
    exact Fintype.card_fin 10
  have hCov : (tenDoorKernel_beyondCapacity margin).cover = 1 := rfl
  rw [hCard, hCov] at hB
  exact hB


end AcornVerif.V2.AgentV2CapacityMemory
