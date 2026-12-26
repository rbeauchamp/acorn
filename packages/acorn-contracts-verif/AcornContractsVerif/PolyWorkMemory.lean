module

public import AcornContractsVerif.PolyWork

@[expose] public section

namespace AcornVerif.PolyWorkMemory
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Targets.TrackBRung AcornVerif.PolyWork

structure Gate1Op where
  onFalse : Bool
  onTrue : Bool
  deriving DecidableEq

def Gate1Op.apply (op : Gate1Op) (b : Bool) : Bool :=
  if b then op.onTrue else op.onFalse

def Gate1Op.id : Gate1Op := ⟨false, true⟩

def Gate1Op.not : Gate1Op := ⟨true, false⟩

structure Gate2Op where
  onFF : Bool
  onFT : Bool
  onTF : Bool
  onTT : Bool
  deriving DecidableEq

def Gate2Op.apply (op : Gate2Op) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.onFF
  | false, true => op.onFT
  | true, false => op.onTF
  | true, true => op.onTT

def Gate2Op.xor : Gate2Op := ⟨false, true, true, false⟩

def Gate2Op.and : Gate2Op := ⟨false, false, false, true⟩

def Gate2Op.or : Gate2Op := ⟨false, true, true, true⟩

theorem Gate2Op.xor_apply (a b : Bool) : Gate2Op.xor.apply a b = Bool.xor a b := by
  cases a <;> cases b <;> rfl

theorem Gate2Op.and_apply (a b : Bool) : Gate2Op.and.apply a b = (a && b) := by
  cases a <;> cases b <;> rfl

def updateBit {m : Nat} {α : Type} (f : Fin m → α) (addr : Fin m) (v : α) : Fin m → α :=
  fun i => if i = addr then v else f i

theorem updateBit_same {m : Nat} {α : Type} (f : Fin m → α) (addr : Fin m) (v : α) :
    updateBit f addr v addr = v := by
  simp [updateBit]

theorem updateBit_ne {m : Nat} {α : Type} (f : Fin m → α) {addr i : Fin m} (v : α)
    (hNe : i ≠ addr) : updateBit f addr v i = f i := by
  simp [updateBit, hNe]

private theorem snocWire_castSucc_local {α : Type} {n : Nat} (env : Fin n → α) (v : α) (i : Fin n) :
    snocWire env v i.castSucc = env i := by
  simp [snocWire, i.isLt]

private theorem snocWire_last_local {α : Type} {n : Nat} (env : Fin n → α) (v : α) :
    snocWire env v (Fin.last n) = v := by
  simp [snocWire]

private theorem legalizeAction_all_local {iface : PolyInterface} (a : PolyAction iface) :
    legalizeAction (ActionMask.all iface.maxActions) a = a := by
  unfold legalizeAction
  have hAll : (ActionMask.all iface.maxActions).allowed[a] = true := ActionMask.all_legal a
  simp only [hAll, ↓reduceIte]

def padBits (width : Nat) (bits : List Bool) : List Bool :=
  bits ++ List.replicate (width - bits.length) false

theorem padBits_length {width : Nat} {bits : List Bool} (hLe : bits.length ≤ width) :
    (padBits width bits).length = width := by
  simp only [padBits, List.length_append, List.length_replicate]
  omega

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

theorem bitsToNat_lt : ∀ bits : List Bool, bitsToNat bits < 2 ^ bits.length
  | [] => by decide
  | b :: rest => by
    have ih := bitsToNat_lt rest
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem bitsToNat_injective_of_length_eq : ∀ {xs ys : List Bool},
    xs.length = ys.length → bitsToNat xs = bitsToNat ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => by simp at hLen
  | _ :: _, [], hLen, _ => by simp at hLen
  | a :: xs, b :: ys, hLen, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    unfold bitsToNat at hEq
    have hHead : a = b := by
      cases a <;> cases b <;> simp at hEq <;> first | rfl | omega
    subst hHead
    have hTail : bitsToNat xs = bitsToNat ys := by
      cases a <;> simp at hEq <;> omega
    exact congrArg (List.cons a) (bitsToNat_injective_of_length_eq hLen hTail)

def bitVecToNat : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, v => (if v 0 then 1 else 0) + 2 * bitVecToNat m (fun i => v i.succ)

def natToBitVec : (m : Nat) → Nat → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, n => Fin.cons (n % 2 == 1) (natToBitVec m (n / 2))

theorem bitVecToNat_lt : ∀ (m : Nat) (v : Fin m → Bool), bitVecToNat m v < 2 ^ m
  | 0, _ => by simp [bitVecToNat]
  | m + 1, v => by
    have ih := bitVecToNat_lt m (fun i => v i.succ)
    simp only [bitVecToNat, Nat.pow_succ]
    cases v 0 <;> simp <;> omega

theorem natToBitVec_bitVecToNat : ∀ (m : Nat) (v : Fin m → Bool),
    natToBitVec m (bitVecToNat m v) = v
  | 0, v => funext fun i => Fin.elim0 i
  | m + 1, v => by
    funext i
    have hDiv : bitVecToNat (m + 1) v / 2 = bitVecToNat m (fun j => v j.succ) := by
      simp only [bitVecToNat]
      cases v 0
      · simp
      · simp; omega
    have hMod : (bitVecToNat (m + 1) v % 2 == 1) = v 0 := by
      simp only [bitVecToNat]
      cases v 0 <;> simp
    cases i using Fin.cases with
    | zero =>
      simp only [natToBitVec, Fin.cons_zero, hMod]
    | succ j =>
      simp only [natToBitVec, Fin.cons_succ, hDiv]
      exact congrFun (natToBitVec_bitVecToNat m (fun k => v k.succ)) j

theorem bitVecToNat_natToBitVec : ∀ (m : Nat) (n : Nat), n < 2 ^ m →
    bitVecToNat m (natToBitVec m n) = n
  | 0, n, hLt => by
    have : n < 1 := hLt
    simp only [bitVecToNat]
    omega
  | m + 1, n, hLt => by
    have hHalf : n / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hLt
      omega
    have ih := bitVecToNat_natToBitVec m (n / 2) hHalf
    simp only [bitVecToNat, natToBitVec, Fin.cons_zero, Fin.cons_succ]
    rw [ih]
    by_cases hOdd : n % 2 = 1
    · simp only [hOdd, beq_self_eq_true, ↓reduceIte]
      omega
    · have hEven : n % 2 = 0 := by omega
      simp only [hEven, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      omega

def bitVecEquivFin (m : Nat) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun v := ⟨bitVecToNat m v, bitVecToNat_lt m v⟩
  invFun k := natToBitVec m k.val
  left_inv v := natToBitVec_bitVecToNat m v
  right_inv k := Fin.ext (bitVecToNat_natToBitVec m k.val k.isLt)

def bytesForBits (m : Nat) : Nat := (m + 7) / 8

theorem two_pow_le_256_pow_bytesForBits (m : Nat) :
    2 ^ m ≤ 256 ^ bytesForBits m := by
  rw [← two_pow_eight_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold bytesForBits; omega)

def bitVecExactCodec (m : Nat) : ExactCodec (Fin m → Bool) Unit :=
  ExactCodec.mapEquiv
    (finExactCodec (bytesForBits m) (2 ^ m) (two_pow_le_256_pow_bytesForBits m))
    (bitVecEquivFin m).symm

def encodeNatBits (n : Nat) : List Bool :=
  if h : n = 0 then
    [false]
  else
    true :: (n % 2 == 1) :: encodeNatBits (n / 2)
termination_by n
decreasing_by omega

def decodeNatBits : List Bool → Option (Nat × List Bool)
  | false :: rest => some (0, rest)
  | true :: b :: rest =>
    match decodeNatBits rest with
    | some (q, rem) => some (2 * q + (if b then 1 else 0), rem)
    | none => none
  | _ => none

theorem decodeNatBits_encodeNatBits (n : Nat) (rest : List Bool) :
    decodeNatBits (encodeNatBits n ++ rest) = some (n, rest) := by
  unfold encodeNatBits
  split
  · rename_i hZero
    subst hZero
    rfl
  · rename_i hNz
    have ih := decodeNatBits_encodeNatBits (n / 2) rest
    simp only [List.cons_append, decodeNatBits, ih]
    refine congrArg Option.some (Prod.ext ?_ rfl)
    by_cases hOdd : n % 2 = 1
    · simp only [hOdd, beq_self_eq_true, ↓reduceIte]
      omega
    · have hEven : n % 2 = 0 := by omega
      simp only [hEven, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      omega
termination_by n
decreasing_by omega

theorem encodeNatBits_zero : encodeNatBits 0 = [false] := by
  unfold encodeNatBits
  rfl

theorem encodeNatBits_length_pos (n : Nat) : 1 ≤ (encodeNatBits n).length := by
  unfold encodeNatBits
  split <;> simp

theorem encodeNatBits_length_le_of_lt_pow : ∀ (b n : Nat),
    n < 2 ^ b → (encodeNatBits n).length ≤ 2 * b + 1
  | 0, n, hLt => by
    have hZero : n = 0 := by
      have : n < 1 := hLt
      omega
    subst hZero
    rw [encodeNatBits_zero]
    decide
  | b + 1, n, hLt => by
    unfold encodeNatBits
    split
    · simp
    · have hHalf : n / 2 < 2 ^ b := by
        rw [Nat.pow_succ] at hLt
        omega
      have ih := encodeNatBits_length_le_of_lt_pow b (n / 2) hHalf
      simp only [List.length_cons]
      omega

theorem encodeNatBits_length_le_linear (n : Nat) :
    (encodeNatBits n).length ≤ 2 * n + 1 := by
  unfold encodeNatBits
  split
  · simp
  · rename_i hNz
    have ih := encodeNatBits_length_le_linear (n / 2)
    simp only [List.length_cons]
    omega
termination_by n
decreasing_by omega

inductive StoredCircuitSite where
  | const
  | probeObs
  | probeMask
  | readMem
  | writeMem
  | gate1
  | gate2
  | branch
  | legalize
  deriving DecidableEq

inductive MemoryCircuitTree (iface : PolyInterface) (obsCount memBits : Nat) : Nat → Type where
  | halt {n : Nat} (act : PolyAction iface) : MemoryCircuitTree iface obsCount memBits n
  | const {n : Nat} (b : Bool) (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
      MemoryCircuitTree iface obsCount memBits n
  | probeObs {n : Nat} (idx : Fin obsCount)
      (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
      MemoryCircuitTree iface obsCount memBits n
  | probeMask {n : Nat} (a : PolyAction iface)
      (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
      MemoryCircuitTree iface obsCount memBits n
  | readMem {n : Nat} (addr : Fin memBits)
      (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
      MemoryCircuitTree iface obsCount memBits n
  | writeMem {n : Nat} (addr : Fin memBits) (u : Fin n)
      (next : MemoryCircuitTree iface obsCount memBits n) :
      MemoryCircuitTree iface obsCount memBits n
  | gate1 {n : Nat} (op : Gate1Op) (u : Fin n)
      (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
      MemoryCircuitTree iface obsCount memBits n
  | gate2 {n : Nat} (op : Gate2Op) (u v : Fin n)
      (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
      MemoryCircuitTree iface obsCount memBits n
  | branch {n : Nat} (u : Fin n)
      (onFalse onTrue : MemoryCircuitTree iface obsCount memBits n) :
      MemoryCircuitTree iface obsCount memBits n

def MemoryCircuitTree.eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → PolyAction iface × (Fin memBits → Bool)
  | _, _, mem, .halt act => (act, mem)
  | _, env, mem, .const b next => next.eval read percept (snocWire env b) mem
  | _, env, mem, .probeObs idx next =>
    next.eval read percept (snocWire env (read percept idx)) mem
  | _, env, mem, .probeMask a next =>
    next.eval read percept (snocWire env percept.available.allowed[a]) mem
  | _, env, mem, .readMem addr next =>
    next.eval read percept (snocWire env (mem addr)) mem
  | _, env, mem, .writeMem addr u next =>
    next.eval read percept env (updateBit mem addr (env u))
  | _, env, mem, .gate1 op u next =>
    next.eval read percept (snocWire env (op.apply (env u))) mem
  | _, env, mem, .gate2 op u v next =>
    next.eval read percept (snocWire env (op.apply (env u) (env v))) mem
  | _, env, mem, .branch u onFalse onTrue =>
    if env u then onTrue.eval read percept env mem else onFalse.eval read percept env mem

def MemoryCircuitTree.ops {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Nat
  | _, _, _, .halt _ => 0
  | _, env, mem, .const b next => next.ops read percept (snocWire env b) mem + 1
  | _, env, mem, .probeObs idx next =>
    next.ops read percept (snocWire env (read percept idx)) mem + 1
  | _, env, mem, .probeMask a next =>
    next.ops read percept (snocWire env percept.available.allowed[a]) mem + 1
  | _, env, mem, .readMem addr next =>
    next.ops read percept (snocWire env (mem addr)) mem + 1
  | _, env, mem, .writeMem addr u next =>
    next.ops read percept env (updateBit mem addr (env u)) + 1
  | _, env, mem, .gate1 op u next =>
    next.ops read percept (snocWire env (op.apply (env u))) mem + 1
  | _, env, mem, .gate2 op u v next =>
    next.ops read percept (snocWire env (op.apply (env u) (env v))) mem + 1
  | _, env, mem, .branch u onFalse onTrue =>
    (if env u then onTrue.ops read percept env mem else onFalse.ops read percept env mem) + 1

def MemoryCircuitTree.maxOps {iface : PolyInterface} {obsCount memBits : Nat} :
    {n : Nat} → MemoryCircuitTree iface obsCount memBits n → Nat
  | _, .halt _ => 0
  | _, .const _ next => next.maxOps + 1
  | _, .probeObs _ next => next.maxOps + 1
  | _, .probeMask _ next => next.maxOps + 1
  | _, .readMem _ next => next.maxOps + 1
  | _, .writeMem _ _ next => next.maxOps + 1
  | _, .gate1 _ _ next => next.maxOps + 1
  | _, .gate2 _ _ _ next => next.maxOps + 1
  | _, .branch _ onFalse onTrue => max onFalse.maxOps onTrue.maxOps + 1

theorem MemoryCircuitTree.ops_le_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n),
      tree.ops read percept env mem ≤ tree.maxOps
  | _, _, _, .halt _ => le_rfl
  | _, env, mem, .const b next =>
    Nat.succ_le_succ (next.ops_le_maxOps read percept (snocWire env b) mem)
  | _, env, mem, .probeObs idx next =>
    Nat.succ_le_succ (next.ops_le_maxOps read percept (snocWire env (read percept idx)) mem)
  | _, env, mem, .probeMask a next =>
    Nat.succ_le_succ (next.ops_le_maxOps read percept
      (snocWire env percept.available.allowed[a]) mem)
  | _, env, mem, .readMem addr next =>
    Nat.succ_le_succ (next.ops_le_maxOps read percept (snocWire env (mem addr)) mem)
  | _, env, mem, .writeMem addr u next =>
    Nat.succ_le_succ (next.ops_le_maxOps read percept env (updateBit mem addr (env u)))
  | _, env, mem, .gate1 op u next =>
    Nat.succ_le_succ (next.ops_le_maxOps read percept (snocWire env (op.apply (env u))) mem)
  | _, env, mem, .gate2 op u v next =>
    Nat.succ_le_succ (next.ops_le_maxOps read percept
      (snocWire env (op.apply (env u) (env v))) mem)
  | _, env, mem, .branch u onFalse onTrue => by
    simp only [MemoryCircuitTree.ops, MemoryCircuitTree.maxOps]
    split
    · exact Nat.succ_le_succ
        ((onTrue.ops_le_maxOps read percept env mem).trans (Nat.le_max_right _ _))
    · exact Nat.succ_le_succ
        ((onFalse.ops_le_maxOps read percept env mem).trans (Nat.le_max_left _ _))

def MemoryCircuitTree.obsMaskProbeCount {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Nat
  | _, _, _, .halt _ => 0
  | _, env, mem, .const b next => next.obsMaskProbeCount read percept (snocWire env b) mem
  | _, env, mem, .probeObs idx next =>
    next.obsMaskProbeCount read percept (snocWire env (read percept idx)) mem + 1
  | _, env, mem, .probeMask a next =>
    next.obsMaskProbeCount read percept (snocWire env percept.available.allowed[a]) mem + 1
  | _, env, mem, .readMem addr next =>
    next.obsMaskProbeCount read percept (snocWire env (mem addr)) mem
  | _, env, mem, .writeMem addr u next =>
    next.obsMaskProbeCount read percept env (updateBit mem addr (env u))
  | _, env, mem, .gate1 op u next =>
    next.obsMaskProbeCount read percept (snocWire env (op.apply (env u))) mem
  | _, env, mem, .gate2 op u v next =>
    next.obsMaskProbeCount read percept (snocWire env (op.apply (env u) (env v))) mem
  | _, env, mem, .branch u onFalse onTrue =>
    if env u then onTrue.obsMaskProbeCount read percept env mem
    else onFalse.obsMaskProbeCount read percept env mem

def MemoryCircuitTree.readMemCount {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Nat
  | _, _, _, .halt _ => 0
  | _, env, mem, .const b next => next.readMemCount read percept (snocWire env b) mem
  | _, env, mem, .probeObs idx next =>
    next.readMemCount read percept (snocWire env (read percept idx)) mem
  | _, env, mem, .probeMask a next =>
    next.readMemCount read percept (snocWire env percept.available.allowed[a]) mem
  | _, env, mem, .readMem addr next =>
    next.readMemCount read percept (snocWire env (mem addr)) mem + 1
  | _, env, mem, .writeMem addr u next =>
    next.readMemCount read percept env (updateBit mem addr (env u))
  | _, env, mem, .gate1 op u next =>
    next.readMemCount read percept (snocWire env (op.apply (env u))) mem
  | _, env, mem, .gate2 op u v next =>
    next.readMemCount read percept (snocWire env (op.apply (env u) (env v))) mem
  | _, env, mem, .branch u onFalse onTrue =>
    if env u then onTrue.readMemCount read percept env mem
    else onFalse.readMemCount read percept env mem

def MemoryCircuitTree.writeMemCount {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Nat
  | _, _, _, .halt _ => 0
  | _, env, mem, .const b next => next.writeMemCount read percept (snocWire env b) mem
  | _, env, mem, .probeObs idx next =>
    next.writeMemCount read percept (snocWire env (read percept idx)) mem
  | _, env, mem, .probeMask a next =>
    next.writeMemCount read percept (snocWire env percept.available.allowed[a]) mem
  | _, env, mem, .readMem addr next =>
    next.writeMemCount read percept (snocWire env (mem addr)) mem
  | _, env, mem, .writeMem addr u next =>
    next.writeMemCount read percept env (updateBit mem addr (env u)) + 1
  | _, env, mem, .gate1 op u next =>
    next.writeMemCount read percept (snocWire env (op.apply (env u))) mem
  | _, env, mem, .gate2 op u v next =>
    next.writeMemCount read percept (snocWire env (op.apply (env u) (env v))) mem
  | _, env, mem, .branch u onFalse onTrue =>
    if env u then onTrue.writeMemCount read percept env mem
    else onFalse.writeMemCount read percept env mem

def MemoryCircuitTree.combineCount {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Nat
  | _, _, _, .halt _ => 0
  | _, env, mem, .const b next => next.combineCount read percept (snocWire env b) mem
  | _, env, mem, .probeObs idx next =>
    next.combineCount read percept (snocWire env (read percept idx)) mem
  | _, env, mem, .probeMask a next =>
    next.combineCount read percept (snocWire env percept.available.allowed[a]) mem
  | _, env, mem, .readMem addr next =>
    next.combineCount read percept (snocWire env (mem addr)) mem
  | _, env, mem, .writeMem addr u next =>
    next.combineCount read percept env (updateBit mem addr (env u))
  | _, env, mem, .gate1 op u next =>
    next.combineCount read percept (snocWire env (op.apply (env u))) mem
  | _, env, mem, .gate2 op u v next =>
    next.combineCount read percept (snocWire env (op.apply (env u) (env v))) mem + 1
  | _, env, mem, .branch u onFalse onTrue =>
    (if env u then onTrue.combineCount read percept env mem
      else onFalse.combineCount read percept env mem) + 1

theorem MemoryCircuitTree.counts_le_ops {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n),
      tree.obsMaskProbeCount read percept env mem +
        tree.readMemCount read percept env mem +
        tree.writeMemCount read percept env mem +
        tree.combineCount read percept env mem ≤
        tree.ops read percept env mem
  | _, _, _, .halt _ => Nat.le_refl 0
  | _, env, mem, .const b next =>
    Nat.le_trans (next.counts_le_ops read percept (snocWire env b) mem) (Nat.le_succ _)
  | _, env, mem, .probeObs idx next => by
    have ih := next.counts_le_ops read percept (snocWire env (read percept idx)) mem
    simp only [obsMaskProbeCount, readMemCount, writeMemCount, combineCount, ops]
    omega
  | _, env, mem, .probeMask a next => by
    have ih := next.counts_le_ops read percept (snocWire env percept.available.allowed[a]) mem
    simp only [obsMaskProbeCount, readMemCount, writeMemCount, combineCount, ops]
    omega
  | _, env, mem, .readMem addr next => by
    have ih := next.counts_le_ops read percept (snocWire env (mem addr)) mem
    simp only [obsMaskProbeCount, readMemCount, writeMemCount, combineCount, ops]
    omega
  | _, env, mem, .writeMem addr u next => by
    have ih := next.counts_le_ops read percept env (updateBit mem addr (env u))
    simp only [obsMaskProbeCount, readMemCount, writeMemCount, combineCount, ops]
    omega
  | _, env, mem, .gate1 op u next =>
    Nat.le_trans (next.counts_le_ops read percept (snocWire env (op.apply (env u))) mem)
      (Nat.le_succ _)
  | _, env, mem, .gate2 op u v next => by
    have ih := next.counts_le_ops read percept (snocWire env (op.apply (env u) (env v))) mem
    simp only [obsMaskProbeCount, readMemCount, writeMemCount, combineCount, ops]
    omega
  | _, env, mem, .branch u onFalse onTrue => by
    simp only [obsMaskProbeCount, readMemCount, writeMemCount, combineCount, ops]
    split
    · have ih := onTrue.counts_le_ops read percept env mem
      omega
    · have ih := onFalse.counts_le_ops read percept env mem
      omega

def MemoryCircuitTree.writtenAddrs {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Finset (Fin memBits)
  | _, _, _, .halt _ => ∅
  | _, env, mem, .const b next => next.writtenAddrs read percept (snocWire env b) mem
  | _, env, mem, .probeObs idx next =>
    next.writtenAddrs read percept (snocWire env (read percept idx)) mem
  | _, env, mem, .probeMask a next =>
    next.writtenAddrs read percept (snocWire env percept.available.allowed[a]) mem
  | _, env, mem, .readMem addr next =>
    next.writtenAddrs read percept (snocWire env (mem addr)) mem
  | _, env, mem, .writeMem addr u next =>
    insert addr (next.writtenAddrs read percept env (updateBit mem addr (env u)))
  | _, env, mem, .gate1 op u next =>
    next.writtenAddrs read percept (snocWire env (op.apply (env u))) mem
  | _, env, mem, .gate2 op u v next =>
    next.writtenAddrs read percept (snocWire env (op.apply (env u) (env v))) mem
  | _, env, mem, .branch u onFalse onTrue =>
    if env u then onTrue.writtenAddrs read percept env mem
    else onFalse.writtenAddrs read percept env mem

theorem MemoryCircuitTree.eval_mem_eq_of_not_written {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n) (addr : Fin memBits),
      addr ∉ tree.writtenAddrs read percept env mem →
      (tree.eval read percept env mem).2 addr = mem addr
  | _, _, _, .halt _, _, _ => rfl
  | _, env, mem, .const b next, addr, hNot =>
    next.eval_mem_eq_of_not_written read percept (snocWire env b) mem addr hNot
  | _, env, mem, .probeObs idx next, addr, hNot =>
    next.eval_mem_eq_of_not_written read percept (snocWire env (read percept idx)) mem addr hNot
  | _, env, mem, .probeMask a next, addr, hNot =>
    next.eval_mem_eq_of_not_written read percept (snocWire env percept.available.allowed[a])
      mem addr hNot
  | _, env, mem, .readMem a next, addr, hNot =>
    next.eval_mem_eq_of_not_written read percept (snocWire env (mem a)) mem addr hNot
  | _, env, mem, .writeMem a u next, addr, hNot => by
    have hNe : addr ≠ a := fun hEq => hNot (by rw [hEq]; exact Finset.mem_insert_self a _)
    have hSub : addr ∉ next.writtenAddrs read percept env (updateBit mem a (env u)) := fun hM =>
      hNot (Finset.mem_insert_of_mem hM)
    have ih := next.eval_mem_eq_of_not_written read percept env (updateBit mem a (env u)) addr hSub
    exact ih.trans (updateBit_ne mem (env u) hNe)
  | _, env, mem, .gate1 op u next, addr, hNot =>
    next.eval_mem_eq_of_not_written read percept (snocWire env (op.apply (env u))) mem addr hNot
  | _, env, mem, .gate2 op u v next, addr, hNot =>
    next.eval_mem_eq_of_not_written read percept (snocWire env (op.apply (env u) (env v)))
      mem addr hNot
  | _, env, mem, .branch u onFalse onTrue, addr, hNot => by
    simp only [MemoryCircuitTree.eval]
    by_cases hb : env u = true
    · simp only [hb, ↓reduceIte]
      have hSub : addr ∉ onTrue.writtenAddrs read percept env mem := by
        simpa [MemoryCircuitTree.writtenAddrs, hb] using hNot
      exact onTrue.eval_mem_eq_of_not_written read percept env mem addr hSub
    · simp only [hb]
      have hSub : addr ∉ onFalse.writtenAddrs read percept env mem := by
        simpa [MemoryCircuitTree.writtenAddrs, hb] using hNot
      exact onFalse.eval_mem_eq_of_not_written read percept env mem addr hSub

theorem MemoryCircuitTree.writtenAddrs_card_le_writeMemCount {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n),
      (tree.writtenAddrs read percept env mem).card ≤ tree.writeMemCount read percept env mem
  | _, _, _, .halt _ => Nat.le_refl 0
  | _, env, mem, .const b next =>
    next.writtenAddrs_card_le_writeMemCount read percept (snocWire env b) mem
  | _, env, mem, .probeObs idx next =>
    next.writtenAddrs_card_le_writeMemCount read percept (snocWire env (read percept idx)) mem
  | _, env, mem, .probeMask a next =>
    next.writtenAddrs_card_le_writeMemCount read percept
      (snocWire env percept.available.allowed[a]) mem
  | _, env, mem, .readMem addr next =>
    next.writtenAddrs_card_le_writeMemCount read percept (snocWire env (mem addr)) mem
  | _, env, mem, .writeMem addr u next => by
    have ih := next.writtenAddrs_card_le_writeMemCount read percept env (updateBit mem addr (env u))
    have hIns := Finset.card_insert_le addr
      (next.writtenAddrs read percept env (updateBit mem addr (env u)))
    simp only [MemoryCircuitTree.writtenAddrs, MemoryCircuitTree.writeMemCount]
    omega
  | _, env, mem, .gate1 op u next =>
    next.writtenAddrs_card_le_writeMemCount read percept (snocWire env (op.apply (env u))) mem
  | _, env, mem, .gate2 op u v next =>
    next.writtenAddrs_card_le_writeMemCount read percept
      (snocWire env (op.apply (env u) (env v))) mem
  | _, env, mem, .branch u onFalse onTrue => by
    simp only [MemoryCircuitTree.writtenAddrs, MemoryCircuitTree.writeMemCount]
    split
    · exact onTrue.writtenAddrs_card_le_writeMemCount read percept env mem
    · exact onFalse.writtenAddrs_card_le_writeMemCount read percept env mem

theorem MemoryCircuitTree.diffAddrs_card_le_writeMemCount {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
    (tree : MemoryCircuitTree iface obsCount memBits n) :
    (Finset.univ.filter fun addr : Fin memBits =>
      (tree.eval read percept env mem).2 addr ≠ mem addr).card ≤
      tree.writeMemCount read percept env mem := by
  have hSub : (Finset.univ.filter fun addr : Fin memBits =>
      (tree.eval read percept env mem).2 addr ≠ mem addr) ⊆
      tree.writtenAddrs read percept env mem := by
    intro addr hMem
    have hNe : (tree.eval read percept env mem).2 addr ≠ mem addr :=
      (Finset.mem_filter.mp hMem).2
    by_contra hNot
    exact hNe (tree.eval_mem_eq_of_not_written read percept env mem addr hNot)
  exact (Finset.card_le_card hSub).trans
    (tree.writtenAddrs_card_le_writeMemCount read percept env mem)

def MemoryCircuitTree.toCosted {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n →
      CostedWith StoredCircuitSite (PolyAction iface × (Fin memBits → Bool))
  | _, _, mem, .halt act => CostedWith.pure (act, mem)
  | _, env, mem, .const b next =>
    CostedWith.charge .const (next.toCosted read percept (snocWire env b) mem)
  | _, env, mem, .probeObs idx next =>
    CostedWith.charge .probeObs (next.toCosted read percept (snocWire env (read percept idx)) mem)
  | _, env, mem, .probeMask a next =>
    CostedWith.charge .probeMask
      (next.toCosted read percept (snocWire env percept.available.allowed[a]) mem)
  | _, env, mem, .readMem addr next =>
    CostedWith.charge .readMem (next.toCosted read percept (snocWire env (mem addr)) mem)
  | _, env, mem, .writeMem addr u next =>
    CostedWith.charge .writeMem (next.toCosted read percept env (updateBit mem addr (env u)))
  | _, env, mem, .gate1 op u next =>
    CostedWith.charge .gate1 (next.toCosted read percept (snocWire env (op.apply (env u))) mem)
  | _, env, mem, .gate2 op u v next =>
    CostedWith.charge .gate2
      (next.toCosted read percept (snocWire env (op.apply (env u) (env v))) mem)
  | _, env, mem, .branch u onFalse onTrue =>
    CostedWith.charge .branch
      (if env u then onTrue.toCosted read percept env mem
        else onFalse.toCosted read percept env mem)

theorem MemoryCircuitTree.toCosted_val {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n),
      (tree.toCosted read percept env mem).val = tree.eval read percept env mem
  | _, _, mem, .halt act => CostedWith.pure_val (act, mem)
  | _, env, mem, .const b next =>
    (CostedWith.charge_val StoredCircuitSite.const _).trans
      (next.toCosted_val read percept (snocWire env b) mem)
  | _, env, mem, .probeObs idx next =>
    (CostedWith.charge_val StoredCircuitSite.probeObs _).trans
      (next.toCosted_val read percept (snocWire env (read percept idx)) mem)
  | _, env, mem, .probeMask a next =>
    (CostedWith.charge_val StoredCircuitSite.probeMask _).trans
      (next.toCosted_val read percept (snocWire env percept.available.allowed[a]) mem)
  | _, env, mem, .readMem addr next =>
    (CostedWith.charge_val StoredCircuitSite.readMem _).trans
      (next.toCosted_val read percept (snocWire env (mem addr)) mem)
  | _, env, mem, .writeMem addr u next =>
    (CostedWith.charge_val StoredCircuitSite.writeMem _).trans
      (next.toCosted_val read percept env (updateBit mem addr (env u)))
  | _, env, mem, .gate1 op u next =>
    (CostedWith.charge_val StoredCircuitSite.gate1 _).trans
      (next.toCosted_val read percept (snocWire env (op.apply (env u))) mem)
  | _, env, mem, .gate2 op u v next =>
    (CostedWith.charge_val StoredCircuitSite.gate2 _).trans
      (next.toCosted_val read percept (snocWire env (op.apply (env u) (env v))) mem)
  | _, env, mem, .branch u onFalse onTrue => by
    simp only [MemoryCircuitTree.toCosted, MemoryCircuitTree.eval, CostedWith.charge_val]
    split
    · exact onTrue.toCosted_val read percept env mem
    · exact onFalse.toCosted_val read percept env mem

theorem MemoryCircuitTree.toCosted_work_unit_iff {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n) (w : Nat),
      (tree.toCosted read percept env mem).work (fun _ => 1) w ↔
        w = tree.ops read percept env mem
  | _, _, mem, .halt act, w => CostedWith.pure_work (act, mem) (fun _ => 1) w
  | _, env, mem, .const b next, w => by
    refine (CostedWith.charge_work StoredCircuitSite.const _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept (snocWire env b) mem later).mp hL] at hEq
      simp only [MemoryCircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env b) mem,
        (next.toCosted_work_unit_iff read percept (snocWire env b) mem _).mpr rfl,
        by simp only [MemoryCircuitTree.ops] at hEq; omega⟩
  | _, env, mem, .probeObs idx next, w => by
    refine (CostedWith.charge_work StoredCircuitSite.probeObs _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept
        (snocWire env (read percept idx)) mem later).mp hL] at hEq
      simp only [MemoryCircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env (read percept idx)) mem,
        (next.toCosted_work_unit_iff read percept (snocWire env (read percept idx)) mem _).mpr rfl,
        by simp only [MemoryCircuitTree.ops] at hEq; omega⟩
  | _, env, mem, .probeMask a next, w => by
    refine (CostedWith.charge_work StoredCircuitSite.probeMask _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept
        (snocWire env percept.available.allowed[a]) mem later).mp hL] at hEq
      simp only [MemoryCircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env percept.available.allowed[a]) mem,
        (next.toCosted_work_unit_iff read percept
          (snocWire env percept.available.allowed[a]) mem _).mpr rfl,
        by simp only [MemoryCircuitTree.ops] at hEq; omega⟩
  | _, env, mem, .readMem addr next, w => by
    refine (CostedWith.charge_work StoredCircuitSite.readMem _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept (snocWire env (mem addr)) mem later).mp hL]
        at hEq
      simp only [MemoryCircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env (mem addr)) mem,
        (next.toCosted_work_unit_iff read percept (snocWire env (mem addr)) mem _).mpr rfl,
        by simp only [MemoryCircuitTree.ops] at hEq; omega⟩
  | _, env, mem, .writeMem addr u next, w => by
    refine (CostedWith.charge_work StoredCircuitSite.writeMem _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept env (updateBit mem addr (env u)) later).mp hL]
        at hEq
      simp only [MemoryCircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept env (updateBit mem addr (env u)),
        (next.toCosted_work_unit_iff read percept env (updateBit mem addr (env u)) _).mpr rfl,
        by simp only [MemoryCircuitTree.ops] at hEq; omega⟩
  | _, env, mem, .gate1 op u next, w => by
    refine (CostedWith.charge_work StoredCircuitSite.gate1 _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept
        (snocWire env (op.apply (env u))) mem later).mp hL] at hEq
      simp only [MemoryCircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env (op.apply (env u))) mem,
        (next.toCosted_work_unit_iff read percept (snocWire env (op.apply (env u))) mem _).mpr rfl,
        by simp only [MemoryCircuitTree.ops] at hEq; omega⟩
  | _, env, mem, .gate2 op u v next, w => by
    refine (CostedWith.charge_work StoredCircuitSite.gate2 _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept
        (snocWire env (op.apply (env u) (env v))) mem later).mp hL] at hEq
      simp only [MemoryCircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env (op.apply (env u) (env v))) mem,
        (next.toCosted_work_unit_iff read percept
          (snocWire env (op.apply (env u) (env v))) mem _).mpr rfl,
        by simp only [MemoryCircuitTree.ops] at hEq; omega⟩
  | _, env, mem, .branch u onFalse onTrue, w => by
    refine (CostedWith.charge_work StoredCircuitSite.branch _ (fun _ => 1) w).trans ?_
    by_cases hu : env u = true
    · simp only [hu, ↓reduceIte, MemoryCircuitTree.ops]
      constructor
      · rintro ⟨later, hL, hEq⟩
        rw [(onTrue.toCosted_work_unit_iff read percept env mem later).mp hL] at hEq
        omega
      · intro hEq
        exact ⟨onTrue.ops read percept env mem,
          (onTrue.toCosted_work_unit_iff read percept env mem _).mpr rfl, by omega⟩
    · have hFalse : env u = false := Bool.eq_false_iff.mpr hu
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, MemoryCircuitTree.ops]
      constructor
      · rintro ⟨later, hL, hEq⟩
        rw [(onFalse.toCosted_work_unit_iff read percept env mem later).mp hL] at hEq
        omega
      · intro hEq
        exact ⟨onFalse.ops read percept env mem,
          (onFalse.toCosted_work_unit_iff read percept env mem _).mpr rfl, by omega⟩

theorem MemoryCircuitTree.toCosted_within_unit_iff {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
    (tree : MemoryCircuitTree iface obsCount memBits n) (bound : Nat) :
    (tree.toCosted read percept env mem).Within (fun _ => 1) bound ↔
      tree.ops read percept env mem ≤ bound := by
  constructor
  · intro hWithin
    exact hWithin _ ((tree.toCosted_work_unit_iff read percept env mem _).mpr rfl)
  · intro hLe w hW
    rw [(tree.toCosted_work_unit_iff read percept env mem w).mp hW]
    exact hLe

def encodeTree {iface : PolyInterface} {obsCount memBits : Nat} :
    {n : Nat} → MemoryCircuitTree iface obsCount memBits n → List Bool
  | _, .halt act =>
    false :: false :: false :: false :: encodeNatBits act.val
  | _, .const b next =>
    false :: false :: false :: true :: b :: encodeTree next
  | _, .probeObs idx next =>
    false :: false :: true :: false :: (encodeNatBits idx.val ++ encodeTree next)
  | _, .probeMask a next =>
    false :: false :: true :: true :: (encodeNatBits a.val ++ encodeTree next)
  | _, .readMem addr next =>
    false :: true :: false :: false :: (encodeNatBits addr.val ++ encodeTree next)
  | _, .writeMem addr u next =>
    false :: true :: false :: true ::
      (encodeNatBits addr.val ++ encodeNatBits u.val ++ encodeTree next)
  | _, .gate1 op u next =>
    false :: true :: true :: false :: op.onFalse :: op.onTrue ::
      (encodeNatBits u.val ++ encodeTree next)
  | _, .gate2 op u v next =>
    false :: true :: true :: true :: op.onFF :: op.onFT :: op.onTF :: op.onTT ::
      (encodeNatBits u.val ++ encodeNatBits v.val ++ encodeTree next)
  | _, .branch u onFalse onTrue =>
    true :: false :: false :: false ::
      (encodeNatBits u.val ++ encodeTree onFalse ++ encodeTree onTrue)

theorem encodeTree_length_ge_four {iface : PolyInterface} {obsCount memBits n : Nat}
    (tree : MemoryCircuitTree iface obsCount memBits n) :
    4 ≤ (encodeTree tree).length := by
  cases tree <;> simp [encodeTree]

def decodeTreeAux {iface : PolyInterface} {obsCount memBits : Nat} :
    (fuel n : Nat) → List Bool → Option (MemoryCircuitTree iface obsCount memBits n × List Bool)
  | 0, _, _ => none
  | fuel + 1, n, bits =>
    match bits with
    | false :: false :: false :: false :: rest =>
      match decodeNatBits rest with
      | some (aVal, rem) =>
        if h : aVal < iface.maxActions.word.toNat then some (.halt ⟨aVal, h⟩, rem) else none
      | none => none
    | false :: false :: false :: true :: b :: rest =>
      match decodeTreeAux fuel (n + 1) rest with
      | some (next, rem) => some (.const b next, rem)
      | none => none
    | false :: false :: true :: false :: rest =>
      match decodeNatBits rest with
      | some (iVal, rem₁) =>
        if h : iVal < obsCount then
          match decodeTreeAux fuel (n + 1) rem₁ with
          | some (next, rem₂) => some (.probeObs ⟨iVal, h⟩ next, rem₂)
          | none => none
        else none
      | none => none
    | false :: false :: true :: true :: rest =>
      match decodeNatBits rest with
      | some (aVal, rem₁) =>
        if h : aVal < iface.maxActions.word.toNat then
          match decodeTreeAux fuel (n + 1) rem₁ with
          | some (next, rem₂) => some (.probeMask ⟨aVal, h⟩ next, rem₂)
          | none => none
        else none
      | none => none
    | false :: true :: false :: false :: rest =>
      match decodeNatBits rest with
      | some (addrVal, rem₁) =>
        if h : addrVal < memBits then
          match decodeTreeAux fuel (n + 1) rem₁ with
          | some (next, rem₂) => some (.readMem ⟨addrVal, h⟩ next, rem₂)
          | none => none
        else none
      | none => none
    | false :: true :: false :: true :: rest =>
      match decodeNatBits rest with
      | some (addrVal, rem₁) =>
        if hA : addrVal < memBits then
          match decodeNatBits rem₁ with
          | some (uVal, rem₂) =>
            if hU : uVal < n then
              match decodeTreeAux fuel n rem₂ with
              | some (next, rem₃) => some (.writeMem ⟨addrVal, hA⟩ ⟨uVal, hU⟩ next, rem₃)
              | none => none
            else none
          | none => none
        else none
      | none => none
    | false :: true :: true :: false :: bF :: bT :: rest =>
      match decodeNatBits rest with
      | some (uVal, rem₁) =>
        if hU : uVal < n then
          match decodeTreeAux fuel (n + 1) rem₁ with
          | some (next, rem₂) => some (.gate1 ⟨bF, bT⟩ ⟨uVal, hU⟩ next, rem₂)
          | none => none
        else none
      | none => none
    | false :: true :: true :: true :: bFF :: bFT :: bTF :: bTT :: rest =>
      match decodeNatBits rest with
      | some (uVal, rem₁) =>
        if hU : uVal < n then
          match decodeNatBits rem₁ with
          | some (vVal, rem₂) =>
            if hV : vVal < n then
              match decodeTreeAux fuel (n + 1) rem₂ with
              | some (next, rem₃) =>
                some (.gate2 ⟨bFF, bFT, bTF, bTT⟩ ⟨uVal, hU⟩ ⟨vVal, hV⟩ next, rem₃)
              | none => none
            else none
          | none => none
        else none
      | none => none
    | true :: false :: false :: false :: rest =>
      match decodeNatBits rest with
      | some (uVal, rem₁) =>
        if hU : uVal < n then
          match decodeTreeAux fuel n rem₁ with
          | some (onF, rem₂) =>
            match decodeTreeAux fuel n rem₂ with
            | some (onT, rem₃) => some (.branch ⟨uVal, hU⟩ onF onT, rem₃)
            | none => none
          | none => none
        else none
      | none => none
    | _ => none

theorem decodeTreeAux_encodeTree {iface : PolyInterface} {obsCount memBits : Nat} :
    ∀ {n : Nat} (tree : MemoryCircuitTree iface obsCount memBits n)
      (rest : List Bool) (fuel : Nat),
      (encodeTree tree).length ≤ fuel →
      decodeTreeAux fuel n (encodeTree tree ++ rest) = some (tree, rest)
  | n, .halt act, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four
        (.halt act : MemoryCircuitTree iface obsCount memBits n)
      omega
    | succ f =>
      simp only [encodeTree, List.cons_append, decodeTreeAux, decodeNatBits_encodeNatBits,
        act.isLt, ↓reduceDIte]
  | _, .const b next, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.const b next)
      omega
    | succ f =>
      have hSub : (encodeTree next).length ≤ f := by
        simp only [encodeTree, List.length_cons] at hFuel
        omega
      simp only [encodeTree, List.cons_append, decodeTreeAux,
        decodeTreeAux_encodeTree next rest f hSub]
  | _, .probeObs idx next, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.probeObs idx next)
      omega
    | succ f =>
      have hSub : (encodeTree next).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      simp only [encodeTree, List.cons_append, List.append_assoc, decodeTreeAux,
        decodeNatBits_encodeNatBits, idx.isLt, ↓reduceDIte,
        decodeTreeAux_encodeTree next rest f hSub]
  | _, .probeMask a next, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.probeMask a next)
      omega
    | succ f =>
      have hSub : (encodeTree next).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      simp only [encodeTree, List.cons_append, List.append_assoc, decodeTreeAux,
        decodeNatBits_encodeNatBits, a.isLt, ↓reduceDIte,
        decodeTreeAux_encodeTree next rest f hSub]
  | _, .readMem addr next, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.readMem addr next)
      omega
    | succ f =>
      have hSub : (encodeTree next).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      simp only [encodeTree, List.cons_append, List.append_assoc, decodeTreeAux,
        decodeNatBits_encodeNatBits, addr.isLt, ↓reduceDIte,
        decodeTreeAux_encodeTree next rest f hSub]
  | _, .writeMem addr u next, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.writeMem addr u next)
      omega
    | succ f =>
      have hSub : (encodeTree next).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      simp only [encodeTree, List.cons_append, List.append_assoc, decodeTreeAux,
        decodeNatBits_encodeNatBits, addr.isLt, u.isLt, ↓reduceDIte,
        decodeTreeAux_encodeTree next rest f hSub]
  | _, .gate1 op u next, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.gate1 op u next)
      omega
    | succ f =>
      have hSub : (encodeTree next).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      simp only [encodeTree, List.cons_append, List.append_assoc, decodeTreeAux,
        decodeNatBits_encodeNatBits, u.isLt, ↓reduceDIte,
        decodeTreeAux_encodeTree next rest f hSub]
  | _, .gate2 op u v next, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.gate2 op u v next)
      omega
    | succ f =>
      have hSub : (encodeTree next).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      simp only [encodeTree, List.cons_append, List.append_assoc, decodeTreeAux,
        decodeNatBits_encodeNatBits, u.isLt, v.isLt, ↓reduceDIte,
        decodeTreeAux_encodeTree next rest f hSub]
  | _, .branch u onFalse onTrue, rest, fuel, hFuel => by
    cases fuel with
    | zero =>
      have h4 := encodeTree_length_ge_four (.branch u onFalse onTrue)
      omega
    | succ f =>
      have hF : (encodeTree onFalse).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      have hT : (encodeTree onTrue).length ≤ f := by
        simp only [encodeTree, List.length_cons, List.length_append] at hFuel
        omega
      simp only [encodeTree, List.cons_append, List.append_assoc, decodeTreeAux,
        decodeNatBits_encodeNatBits, u.isLt, ↓reduceDIte,
        decodeTreeAux_encodeTree onFalse (encodeTree onTrue ++ rest) f hF,
        decodeTreeAux_encodeTree onTrue rest f hT]

structure StoredCircuitCode (iface : PolyInterface) (obsCount : Nat) where
  memBits : Nat
  program : MemoryCircuitTree iface obsCount memBits 0

def encodeStoredCode {iface : PolyInterface} {obsCount : Nat}
    (code : StoredCircuitCode iface obsCount) : List Bool :=
  encodeNatBits code.memBits ++ encodeTree code.program

def decodeStoredCode {iface : PolyInterface} {obsCount : Nat}
    (bits : List Bool) : Option (StoredCircuitCode iface obsCount × List Bool) :=
  match decodeNatBits bits with
  | some (memBits, rem₁) =>
    match decodeTreeAux (iface := iface) (obsCount := obsCount) (memBits := memBits)
        rem₁.length 0 rem₁ with
    | some (program, rem₂) => some (⟨memBits, program⟩, rem₂)
    | none => none
  | none => none

def StoredCircuitCode.codeBits {iface : PolyInterface} {obsCount : Nat}
    (code : StoredCircuitCode iface obsCount) : Nat :=
  (encodeStoredCode code).length

theorem decodeStoredCode_encodeStoredCode {iface : PolyInterface} {obsCount : Nat}
    (code : StoredCircuitCode iface obsCount) (rest : List Bool) :
    decodeStoredCode (encodeStoredCode code ++ rest) = some (code, rest) := by
  cases code with
  | mk memBits program =>
    unfold decodeStoredCode encodeStoredCode
    rw [List.append_assoc, decodeNatBits_encodeNatBits]
    dsimp only
    have hFuel : (encodeTree program).length ≤ (encodeTree program ++ rest).length := by
      simp
    rw [decodeTreeAux_encodeTree program rest (encodeTree program ++ rest).length hFuel]

theorem encodeStoredCode_prefixFree {iface : PolyInterface} {obsCount : Nat}
    {c₁ c₂ : StoredCircuitCode iface obsCount} {s₁ s₂ : List Bool}
    (hEq : encodeStoredCode c₁ ++ s₁ = encodeStoredCode c₂ ++ s₂) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  have hDec := congrArg (decodeStoredCode (iface := iface) (obsCount := obsCount)) hEq
  rw [decodeStoredCode_encodeStoredCode c₁ s₁, decodeStoredCode_encodeStoredCode c₂ s₂] at hDec
  exact Prod.mk.inj (Option.some.inj hDec)

theorem encodeStoredCode_injective {iface : PolyInterface} {obsCount : Nat} :
    Function.Injective (encodeStoredCode (iface := iface) (obsCount := obsCount)) := by
  intro c₁ c₂ hEq
  have hApp : encodeStoredCode c₁ ++ [] = encodeStoredCode c₂ ++ [] := by simp [hEq]
  exact (encodeStoredCode_prefixFree hApp).1

def storedCodeEmbed {iface : PolyInterface} {obsCount : Nat} (C : Nat) :
    { c : StoredCircuitCode iface obsCount // c.codeBits ≤ C } ↪ Fin (2 ^ C) where
  toFun c :=
    ⟨bitsToNat (padBits C (encodeStoredCode c.val)), by
      have hLen : (padBits C (encodeStoredCode c.val)).length = C := padBits_length c.property
      simpa [hLen] using bitsToNat_lt (padBits C (encodeStoredCode c.val))⟩
  inj' c₁ c₂ hEq := by
    have hNat : bitsToNat (padBits C (encodeStoredCode c₁.val)) =
        bitsToNat (padBits C (encodeStoredCode c₂.val)) := congrArg Fin.val hEq
    have hLen : (padBits C (encodeStoredCode c₁.val)).length =
        (padBits C (encodeStoredCode c₂.val)).length := by
      rw [padBits_length c₁.property, padBits_length c₂.property]
    have hPad : padBits C (encodeStoredCode c₁.val) = padBits C (encodeStoredCode c₂.val) :=
      bitsToNat_injective_of_length_eq hLen hNat
    exact Subtype.ext (encodeStoredCode_prefixFree hPad).1

theorem exists_not_in_image_of_codeBits_lt {iface : PolyInterface} {obsCount : Nat}
    {α : Type} [Fintype α]
    (evalFn : StoredCircuitCode iface obsCount → α) (C : Nat)
    (hLt : 2 ^ C < Fintype.card α) :
    ∃ target : α, ∀ c : StoredCircuitCode iface obsCount, c.codeBits ≤ C →
      evalFn c ≠ target := by
  classical
  by_contra hAll
  have hSurj : ∀ target : α, ∃ c : StoredCircuitCode iface obsCount,
      c.codeBits ≤ C ∧ evalFn c = target := fun target =>
    Classical.byContradiction fun hNone => hAll ⟨target, fun c hc hEq => hNone ⟨c, hc, hEq⟩⟩
  let pick : α → { c : StoredCircuitCode iface obsCount // c.codeBits ≤ C } := fun target =>
    ⟨Classical.choose (hSurj target), (Classical.choose_spec (hSurj target)).1⟩
  have hPickInj : Function.Injective pick := by
    intro a₁ a₂ hEq
    have h1 := (Classical.choose_spec (hSurj a₁)).2
    have h2 := (Classical.choose_spec (hSurj a₂)).2
    have hCode : Classical.choose (hSurj a₁) = Classical.choose (hSurj a₂) :=
      congrArg Subtype.val hEq
    rw [← h1, ← h2, hCode]
  have hCardLe := Fintype.card_le_of_injective
    (fun a => storedCodeEmbed C (pick a)) ((storedCodeEmbed C).injective.comp hPickInj)
  rw [Fintype.card_fin] at hCardLe
  omega

def storedCircuitStepCosted {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (program : MemoryCircuitTree iface obsCount memBits 0)
    (mem : Fin memBits → Bool) (percept : PolyPercept iface) :
    CostedWith StoredCircuitSite (PolyAction iface × (Fin memBits → Bool)) :=
  program.toCosted read percept Fin.elim0 mem >>= fun res =>
    legalizeActionCosted .legalize percept.available res.1 >>= fun act =>
      CostedWith.pure (act, res.2)

theorem storedCircuitStepCosted_val {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (program : MemoryCircuitTree iface obsCount memBits 0)
    (mem : Fin memBits → Bool) (percept : PolyPercept iface) :
    (storedCircuitStepCosted read program mem percept).val =
      (legalizeAction percept.available (program.eval read percept Fin.elim0 mem).1,
        (program.eval read percept Fin.elim0 mem).2) := by
  unfold storedCircuitStepCosted
  rw [CostedWith.bind_val, MemoryCircuitTree.toCosted_val, CostedWith.bind_val,
    legalizeActionCosted_val, CostedWith.pure_val]

theorem storedCircuitStepCosted_work_unit_iff {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (program : MemoryCircuitTree iface obsCount memBits 0)
    (mem : Fin memBits → Bool) (percept : PolyPercept iface) (w : Nat) :
    (storedCircuitStepCosted read program mem percept).work (fun _ => 1) w ↔
      w = program.ops read percept Fin.elim0 mem +
        legalizeReads percept.available (program.eval read percept Fin.elim0 mem).1 := by
  unfold storedCircuitStepCosted
  refine (CostedWith.bind_work _ _ (fun _ => 1) w).trans ?_
  constructor
  · rintro ⟨here, later, hHere, hLater, hEq⟩
    have hH := (program.toCosted_work_unit_iff read percept Fin.elim0 mem here).mp hHere
    rw [MemoryCircuitTree.toCosted_val] at hLater
    obtain ⟨leg, tail, hLeg, hTail, hLaterEq⟩ :=
      (CostedWith.bind_work _ _ (fun _ => 1) later).mp hLater
    have hL := (legalizeActionCosted_work_iff StoredCircuitSite.legalize
      percept.available _ (fun _ => 1) leg).mp hLeg
    have hT := (CostedWith.pure_work _ (fun _ => 1) tail).mp hTail
    omega
  · intro hEq
    refine ⟨program.ops read percept Fin.elim0 mem,
      legalizeReads percept.available (program.eval read percept Fin.elim0 mem).1,
      (program.toCosted_work_unit_iff read percept Fin.elim0 mem _).mpr rfl, ?_, hEq⟩
    rw [MemoryCircuitTree.toCosted_val]
    refine (CostedWith.bind_work _ _ (fun _ => 1) _).mpr ?_
    exact ⟨legalizeReads percept.available (program.eval read percept Fin.elim0 mem).1, 0,
      (legalizeActionCosted_work_iff StoredCircuitSite.legalize percept.available _ (fun _ => 1) _)
        |>.mpr (Nat.mul_one _).symm,
      (CostedWith.pure_work _ (fun _ => 1) 0).mpr rfl, (Nat.add_zero _).symm⟩

theorem storedCircuitStepCosted_within_unit_iff {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (program : MemoryCircuitTree iface obsCount memBits 0)
    (mem : Fin memBits → Bool) (percept : PolyPercept iface) (bound : Nat) :
    (storedCircuitStepCosted read program mem percept).Within (fun _ => 1) bound ↔
      program.ops read percept Fin.elim0 mem +
        legalizeReads percept.available (program.eval read percept Fin.elim0 mem).1 ≤ bound := by
  constructor
  · intro hWithin
    exact hWithin _ ((storedCircuitStepCosted_work_unit_iff read program mem percept _).mpr rfl)
  · intro hLe w hW
    rw [(storedCircuitStepCosted_work_unit_iff read program mem percept w).mp hW]
    exact hLe

def StoredCircuitCode.toCostedPolyAgent {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (code : StoredCircuitCode iface obsCount) : CostedPolyAgent iface where
  agent :=
    { Memory := Fin code.memBits → Bool
      initial := fun _ => false
      act mem percept :=
        let res := code.program.eval read percept Fin.elim0 mem
        (legalizeAction percept.available res.1, res.2)
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := StoredCircuitSite
  stepCosted := storedCircuitStepCosted read code.program
  stepMatches := storedCircuitStepCosted_val read code.program

theorem StoredCircuitCode.workWithin_iff {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (code : StoredCircuitCode iface obsCount) (bound : Nat) :
    WorkWithin (code.toCostedPolyAgent read) bound ↔
      ∀ mem percept,
        code.program.ops read percept Fin.elim0 mem +
          legalizeReads percept.available (code.program.eval read percept Fin.elim0 mem).1 ≤
          bound := by
  constructor
  · intro hWithin mem percept
    exact (storedCircuitStepCosted_within_unit_iff read code.program mem percept bound).mp
      (hWithin mem percept)
  · intro hB mem percept
    exact (storedCircuitStepCosted_within_unit_iff read code.program mem percept bound).mpr
      (hB mem percept)

theorem StoredCircuitCode.workWithin_maxOps {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (code : StoredCircuitCode iface obsCount) :
    WorkWithin (code.toCostedPolyAgent read)
      (code.program.maxOps + iface.maxActions.word.toNat + 1) := by
  refine (code.workWithin_iff read _).mpr fun mem percept => ?_
  have hOps := code.program.ops_le_maxOps read percept Fin.elim0 mem
  have hLeg := legalizeReads_le_succ percept.available
    (code.program.eval read percept Fin.elim0 mem).1
  omega

theorem StoredCircuitCode.memoryBitsWithin {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (code : StoredCircuitCode iface obsCount) :
    MemoryBitsWithin (code.toCostedPolyAgent read).agent code.memBits :=
  ⟨(bitVecEquivFin code.memBits).toEmbedding⟩

theorem StoredCircuitCode.toKernel_memoryWithin {fixed : Features.Interface} {obsCount : Nat}
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (code : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount) :
    Kernel.MemoryWithin (code.toCostedPolyAgent read).toKernel.agent code.memBits :=
  code.memoryBitsWithin read

theorem StoredCircuitCode.polyCodecWithin {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (code : StoredCircuitCode iface obsCount) :
    PolyCodecWithin (code.toCostedPolyAgent read).agent
      (bytesForBits code.memBits) (bytesForBits code.memBits + 1)
      (bytesForBits code.memBits + 1) (bytesForBits code.memBits) :=
  ⟨Unit, bitVecExactCodec code.memBits, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

structure StoredCircuitWorkAgent (iface : PolyInterface) (obsCount : Nat)
    (read : PolyPercept iface → Fin obsCount → Bool) where
  code : StoredCircuitCode iface obsCount
  maxWorkPerStep : Nat
  workBounded : ∀ mem percept,
    code.program.ops read percept Fin.elim0 mem +
      legalizeReads percept.available (code.program.eval read percept Fin.elim0 mem).1 ≤
      maxWorkPerStep

def StoredCircuitWorkAgent.toCostedPolyAgent {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool}
    (wa : StoredCircuitWorkAgent iface obsCount read) : CostedPolyAgent iface :=
  wa.code.toCostedPolyAgent read

theorem StoredCircuitWorkAgent.toCostedPolyAgent_workWithin {iface : PolyInterface}
    {obsCount : Nat} {read : PolyPercept iface → Fin obsCount → Bool}
    (wa : StoredCircuitWorkAgent iface obsCount read) :
    WorkWithin wa.toCostedPolyAgent wa.maxWorkPerStep :=
  (wa.code.workWithin_iff read wa.maxWorkPerStep).mpr wa.workBounded

def StoredCircuitWorkAgent.toPolyWorkAgent {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool}
    (wa : StoredCircuitWorkAgent iface obsCount read) : PolyWorkAgent iface where
  toCostedPolyAgent := wa.toCostedPolyAgent
  maxWorkPerStep := wa.maxWorkPerStep
  workWithin := wa.toCostedPolyAgent_workWithin

structure StoredResourceBudget where
  mutableMemoryBits : Nat
  staticCodeBits : Nat
  maxWorkPerStep : Nat
  deriving DecidableEq

def StoredResourceBudget.le (tight loose : StoredResourceBudget) : Prop :=
  tight.mutableMemoryBits ≤ loose.mutableMemoryBits ∧
  tight.staticCodeBits ≤ loose.staticCodeBits ∧
  tight.maxWorkPerStep ≤ loose.maxWorkPerStep

theorem StoredResourceBudget.le_refl (budget : StoredResourceBudget) : budget.le budget :=
  ⟨le_rfl, le_rfl, le_rfl⟩

theorem StoredResourceBudget.le_trans {a b c : StoredResourceBudget}
    (h₁ : a.le b) (h₂ : b.le c) : a.le c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem StoredResourceBudget.le_antisymm {a b : StoredResourceBudget}
    (h₁ : a.le b) (h₂ : b.le a) : a = b := by
  cases a
  cases b
  simp only [StoredResourceBudget.le] at h₁ h₂
  have hm : _ = _ := Nat.le_antisymm h₁.1 h₂.1
  have hc : _ = _ := Nat.le_antisymm h₁.2.1 h₂.2.1
  have hw : _ = _ := Nat.le_antisymm h₁.2.2 h₂.2.2
  subst hm; subst hc; subst hw
  rfl

def StoredCodeWithin {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (budget : StoredResourceBudget) (code : StoredCircuitCode iface obsCount) : Prop :=
  code.memBits ≤ budget.mutableMemoryBits ∧
  code.codeBits ≤ budget.staticCodeBits ∧
  WorkWithin (code.toCostedPolyAgent read) budget.maxWorkPerStep

theorem StoredCodeWithin.mono {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool}
    {tight loose : StoredResourceBudget} {code : StoredCircuitCode iface obsCount}
    (hLe : tight.le loose) (hFits : StoredCodeWithin read tight code) :
    StoredCodeWithin read loose code :=
  ⟨hFits.1.trans hLe.1, hFits.2.1.trans hLe.2.1, hFits.2.2.mono hLe.2.2⟩

theorem StoredCodeWithin.memoryBitsWithin {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool}
    {budget : StoredResourceBudget} {code : StoredCircuitCode iface obsCount}
    (hFits : StoredCodeWithin read budget code) :
    MemoryBitsWithin (code.toCostedPolyAgent read).agent budget.mutableMemoryBits := by
  obtain ⟨embed⟩ := code.memoryBitsWithin read
  exact ⟨embed.trans
    ⟨Fin.castLE (Nat.pow_le_pow_right (by decide) hFits.1), Fin.castLE_injective _⟩⟩

theorem StoredCodeWithin.toKernel_memoryWithin {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget : StoredResourceBudget}
    {code : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount}
    (hFits : StoredCodeWithin read budget code) :
    Kernel.MemoryWithin (code.toCostedPolyAgent read).toKernel.agent budget.mutableMemoryBits :=
  hFits.memoryBitsWithin

structure StoredResourceGap {iface : PolyInterface} {obsCount : Nat} {Score : Type} [LT Score]
    (read : PolyPercept iface → Fin obsCount → Bool)
    (score : PolyAgent iface → Score)
    (tight loose : StoredResourceBudget) : Prop where
  looser : tight.le loose
  strictlyBetter : ∃ code : StoredCircuitCode iface obsCount,
    StoredCodeWithin read loose code ∧
    ∀ bounded : StoredCircuitCode iface obsCount,
      StoredCodeWithin read tight bounded →
      score (bounded.toCostedPolyAgent read).agent < score (code.toCostedPolyAgent read).agent

theorem not_storedResourceGap_self {iface : PolyInterface} {obsCount : Nat}
    {Score : Type} [LT Score] (irrefl : ∀ x : Score, ¬ x < x)
    (read : PolyPercept iface → Fin obsCount → Bool)
    (score : PolyAgent iface → Score) (budget : StoredResourceBudget) :
    ¬ StoredResourceGap read score budget budget := by
  intro gap
  obtain ⟨code, hFits, hBetter⟩ := gap.strictlyBetter
  exact irrefl _ (hBetter code hFits)

theorem StoredResourceGap.workDependent {iface : PolyInterface} {obsCount : Nat}
    {Score : Type} [LT Score] (irrefl : ∀ x : Score, ¬ x < x)
    {read : PolyPercept iface → Fin obsCount → Bool}
    {score : PolyAgent iface → Score} {M C tightWork looseWork : Nat}
    (gap : StoredResourceGap read score ⟨M, C, tightWork⟩ ⟨M, C, looseWork⟩) :
    ∃ target : Score, WorkDependent
      (fun work => ∀ code : StoredCircuitCode iface obsCount,
        StoredCodeWithin read ⟨M, C, work⟩ code →
        score (code.toCostedPolyAgent read).agent < target)
      tightWork looseWork := by
  obtain ⟨code, hFits, hBetter⟩ := gap.strictlyBetter
  exact ⟨score (code.toCostedPolyAgent read).agent, gap.looser.2.2, hBetter,
    fun hAll => irrefl _ (hAll code hFits)⟩

theorem StoredResourceGap.staticCodeDependent {iface : PolyInterface} {obsCount : Nat}
    {Score : Type} [LT Score] (irrefl : ∀ x : Score, ¬ x < x)
    {read : PolyPercept iface → Fin obsCount → Bool}
    {score : PolyAgent iface → Score} {M tightCode looseCode W : Nat}
    (gap : StoredResourceGap read score ⟨M, tightCode, W⟩ ⟨M, looseCode, W⟩) :
    ∃ target : Score, CapacityDependent
      (fun c => ∀ code : StoredCircuitCode iface obsCount,
        StoredCodeWithin read ⟨M, c, W⟩ code →
        score (code.toCostedPolyAgent read).agent < target)
      tightCode looseCode := by
  obtain ⟨code, hFits, hBetter⟩ := gap.strictlyBetter
  exact ⟨score (code.toCostedPolyAgent read).agent, gap.looser.2.1, hBetter,
    fun hAll => irrefl _ (hAll code hFits)⟩

theorem StoredResourceGap.memoryDependent {iface : PolyInterface} {obsCount : Nat}
    {Score : Type} [LT Score] (irrefl : ∀ x : Score, ¬ x < x)
    {read : PolyPercept iface → Fin obsCount → Bool}
    {score : PolyAgent iface → Score} {tightMem looseMem C W : Nat}
    (gap : StoredResourceGap read score ⟨tightMem, C, W⟩ ⟨looseMem, C, W⟩) :
    ∃ target : Score, CapacityDependent
      (fun m => ∀ code : StoredCircuitCode iface obsCount,
        StoredCodeWithin read ⟨m, C, W⟩ code →
        score (code.toCostedPolyAgent read).agent < target)
      tightMem looseMem := by
  obtain ⟨code, hFits, hBetter⟩ := gap.strictlyBetter
  exact ⟨score (code.toCostedPolyAgent read).agent, gap.looser.1, hBetter,
    fun hAll => irrefl _ (hAll code hFits)⟩

def storedCircuitKernelClass (fixed : Features.Interface) (obsCount : Nat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool) :
    CostedKernelClass fixed where
  Code := StoredCircuitWorkAgent (PolyInterface.ofFixed fixed) obsCount read
  decode wa := wa.toCostedPolyAgent.toKernel
  codeBits wa := wa.code.codeBits
  workBound wa := wa.maxWorkPerStep
  workValid wa := CostedPolyAgent.toKernel_workWithin wa.toCostedPolyAgent_workWithin

theorem storedCircuitKernelClass_withinResourceBudget_of_storedCodeWithin
    {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget : StoredResourceBudget}
    {code : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount}
    (hFits : StoredCodeWithin read budget code) :
    WithinResourceBudget (storedCircuitKernelClass fixed obsCount read).toParameterizedClass
      ⟨budget.mutableMemoryBits, budget.staticCodeBits, budget.maxWorkPerStep⟩
      (code.toCostedPolyAgent read).toKernel.agent := by
  let wa : StoredCircuitWorkAgent (PolyInterface.ofFixed fixed) obsCount read :=
    ⟨code, budget.maxWorkPerStep, (code.workWithin_iff read budget.maxWorkPerStep).mp hFits.2.2⟩
  exact ⟨hFits.toKernel_memoryWithin, wa, rfl, hFits.2.1, le_rfl⟩

def constLastStoredCode (iface : PolyInterface) (obsCount : Nat) :
    StoredCircuitCode iface obsCount where
  memBits := 0
  program := .halt ⟨iface.maxActions.word.toNat - 1,
    Nat.sub_lt iface.maxActions.positive Nat.one_pos⟩

theorem constLastStoredCode_codeBits (iface : PolyInterface) (obsCount : Nat) :
    (constLastStoredCode iface obsCount).codeBits =
      5 + (encodeNatBits (iface.maxActions.word.toNat - 1)).length := by
  simp only [StoredCircuitCode.codeBits, encodeStoredCode, constLastStoredCode, encodeTree,
    encodeNatBits_zero, List.length_append, List.length_cons, List.length_nil]
  omega

theorem constLastStoredCode_workWithin (iface : PolyInterface) (obsCount : Nat)
    (read : PolyPercept iface → Fin obsCount → Bool) :
    WorkWithin ((constLastStoredCode iface obsCount).toCostedPolyAgent read)
      iface.maxActions.word.toNat := by
  refine ((constLastStoredCode iface obsCount).workWithin_iff read _).mpr fun _ percept => ?_
  have hPos := iface.maxActions.positive
  let lastAct : PolyAction iface :=
    ⟨iface.maxActions.word.toNat - 1, Nat.sub_lt hPos Nat.one_pos⟩
  change 0 + legalizeReads percept.available lastAct ≤ iface.maxActions.word.toNat
  rw [Nat.zero_add]
  by_cases hLegal : PolyAction.Legal percept.available lastAct
  · rw [legalizeReads_of_legal hLegal]
    exact hPos
  · rw [legalizeReads_of_not_legal hLegal]
    have hNe : percept.available.firstLegal ≠ lastAct := by
      intro hEq
      have hAllow := percept.available.firstLegal_allowed
      simp only [hEq] at hAllow
      exact hLegal hAllow
    have hValNe : percept.available.firstLegal.val ≠ iface.maxActions.word.toNat - 1 := fun eq =>
      hNe (Fin.ext eq)
    have hLt := percept.available.firstLegal.isLt
    omega

theorem constLastStoredCode_within (iface : PolyInterface) (obsCount : Nat)
    (read : PolyPercept iface → Fin obsCount → Bool)
    {M C W : Nat}
    (hCode : 5 + (encodeNatBits (iface.maxActions.word.toNat - 1)).length ≤ C)
    (hWork : iface.maxActions.word.toNat ≤ W) :
    StoredCodeWithin read ⟨M, C, W⟩ (constLastStoredCode iface obsCount) :=
  ⟨Nat.zero_le M, by rw [constLastStoredCode_codeBits]; exact hCode,
    (constLastStoredCode_workWithin iface obsCount read).mono hWork⟩

private def storedEvalWithOracle {iface : PolyInterface} {obsCount memBits : Nat}
    (obsVal : Fin obsCount → Bool) (maskVal : PolyAction iface → Bool) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → PolyAction iface × (Fin memBits → Bool)
  | _, _, mem, .halt act => (act, mem)
  | _, env, mem, .const b next => storedEvalWithOracle obsVal maskVal (snocWire env b) mem next
  | _, env, mem, .probeObs idx next =>
    storedEvalWithOracle obsVal maskVal (snocWire env (obsVal idx)) mem next
  | _, env, mem, .probeMask a next =>
    storedEvalWithOracle obsVal maskVal (snocWire env (maskVal a)) mem next
  | _, env, mem, .readMem addr next =>
    storedEvalWithOracle obsVal maskVal (snocWire env (mem addr)) mem next
  | _, env, mem, .writeMem addr u next =>
    storedEvalWithOracle obsVal maskVal env (updateBit mem addr (env u)) next
  | _, env, mem, .gate1 op u next =>
    storedEvalWithOracle obsVal maskVal (snocWire env (op.apply (env u))) mem next
  | _, env, mem, .gate2 op u v next =>
    storedEvalWithOracle obsVal maskVal (snocWire env (op.apply (env u) (env v))) mem next
  | _, env, mem, .branch u onFalse onTrue =>
    if env u then storedEvalWithOracle obsVal maskVal env mem onTrue
    else storedEvalWithOracle obsVal maskVal env mem onFalse

private def storedOpsWithOracle {iface : PolyInterface} {obsCount memBits : Nat}
    (obsVal : Fin obsCount → Bool) (maskVal : PolyAction iface → Bool) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Nat
  | _, _, _, .halt _ => 0
  | _, env, mem, .const b next => storedOpsWithOracle obsVal maskVal (snocWire env b) mem next + 1
  | _, env, mem, .probeObs idx next =>
    storedOpsWithOracle obsVal maskVal (snocWire env (obsVal idx)) mem next + 1
  | _, env, mem, .probeMask a next =>
    storedOpsWithOracle obsVal maskVal (snocWire env (maskVal a)) mem next + 1
  | _, env, mem, .readMem addr next =>
    storedOpsWithOracle obsVal maskVal (snocWire env (mem addr)) mem next + 1
  | _, env, mem, .writeMem addr u next =>
    storedOpsWithOracle obsVal maskVal env (updateBit mem addr (env u)) next + 1
  | _, env, mem, .gate1 op u next =>
    storedOpsWithOracle obsVal maskVal (snocWire env (op.apply (env u))) mem next + 1
  | _, env, mem, .gate2 op u v next =>
    storedOpsWithOracle obsVal maskVal (snocWire env (op.apply (env u) (env v))) mem next + 1
  | _, env, mem, .branch u onFalse onTrue =>
    (if env u then storedOpsWithOracle obsVal maskVal env mem onTrue
      else storedOpsWithOracle obsVal maskVal env mem onFalse) + 1

private def storedMaskProbesWithOracle {iface : PolyInterface} {obsCount memBits : Nat}
    (obsVal : Fin obsCount → Bool) (maskVal : PolyAction iface → Bool) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      MemoryCircuitTree iface obsCount memBits n → Finset (PolyAction iface)
  | _, _, _, .halt _ => ∅
  | _, env, mem, .const b next =>
    storedMaskProbesWithOracle obsVal maskVal (snocWire env b) mem next
  | _, env, mem, .probeObs idx next =>
    storedMaskProbesWithOracle obsVal maskVal (snocWire env (obsVal idx)) mem next
  | _, env, mem, .probeMask a next =>
    insert a (storedMaskProbesWithOracle obsVal maskVal (snocWire env (maskVal a)) mem next)
  | _, env, mem, .readMem addr next =>
    storedMaskProbesWithOracle obsVal maskVal (snocWire env (mem addr)) mem next
  | _, env, mem, .writeMem addr u next =>
    storedMaskProbesWithOracle obsVal maskVal env (updateBit mem addr (env u)) next
  | _, env, mem, .gate1 op u next =>
    storedMaskProbesWithOracle obsVal maskVal (snocWire env (op.apply (env u))) mem next
  | _, env, mem, .gate2 op u v next =>
    storedMaskProbesWithOracle obsVal maskVal (snocWire env (op.apply (env u) (env v))) mem next
  | _, env, mem, .branch u onFalse onTrue =>
    if env u then storedMaskProbesWithOracle obsVal maskVal env mem onTrue
    else storedMaskProbesWithOracle obsVal maskVal env mem onFalse

private theorem stored_allFalse_trace_match {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (obsVal : Fin obsCount → Bool)
    (j : PolyAction iface)
    (hObs : ∀ idx, read (singletonMaskPercept iface j) idx = obsVal idx) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n),
      j ∉ storedMaskProbesWithOracle obsVal (fun _ => false) env mem tree →
      tree.eval read (singletonMaskPercept iface j) env mem =
          storedEvalWithOracle obsVal (fun _ => false) env mem tree ∧
        tree.ops read (singletonMaskPercept iface j) env mem =
          storedOpsWithOracle obsVal (fun _ => false) env mem tree
  | _, _, _, .halt _, _ => ⟨rfl, rfl⟩
  | _, env, mem, .const b next, hNot => by
    obtain ⟨hE, hO⟩ :=
      stored_allFalse_trace_match read obsVal j hObs (snocWire env b) mem next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, mem, .probeObs idx next, hNot => by
    have hEq := hObs idx
    obtain ⟨hE, hO⟩ :=
      stored_allFalse_trace_match read obsVal j hObs (snocWire env (obsVal idx)) mem next hNot
    exact ⟨by simp [MemoryCircuitTree.eval, storedEvalWithOracle, hEq, hE],
      by simp [MemoryCircuitTree.ops, storedOpsWithOracle, hEq, hO]⟩
  | _, env, mem, .probeMask a next, hNot => by
    have hNe : j ≠ a := fun eq => hNot (by simp [storedMaskProbesWithOracle, eq])
    have hSub : j ∉ storedMaskProbesWithOracle obsVal (fun _ => false)
        (snocWire env false) mem next :=
      fun hMem => hNot (Finset.mem_insert_of_mem hMem)
    have hMaskFalse : (singletonMaskPercept iface j).available.allowed[a] = false := by
      change (singletonMask iface.maxActions j).allowed[a] = false
      rw [singletonMask_allowed]
      exact decide_eq_false hNe.symm
    obtain ⟨hE, hO⟩ :=
      stored_allFalse_trace_match read obsVal j hObs (snocWire env false) mem next hSub
    exact ⟨by simp [MemoryCircuitTree.eval, storedEvalWithOracle, hMaskFalse, hE],
      by simp [MemoryCircuitTree.ops, storedOpsWithOracle, hMaskFalse, hO]⟩
  | _, env, mem, .readMem addr next, hNot => by
    obtain ⟨hE, hO⟩ :=
      stored_allFalse_trace_match read obsVal j hObs (snocWire env (mem addr)) mem next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, mem, .writeMem addr u next, hNot => by
    obtain ⟨hE, hO⟩ :=
      stored_allFalse_trace_match read obsVal j hObs env (updateBit mem addr (env u)) next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, mem, .gate1 op u next, hNot => by
    obtain ⟨hE, hO⟩ :=
      stored_allFalse_trace_match read obsVal j hObs (snocWire env (op.apply (env u))) mem next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, mem, .gate2 op u v next, hNot => by
    obtain ⟨hE, hO⟩ :=
      stored_allFalse_trace_match read obsVal j hObs
        (snocWire env (op.apply (env u) (env v))) mem next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, mem, .branch u onFalse onTrue, hNot => by
    by_cases hb : env u = true
    · have hSub : j ∉ storedMaskProbesWithOracle obsVal (fun _ => false) env mem onTrue := by
        simpa [storedMaskProbesWithOracle, hb] using hNot
      obtain ⟨hE, hO⟩ := stored_allFalse_trace_match read obsVal j hObs env mem onTrue hSub
      exact ⟨by simp [MemoryCircuitTree.eval, storedEvalWithOracle, hb, hE],
        by simp [MemoryCircuitTree.ops, storedOpsWithOracle, hb, hO]⟩
    · have hSub : j ∉ storedMaskProbesWithOracle obsVal (fun _ => false) env mem onFalse := by
        simpa [storedMaskProbesWithOracle, hb] using hNot
      obtain ⟨hE, hO⟩ := stored_allFalse_trace_match read obsVal j hObs env mem onFalse hSub
      exact ⟨by simp [MemoryCircuitTree.eval, storedEvalWithOracle, hb, hE],
        by simp [MemoryCircuitTree.ops, storedOpsWithOracle, hb, hO]⟩

private theorem stored_maskProbes_card_le_ops {iface : PolyInterface} {obsCount memBits : Nat}
    (obsVal : Fin obsCount → Bool) (maskVal : PolyAction iface → Bool) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n),
      (storedMaskProbesWithOracle obsVal maskVal env mem tree).card ≤
        storedOpsWithOracle obsVal maskVal env mem tree
  | _, _, _, .halt _ => Nat.le_refl 0
  | _, env, mem, .const b next =>
    Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal (snocWire env b) mem next)
      (Nat.le_succ _)
  | _, env, mem, .probeObs idx next =>
    Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal
      (snocWire env (obsVal idx)) mem next) (Nat.le_succ _)
  | _, env, mem, .probeMask a next => by
    have ih := stored_maskProbes_card_le_ops obsVal maskVal (snocWire env (maskVal a)) mem next
    have hIns := Finset.card_insert_le a (storedMaskProbesWithOracle obsVal maskVal
      (snocWire env (maskVal a)) mem next)
    simp only [storedMaskProbesWithOracle, storedOpsWithOracle]
    omega
  | _, env, mem, .readMem addr next =>
    Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal (snocWire env (mem addr)) mem next)
      (Nat.le_succ _)
  | _, env, mem, .writeMem addr u next =>
    Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal env
      (updateBit mem addr (env u)) next) (Nat.le_succ _)
  | _, env, mem, .gate1 op u next =>
    Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal
      (snocWire env (op.apply (env u))) mem next) (Nat.le_succ _)
  | _, env, mem, .gate2 op u v next =>
    Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal
      (snocWire env (op.apply (env u) (env v))) mem next) (Nat.le_succ _)
  | _, env, mem, .branch u onFalse onTrue => by
    simp only [storedMaskProbesWithOracle, storedOpsWithOracle]
    split
    · exact Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal env mem onTrue)
        (Nat.le_succ _)
    · exact Nat.le_trans (stored_maskProbes_card_le_ops obsVal maskVal env mem onFalse)
        (Nat.le_succ _)

private theorem stored_allFalse_prefix_dichotomy {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (obsVal : Fin obsCount → Bool)
    (hObs : ∀ j idx, read (singletonMaskPercept iface j) idx = obsVal idx) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (tree : MemoryCircuitTree iface obsCount memBits n) (budget : Nat),
      storedOpsWithOracle obsVal (fun _ => false) env mem tree ≤ budget ∨
      ∃ S : Finset (PolyAction iface), S.card ≤ budget ∧
        ∀ j : PolyAction iface, j ∉ S →
          budget < tree.ops read (singletonMaskPercept iface j) env mem
  | _, _, _, .halt _, _ => Or.inl (Nat.zero_le _)
  | _, env, mem, .const b next, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases stored_allFalse_prefix_dichotomy read obsVal hObs (snocWire env b) mem next k with
        hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, mem, .probeObs idx next, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases stored_allFalse_prefix_dichotomy read obsVal hObs
        (snocWire env (obsVal idx)) mem next k with hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · refine Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => ?_⟩
        simp only [MemoryCircuitTree.ops, hObs j idx]
        exact Nat.succ_lt_succ (hGt j hj)
  | _, env, mem, .probeMask a next, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases stored_allFalse_prefix_dichotomy read obsVal hObs
        (snocWire env false) mem next k with hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · refine Or.inr ⟨insert a S, Nat.le_trans (Finset.card_insert_le a S) (Nat.succ_le_succ hC),
          fun j hj => ?_⟩
        have hNe : j ≠ a := fun eq => hj (eq ▸ Finset.mem_insert_self a S)
        have hNotS : j ∉ S := fun hMem => hj (Finset.mem_insert_of_mem hMem)
        have hMaskFalse : (singletonMaskPercept iface j).available.allowed[a] = false := by
          change (singletonMask iface.maxActions j).allowed[a] = false
          rw [singletonMask_allowed]
          exact decide_eq_false hNe.symm
        simp only [MemoryCircuitTree.ops, hMaskFalse]
        exact Nat.succ_lt_succ (hGt j hNotS)
  | _, env, mem, .readMem addr next, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases stored_allFalse_prefix_dichotomy read obsVal hObs
        (snocWire env (mem addr)) mem next k with hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, mem, .writeMem addr u next, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases stored_allFalse_prefix_dichotomy read obsVal hObs env
        (updateBit mem addr (env u)) next k with hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, mem, .gate1 op u next, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases stored_allFalse_prefix_dichotomy read obsVal hObs
        (snocWire env (op.apply (env u))) mem next k with hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, mem, .gate2 op u v next, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases stored_allFalse_prefix_dichotomy read obsVal hObs
        (snocWire env (op.apply (env u) (env v))) mem next k with hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, mem, .branch u onFalse onTrue, budget => by
    cases budget with
    | zero => exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      by_cases hb : env u = true
      · rcases stored_allFalse_prefix_dichotomy read obsVal hObs env mem onTrue k with
          hLe | ⟨S, hC, hGt⟩
        · exact Or.inl (by simpa [storedOpsWithOracle, hb] using Nat.succ_le_succ hLe)
        · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => by
            simpa [MemoryCircuitTree.ops, hb] using Nat.succ_lt_succ (hGt j hj)⟩
      · rcases stored_allFalse_prefix_dichotomy read obsVal hObs env mem onFalse k with
          hLe | ⟨S, hC, hGt⟩
        · exact Or.inl (by simpa [storedOpsWithOracle, hb] using Nat.succ_le_succ hLe)
        · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => by
            simpa [MemoryCircuitTree.ops, hb] using Nat.succ_lt_succ (hGt j hj)⟩

theorem storedCircuitWorkAgent_work_ge_maxActions {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} (hIndep : MaskIndependentProbe read)
    (wa : StoredCircuitWorkAgent iface obsCount read) :
    iface.maxActions.word.toNat ≤ wa.maxWorkPerStep := by
  let m := iface.maxActions.word.toNat
  have hPos : 0 < m := iface.maxActions.positive
  let initMem : Fin wa.code.memBits → Bool := fun _ => false
  by_cases hm : m = 1
  · have hB := wa.workBounded initMem (defaultPolyPercept iface)
    have hLeg := legalizeReads_ge_one (defaultPolyPercept iface).available
      (wa.code.program.eval read (defaultPolyPercept iface) Fin.elim0 initMem).1
    omega
  · have hm2 : 2 ≤ m := by omega
    let obsVal : Fin obsCount → Bool := read (defaultPolyPercept iface)
    have hObs : ∀ j idx, read (singletonMaskPercept iface j) idx = obsVal idx := fun j idx =>
      hIndep (singletonMaskPercept iface j) (defaultPolyPercept iface) rfl rfl rfl idx
    rcases stored_allFalse_prefix_dichotomy read obsVal hObs Fin.elim0 initMem wa.code.program
        (m - 2) with hShort | ⟨S, hSCard, hGt⟩
    · let p := storedOpsWithOracle obsVal (fun _ => false) Fin.elim0 initMem wa.code.program
      let S := storedMaskProbesWithOracle obsVal (fun _ => false) Fin.elim0 initMem wa.code.program
      let a := (storedEvalWithOracle obsVal (fun _ => false) Fin.elim0 initMem wa.code.program).1
      have hSLe : S.card ≤ p :=
        stored_maskProbes_card_le_ops obsVal (fun _ => false) Fin.elim0 initMem _
      let T : Finset (Fin m) := Finset.univ \ insert a S
      have hTCard : m - (p + 1) ≤ T.card := by
        have hCardDiff : T.card ≥ Finset.univ.card - (insert a S).card :=
          Finset.le_card_sdiff (insert a S) Finset.univ
        have hUniv : (Finset.univ : Finset (Fin m)).card = m := by simp
        have hIns : (insert a S).card ≤ S.card + 1 := Finset.card_insert_le a S
        omega
      have hTNonempty : T.Nonempty := Finset.card_pos.mp (by omega)
      let j : Fin m := T.max' hTNonempty
      have hjMem : j ∈ T := Finset.max'_mem T hTNonempty
      have hjNotIns : j ∉ insert a S := (Finset.mem_sdiff.mp hjMem).2
      have hjNeA : j ≠ a := fun eq => hjNotIns (eq ▸ Finset.mem_insert_self a S)
      have hjNotS : j ∉ S := fun hMem => hjNotIns (Finset.mem_insert_of_mem hMem)
      have hTSub : T ⊆ Finset.univ.filter (fun x : Fin m => x.val ≤ j.val) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.le_max' T x hx⟩
      have hFilterCard :
          (Finset.univ.filter (fun x : Fin m => x.val ≤ j.val)).card = j.val + 1 := by
        have hImg : (Finset.range (j.val + 1)).attach.image
            (fun y =>
              (⟨y.val, Nat.lt_of_lt_of_le (Finset.mem_range.mp y.property) j.isLt⟩ : Fin m)) =
            Finset.univ.filter (fun x : Fin m => x.val ≤ j.val) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_range, Finset.mem_filter, Finset.mem_univ]
          constructor
          · rintro ⟨y, hy, rfl⟩
            dsimp only
            omega
          · intro hLe
            exact ⟨x.val, by omega, Fin.ext rfl⟩
        rw [← hImg, Finset.card_image_of_injective]
        · simp
        · intro x y hEq
          exact Subtype.ext (congrArg Fin.val hEq)
      have hJGe : m ≤ p + j.val + 2 := by
        have hLe := Finset.card_le_card hTSub
        rw [hFilterCard] at hLe
        omega
      obtain ⟨hEval, hOps⟩ := stored_allFalse_trace_match read obsVal j (hObs j) Fin.elim0 initMem
        wa.code.program hjNotS
      have hB := wa.workBounded initMem (singletonMaskPercept iface j)
      have hIllegal : ¬ PolyAction.Legal (singletonMaskPercept iface j).available a := by
        unfold PolyAction.Legal
        change (singletonMask iface.maxActions j).allowed[a] ≠ true
        rw [singletonMask_allowed]
        simp [hjNeA.symm]
      have hLeg : legalizeReads (singletonMaskPercept iface j).available a = j.val + 2 := by
        rw [legalizeReads_of_not_legal hIllegal]
        change (singletonMask iface.maxActions j).firstLegal.val + 2 = j.val + 2
        rw [singletonMask_firstLegal]
      rw [hOps, hEval] at hB
      change p + legalizeReads (singletonMaskPercept iface j).available a ≤ wa.maxWorkPerStep at hB
      rw [hLeg] at hB
      omega
    · have hDiffPos : 0 < (Finset.univ \ S).card := by
        have hCardDiff : (Finset.univ \ S).card ≥ Finset.univ.card - S.card :=
          Finset.le_card_sdiff S Finset.univ
        have hUniv : (Finset.univ : Finset (Fin m)).card = m := by simp
        omega
      obtain ⟨j, hjMem⟩ := Finset.card_pos.mp hDiffPos
      have hjNotS : j ∉ S := (Finset.mem_sdiff.mp hjMem).2
      have hOpsGt := hGt j hjNotS
      have hB := wa.workBounded initMem (singletonMaskPercept iface j)
      have hLeg := legalizeReads_ge_one (singletonMaskPercept iface j).available
        (wa.code.program.eval read (singletonMaskPercept iface j) Fin.elim0 initMem).1
      omega

theorem storedCircuit_maxActions_floor_sharp (iface : PolyInterface) (obsCount : Nat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hIndep : MaskIndependentProbe read) :
    (∀ (wa : StoredCircuitWorkAgent iface obsCount read),
      iface.maxActions.word.toNat ≤ wa.maxWorkPerStep) ∧
    WorkWithin ((constLastStoredCode iface obsCount).toCostedPolyAgent read)
      iface.maxActions.word.toNat :=
  ⟨fun wa => storedCircuitWorkAgent_work_ge_maxActions hIndep wa,
    constLastStoredCode_workWithin iface obsCount read⟩

abbrev StoredSource (iface : PolyInterface) (obsCount memBits : Nat) : Type :=
  (Fin obsCount ⊕ PolyAction iface) ⊕ Fin memBits

def readStoredSource {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (percept : PolyPercept iface) (initMem : Fin memBits → Bool) :
    StoredSource iface obsCount memBits → Bool
  | .inl (.inl idx) => read percept idx
  | .inl (.inr a) => percept.available.allowed[a]
  | .inr addr => initMem addr

def MemoryCircuitTree.allBranchDepsAux {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin memBits → Bool) →
      (Fin n → Finset (StoredSource iface obsCount memBits)) →
      (Fin memBits → Finset (StoredSource iface obsCount memBits)) →
      MemoryCircuitTree iface obsCount memBits n →
      Finset (StoredSource iface obsCount memBits)
  | _, _, _, _, _, .halt _ => ∅
  | _, env, mem, wDeps, mDeps, .const b next =>
    next.allBranchDepsAux read percept (snocWire env b) mem (snocWire wDeps ∅) mDeps
  | _, env, mem, wDeps, mDeps, .probeObs idx next =>
    next.allBranchDepsAux read percept (snocWire env (read percept idx)) mem
      (snocWire wDeps {.inl (.inl idx)}) mDeps
  | _, env, mem, wDeps, mDeps, .probeMask a next =>
    next.allBranchDepsAux read percept (snocWire env percept.available.allowed[a]) mem
      (snocWire wDeps {.inl (.inr a)}) mDeps
  | _, env, mem, wDeps, mDeps, .readMem addr next =>
    next.allBranchDepsAux read percept (snocWire env (mem addr)) mem
      (snocWire wDeps (mDeps addr)) mDeps
  | _, env, mem, wDeps, mDeps, .writeMem addr u next =>
    next.allBranchDepsAux read percept env (updateBit mem addr (env u)) wDeps
      (updateBit mDeps addr (wDeps u))
  | _, env, mem, wDeps, mDeps, .gate1 op u next =>
    next.allBranchDepsAux read percept (snocWire env (op.apply (env u))) mem
      (snocWire wDeps (wDeps u)) mDeps
  | _, env, mem, wDeps, mDeps, .gate2 op u v next =>
    next.allBranchDepsAux read percept (snocWire env (op.apply (env u) (env v))) mem
      (snocWire wDeps (wDeps u ∪ wDeps v)) mDeps
  | _, env, mem, wDeps, mDeps, .branch u onFalse onTrue =>
    wDeps u ∪ (if env u then onTrue.allBranchDepsAux read percept env mem wDeps mDeps
      else onFalse.allBranchDepsAux read percept env mem wDeps mDeps)

def MemoryCircuitTree.allBranchDeps {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    Finset (StoredSource iface obsCount memBits) :=
  tree.allBranchDepsAux read percept Fin.elim0 initMem Fin.elim0 (fun addr => {.inr addr})

private theorem MemoryCircuitTree.eq_of_agree_allBranchDeps_aux {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (p₁ p₂ : PolyPercept iface) (initMem₁ initMem₂ : Fin memBits → Bool) :
    ∀ {n : Nat} (env₁ env₂ : Fin n → Bool) (mem₁ mem₂ : Fin memBits → Bool)
      (wDeps : Fin n → Finset (StoredSource iface obsCount memBits))
      (mDeps : Fin memBits → Finset (StoredSource iface obsCount memBits))
      (tree : MemoryCircuitTree iface obsCount memBits n),
      (∀ i : Fin n,
        (∀ s ∈ wDeps i,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        env₁ i = env₂ i) →
      (∀ a : Fin memBits,
        (∀ s ∈ mDeps a,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        mem₁ a = mem₂ a) →
      (∀ s ∈ tree.allBranchDepsAux read p₁ env₁ mem₁ wDeps mDeps,
        readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
      (tree.eval read p₁ env₁ mem₁).1 = (tree.eval read p₂ env₂ mem₂).1 ∧
        tree.allBranchDepsAux read p₁ env₁ mem₁ wDeps mDeps =
          tree.allBranchDepsAux read p₂ env₂ mem₂ wDeps mDeps ∧
        tree.ops read p₁ env₁ mem₁ = tree.ops read p₂ env₂ mem₂
  | _, _, _, _, _, _, _, .halt _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .const b next, hEnv, hMem, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire wDeps ∅ i,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        snocWire env₁ b i = snocWire env₂ b i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte]
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
      (snocWire env₁ b) (snocWire env₂ b) mem₁ mem₂ (snocWire wDeps ∅) mDeps hNextEnv hMem hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .probeObs idx next, hEnv, hMem, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire wDeps ({.inl (.inl idx)} : Finset (StoredSource iface obsCount memBits)) i,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        snocWire env₁ (read p₁ idx) i = snocWire env₂ (read p₂ idx) i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hS (.inl (.inl idx)) (Finset.mem_singleton_self _)
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
      (snocWire env₁ (read p₁ idx)) (snocWire env₂ (read p₂ idx)) mem₁ mem₂
      (snocWire wDeps ({Sum.inl (Sum.inl idx)} : Finset (StoredSource iface obsCount memBits)))
      mDeps hNextEnv hMem hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .probeMask a next, hEnv, hMem, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire wDeps
            ({Sum.inl (Sum.inr a)} : Finset (StoredSource iface obsCount memBits)) i,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        snocWire env₁ p₁.available.allowed[a] i = snocWire env₂ p₂.available.allowed[a] i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hS (.inl (.inr a)) (Finset.mem_singleton_self _)
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
      (snocWire env₁ p₁.available.allowed[a]) (snocWire env₂ p₂.available.allowed[a]) mem₁ mem₂
      (snocWire wDeps ({Sum.inl (Sum.inr a)} : Finset (StoredSource iface obsCount memBits)))
      mDeps hNextEnv hMem hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .readMem addr next, hEnv, hMem, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire wDeps (mDeps addr) i,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        snocWire env₁ (mem₁ addr) i = snocWire env₂ (mem₂ addr) i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hMem addr hS
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
      (snocWire env₁ (mem₁ addr)) (snocWire env₂ (mem₂ addr)) mem₁ mem₂
      (snocWire wDeps (mDeps addr)) mDeps hNextEnv hMem hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | _, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .writeMem addr u next, hEnv, hMem, hAgree => by
    have hNextMem : ∀ a : Fin memBits,
        (∀ s ∈ updateBit mDeps addr (wDeps u) a,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        updateBit mem₁ addr (env₁ u) a = updateBit mem₂ addr (env₂ u) a := by
      intro a hS
      by_cases hEq : a = addr
      · subst hEq
        simp only [updateBit_same] at hS ⊢
        exact hEnv u hS
      · simp only [updateBit_ne _ _ hEq] at hS ⊢
        exact hMem a hS
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
      env₁ env₂ (updateBit mem₁ addr (env₁ u)) (updateBit mem₂ addr (env₂ u))
      wDeps (updateBit mDeps addr (wDeps u)) hEnv hNextMem hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .gate1 op u next, hEnv, hMem, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire wDeps (wDeps u) i,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        snocWire env₁ (op.apply (env₁ u)) i = snocWire env₂ (op.apply (env₂ u)) i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact congrArg op.apply (hEnv u hS)
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
      (snocWire env₁ (op.apply (env₁ u))) (snocWire env₂ (op.apply (env₂ u))) mem₁ mem₂
      (snocWire wDeps (wDeps u)) mDeps hNextEnv hMem hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .gate2 op u v next, hEnv, hMem, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire wDeps (wDeps u ∪ wDeps v) i,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s) →
        snocWire env₁ (op.apply (env₁ u) (env₁ v)) i =
          snocWire env₂ (op.apply (env₂ u) (env₂ v)) i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        have hu := hEnv u fun s hs => hS s (Finset.mem_union_left _ hs)
        have hv := hEnv v fun s hs => hS s (Finset.mem_union_right _ hs)
        rw [hu, hv]
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
      (snocWire env₁ (op.apply (env₁ u) (env₁ v))) (snocWire env₂ (op.apply (env₂ u) (env₂ v)))
      mem₁ mem₂ (snocWire wDeps (wDeps u ∪ wDeps v)) mDeps hNextEnv hMem hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | _, env₁, env₂, mem₁, mem₂, wDeps, mDeps, .branch u onFalse onTrue, hEnv, hMem, hAgree => by
    have hU : env₁ u = env₂ u :=
      hEnv u fun s hs => hAgree s (Finset.mem_union_left _ hs)
    by_cases hb : env₁ u = true
    · have hb₂ : env₂ u = true := by rw [← hU, hb]
      have hSub : ∀ s ∈ onTrue.allBranchDepsAux read p₁ env₁ mem₁ wDeps mDeps,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s := fun s hs =>
        hAgree s (Finset.mem_union_right _ (by simp [hb, hs]))
      obtain ⟨hE, hB, hO⟩ := onTrue.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
        env₁ env₂ mem₁ mem₂ wDeps mDeps hEnv hMem hSub
      refine ⟨by simp [MemoryCircuitTree.eval, hb, hb₂, hE],
        by simp [MemoryCircuitTree.allBranchDepsAux, hb, hb₂, hB],
        by simp [MemoryCircuitTree.ops, hb, hb₂, hO]⟩
    · have hb₂ : env₂ u ≠ true := by rw [← hU]; exact hb
      have hSub : ∀ s ∈ onFalse.allBranchDepsAux read p₁ env₁ mem₁ wDeps mDeps,
          readStoredSource read p₁ initMem₁ s = readStoredSource read p₂ initMem₂ s := fun s hs =>
        hAgree s (Finset.mem_union_right _ (by simp [hb, hs]))
      obtain ⟨hE, hB, hO⟩ := onFalse.eq_of_agree_allBranchDeps_aux read p₁ p₂ initMem₁ initMem₂
        env₁ env₂ mem₁ mem₂ wDeps mDeps hEnv hMem hSub
      refine ⟨by simp [MemoryCircuitTree.eval, hb, hb₂, hE],
        by simp [MemoryCircuitTree.allBranchDepsAux, hb, hb₂, hB],
        by simp [MemoryCircuitTree.ops, hb, hb₂, hO]⟩

theorem MemoryCircuitTree.eq_of_agree_allBranchDeps {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (p₁ p₂ : PolyPercept iface) (mem₁ mem₂ : Fin memBits → Bool)
    (tree : MemoryCircuitTree iface obsCount memBits 0)
    (hAgree : ∀ s ∈ tree.allBranchDeps read p₁ mem₁,
      readStoredSource read p₁ mem₁ s = readStoredSource read p₂ mem₂ s) :
    (tree.eval read p₁ Fin.elim0 mem₁).1 = (tree.eval read p₂ Fin.elim0 mem₂).1 ∧
      tree.allBranchDeps read p₁ mem₁ = tree.allBranchDeps read p₂ mem₂ ∧
      tree.ops read p₁ Fin.elim0 mem₁ = tree.ops read p₂ Fin.elim0 mem₂ :=
  tree.eq_of_agree_allBranchDeps_aux read p₁ p₂ mem₁ mem₂ Fin.elim0 Fin.elim0 mem₁ mem₂
    Fin.elim0
    (fun addr => ({Sum.inr addr} : Finset (StoredSource iface obsCount memBits)))
    (fun i => Fin.elim0 i)
    (fun addr hS => hS (.inr addr) (Finset.mem_singleton_self _)) hAgree

private theorem MemoryCircuitTree.allBranchDeps_subset_of_covered {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (wDeps : Fin n → Finset (StoredSource iface obsCount memBits))
      (mDeps : Fin memBits → Finset (StoredSource iface obsCount memBits))
      (S : Finset (StoredSource iface obsCount memBits))
      (tree : MemoryCircuitTree iface obsCount memBits n),
      (∀ i : Fin n, wDeps i ⊆ S) →
      (∀ a : Fin memBits, mDeps a ⊆ insert (.inr a) S) →
      ∃ T : Finset (StoredSource iface obsCount memBits),
        tree.allBranchDepsAux read percept env mem wDeps mDeps ⊆ S ∪ T ∧
        T.card ≤ tree.obsMaskProbeCount read percept env mem +
          tree.readMemCount read percept env mem
  | _, _, _, _, _, _, .halt _, _, _ => ⟨∅, Finset.empty_subset _, Nat.le_refl 0⟩
  | _, env, mem, wDeps, mDeps, S, .const b next, hW, hM => by
    refine next.allBranchDeps_subset_of_covered read percept (snocWire env b) mem
      (snocWire wDeps ∅) mDeps S ?_ hM
    intro i
    unfold snocWire
    split
    · exact hW _
    · exact Finset.empty_subset S
  | _, env, mem, wDeps, mDeps, S, .probeObs idx next, hW, hM => by
    have hW' : ∀ i, snocWire wDeps {.inl (.inl idx)} i ⊆ insert (.inl (.inl idx)) S := by
      intro i
      unfold snocWire
      split
      · exact (hW _).trans (Finset.subset_insert _ _)
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
        exact Finset.mem_insert_self _ _
    have hM' : ∀ a, mDeps a ⊆ insert (.inr a) (insert (.inl (.inl idx)) S) := fun a s hs => by
      have h := hM a hs
      simp only [Finset.mem_insert] at h ⊢
      tauto
    obtain ⟨T, hSub, hCard⟩ := next.allBranchDeps_subset_of_covered read percept
      (snocWire env (read percept idx)) mem (snocWire wDeps {.inl (.inl idx)}) mDeps
      (insert (.inl (.inl idx)) S) hW' hM'
    refine ⟨insert (.inl (.inl idx)) T, ?_, ?_⟩
    · intro s hs
      have h := hSub hs
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢
      tauto
    · have hIns := Finset.card_insert_le (.inl (.inl idx) : StoredSource iface obsCount memBits) T
      simp only [MemoryCircuitTree.obsMaskProbeCount, MemoryCircuitTree.readMemCount]
      omega
  | _, env, mem, wDeps, mDeps, S, .probeMask a next, hW, hM => by
    have hW' : ∀ i, snocWire wDeps {.inl (.inr a)} i ⊆ insert (.inl (.inr a)) S := by
      intro i
      unfold snocWire
      split
      · exact (hW _).trans (Finset.subset_insert _ _)
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
        exact Finset.mem_insert_self _ _
    have hM' : ∀ addr, mDeps addr ⊆ insert (.inr addr) (insert (.inl (.inr a)) S) :=
      fun addr s hs => by
        have h := hM addr hs
        simp only [Finset.mem_insert] at h ⊢
        tauto
    obtain ⟨T, hSub, hCard⟩ := next.allBranchDeps_subset_of_covered read percept
      (snocWire env percept.available.allowed[a]) mem (snocWire wDeps {.inl (.inr a)}) mDeps
      (insert (.inl (.inr a)) S) hW' hM'
    refine ⟨insert (.inl (.inr a)) T, ?_, ?_⟩
    · intro s hs
      have h := hSub hs
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢
      tauto
    · have hIns := Finset.card_insert_le (.inl (.inr a) : StoredSource iface obsCount memBits) T
      simp only [MemoryCircuitTree.obsMaskProbeCount, MemoryCircuitTree.readMemCount]
      omega
  | _, env, mem, wDeps, mDeps, S, .readMem addr next, hW, hM => by
    have hW' : ∀ i, snocWire wDeps (mDeps addr) i ⊆ insert (.inr addr) S := by
      intro i
      unfold snocWire
      split
      · exact (hW _).trans (Finset.subset_insert _ _)
      · exact hM addr
    have hM' : ∀ a, mDeps a ⊆ insert (.inr a) (insert (.inr addr) S) := fun a s hs => by
      have h := hM a hs
      simp only [Finset.mem_insert] at h ⊢
      tauto
    obtain ⟨T, hSub, hCard⟩ := next.allBranchDeps_subset_of_covered read percept
      (snocWire env (mem addr)) mem (snocWire wDeps (mDeps addr)) mDeps
      (insert (.inr addr) S) hW' hM'
    refine ⟨insert (.inr addr) T, ?_, ?_⟩
    · intro s hs
      have h := hSub hs
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢
      tauto
    · have hIns := Finset.card_insert_le (.inr addr : StoredSource iface obsCount memBits) T
      simp only [MemoryCircuitTree.obsMaskProbeCount, MemoryCircuitTree.readMemCount]
      omega
  | _, env, mem, wDeps, mDeps, S, .writeMem addr u next, hW, hM => by
    have hM' : ∀ a, updateBit mDeps addr (wDeps u) a ⊆ insert (.inr a) S := by
      intro a
      by_cases hEq : a = addr
      · subst hEq
        rw [updateBit_same]
        exact (hW u).trans (Finset.subset_insert _ _)
      · rw [updateBit_ne _ _ hEq]
        exact hM a
    exact next.allBranchDeps_subset_of_covered read percept env (updateBit mem addr (env u))
      wDeps (updateBit mDeps addr (wDeps u)) S hW hM'
  | _, env, mem, wDeps, mDeps, S, .gate1 op u next, hW, hM => by
    refine next.allBranchDeps_subset_of_covered read percept
      (snocWire env (op.apply (env u))) mem (snocWire wDeps (wDeps u)) mDeps S ?_ hM
    intro i
    unfold snocWire
    split
    · exact hW _
    · exact hW u
  | _, env, mem, wDeps, mDeps, S, .gate2 op u v next, hW, hM => by
    refine next.allBranchDeps_subset_of_covered read percept
      (snocWire env (op.apply (env u) (env v))) mem (snocWire wDeps (wDeps u ∪ wDeps v))
      mDeps S ?_ hM
    intro i
    unfold snocWire
    split
    · exact hW _
    · exact Finset.union_subset (hW u) (hW v)
  | _, env, mem, wDeps, mDeps, S, .branch u onFalse onTrue, hW, hM => by
    by_cases hb : env u = true
    · obtain ⟨T, hSub, hCard⟩ := onTrue.allBranchDeps_subset_of_covered read percept env mem
        wDeps mDeps S hW hM
      refine ⟨T, ?_, by simpa [obsMaskProbeCount, readMemCount, hb] using hCard⟩
      simp only [MemoryCircuitTree.allBranchDepsAux, hb, ↓reduceIte]
      exact Finset.union_subset ((hW u).trans Finset.subset_union_left) hSub
    · obtain ⟨T, hSub, hCard⟩ := onFalse.allBranchDeps_subset_of_covered read percept env mem
        wDeps mDeps S hW hM
      refine ⟨T, ?_, by simpa [obsMaskProbeCount, readMemCount, hb] using hCard⟩
      simp only [MemoryCircuitTree.allBranchDepsAux, hb]
      exact Finset.union_subset ((hW u).trans Finset.subset_union_left) hSub

theorem MemoryCircuitTree.allBranchDeps_card_le_probes {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    (tree.allBranchDeps read percept initMem).card ≤
      tree.obsMaskProbeCount read percept Fin.elim0 initMem +
        tree.readMemCount read percept Fin.elim0 initMem := by
  obtain ⟨T, hSub, hCard⟩ := tree.allBranchDeps_subset_of_covered read percept
    Fin.elim0 initMem Fin.elim0 (fun a => {.inr a}) ∅ (fun i => Fin.elim0 i)
    (fun a => by simp)
  rw [Finset.empty_union] at hSub
  exact (Finset.card_le_card hSub).trans hCard

private def MemGateBounded {α : Type} [DecidableEq α] {n memBits : Nat}
    (wDeps : Fin n → Finset α) (mDeps : Fin memBits → Finset α) (G : Nat) : Prop :=
  ∀ (W : Finset (Fin n)) (M : Finset (Fin memBits)),
    (W.biUnion wDeps ∪ M.biUnion mDeps).card ≤ W.card + M.card + G

private def lowerFinsetLocal {n : Nat} (W : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.castSucc ∈ W

private theorem lowerFinsetLocal_card_of_not_mem {n : Nat} {W : Finset (Fin (n + 1))}
    (hNot : Fin.last n ∉ W) : (lowerFinsetLocal W).card = W.card := by
  have hImg : (lowerFinsetLocal W).image Fin.castSucc = W := by
    ext x
    simp only [Finset.mem_image, lowerFinsetLocal, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hNe : x ≠ Fin.last n := fun eq => hNot (eq ▸ hx)
      have hLt : x.val < n := by
        have hValNe : x.val ≠ n := fun eq => hNe (Fin.ext eq)
        omega
      exact ⟨⟨x.val, hLt⟩, by simpa using hx, Fin.ext rfl⟩
  have hCard := Finset.card_image_of_injective (lowerFinsetLocal W) (Fin.castSucc_injective n)
  rw [hImg] at hCard
  exact hCard.symm

private theorem lowerFinsetLocal_card_of_mem {n : Nat} {W : Finset (Fin (n + 1))}
    (hMem : Fin.last n ∈ W) : (lowerFinsetLocal W).card + 1 = W.card := by
  have hNot : Fin.last n ∉ W.erase (Fin.last n) := Finset.notMem_erase _ _
  have hEq : lowerFinsetLocal (W.erase (Fin.last n)) = lowerFinsetLocal W := by
    ext i
    simp [lowerFinsetLocal, Fin.castSucc_ne_last]
  have hCard := lowerFinsetLocal_card_of_not_mem hNot
  rw [hEq, Finset.card_erase_of_mem hMem] at hCard
  have hPos : 1 ≤ W.card := Finset.card_pos.mpr ⟨Fin.last n, hMem⟩
  omega

private theorem biUnion_snoc_of_not_mem {α : Type} [DecidableEq α] {n : Nat}
    (deps : Fin n → Finset α) (d : Finset α) {W : Finset (Fin (n + 1))}
    (hNot : Fin.last n ∉ W) :
    W.biUnion (snocWire deps d) = (lowerFinsetLocal W).biUnion deps := by
  ext x
  simp only [Finset.mem_biUnion, lowerFinsetLocal, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hx⟩
    have hNe : i ≠ Fin.last n := fun eq => hNot (eq ▸ hi)
    have hLt : i.val < n := by
      have hValNe : i.val ≠ n := fun eq => hNe (Fin.ext eq)
      omega
    refine ⟨⟨i.val, hLt⟩, by simpa using hi, ?_⟩
    simpa [snocWire, hLt] using hx
  · rintro ⟨i, hi, hx⟩
    exact ⟨i.castSucc, hi, by rwa [snocWire_castSucc_local]⟩

private theorem biUnion_snoc_of_mem {α : Type} [DecidableEq α] {n : Nat}
    (deps : Fin n → Finset α) (d : Finset α) {W : Finset (Fin (n + 1))}
    (hMem : Fin.last n ∈ W) :
    W.biUnion (snocWire deps d) = (lowerFinsetLocal W).biUnion deps ∪ d := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union, lowerFinsetLocal, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases hLast : i = Fin.last n
    · subst hLast
      rw [snocWire_last_local] at hx
      exact Or.inr hx
    · have hLt : i.val < n := by
        have hValNe : i.val ≠ n := fun eq => hLast (Fin.ext eq)
        omega
      refine Or.inl ⟨⟨i.val, hLt⟩, by simpa using hi, ?_⟩
      simpa [snocWire, hLt] using hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i.castSucc, hi, by rwa [snocWire_castSucc_local]⟩
    · exact ⟨Fin.last n, hMem, by rwa [snocWire_last_local]⟩

private theorem memGateBounded_snoc_empty {α : Type} [DecidableEq α] {n memBits G : Nat}
    {wDeps : Fin n → Finset α} {mDeps : Fin memBits → Finset α}
    (hG : MemGateBounded wDeps mDeps G) :
    MemGateBounded (snocWire wDeps ∅) mDeps G := by
  intro W M
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snoc_of_mem wDeps ∅ hMem, Finset.union_empty]
    have hC := lowerFinsetLocal_card_of_mem hMem
    have hB := hG (lowerFinsetLocal W) M
    omega
  · rw [biUnion_snoc_of_not_mem wDeps ∅ hMem, ← lowerFinsetLocal_card_of_not_mem hMem]
    exact hG (lowerFinsetLocal W) M

private theorem memGateBounded_snoc_singleton {α : Type} [DecidableEq α] {n memBits G : Nat}
    {wDeps : Fin n → Finset α} {mDeps : Fin memBits → Finset α}
    (hG : MemGateBounded wDeps mDeps G) (a : α) :
    MemGateBounded (snocWire wDeps {a}) mDeps G := by
  intro W M
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snoc_of_mem wDeps {a} hMem]
    have hEq : ((lowerFinsetLocal W).biUnion wDeps ∪ {a}) ∪ M.biUnion mDeps =
        ((lowerFinsetLocal W).biUnion wDeps ∪ M.biUnion mDeps) ∪ {a} := by
      ext x
      simp only [Finset.mem_union]
      tauto
    rw [hEq]
    have hC := lowerFinsetLocal_card_of_mem hMem
    have hB := hG (lowerFinsetLocal W) M
    have hU := Finset.card_union_le ((lowerFinsetLocal W).biUnion wDeps ∪ M.biUnion mDeps) {a}
    simp only [Finset.card_singleton] at hU
    omega
  · rw [biUnion_snoc_of_not_mem wDeps {a} hMem, ← lowerFinsetLocal_card_of_not_mem hMem]
    exact hG (lowerFinsetLocal W) M

private theorem memGateBounded_snoc_mem {α : Type} [DecidableEq α] {n memBits G : Nat}
    {wDeps : Fin n → Finset α} {mDeps : Fin memBits → Finset α}
    (hG : MemGateBounded wDeps mDeps G) (addr : Fin memBits) :
    MemGateBounded (snocWire wDeps (mDeps addr)) mDeps G := by
  intro W M
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snoc_of_mem wDeps (mDeps addr) hMem]
    have hEq : ((lowerFinsetLocal W).biUnion wDeps ∪ mDeps addr) ∪ M.biUnion mDeps =
        (lowerFinsetLocal W).biUnion wDeps ∪ (insert addr M).biUnion mDeps := by
      rw [Finset.biUnion_insert, Finset.union_assoc]
    rw [hEq]
    have hC := lowerFinsetLocal_card_of_mem hMem
    have hIns : (insert addr M).card ≤ M.card + 1 := Finset.card_insert_le addr M
    have hB := hG (lowerFinsetLocal W) (insert addr M)
    omega
  · rw [biUnion_snoc_of_not_mem wDeps (mDeps addr) hMem, ← lowerFinsetLocal_card_of_not_mem hMem]
    exact hG (lowerFinsetLocal W) M

private theorem memGateBounded_writeMem {α : Type} [DecidableEq α] {n memBits G : Nat}
    {wDeps : Fin n → Finset α} {mDeps : Fin memBits → Finset α}
    (hG : MemGateBounded wDeps mDeps G) (addr : Fin memBits) (u : Fin n) :
    MemGateBounded wDeps (updateBit mDeps addr (wDeps u)) G := by
  intro W M
  by_cases hMem : addr ∈ M
  · have hEq : W.biUnion wDeps ∪ M.biUnion (updateBit mDeps addr (wDeps u)) =
        (insert u W).biUnion wDeps ∪ (M.erase addr).biUnion mDeps := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (⟨i, hi, hx⟩ | ⟨a, ha, hx⟩)
        · exact Or.inl ⟨i, Or.inr hi, hx⟩
        · by_cases hA : a = addr
          · subst hA
            rw [updateBit_same] at hx
            exact Or.inl ⟨u, Or.inl rfl, hx⟩
          · rw [updateBit_ne _ _ hA] at hx
            exact Or.inr ⟨a, ⟨hA, ha⟩, hx⟩
      · rintro (⟨i, rfl | hi, hx⟩ | ⟨a, ⟨hNe, ha⟩, hx⟩)
        · exact Or.inr ⟨addr, hMem, by rwa [updateBit_same]⟩
        · exact Or.inl ⟨i, hi, hx⟩
        · exact Or.inr ⟨a, ha, by rwa [updateBit_ne _ _ hNe]⟩
    rw [hEq]
    have hIns : (insert u W).card ≤ W.card + 1 := Finset.card_insert_le u W
    have hEr : (M.erase addr).card + 1 = M.card := by
      rw [Finset.card_erase_of_mem hMem]
      have hPos : 1 ≤ M.card := Finset.card_pos.mpr ⟨addr, hMem⟩
      omega
    have hB := hG (insert u W) (M.erase addr)
    omega
  · have hEq : M.biUnion (updateBit mDeps addr (wDeps u)) = M.biUnion mDeps := by
      apply Finset.biUnion_congr rfl
      intro a ha
      have hNe : a ≠ addr := fun hE => hMem (hE ▸ ha)
      exact updateBit_ne mDeps (wDeps u) hNe
    rw [hEq]
    exact hG W M

private theorem memGateBounded_snoc_wire {α : Type} [DecidableEq α] {n memBits G : Nat}
    {wDeps : Fin n → Finset α} {mDeps : Fin memBits → Finset α}
    (hG : MemGateBounded wDeps mDeps G) (u : Fin n) :
    MemGateBounded (snocWire wDeps (wDeps u)) mDeps G := by
  intro W M
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snoc_of_mem wDeps (wDeps u) hMem]
    have hEq : ((lowerFinsetLocal W).biUnion wDeps ∪ wDeps u) ∪ M.biUnion mDeps =
        (insert u (lowerFinsetLocal W)).biUnion wDeps ∪ M.biUnion mDeps := by
      rw [Finset.biUnion_insert, Finset.union_comm (wDeps u)]
    rw [hEq]
    have hC := lowerFinsetLocal_card_of_mem hMem
    have hIns : (insert u (lowerFinsetLocal W)).card ≤ (lowerFinsetLocal W).card + 1 :=
      Finset.card_insert_le _ _
    have hB := hG (insert u (lowerFinsetLocal W)) M
    omega
  · rw [biUnion_snoc_of_not_mem wDeps (wDeps u) hMem, ← lowerFinsetLocal_card_of_not_mem hMem]
    exact hG (lowerFinsetLocal W) M

private theorem memGateBounded_snoc_union {α : Type} [DecidableEq α] {n memBits G : Nat}
    {wDeps : Fin n → Finset α} {mDeps : Fin memBits → Finset α}
    (hG : MemGateBounded wDeps mDeps G) (u v : Fin n) :
    MemGateBounded (snocWire wDeps (wDeps u ∪ wDeps v)) mDeps (G + 1) := by
  intro W M
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snoc_of_mem wDeps (wDeps u ∪ wDeps v) hMem]
    have hEq : ((lowerFinsetLocal W).biUnion wDeps ∪ (wDeps u ∪ wDeps v)) ∪ M.biUnion mDeps =
        (insert u (insert v (lowerFinsetLocal W))).biUnion wDeps ∪ M.biUnion mDeps := by
      rw [Finset.biUnion_insert, Finset.biUnion_insert]
      ext x
      simp only [Finset.mem_union]
      tauto
    rw [hEq]
    have hC := lowerFinsetLocal_card_of_mem hMem
    have hIns₁ : (insert v (lowerFinsetLocal W)).card ≤ (lowerFinsetLocal W).card + 1 :=
      Finset.card_insert_le _ _
    have hIns₂ : (insert u (insert v (lowerFinsetLocal W))).card ≤
        (insert v (lowerFinsetLocal W)).card + 1 := Finset.card_insert_le _ _
    have hB := hG (insert u (insert v (lowerFinsetLocal W))) M
    omega
  · rw [biUnion_snoc_of_not_mem wDeps (wDeps u ∪ wDeps v) hMem,
      ← lowerFinsetLocal_card_of_not_mem hMem]
    have hB := hG (lowerFinsetLocal W) M
    omega

private theorem liftFinsetLocal_props {α : Type} [DecidableEq α] {n : Nat}
    (deps : Fin n → Finset α) (d : Finset α) (W : Finset (Fin n)) :
    (W.image Fin.castSucc).card = W.card ∧
      (W.image Fin.castSucc).biUnion (snocWire deps d) = W.biUnion deps := by
  refine ⟨Finset.card_image_of_injective W (Fin.castSucc_injective n), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    rw [snocWire_castSucc_local] at hx
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨i.castSucc, ⟨i, hi, rfl⟩, by rwa [snocWire_castSucc_local]⟩

private theorem MemoryCircuitTree.allBranchDeps_card_le_combineCount_aux {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool)
      (wDeps : Fin n → Finset (StoredSource iface obsCount memBits))
      (mDeps : Fin memBits → Finset (StoredSource iface obsCount memBits))
      (G : Nat) (W : Finset (Fin n))
      (tree : MemoryCircuitTree iface obsCount memBits n),
      MemGateBounded wDeps mDeps G →
      (W.biUnion wDeps ∪ tree.allBranchDepsAux read percept env mem wDeps mDeps).card ≤
        W.card + G + tree.combineCount read percept env mem
  | _, _, _, wDeps, mDeps, G, W, .halt _, hG => by
    change (W.biUnion wDeps ∪ ∅).card ≤ W.card + G + 0
    rw [Finset.union_empty, Nat.add_zero]
    have h := hG W ∅
    simpa using h
  | _, env, mem, wDeps, mDeps, G, W, .const b next, hG => by
    obtain ⟨hC, hU⟩ := liftFinsetLocal_props wDeps ∅ W
    have ih := next.allBranchDeps_card_le_combineCount_aux read percept
      (snocWire env b) mem (snocWire wDeps ∅) mDeps G (W.image Fin.castSucc)
      (memGateBounded_snoc_empty hG)
    rw [hC, hU] at ih
    exact ih
  | _, env, mem, wDeps, mDeps, G, W, .probeObs idx next, hG => by
    obtain ⟨hC, hU⟩ := liftFinsetLocal_props wDeps
      ({.inl (.inl idx)} : Finset (StoredSource iface obsCount memBits)) W
    have ih := next.allBranchDeps_card_le_combineCount_aux read percept
      (snocWire env (read percept idx)) mem (snocWire wDeps {.inl (.inl idx)}) mDeps G
      (W.image Fin.castSucc) (memGateBounded_snoc_singleton hG _)
    rw [hC, hU] at ih
    exact ih
  | _, env, mem, wDeps, mDeps, G, W, .probeMask a next, hG => by
    obtain ⟨hC, hU⟩ := liftFinsetLocal_props wDeps
      ({.inl (.inr a)} : Finset (StoredSource iface obsCount memBits)) W
    have ih := next.allBranchDeps_card_le_combineCount_aux read percept
      (snocWire env percept.available.allowed[a]) mem (snocWire wDeps {.inl (.inr a)}) mDeps G
      (W.image Fin.castSucc) (memGateBounded_snoc_singleton hG _)
    rw [hC, hU] at ih
    exact ih
  | _, env, mem, wDeps, mDeps, G, W, .readMem addr next, hG => by
    obtain ⟨hC, hU⟩ := liftFinsetLocal_props wDeps (mDeps addr) W
    have ih := next.allBranchDeps_card_le_combineCount_aux read percept
      (snocWire env (mem addr)) mem (snocWire wDeps (mDeps addr)) mDeps G
      (W.image Fin.castSucc) (memGateBounded_snoc_mem hG addr)
    rw [hC, hU] at ih
    exact ih
  | _, env, mem, wDeps, mDeps, G, W, .writeMem addr u next, hG =>
    next.allBranchDeps_card_le_combineCount_aux read percept env (updateBit mem addr (env u))
      wDeps (updateBit mDeps addr (wDeps u)) G W (memGateBounded_writeMem hG addr u)
  | _, env, mem, wDeps, mDeps, G, W, .gate1 op u next, hG => by
    obtain ⟨hC, hU⟩ := liftFinsetLocal_props wDeps (wDeps u) W
    have ih := next.allBranchDeps_card_le_combineCount_aux read percept
      (snocWire env (op.apply (env u))) mem (snocWire wDeps (wDeps u)) mDeps G
      (W.image Fin.castSucc) (memGateBounded_snoc_wire hG u)
    rw [hC, hU] at ih
    exact ih
  | _, env, mem, wDeps, mDeps, G, W, .gate2 op u v next, hG => by
    obtain ⟨hC, hU⟩ := liftFinsetLocal_props wDeps (wDeps u ∪ wDeps v) W
    have ih := next.allBranchDeps_card_le_combineCount_aux read percept
      (snocWire env (op.apply (env u) (env v))) mem (snocWire wDeps (wDeps u ∪ wDeps v)) mDeps
      (G + 1) (W.image Fin.castSucc) (memGateBounded_snoc_union hG u v)
    rw [hC, hU] at ih
    change (W.biUnion wDeps ∪ next.allBranchDepsAux read percept _ _ _ _).card ≤
      W.card + G + (next.combineCount read percept _ _ + 1)
    omega
  | _, env, mem, wDeps, mDeps, G, W, .branch u onFalse onTrue, hG => by
    have hIns : (insert u W).card ≤ W.card + 1 := Finset.card_insert_le u W
    have hEqU : ∀ B : Finset (StoredSource iface obsCount memBits),
        W.biUnion wDeps ∪ (wDeps u ∪ B) = (insert u W).biUnion wDeps ∪ B := by
      intro B
      rw [Finset.biUnion_insert, ← Finset.union_assoc,
        Finset.union_comm (W.biUnion wDeps) (wDeps u)]
    by_cases hb : env u = true
    · have ih := onTrue.allBranchDeps_card_le_combineCount_aux read percept env mem wDeps mDeps
        G (insert u W) hG
      simp only [MemoryCircuitTree.allBranchDepsAux, MemoryCircuitTree.combineCount, hb,
        ↓reduceIte]
      rw [hEqU]
      omega
    · have ih := onFalse.allBranchDeps_card_le_combineCount_aux read percept env mem wDeps mDeps
        G (insert u W) hG
      have hFalse : env u = false := Bool.eq_false_iff.mpr hb
      simp only [MemoryCircuitTree.allBranchDepsAux, MemoryCircuitTree.combineCount, hFalse,
        Bool.false_eq_true, ↓reduceIte]
      rw [hEqU]
      omega

theorem MemoryCircuitTree.allBranchDeps_card_le_combineCount {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    (tree.allBranchDeps read percept initMem).card ≤
      tree.combineCount read percept Fin.elim0 initMem := by
  have hG0 : MemGateBounded
      (Fin.elim0 : Fin 0 → Finset (StoredSource iface obsCount memBits))
      (fun a : Fin memBits => ({.inr a} : Finset (StoredSource iface obsCount memBits))) 0 := by
    intro W M
    have hEmpty : W = ∅ := by
      ext i
      exact Fin.elim0 i
    subst hEmpty
    have hImg : M.biUnion (fun a : Fin memBits =>
        ({Sum.inr a} : Finset (StoredSource iface obsCount memBits))) = M.image Sum.inr := by
      ext s
      simp [eq_comm]
    rw [Finset.biUnion_empty, Finset.empty_union, hImg,
      Finset.card_image_of_injective M Sum.inr_injective]
    simp
  have h := tree.allBranchDeps_card_le_combineCount_aux read percept Fin.elim0 initMem
    Fin.elim0 (fun a => ({Sum.inr a} : Finset (StoredSource iface obsCount memBits))) 0 ∅ hG0
  simpa [MemoryCircuitTree.allBranchDeps] using h

theorem MemoryCircuitTree.two_mul_allBranchDeps_card_le_ops {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    2 * (tree.allBranchDeps read percept initMem).card ≤
      tree.ops read percept Fin.elim0 initMem := by
  have hP := tree.allBranchDeps_card_le_probes read percept initMem
  have hC := tree.allBranchDeps_card_le_combineCount read percept initMem
  have hSum := tree.counts_le_ops read percept Fin.elim0 initMem
  omega

def MemoryCircuitTree.obsMaskBranchDeps {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    Finset (Fin obsCount ⊕ PolyAction iface) :=
  (tree.allBranchDeps read percept initMem).biUnion fun s =>
    match s with
    | .inl x => {x}
    | .inr _ => ∅

def MemoryCircuitTree.memBranchDeps {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    Finset (Fin memBits) :=
  (tree.allBranchDeps read percept initMem).biUnion fun s =>
    match s with
    | .inl _ => ∅
    | .inr a => {a}

theorem MemoryCircuitTree.obsMaskBranchDeps_add_memBranchDeps_eq {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    (tree.obsMaskBranchDeps read percept initMem).card +
      (tree.memBranchDeps read percept initMem).card =
      (tree.allBranchDeps read percept initMem).card := by
  let S := tree.allBranchDeps read percept initMem
  have hL : (tree.obsMaskBranchDeps read percept initMem).image Sum.inl =
      S.filter (fun s => s.isLeft = true) := by
    ext s
    cases s with
    | inl x => simp [S, MemoryCircuitTree.obsMaskBranchDeps]
    | inr a => simp [S, MemoryCircuitTree.obsMaskBranchDeps]
  have hR : (tree.memBranchDeps read percept initMem).image Sum.inr =
      S.filter (fun s => ¬ s.isLeft = true) := by
    ext s
    cases s with
    | inl x => simp [S, MemoryCircuitTree.memBranchDeps]
    | inr a => simp [S, MemoryCircuitTree.memBranchDeps]
  have hCardL : (tree.obsMaskBranchDeps read percept initMem).card =
      (S.filter (fun s => s.isLeft = true)).card := by
    rw [← hL, Finset.card_image_of_injective _ Sum.inl_injective]
  have hCardR : (tree.memBranchDeps read percept initMem).card =
      (S.filter (fun s => ¬ s.isLeft = true)).card := by
    rw [← hR, Finset.card_image_of_injective _ Sum.inr_injective]
  rw [hCardL, hCardR]
  exact Finset.card_filter_add_card_filter_not (p := fun s => Sum.isLeft s = true)

theorem MemoryCircuitTree.two_mul_obsMaskBranchDeps_card_le_ops {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    2 * (tree.obsMaskBranchDeps read percept initMem).card ≤
      tree.ops read percept Fin.elim0 initMem := by
  have hAll := tree.two_mul_allBranchDeps_card_le_ops read percept initMem
  have hSplit := tree.obsMaskBranchDeps_add_memBranchDeps_eq read percept initMem
  omega

theorem MemoryCircuitTree.two_mul_memBranchDeps_card_le_ops {iface : PolyInterface}
    {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (initMem : Fin memBits → Bool) (tree : MemoryCircuitTree iface obsCount memBits 0) :
    2 * (tree.memBranchDeps read percept initMem).card ≤
      tree.ops read percept Fin.elim0 initMem := by
  have hAll := tree.two_mul_allBranchDeps_card_le_ops read percept initMem
  have hSplit := tree.obsMaskBranchDeps_add_memBranchDeps_eq read percept initMem
  omega

end AcornVerif.PolyWorkMemory
