module

public import AcornContractsVerif.PolyWorkMemoryClock

@[expose] public section

namespace AcornVerif.PolyWorkMemoryWitnesses

open Acorn Acorn.Features Acorn.Poly AcornVerif.PolyKernel
open AcornVerif.PolyWork AcornVerif.PolyWorkMemory AcornVerif.PolyWorkMemoryThreeAxis
open AcornVerif.PolyWorkMemoryClock

private theorem legalize_workBitAct_all {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (percept : PolyPercept iface)
    (hAll : percept.available = ActionMask.all iface.maxActions) (x : Bool) :
    legalizeAction percept.available (workBitAct two x) = workBitAct two x := by
  rw [hAll]
  unfold legalizeAction
  have hA : (ActionMask.all iface.maxActions).allowed[workBitAct two x] = true :=
    ActionMask.all_legal (workBitAct two x)
  simp only [hA, ↓reduceIte]

def frozenMem (b step slot : Nat) (cycle hit0 : Bool) : Fin (cBits b + 1) → Bool :=
  clockMemWith b 1 step slot cycle (fun _ => hit0)

theorem frozenMem_initial (b : Nat) :
    frozenMem b 0 0 false false = fun _ => false :=
  clockMemWith_initial b 1

def frozenBody {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (b : Nat) {n : Nat}
    (cycleW hit0W stepZ slotZ stepM slotM : Fin n) :
    MemoryCircuitTree iface obsCount (cBits b + 1) n :=
  .gate1 Gate1Op.not hit0W <|
    .gate2 Gate2Op.and cycleW.castSucc slotZ.castSucc <|
      .gate2 Gate2Op.and (Fin.last (n + 1)) stepZ.castSucc.castSucc <|
        .gate2 Gate2Op.and (Fin.last (n + 2)) ⟨n, by omega⟩ <|
          .gate1 Gate1Op.not ⟨cycleW.val, by have := cycleW.isLt; omega⟩ <|
            .gate2 Gate2Op.and (Fin.last (n + 4)) ⟨slotZ.val, by have := slotZ.isLt; omega⟩ <|
              .gate2 Gate2Op.and (Fin.last (n + 5)) ⟨stepM.val, by have := stepM.isLt; omega⟩ <|
                .branch (Fin.last (n + 6))
                  (clockStepAndHaltTree two b (Nat.le_add_right _ 1)
                    ⟨n + 3, by omega⟩
                    ⟨stepM.val, by have := stepM.isLt; omega⟩
                    ⟨slotM.val, by have := slotM.isLt; omega⟩)
                  (.probeObs hitIdx <|
                    .writeMem ⟨cBits b, by omega⟩ (Fin.last (n + 7)) <|
                      clockStepAndHaltTree two b (Nat.le_add_right _ 1)
                        ⟨n + 3, by omega⟩
                        ⟨stepM.val, by have := stepM.isLt; omega⟩
                        ⟨slotM.val, by have := slotM.isLt; omega⟩)

private theorem frozenBody_maxOps {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (b : Nat) {n : Nat}
    (cycleW hit0W stepZ slotZ stepM slotM : Fin n) :
    (frozenBody two hitIdx b cycleW hit0W stepZ slotZ stepM slotM).maxOps ≤ 5 * b + 16 := by
  unfold frozenBody
  simp only [MemoryCircuitTree.maxOps]
  have h1 := clockStepAndHaltTree_maxOps (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + 1) two b (Nat.le_add_right _ 1) (n := n + 7)
    ⟨n + 3, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  have h2 := clockStepAndHaltTree_maxOps (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + 1) two b (Nat.le_add_right _ 1) (n := n + 8)
    ⟨n + 3, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  omega

private theorem frozenBody_encode_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (b : Nat) {n : Nat}
    (cycleW hit0W stepZ slotZ stepM slotM : Fin n) :
    (encodeTree (frozenBody two hitIdx b cycleW hit0W stepZ slotZ stepM slotM)).length ≤
      2 * hitIdx.val +
        2 * (b * (12 * (cBits b + 1) + 28 * (n + 3 * b + 10) + 84)) +
        6 * (cBits b + 1) + 52 * (n + 3 * b + 10) + 280 := by
  unfold frozenBody
  have hC1 := clockStepAndHaltTree_encode_le (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + 1) two b (Nat.le_add_right _ 1) (n := n + 7)
    ⟨n + 3, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  have hC2 := clockStepAndHaltTree_encode_le (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + 1) two b (Nat.le_add_right _ 1) (n := n + 8)
    ⟨n + 3, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  have hM1 : b * (12 * (cBits b + 1) + 28 * (n + 7 + 3 * b + 2) + 84) ≤
      b * (12 * (cBits b + 1) + 28 * (n + 3 * b + 10) + 84) :=
    Nat.mul_le_mul_left b (by omega)
  have hM2 : b * (12 * (cBits b + 1) + 28 * (n + 8 + 3 * b + 2) + 84) ≤
      b * (12 * (cBits b + 1) + 28 * (n + 3 * b + 10) + 84) :=
    Nat.mul_le_mul_left b (by omega)
  have hHit := encodeNatBits_length_le_linear hitIdx.val
  have hCB : (encodeNatBits (cBits b)).length ≤ 2 * (cBits b + 1) + 1 :=
    (encodeNatBits_length_le_linear _).trans (by omega)
  have hLin : ∀ m, m ≤ n + 8 → (encodeNatBits m).length ≤ 2 * (n + 3 * b + 10) + 1 :=
    fun m hm => (encodeNatBits_length_le_linear m).trans (by omega)
  have hL0 := hLin hit0W.val (by have := hit0W.isLt; omega)
  have hL1 := hLin cycleW.val (by have := cycleW.isLt; omega)
  have hL2 := hLin slotZ.val (by have := slotZ.isLt; omega)
  have hL3 := hLin stepZ.val (by have := stepZ.isLt; omega)
  have hL4 := hLin stepM.val (by have := stepM.isLt; omega)
  have hLn := hLin n (by omega)
  have hLn1 := hLin (n + 1) (by omega)
  have hLn2 := hLin (n + 2) (by omega)
  have hLn4 := hLin (n + 4) (by omega)
  have hLn5 := hLin (n + 5) (by omega)
  have hLn6 := hLin (n + 6) (by omega)
  have hLn7 := hLin (n + 7) (by omega)
  simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc]
  omega

private theorem frozenBody_eval {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) {n : Nat} (env : Fin n → Bool)
    (cycleW hit0W stepZ slotZ stepM slotM : Fin n)
    (step slot : Nat) (cycle hit0 : Bool) (percept : PolyPercept iface)
    (hCyc : env cycleW = cycle) (hHit0 : env hit0W = hit0)
    (hStepZ : env stepZ = decide (step = 0)) (hSlotZ : env slotZ = decide (slot = 0))
    (hStepM : env stepM = decide (step = 2 ^ b - 2))
    (hSlotM : env slotM = decide (slot = 2 ^ b - 2)) :
    (frozenBody two hitIdx b cycleW hit0W stepZ slotZ stepM slotM).eval
        read percept env (frozenMem b step slot cycle hit0) =
      (workBitAct two (cycle && decide (slot = 0) && decide (step = 0) && !hit0),
        frozenMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
          (if !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2)
            then read percept hitIdx else hit0)) := by
  let actVal := cycle && decide (slot = 0) && decide (step = 0) && !hit0
  let learnVal := !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2)
  let e1 : Fin (n + 1) → Bool := snocWire env (!hit0)
  let e2 : Fin (n + 2) → Bool := snocWire e1 (cycle && decide (slot = 0))
  let e3 : Fin (n + 3) → Bool := snocWire e2 (cycle && decide (slot = 0) && decide (step = 0))
  let e4 : Fin (n + 4) → Bool := snocWire e3 actVal
  let e5 : Fin (n + 5) → Bool := snocWire e4 (!cycle)
  let e6 : Fin (n + 6) → Bool := snocWire e5 (!cycle && decide (slot = 0))
  let e7 : Fin (n + 7) → Bool := snocWire e6 learnVal
  have hWn : snocWire (snocWire (snocWire env (!hit0)) (cycle && decide (slot = 0)))
      (cycle && decide (slot = 0) && decide (step = 0)) ⟨n, by omega⟩ = !hit0 := by
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega)]
    exact snocWire_last_cl env (!hit0)
  have hE4Pre : ∀ i : Fin n, e4 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e4, e3, e2, e1]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ i.isLt]
  have hE4Cyc : snocWire (snocWire (snocWire (snocWire env (!hit0)) (cycle && decide (slot = 0)))
      (cycle && decide (slot = 0) && decide (step = 0))) actVal
      ⟨cycleW.val, by have := cycleW.isLt; omega⟩ = cycle := (hE4Pre cycleW).trans hCyc
  have hE5SlotZ : snocWire (snocWire (snocWire (snocWire (snocWire env (!hit0))
      (cycle && decide (slot = 0))) (cycle && decide (slot = 0) && decide (step = 0))) actVal)
      (!cycle) ⟨slotZ.val, by have := slotZ.isLt; omega⟩ = decide (slot = 0) := by
    rw [snocWire_lt_cl _ _ (by have := slotZ.isLt; omega)]
    exact (hE4Pre slotZ).trans hSlotZ
  have hE6StepM : snocWire (snocWire (snocWire (snocWire (snocWire (snocWire env (!hit0))
      (cycle && decide (slot = 0))) (cycle && decide (slot = 0) && decide (step = 0))) actVal)
      (!cycle)) (!cycle && decide (slot = 0)) ⟨stepM.val, by have := stepM.isLt; omega⟩ =
      decide (step = 2 ^ b - 2) := by
    rw [snocWire_lt_cl _ _ (by have := stepM.isLt; omega),
      snocWire_lt_cl _ _ (by have := stepM.isLt; omega)]
    exact (hE4Pre stepM).trans hStepM
  have hE7Pre : ∀ i : Fin n, e7 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e7, e6, e5]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega)]
    exact hE4Pre i
  have hE7Act : e7 ⟨n + 3, by omega⟩ = actVal := by
    dsimp only [e7, e6, e5, e4]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega)]
    exact snocWire_last_cl e3 actVal
  have hE7StepM : e7 ⟨stepM.val, by have := stepM.isLt; omega⟩ = decide (step = 2 ^ b - 2) :=
    (hE7Pre stepM).trans hStepM
  have hE7SlotM : e7 ⟨slotM.val, by have := slotM.isLt; omega⟩ = decide (slot = 2 ^ b - 2) :=
    (hE7Pre slotM).trans hSlotM
  unfold frozenBody
  rw [MemoryCircuitTree.eval, gate1Op_not_apply, hHit0]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_castSucc_cl, snocWire_castSucc_cl,
    hCyc, hSlotZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, snocWire_castSucc_cl,
    snocWire_castSucc_cl, hStepZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hWn]
  rw [MemoryCircuitTree.eval, gate1Op_not_apply, hE4Cyc]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hE5SlotZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hE6StepM]
  rw [MemoryCircuitTree.eval, snocWire_last_cl]
  cases hL : (!cycle && decide (slot = 0) && decide (step = 2 ^ b - 2))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hE7Eq : snocWire e6 false = e7 := by dsimp only [e7, learnVal]; rw [hL]
    rw [hE7Eq]
    unfold frozenMem
    have hCl := clockStepAndHaltTree_eval (extra := 1) two read percept b hb e7
      ⟨n + 3, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
      ⟨slotM.val, by have := slotM.isLt; omega⟩
      step slot cycle (fun _ => hit0) hE7StepM hE7SlotM
    rw [hCl, hE7Act]
  · simp only [↓reduceIte]
    have hE7Eq : snocWire e6 true = e7 := by dsimp only [e7, learnVal]; rw [hL]
    rw [hE7Eq, MemoryCircuitTree.eval, MemoryCircuitTree.eval, snocWire_last_cl]
    have hUpd : updateBit (frozenMem b step slot cycle hit0) ⟨cBits b, by omega⟩
        (read percept hitIdx) = frozenMem b step slot cycle (read percept hitIdx) := by
      funext a
      unfold updateBit
      by_cases hEq : a = ⟨cBits b, by omega⟩
      · subst hEq
        simp only [↓reduceIte]
        unfold frozenMem clockMemWith cBits
        have h1 : ¬ 2 * b + 1 < b := by omega
        have h2 : ¬ 2 * b + 1 < 2 * b := by omega
        simp [h1, h2]
      · simp only [hEq, ↓reduceIte]
        unfold frozenMem clockMemWith
        have hLtA := a.isLt
        have hNe : a.val ≠ 2 * b + 1 := fun h => hEq (Fin.ext (by unfold cBits; omega))
        unfold cBits at hLtA ⊢
        by_cases h1 : a.val < b
        · simp [h1]
        · by_cases h2 : a.val < 2 * b
          · simp [h1, h2]
          · have h3 : a.val = 2 * b := by omega
            simp [h3]
    rw [hUpd]
    let e8 : Fin (n + 8) → Bool := snocWire e7 (read percept hitIdx)
    have hE8Act : e8 ⟨n + 3, by omega⟩ = actVal := by
      dsimp only [e8]; rw [snocWire_lt_cl _ _ (by omega)]; exact hE7Act
    have hE8StepM : e8 ⟨stepM.val, by have := stepM.isLt; omega⟩ = decide (step = 2 ^ b - 2) := by
      dsimp only [e8]; rw [snocWire_lt_cl _ _ (by have := stepM.isLt; omega)]; exact hE7StepM
    have hE8SlotM : e8 ⟨slotM.val, by have := slotM.isLt; omega⟩ = decide (slot = 2 ^ b - 2) := by
      dsimp only [e8]; rw [snocWire_lt_cl _ _ (by have := slotM.isLt; omega)]; exact hE7SlotM
    unfold frozenMem
    have hCl := clockStepAndHaltTree_eval (extra := 1) two read percept b hb e8
      ⟨n + 3, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
      ⟨slotM.val, by have := slotM.isLt; omega⟩
      step slot cycle (fun _ => read percept hitIdx) hE8StepM hE8SlotM
    rw [hCl, hE8Act]

def frozenInnerTree {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) : MemoryCircuitTree iface obsCount (cBits b + 1) 2 :=
  isZeroRange 0 b (by unfold cBits; omega) fun hk1 stepZeroW =>
    isZeroRange b b (by unfold cBits; omega) fun hk2 slotZeroW =>
      isMaxMinusTwoRange 0 b hb (by unfold cBits; omega) fun hk3 stepMaxW =>
        isMaxMinusTwoRange b b hb (by unfold cBits; omega) fun hk4 slotMaxW =>
          frozenBody two hitIdx b
            ⟨0, by omega⟩ ⟨1, by omega⟩
            ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
            ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩
            ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩
            slotMaxW

def frozenStoredCode {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) : StoredCircuitCode iface obsCount where
  memBits := cBits b + 1
  program :=
    .readMem ⟨2 * b, by unfold cBits; omega⟩ <|
      .readMem ⟨cBits b, by omega⟩ <|
        frozenInnerTree two hitIdx b hb

def frozenCodeBitsBound (b hitIdxVal : Nat) : Nat :=
  2 * hitIdxVal + 2000 * b * b + 12000 * b + 4000

theorem frozenStoredCode_workWithin {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) :
    WorkWithin ((frozenStoredCode two hitIdx b hb).toCostedPolyAgent read)
      (iface.maxActions.word.toNat + 13 * b + 24) := by
  have hInner : (frozenInnerTree two hitIdx b hb).maxOps ≤ 13 * b + 20 := by
    unfold frozenInnerTree
    refine (isZeroRange_maxOps 0 b _ _ (11 * b + 18) fun hk1 stepZeroW => ?_).trans (by omega)
    refine (isZeroRange_maxOps b b _ _ (9 * b + 16) fun hk2 slotZeroW => ?_).trans (by omega)
    refine (isMaxMinusTwoRange_maxOps 0 b hb _ _ (7 * b + 16) fun hk3 stepMaxW => ?_).trans
      (by omega)
    refine (isMaxMinusTwoRange_maxOps b b hb _ _ (5 * b + 16) fun hk4 slotMaxW =>
      frozenBody_maxOps two hitIdx b _ _ _ _ _ _).trans (by omega)
  have hOps : (frozenStoredCode two hitIdx b hb).program.maxOps ≤ 13 * b + 23 := by
    unfold frozenStoredCode
    simp only [MemoryCircuitTree.maxOps]
    omega
  exact ((frozenStoredCode two hitIdx b hb).workWithin_maxOps read).mono (by omega)

theorem frozenStoredCode_codeBits_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) :
    (frozenStoredCode two hitIdx b hb).codeBits ≤ frozenCodeBitsBound b hitIdx.val := by
  unfold StoredCircuitCode.codeBits encodeStoredCode frozenStoredCode frozenCodeBitsBound
  have hM : (encodeNatBits (cBits b + 1)).length ≤ 4 * b + 5 :=
    (encodeNatBits_length_le_linear _).trans (by unfold cBits; omega)
  have h2b : (encodeNatBits (2 * b)).length ≤ 4 * b + 1 :=
    (encodeNatBits_length_le_linear _).trans (by omega)
  have hCB : (encodeNatBits (cBits b)).length ≤ 4 * b + 3 :=
    (encodeNatBits_length_le_linear _).trans (by unfold cBits; omega)
  let B4 := 2 * hitIdx.val + 1400 * b * b + 9000 * b + 3000
  let B3 := B4 + b * (2 * (cBits b + 1) + 4 * (8 * b + 6) + 18)
  let B2 := B3 + b * (2 * (cBits b + 1) + 4 * (6 * b + 6) + 18)
  let B1 := B2 + b * (2 * (cBits b + 1) + 4 * (4 * b + 6) + 18) + (2 * (4 * b + 6) + 16)
  have hInner : (encodeTree (frozenInnerTree two hitIdx b hb)).length ≤
      b * (2 * (cBits b + 1) + 4 * (2 + 2 * b + 2) + 18) + (2 * (2 + 2 * b + 2) + 16) + B1 := by
    unfold frozenInnerTree
    refine isZeroRange_encode_le 0 b _ _ B1 fun {k1} hk1 stepZeroW => ?_
    refine (isZeroRange_encode_le b b _ _ B2 fun {k2} hk2 slotZeroW => ?_).trans ?_
    · refine (isMaxMinusTwoRange_encode_le 0 b hb _ _ B3 fun {k3} hk3 stepMaxW => ?_).trans ?_
      · refine (isMaxMinusTwoRange_encode_le b b hb _ _ B4 fun {k4} hk4 slotMaxW => ?_).trans ?_
        · have hBody := frozenBody_encode_le two hitIdx b (n := k4)
            ⟨0, by omega⟩ ⟨1, by omega⟩
            ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
            ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩
            ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩ slotMaxW
          have hMulC : 2 * (b * (12 * (cBits b + 1) + 28 * (k4 + 3 * b + 10) + 84)) ≤
              700 * (b * b) + 1500 * b := by
            have hIn : 12 * (cBits b + 1) + 28 * (k4 + 3 * b + 10) + 84 ≤ 350 * b + 750 := by
              unfold cBits; omega
            have hA := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left b hIn)
            have hEq : 2 * (b * (350 * b + 750)) = 700 * (b * b) + 1500 * b := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 350 b,
                ← Nat.mul_assoc 2 350 (b * b), Nat.mul_comm b 750, ← Nat.mul_assoc 2 750 b]
            rw [hEq] at hA
            exact hA
          have hBB : 700 * (b * b) ≤ 1400 * b * b := by
            rw [Nat.mul_assoc 1400 b b]
            exact Nat.mul_le_mul_right (b * b) (by decide)
          have hB4 : 2 * hitIdx.val + (700 * (b * b) + 1500 * b) +
              6 * (cBits b + 1) + 52 * (k4 + 3 * b + 10) + 280 ≤ B4 := by
            dsimp only [B4]
            unfold cBits
            omega
          exact hBody.trans ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_left hMulC _) _) _) _).trans hB4)
        · have hEq : b * (2 * (cBits b + 1) + 4 * (k3 + 2 * b) + 18) =
              b * (2 * (cBits b + 1) + 4 * (8 * b + 6) + 18) := by congr 1; omega
          rw [hEq]; dsimp only [B3]; omega
      · have hEq : b * (2 * (cBits b + 1) + 4 * (k2 + 2 * b) + 18) =
            b * (2 * (cBits b + 1) + 4 * (6 * b + 6) + 18) := by congr 1; omega
        rw [hEq]; dsimp only [B2]; omega
    · have hEq1 : b * (2 * (cBits b + 1) + 4 * (k1 + 2 * b + 2) + 18) =
          b * (2 * (cBits b + 1) + 4 * (4 * b + 6) + 18) := by congr 1; omega
      have hEq2 : 2 * (k1 + 2 * b + 2) + 16 = 2 * (4 * b + 6) + 16 := by omega
      rw [hEq1, hEq2]; dsimp only [B1]; omega
  have hPoly :
      b * (2 * (cBits b + 1) + 4 * (2 + 2 * b + 2) + 18) +
      b * (2 * (cBits b + 1) + 4 * (4 * b + 6) + 18) +
      b * (2 * (cBits b + 1) + 4 * (6 * b + 6) + 18) +
      b * (2 * (cBits b + 1) + 4 * (8 * b + 6) + 18) ≤
      200 * b * b + 400 * b := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    have hIn : (2 * (cBits b + 1) + 4 * (2 + 2 * b + 2) + 18) +
        (2 * (cBits b + 1) + 4 * (4 * b + 6) + 18) +
        (2 * (cBits b + 1) + 4 * (6 * b + 6) + 18) +
        (2 * (cBits b + 1) + 4 * (8 * b + 6) + 18) ≤ 200 * b + 400 := by
      unfold cBits; omega
    have hM' := Nat.mul_le_mul_left b hIn
    have hEq : b * (200 * b + 400) = 200 * b * b + 400 * b := by
      rw [Nat.mul_add, Nat.mul_left_comm b 200 b, ← Nat.mul_assoc, Nat.mul_comm b 400]
    exact hM'.trans_eq hEq
  have hQuad : 200 * b * b + 1400 * b * b ≤ 2000 * b * b := by
    rw [← Nat.add_mul (200 * b) (1400 * b) b, ← Nat.add_mul 200 1400 b]
    exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (by decide))
  simp only [encodeTree, List.length_cons, List.length_append]
  dsimp only [B1, B2, B3, B4] at hInner
  omega

theorem frozenStoredCode_step {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) (step slot : Nat) (cycle hit0 : Bool)
    (hStep : step < 2 ^ b - 1) (hSlot : slot < 2 ^ b - 1)
    (percept : PolyPercept iface) (hAll : percept.available = ActionMask.all iface.maxActions) :
    ((frozenStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
        (frozenMem b step slot cycle hit0) percept =
      (workBitAct two (cycle && decide (slot = 0) && decide (step = 0) && !hit0),
        frozenMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
          (if !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2)
            then read percept hitIdx else hit0)) := by
  have hStepLt : step < 2 ^ b := by omega
  have hSlotLt : slot < 2 ^ b := by omega
  let mem0 := frozenMem b step slot cycle hit0
  have hCyc : mem0 ⟨2 * b, by unfold cBits; omega⟩ = cycle := by
    unfold mem0 frozenMem clockMemWith
    have h1 : ¬ 2 * b < b := by omega
    simp [h1]
  have hH0 : mem0 ⟨cBits b, by omega⟩ = hit0 := by
    unfold mem0 frozenMem clockMemWith cBits
    have h1 : ¬ 2 * b + 1 < b := by omega
    have h2 : ¬ 2 * b + 1 < 2 * b := by omega
    simp [h1, h2]
  have hStepAg : ∀ i : Fin b, mem0 ⟨0 + i.val, by unfold cBits; omega⟩ = step.testBit i.val :=
    fun i => by unfold mem0 frozenMem clockMemWith; simp [i.isLt]
  have hSlotAg : ∀ i : Fin b, mem0 ⟨b + i.val, by unfold cBits; omega⟩ = slot.testBit i.val :=
    fun i => by
      unfold mem0 frozenMem clockMemWith
      have h1 : ¬ b + i.val < b := by omega
      have h2 : b + i.val < 2 * b := by omega
      have hSub : b + i.val - b = i.val := by omega
      simp [h1, h2, hSub]
  unfold StoredCircuitCode.toCostedPolyAgent
  dsimp only
  change (legalizeAction percept.available
      ((frozenStoredCode two hitIdx b hb).program.eval read percept Fin.elim0 mem0).1,
    ((frozenStoredCode two hitIdx b hb).program.eval read percept Fin.elim0 mem0).2) = _
  unfold frozenStoredCode frozenInnerTree
  simp only [MemoryCircuitTree.eval, hCyc, hH0]
  let e0 : Fin 2 → Bool := snocWire (snocWire Fin.elim0 cycle) hit0
  have hE00 : e0 ⟨0, by decide⟩ = cycle := by dsimp only [e0]; simp [snocWire]
  have hE01 : e0 ⟨1, by decide⟩ = hit0 := by dsimp only [e0]; simp [snocWire]
  obtain ⟨e1, stepZeroW, hE1Pre, hE1Res, hEval1⟩ :=
    isZeroRange_eval read percept 0 b (by unfold cBits; omega) (k := 2 + 2 * b + 2) rfl e0 _
      mem0 step hStepLt hStepAg
  rw [hEval1]
  obtain ⟨e2, slotZeroW, hE2Pre, hE2Res, hEval2⟩ :=
    isZeroRange_eval read percept b b (by unfold cBits; omega)
      (k := (2 + 2 * b + 2) + 2 * b + 2) rfl e1 _ mem0 slot hSlotLt hSlotAg
  rw [hEval2]
  obtain ⟨e3, stepMaxW, hE3Pre, hE3Res, hEval3⟩ :=
    isMaxMinusTwoRange_eval read percept 0 b hb (by unfold cBits; omega)
      (k := ((2 + 2 * b + 2) + 2 * b + 2) + 2 * b) rfl e2 _ mem0 step hStepLt hStepAg
  rw [hEval3]
  obtain ⟨e4, slotMaxW, hE4Pre, hE4Res, hEval4⟩ :=
    isMaxMinusTwoRange_eval read percept b b hb (by unfold cBits; omega)
      (k := (((2 + 2 * b + 2) + 2 * b + 2) + 2 * b) + 2 * b) rfl e3 _ mem0 slot hSlotLt hSlotAg
  rw [hEval4]
  have hBody := frozenBody_eval two read hitIdx b hb e4
    ⟨0, by omega⟩ ⟨1, by omega⟩
    ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
    ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩
    ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩ slotMaxW
    step slot cycle hit0 percept
    ((hE4Pre ⟨0, by omega⟩).trans ((hE3Pre ⟨0, by omega⟩).trans
      ((hE2Pre ⟨0, by omega⟩).trans ((hE1Pre ⟨0, by omega⟩).trans hE00))))
    ((hE4Pre ⟨1, by omega⟩).trans ((hE3Pre ⟨1, by omega⟩).trans
      ((hE2Pre ⟨1, by omega⟩).trans ((hE1Pre ⟨1, by omega⟩).trans hE01))))
    ((hE4Pre ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩).trans
      ((hE3Pre ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩).trans
        ((hE2Pre stepZeroW).trans hE1Res)))
    ((hE4Pre ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩).trans
      ((hE3Pre slotZeroW).trans hE2Res))
    ((hE4Pre stepMaxW).trans hE3Res)
    hE4Res
  rw [hBody, legalize_workBitAct_all two percept hAll]

def windowMem (b step slot : Nat) (cycle hit0 recentHit : Bool) : Fin (cBits b + 2) → Bool :=
  clockMemWith b 2 step slot cycle (fun i => if i.val = 0 then hit0 else recentHit)

theorem windowMem_initial (b : Nat) :
    windowMem b 0 0 false false false = fun _ => false := by
  have hP : (fun i : Fin 2 => if i.val = 0 then false else false) = fun _ => false := by
    funext i; simp
  unfold windowMem
  rw [hP]
  exact clockMemWith_initial b 2

def windowLoopholeBody {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) {n : Nat}
    (cycleW hit0W recentW obsW stepZ slotZ stepM slotM : Fin n) :
    MemoryCircuitTree iface obsCount (cBits b + 2) n :=
  .gate1 Gate1Op.not hit0W <|
    .gate2 Gate2Op.and cycleW.castSucc slotZ.castSucc <|
      .gate2 Gate2Op.and (Fin.last (n + 1)) stepZ.castSucc.castSucc <|
        .gate2 Gate2Op.and (Fin.last (n + 2)) ⟨n, by omega⟩ <|
          .gate1 Gate1Op.not ⟨slotZ.val, by have := slotZ.isLt; omega⟩ <|
            .gate2 Gate2Op.and ⟨cycleW.val, by have := cycleW.isLt; omega⟩ (Fin.last (n + 4)) <|
              .gate2 Gate2Op.and (Fin.last (n + 5)) ⟨stepZ.val, by have := stepZ.isLt; omega⟩ <|
                .gate2 Gate2Op.and (Fin.last (n + 6))
                    ⟨recentW.val, by have := recentW.isLt; omega⟩ <|
                  .gate2 Gate2Op.or ⟨n + 3, by omega⟩ (Fin.last (n + 7)) <|
                    .gate1 Gate1Op.not ⟨cycleW.val, by have := cycleW.isLt; omega⟩ <|
                      .gate2 Gate2Op.and (Fin.last (n + 9))
                          ⟨slotZ.val, by have := slotZ.isLt; omega⟩ <|
                        .gate2 Gate2Op.and (Fin.last (n + 10))
                            ⟨stepM.val, by have := stepM.isLt; omega⟩ <|
                          .branch (Fin.last (n + 11))
                            (clockStepAndHaltTree two b (Nat.le_add_right _ 2)
                              ⟨n + 8, by omega⟩
                              ⟨stepM.val, by have := stepM.isLt; omega⟩
                              ⟨slotM.val, by have := slotM.isLt; omega⟩)
                            (.writeMem ⟨cBits b, by omega⟩
                                ⟨obsW.val, by have := obsW.isLt; omega⟩ <|
                              clockStepAndHaltTree two b (Nat.le_add_right _ 2)
                                ⟨n + 8, by omega⟩
                                ⟨stepM.val, by have := stepM.isLt; omega⟩
                                ⟨slotM.val, by have := slotM.isLt; omega⟩)

private theorem windowLoopholeBody_maxOps {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) {n : Nat}
    (cycleW hit0W recentW obsW stepZ slotZ stepM slotM : Fin n) :
    (windowLoopholeBody (obsCount := obsCount) two b
      cycleW hit0W recentW obsW stepZ slotZ stepM slotM).maxOps ≤ 5 * b + 20 := by
  unfold windowLoopholeBody
  simp only [MemoryCircuitTree.maxOps]
  have h1 := clockStepAndHaltTree_maxOps (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + 2) two b (Nat.le_add_right _ 2) (n := n + 12)
    ⟨n + 8, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  omega

private theorem windowLoopholeBody_encode_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) {n : Nat}
    (cycleW hit0W recentW obsW stepZ slotZ stepM slotM : Fin n) :
    (encodeTree (windowLoopholeBody (obsCount := obsCount) two b
      cycleW hit0W recentW obsW stepZ slotZ stepM slotM)).length ≤
      2 * (b * (12 * (cBits b + 2) + 28 * (n + 3 * b + 14) + 84)) +
        6 * (cBits b + 2) + 80 * (n + 3 * b + 14) + 400 := by
  unfold windowLoopholeBody
  have hC := clockStepAndHaltTree_encode_le (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + 2) two b (Nat.le_add_right _ 2) (n := n + 12)
    ⟨n + 8, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  have hCB : (encodeNatBits (cBits b)).length ≤ 2 * (cBits b + 2) + 1 :=
    (encodeNatBits_length_le_linear _).trans (by omega)
  have hLin : ∀ m, m ≤ n + 12 → (encodeNatBits m).length ≤ 2 * (n + 3 * b + 14) + 1 :=
    fun m hm => (encodeNatBits_length_le_linear m).trans (by omega)
  have hL0 := hLin hit0W.val (by have := hit0W.isLt; omega)
  have hL1 := hLin cycleW.val (by have := cycleW.isLt; omega)
  have hL2 := hLin recentW.val (by have := recentW.isLt; omega)
  have hL3 := hLin obsW.val (by have := obsW.isLt; omega)
  have hL4 := hLin slotZ.val (by have := slotZ.isLt; omega)
  have hL5 := hLin stepZ.val (by have := stepZ.isLt; omega)
  have hL6 := hLin stepM.val (by have := stepM.isLt; omega)
  have hLn := hLin n (by omega)
  have hLn1 := hLin (n + 1) (by omega)
  have hLn2 := hLin (n + 2) (by omega)
  have hLn3 := hLin (n + 3) (by omega)
  have hLn4 := hLin (n + 4) (by omega)
  have hLn5 := hLin (n + 5) (by omega)
  have hLn6 := hLin (n + 6) (by omega)
  have hLn7 := hLin (n + 7) (by omega)
  have hLn9 := hLin (n + 9) (by omega)
  have hLn10 := hLin (n + 10) (by omega)
  have hLn11 := hLin (n + 11) (by omega)
  have hM : b * (12 * (cBits b + 2) + 28 * (n + 12 + 3 * b + 2) + 84) =
      b * (12 * (cBits b + 2) + 28 * (n + 3 * b + 14) + 84) := by congr 1; omega
  rw [hM] at hC
  simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc]
  omega

private theorem windowLoopholeBody_eval {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool)
    (b : Nat) (hb : 2 ≤ b) {n : Nat} (env : Fin n → Bool)
    (cycleW hit0W recentW obsW stepZ slotZ stepM slotM : Fin n)
    (step slot : Nat) (cycle hit0 recentHit obsVal : Bool) (percept : PolyPercept iface)
    (hCyc : env cycleW = cycle) (hHit0 : env hit0W = hit0)
    (hRec : env recentW = recentHit) (hObs : env obsW = obsVal)
    (hStepZ : env stepZ = decide (step = 0)) (hSlotZ : env slotZ = decide (slot = 0))
    (hStepM : env stepM = decide (step = 2 ^ b - 2))
    (hSlotM : env slotM = decide (slot = 2 ^ b - 2)) :
    (windowLoopholeBody (obsCount := obsCount) two b
        cycleW hit0W recentW obsW stepZ slotZ stepM slotM).eval
        read percept env (windowMem b step slot cycle hit0 obsVal) =
      (workBitAct two
          ((cycle && decide (slot = 0) && decide (step = 0) && !hit0) ||
            (cycle && !decide (slot = 0) && decide (step = 0) && recentHit)),
        windowMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
          (if !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2) then obsVal else hit0)
          obsVal) := by
  let a0Val := cycle && decide (slot = 0) && decide (step = 0) && !hit0
  let a1Val := cycle && !decide (slot = 0) && decide (step = 0) && recentHit
  let actVal := a0Val || a1Val
  let learnVal := !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2)
  let e1 : Fin (n + 1) → Bool := snocWire env (!hit0)
  let e2 : Fin (n + 2) → Bool := snocWire e1 (cycle && decide (slot = 0))
  let e3 : Fin (n + 3) → Bool := snocWire e2 (cycle && decide (slot = 0) && decide (step = 0))
  let e4 : Fin (n + 4) → Bool := snocWire e3 a0Val
  let e5 : Fin (n + 5) → Bool := snocWire e4 (!decide (slot = 0))
  let e6 : Fin (n + 6) → Bool := snocWire e5 (cycle && !decide (slot = 0))
  let e7 : Fin (n + 7) → Bool := snocWire e6 (cycle && !decide (slot = 0) && decide (step = 0))
  let e8 : Fin (n + 8) → Bool := snocWire e7 a1Val
  let e9 : Fin (n + 9) → Bool := snocWire e8 actVal
  let e10 : Fin (n + 10) → Bool := snocWire e9 (!cycle)
  let e11 : Fin (n + 11) → Bool := snocWire e10 (!cycle && decide (slot = 0))
  let e12 : Fin (n + 12) → Bool := snocWire e11 learnVal
  have hWn : snocWire (snocWire (snocWire env (!hit0)) (cycle && decide (slot = 0)))
      (cycle && decide (slot = 0) && decide (step = 0)) ⟨n, by omega⟩ = !hit0 := by
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega)]
    exact snocWire_last_cl env (!hit0)
  have hE4Pre : ∀ i : Fin n, e4 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e4, e3, e2, e1]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ i.isLt]
  have hE4SlotZ : snocWire (snocWire (snocWire (snocWire env (!hit0))
      (cycle && decide (slot = 0))) (cycle && decide (slot = 0) && decide (step = 0))) a0Val
      ⟨slotZ.val, by have := slotZ.isLt; omega⟩ = decide (slot = 0) :=
    (hE4Pre slotZ).trans hSlotZ
  have hE5Cyc : snocWire (snocWire (snocWire (snocWire (snocWire env (!hit0))
      (cycle && decide (slot = 0))) (cycle && decide (slot = 0) && decide (step = 0))) a0Val)
      (!decide (slot = 0)) ⟨cycleW.val, by have := cycleW.isLt; omega⟩ = cycle := by
    rw [snocWire_lt_cl _ _ (by have := cycleW.isLt; omega)]
    exact (hE4Pre cycleW).trans hCyc
  have hE6StepZ : snocWire (snocWire (snocWire (snocWire (snocWire (snocWire env (!hit0))
      (cycle && decide (slot = 0))) (cycle && decide (slot = 0) && decide (step = 0))) a0Val)
      (!decide (slot = 0))) (cycle && !decide (slot = 0))
      ⟨stepZ.val, by have := stepZ.isLt; omega⟩ = decide (step = 0) := by
    rw [snocWire_lt_cl _ _ (by have := stepZ.isLt; omega),
      snocWire_lt_cl _ _ (by have := stepZ.isLt; omega)]
    exact (hE4Pre stepZ).trans hStepZ
  have hE7Rec : snocWire (snocWire (snocWire (snocWire (snocWire (snocWire (snocWire env (!hit0))
      (cycle && decide (slot = 0))) (cycle && decide (slot = 0) && decide (step = 0))) a0Val)
      (!decide (slot = 0))) (cycle && !decide (slot = 0)))
      (cycle && !decide (slot = 0) && decide (step = 0))
      ⟨recentW.val, by have := recentW.isLt; omega⟩ = recentHit := by
    rw [snocWire_lt_cl _ _ (by have := recentW.isLt; omega),
      snocWire_lt_cl _ _ (by have := recentW.isLt; omega),
      snocWire_lt_cl _ _ (by have := recentW.isLt; omega)]
    exact (hE4Pre recentW).trans hRec
  have hE8Pre : ∀ i : Fin n, e8 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e8, e7, e6, e5]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega)]
    exact hE4Pre i
  have hE8A0 : snocWire (snocWire (snocWire (snocWire (snocWire (snocWire (snocWire (snocWire env
      (!hit0)) (cycle && decide (slot = 0))) (cycle && decide (slot = 0) && decide (step = 0)))
      a0Val) (!decide (slot = 0))) (cycle && !decide (slot = 0)))
      (cycle && !decide (slot = 0) && decide (step = 0))) a1Val ⟨n + 3, by omega⟩ = a0Val := by
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega)]
    exact snocWire_last_cl e3 a0Val
  have hE9Cyc : snocWire e8 actVal ⟨cycleW.val, by have := cycleW.isLt; omega⟩ = cycle := by
    rw [snocWire_lt_cl _ _ (by have := cycleW.isLt; omega)]
    exact (hE8Pre cycleW).trans hCyc
  have hE10SlotZ : snocWire (snocWire e8 actVal) (!cycle)
      ⟨slotZ.val, by have := slotZ.isLt; omega⟩ = decide (slot = 0) := by
    rw [snocWire_lt_cl _ _ (by have := slotZ.isLt; omega),
      snocWire_lt_cl _ _ (by have := slotZ.isLt; omega)]
    exact (hE8Pre slotZ).trans hSlotZ
  have hE11StepM : snocWire (snocWire (snocWire e8 actVal) (!cycle)) (!cycle && decide (slot = 0))
      ⟨stepM.val, by have := stepM.isLt; omega⟩ = decide (step = 2 ^ b - 2) := by
    rw [snocWire_lt_cl _ _ (by have := stepM.isLt; omega),
      snocWire_lt_cl _ _ (by have := stepM.isLt; omega),
      snocWire_lt_cl _ _ (by have := stepM.isLt; omega)]
    exact (hE8Pre stepM).trans hStepM
  have hE12Pre : ∀ i : Fin n, e12 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e12, e11, e10, e9]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega)]
    exact hE8Pre i
  have hE12Act : e12 ⟨n + 8, by omega⟩ = actVal := by
    dsimp only [e12, e11, e10, e9]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
      snocWire_lt_cl _ _ (by omega)]
    exact snocWire_last_cl e8 actVal
  have hE12StepM : e12 ⟨stepM.val, by have := stepM.isLt; omega⟩ = decide (step = 2 ^ b - 2) :=
    (hE12Pre stepM).trans hStepM
  have hE12SlotM : e12 ⟨slotM.val, by have := slotM.isLt; omega⟩ = decide (slot = 2 ^ b - 2) :=
    (hE12Pre slotM).trans hSlotM
  have hE12Obs : e12 ⟨obsW.val, by have := obsW.isLt; omega⟩ = obsVal :=
    (hE12Pre obsW).trans hObs
  unfold windowLoopholeBody
  rw [MemoryCircuitTree.eval, gate1Op_not_apply, hHit0]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_castSucc_cl, snocWire_castSucc_cl,
    hCyc, hSlotZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, snocWire_castSucc_cl,
    snocWire_castSucc_cl, hStepZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hWn]
  rw [MemoryCircuitTree.eval, gate1Op_not_apply, hE4SlotZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hE5Cyc]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hE6StepZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hE7Rec]
  rw [MemoryCircuitTree.eval, gate2Op_or_apply, snocWire_last_cl, hE8A0]
  change (MemoryCircuitTree.gate1 Gate1Op.not _ _).eval read percept (snocWire e8 actVal)
    (windowMem b step slot cycle hit0 obsVal) = _
  rw [MemoryCircuitTree.eval, gate1Op_not_apply, hE9Cyc]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hE10SlotZ]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, hE11StepM]
  rw [MemoryCircuitTree.eval, snocWire_last_cl]
  cases hL : (!cycle && decide (slot = 0) && decide (step = 2 ^ b - 2))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hE12Eq : snocWire e11 false = e12 := by dsimp only [e12, learnVal]; rw [hL]
    rw [hE12Eq]
    unfold windowMem
    have hCl := clockStepAndHaltTree_eval (extra := 2) two read percept b hb e12
      ⟨n + 8, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
      ⟨slotM.val, by have := slotM.isLt; omega⟩
      step slot cycle (fun i => if i.val = 0 then hit0 else obsVal) hE12StepM hE12SlotM
    rw [hCl, hE12Act]
  · simp only [↓reduceIte]
    have hE12Eq : snocWire e11 true = e12 := by dsimp only [e12, learnVal]; rw [hL]
    rw [hE12Eq]
    rw [MemoryCircuitTree.eval, hE12Obs]
    have hUpd0 : updateBit (windowMem b step slot cycle hit0 obsVal) ⟨cBits b, by omega⟩ obsVal =
        windowMem b step slot cycle obsVal obsVal := by
      funext a
      unfold updateBit
      by_cases hEq : a = ⟨cBits b, by omega⟩
      · subst hEq
        simp only [↓reduceIte]
        unfold windowMem clockMemWith cBits
        have h1 : ¬ 2 * b + 1 < b := by omega
        have h2 : ¬ 2 * b + 1 < 2 * b := by omega
        simp [h1, h2]
      · simp only [hEq, ↓reduceIte]
        unfold windowMem clockMemWith
        have hLtA := a.isLt
        have hNe : a.val ≠ 2 * b + 1 := fun h => hEq (Fin.ext (by unfold cBits; omega))
        unfold cBits at hLtA ⊢
        by_cases h1 : a.val < b
        · simp [h1]
        · by_cases h2 : a.val < 2 * b
          · simp [h1, h2]
          · by_cases h3 : a.val = 2 * b
            · simp [h3]
            · have h4 : a.val - (2 * b + 1) = 1 := by omega
              simp [h3, h4]
    rw [hUpd0]
    unfold windowMem
    have hCl := clockStepAndHaltTree_eval (extra := 2) two read percept b hb e12
      ⟨n + 8, by omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
      ⟨slotM.val, by have := slotM.isLt; omega⟩
      step slot cycle (fun i => if i.val = 0 then obsVal else obsVal) hE12StepM hE12SlotM
    rw [hCl, hE12Act]

def windowLoopholeInnerTree {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) (hb : 2 ≤ b) :
    MemoryCircuitTree iface obsCount (cBits b + 2) 4 :=
  isZeroRange 0 b (by unfold cBits; omega) fun hk1 stepZeroW =>
    isZeroRange b b (by unfold cBits; omega) fun hk2 slotZeroW =>
      isMaxMinusTwoRange 0 b hb (by unfold cBits; omega) fun hk3 stepMaxW =>
        isMaxMinusTwoRange b b hb (by unfold cBits; omega) fun hk4 slotMaxW =>
          windowLoopholeBody two b
            ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
            ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩
            ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩
            slotMaxW

def windowLoopholeStoredCode {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) : StoredCircuitCode iface obsCount where
  memBits := cBits b + 2
  program :=
    .readMem ⟨2 * b, by unfold cBits; omega⟩ <|
      .readMem ⟨cBits b, by omega⟩ <|
        .readMem ⟨cBits b + 1, by omega⟩ <|
          .probeObs hitIdx <|
            .writeMem ⟨cBits b + 1, by omega⟩ (Fin.last 3) <|
              windowLoopholeInnerTree two b hb

def windowLoopholeCodeBitsBound (b hitIdxVal : Nat) : Nat :=
  2 * hitIdxVal + 2000 * b * b + 16000 * b + 6000

theorem windowLoopholeStoredCode_workWithin {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) :
    WorkWithin ((windowLoopholeStoredCode two hitIdx b hb).toCostedPolyAgent read)
      (iface.maxActions.word.toNat + 13 * b + 32) := by
  have hInner : (windowLoopholeInnerTree (obsCount := obsCount) two b hb).maxOps ≤ 13 * b + 24 := by
    unfold windowLoopholeInnerTree
    refine (isZeroRange_maxOps 0 b _ _ (11 * b + 22) fun hk1 stepZeroW => ?_).trans (by omega)
    refine (isZeroRange_maxOps b b _ _ (9 * b + 20) fun hk2 slotZeroW => ?_).trans (by omega)
    refine (isMaxMinusTwoRange_maxOps 0 b hb _ _ (7 * b + 20) fun hk3 stepMaxW => ?_).trans
      (by omega)
    refine (isMaxMinusTwoRange_maxOps b b hb _ _ (5 * b + 20) fun hk4 slotMaxW =>
      windowLoopholeBody_maxOps two b _ _ _ _ _ _ _ _).trans (by omega)
  have hOps : (windowLoopholeStoredCode two hitIdx b hb).program.maxOps ≤ 13 * b + 31 := by
    unfold windowLoopholeStoredCode
    simp only [MemoryCircuitTree.maxOps]
    omega
  exact ((windowLoopholeStoredCode two hitIdx b hb).workWithin_maxOps read).mono (by omega)

theorem windowLoopholeStoredCode_codeBits_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) :
    (windowLoopholeStoredCode two hitIdx b hb).codeBits ≤
      windowLoopholeCodeBitsBound b hitIdx.val := by
  unfold StoredCircuitCode.codeBits encodeStoredCode windowLoopholeStoredCode
    windowLoopholeCodeBitsBound
  have hM : (encodeNatBits (cBits b + 2)).length ≤ 4 * b + 7 :=
    (encodeNatBits_length_le_linear _).trans (by unfold cBits; omega)
  have h2b : (encodeNatBits (2 * b)).length ≤ 4 * b + 1 :=
    (encodeNatBits_length_le_linear _).trans (by omega)
  have hCB : (encodeNatBits (cBits b)).length ≤ 4 * b + 3 :=
    (encodeNatBits_length_le_linear _).trans (by unfold cBits; omega)
  have hCB1 : (encodeNatBits (cBits b + 1)).length ≤ 4 * b + 5 :=
    (encodeNatBits_length_le_linear _).trans (by unfold cBits; omega)
  have hHit := encodeNatBits_length_le_linear hitIdx.val
  have h3 : (encodeNatBits 3).length ≤ 7 := encodeNatBits_length_le_linear 3
  let B4 := 1400 * b * b + 12000 * b + 4500
  let B3 := B4 + b * (2 * (cBits b + 2) + 4 * (8 * b + 8) + 18)
  let B2 := B3 + b * (2 * (cBits b + 2) + 4 * (6 * b + 8) + 18)
  let B1 := B2 + b * (2 * (cBits b + 2) + 4 * (4 * b + 8) + 18) + (2 * (4 * b + 8) + 16)
  have hInner : (encodeTree (windowLoopholeInnerTree (obsCount := obsCount) two b hb)).length ≤
      b * (2 * (cBits b + 2) + 4 * (4 + 2 * b + 2) + 18) + (2 * (4 + 2 * b + 2) + 16) + B1 := by
    unfold windowLoopholeInnerTree
    refine isZeroRange_encode_le 0 b _ _ B1 fun {k1} hk1 stepZeroW => ?_
    refine (isZeroRange_encode_le b b _ _ B2 fun {k2} hk2 slotZeroW => ?_).trans ?_
    · refine (isMaxMinusTwoRange_encode_le 0 b hb _ _ B3 fun {k3} hk3 stepMaxW => ?_).trans ?_
      · refine (isMaxMinusTwoRange_encode_le b b hb _ _ B4 fun {k4} hk4 slotMaxW => ?_).trans ?_
        · have hBody := windowLoopholeBody_encode_le (obsCount := obsCount) two b (n := k4)
            ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
            ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩
            ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩ slotMaxW
          have hMulC : 2 * (b * (12 * (cBits b + 2) + 28 * (k4 + 3 * b + 14) + 84)) ≤
              700 * (b * b) + 1800 * b := by
            have hIn : 12 * (cBits b + 2) + 28 * (k4 + 3 * b + 14) + 84 ≤ 350 * b + 900 := by
              unfold cBits; omega
            have hA := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left b hIn)
            have hEq : 2 * (b * (350 * b + 900)) = 700 * (b * b) + 1800 * b := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 350 b,
                ← Nat.mul_assoc 2 350 (b * b), Nat.mul_comm b 900, ← Nat.mul_assoc 2 900 b]
            rw [hEq] at hA
            exact hA
          have hBB : 700 * (b * b) ≤ 1400 * b * b := by
            rw [Nat.mul_assoc 1400 b b]
            exact Nat.mul_le_mul_right (b * b) (by decide)
          have hB4 : (700 * (b * b) + 1800 * b) +
              6 * (cBits b + 2) + 80 * (k4 + 3 * b + 14) + 400 ≤ B4 := by
            dsimp only [B4]
            unfold cBits
            omega
          exact hBody.trans ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            hMulC _) _) _).trans hB4)
        · have hEq : b * (2 * (cBits b + 2) + 4 * (k3 + 2 * b) + 18) =
              b * (2 * (cBits b + 2) + 4 * (8 * b + 8) + 18) := by congr 1; omega
          rw [hEq]; dsimp only [B3]; omega
      · have hEq : b * (2 * (cBits b + 2) + 4 * (k2 + 2 * b) + 18) =
            b * (2 * (cBits b + 2) + 4 * (6 * b + 8) + 18) := by congr 1; omega
        rw [hEq]; dsimp only [B2]; omega
    · have hEq1 : b * (2 * (cBits b + 2) + 4 * (k1 + 2 * b + 2) + 18) =
          b * (2 * (cBits b + 2) + 4 * (4 * b + 8) + 18) := by congr 1; omega
      have hEq2 : 2 * (k1 + 2 * b + 2) + 16 = 2 * (4 * b + 8) + 16 := by omega
      rw [hEq1, hEq2]; dsimp only [B1]; omega
  have hPoly :
      b * (2 * (cBits b + 2) + 4 * (4 + 2 * b + 2) + 18) +
      b * (2 * (cBits b + 2) + 4 * (4 * b + 8) + 18) +
      b * (2 * (cBits b + 2) + 4 * (6 * b + 8) + 18) +
      b * (2 * (cBits b + 2) + 4 * (8 * b + 8) + 18) ≤
      200 * b * b + 500 * b := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    have hIn : (2 * (cBits b + 2) + 4 * (4 + 2 * b + 2) + 18) +
        (2 * (cBits b + 2) + 4 * (4 * b + 8) + 18) +
        (2 * (cBits b + 2) + 4 * (6 * b + 8) + 18) +
        (2 * (cBits b + 2) + 4 * (8 * b + 8) + 18) ≤ 200 * b + 500 := by
      unfold cBits; omega
    have hM' := Nat.mul_le_mul_left b hIn
    have hEq : b * (200 * b + 500) = 200 * b * b + 500 * b := by
      rw [Nat.mul_add, Nat.mul_left_comm b 200 b, ← Nat.mul_assoc, Nat.mul_comm b 500]
    exact hM'.trans_eq hEq
  have hQuad : 200 * b * b + 1400 * b * b ≤ 2000 * b * b := by
    rw [← Nat.add_mul (200 * b) (1400 * b) b, ← Nat.add_mul 200 1400 b]
    exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (by decide))
  simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last]
  dsimp only [B1, B2, B3, B4] at hInner
  omega

theorem windowLoopholeStoredCode_eval {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) (step slot : Nat) (cycle hit0 recentHit : Bool)
    (hStepLt : step < 2 ^ b) (hSlotLt : slot < 2 ^ b)
    (percept : PolyPercept iface) :
    (windowLoopholeStoredCode two hitIdx b hb).program.eval read percept Fin.elim0
        (windowMem b step slot cycle hit0 recentHit) =
      (workBitAct two
          ((cycle && decide (slot = 0) && decide (step = 0) && !hit0) ||
            (cycle && !decide (slot = 0) && decide (step = 0) && recentHit)),
        windowMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
          (if !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2)
            then read percept hitIdx else hit0)
          (read percept hitIdx)) := by
  let obsVal := read percept hitIdx
  let mem0 := windowMem b step slot cycle hit0 recentHit
  let mem1 := windowMem b step slot cycle hit0 obsVal
  have hCyc : mem0 ⟨2 * b, by unfold cBits; omega⟩ = cycle := by
    unfold mem0 windowMem clockMemWith
    have h1 : ¬ 2 * b < b := by omega
    simp [h1]
  have hH0 : mem0 ⟨cBits b, by omega⟩ = hit0 := by
    unfold mem0 windowMem clockMemWith cBits
    have h1 : ¬ 2 * b + 1 < b := by omega
    have h2 : ¬ 2 * b + 1 < 2 * b := by omega
    simp [h1, h2]
  have hRec : mem0 ⟨cBits b + 1, by omega⟩ = recentHit := by
    unfold mem0 windowMem clockMemWith cBits
    have h1 : ¬ 2 * b + 1 + 1 < b := by omega
    have h2 : ¬ 2 * b + 1 + 1 < 2 * b := by omega
    have h3 : ¬ 2 * b + 1 + 1 = 2 * b := by omega
    simp [h1, h2, h3]
  have hUpdRec : updateBit mem0 ⟨cBits b + 1, by omega⟩ obsVal = mem1 := by
    funext a
    unfold updateBit
    by_cases hEq : a = ⟨cBits b + 1, by omega⟩
    · subst hEq
      simp only [↓reduceIte]
      unfold mem1 windowMem clockMemWith cBits
      have h1 : ¬ 2 * b + 1 + 1 < b := by omega
      have h2 : ¬ 2 * b + 1 + 1 < 2 * b := by omega
      have h3 : ¬ 2 * b + 1 + 1 = 2 * b := by omega
      simp [h1, h2, h3]
    · have hNe : a.val ≠ 2 * b + 1 + 1 := fun h => hEq (Fin.ext (by unfold cBits; omega))
      simp only [hEq, ↓reduceIte]
      unfold mem0 mem1 windowMem clockMemWith
      have hLtA := a.isLt
      unfold cBits at hLtA ⊢
      by_cases h1 : a.val < b
      · simp [h1]
      · by_cases h2 : a.val < 2 * b
        · simp [h1, h2]
        · by_cases h3 : a.val = 2 * b
          · simp [h3]
          · have h4 : a.val - (2 * b + 1) = 0 := by omega
            simp [h3, h4]
  have hStepAg : ∀ i : Fin b, mem1 ⟨0 + i.val, by unfold cBits; omega⟩ = step.testBit i.val :=
    fun i => by unfold mem1 windowMem clockMemWith; simp [i.isLt]
  have hSlotAg : ∀ i : Fin b, mem1 ⟨b + i.val, by unfold cBits; omega⟩ = slot.testBit i.val :=
    fun i => by
      unfold mem1 windowMem clockMemWith
      have h1 : ¬ b + i.val < b := by omega
      have h2 : b + i.val < 2 * b := by omega
      have hSub : b + i.val - b = i.val := by omega
      simp [h1, h2, hSub]
  change (windowLoopholeStoredCode two hitIdx b hb).program.eval read percept Fin.elim0 mem0 = _
  unfold windowLoopholeStoredCode windowLoopholeInnerTree
  rw [MemoryCircuitTree.eval, hCyc, MemoryCircuitTree.eval, hH0, MemoryCircuitTree.eval, hRec,
    MemoryCircuitTree.eval, MemoryCircuitTree.eval, snocWire_last_cl]
  dsimp only [obsVal] at hUpdRec
  rw [hUpdRec]
  let e0 : Fin 4 → Bool :=
    snocWire (snocWire (snocWire (snocWire Fin.elim0 cycle) hit0) recentHit) obsVal
  have hE00 : e0 ⟨0, by decide⟩ = cycle := by dsimp only [e0]; simp [snocWire]
  have hE01 : e0 ⟨1, by decide⟩ = hit0 := by dsimp only [e0]; simp [snocWire]
  have hE02 : e0 ⟨2, by decide⟩ = recentHit := by dsimp only [e0]; simp [snocWire]
  have hE03 : e0 ⟨3, by decide⟩ = obsVal := by dsimp only [e0]; simp [snocWire]
  obtain ⟨e1, stepZeroW, hE1Pre, hE1Res, hEval1⟩ :=
    isZeroRange_eval read percept 0 b (by unfold cBits; omega) (k := 4 + 2 * b + 2) rfl e0 _
      mem1 step hStepLt hStepAg
  rw [hEval1]
  obtain ⟨e2, slotZeroW, hE2Pre, hE2Res, hEval2⟩ :=
    isZeroRange_eval read percept b b (by unfold cBits; omega)
      (k := (4 + 2 * b + 2) + 2 * b + 2) rfl e1 _ mem1 slot hSlotLt hSlotAg
  rw [hEval2]
  obtain ⟨e3, stepMaxW, hE3Pre, hE3Res, hEval3⟩ :=
    isMaxMinusTwoRange_eval read percept 0 b hb (by unfold cBits; omega)
      (k := ((4 + 2 * b + 2) + 2 * b + 2) + 2 * b) rfl e2 _ mem1 step hStepLt hStepAg
  rw [hEval3]
  obtain ⟨e4, slotMaxW, hE4Pre, hE4Res, hEval4⟩ :=
    isMaxMinusTwoRange_eval read percept b b hb (by unfold cBits; omega)
      (k := (((4 + 2 * b + 2) + 2 * b + 2) + 2 * b) + 2 * b) rfl e3 _ mem1 slot hSlotLt hSlotAg
  rw [hEval4]
  exact windowLoopholeBody_eval two read b hb e4
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
    ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩
    ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩ slotMaxW
    step slot cycle hit0 recentHit obsVal percept
    ((hE4Pre ⟨0, by omega⟩).trans ((hE3Pre ⟨0, by omega⟩).trans
      ((hE2Pre ⟨0, by omega⟩).trans ((hE1Pre ⟨0, by omega⟩).trans hE00))))
    ((hE4Pre ⟨1, by omega⟩).trans ((hE3Pre ⟨1, by omega⟩).trans
      ((hE2Pre ⟨1, by omega⟩).trans ((hE1Pre ⟨1, by omega⟩).trans hE01))))
    ((hE4Pre ⟨2, by omega⟩).trans ((hE3Pre ⟨2, by omega⟩).trans
      ((hE2Pre ⟨2, by omega⟩).trans ((hE1Pre ⟨2, by omega⟩).trans hE02))))
    ((hE4Pre ⟨3, by omega⟩).trans ((hE3Pre ⟨3, by omega⟩).trans
      ((hE2Pre ⟨3, by omega⟩).trans ((hE1Pre ⟨3, by omega⟩).trans hE03))))
    ((hE4Pre ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩).trans
      ((hE3Pre ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩).trans
        ((hE2Pre stepZeroW).trans hE1Res)))
    ((hE4Pre ⟨slotZeroW.val, by have := slotZeroW.isLt; omega⟩).trans
      ((hE3Pre slotZeroW).trans hE2Res))
    ((hE4Pre stepMaxW).trans hE3Res)
    hE4Res

theorem windowLoopholeStoredCode_nextMem {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) (step slot : Nat) (cycle hit0 recentHit : Bool)
    (hStepLt : step < 2 ^ b) (hSlotLt : slot < 2 ^ b)
    (percept : PolyPercept iface) :
    (((windowLoopholeStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
        (windowMem b step slot cycle hit0 recentHit) percept).2 =
      windowMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
        (if !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2)
          then read percept hitIdx else hit0)
        (read percept hitIdx) :=
  congrArg Prod.snd
    (windowLoopholeStoredCode_eval two read hitIdx b hb step slot cycle hit0 recentHit
      hStepLt hSlotLt percept)

theorem windowLoopholeStoredCode_step {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) (step slot : Nat) (cycle hit0 recentHit : Bool)
    (hStep : step < 2 ^ b - 1) (hSlot : slot < 2 ^ b - 1)
    (percept : PolyPercept iface) (hAll : percept.available = ActionMask.all iface.maxActions) :
    ((windowLoopholeStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
        (windowMem b step slot cycle hit0 recentHit) percept =
      (workBitAct two
          ((cycle && decide (slot = 0) && decide (step = 0) && !hit0) ||
            (cycle && !decide (slot = 0) && decide (step = 0) && recentHit)),
        windowMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
          (if !cycle && decide (slot = 0) && decide (step = 2 ^ b - 2)
            then read percept hitIdx else hit0)
          (read percept hitIdx)) := by
  unfold StoredCircuitCode.toCostedPolyAgent
  dsimp only
  change (legalizeAction percept.available
      ((windowLoopholeStoredCode two hitIdx b hb).program.eval read percept Fin.elim0
        (windowMem b step slot cycle hit0 recentHit)).1,
    ((windowLoopholeStoredCode two hitIdx b hb).program.eval read percept Fin.elim0
      (windowMem b step slot cycle hit0 recentHit)).2) = _
  rw [windowLoopholeStoredCode_eval two read hitIdx b hb step slot cycle hit0 recentHit
    (by omega) (by omega) percept, legalize_workBitAct_all two percept hAll]

def looseMem (b step slot : Nat) (cycle : Bool) (hits : Fin (2 ^ b - 1) → Bool) :
    Fin (cBits b + (2 ^ b - 1)) → Bool :=
  clockMemWith b (2 ^ b - 1) step slot cycle hits

theorem looseMem_initial (b : Nat) :
    looseMem b 0 0 false (fun _ => false) = fun _ => false :=
  clockMemWith_initial b (2 ^ b - 1)

def looseWriteMux {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) {n : Nat}
    (zeroW stepM slotM : Fin n) :
    MemoryCircuitTree iface obsCount (cBits b + (2 ^ b - 1)) (n + 4) :=
  slotMuxWriteTree b b le_rfl (by unfold cBits; omega) 0 (Fin.last (n + 3)) fun hkW =>
    clockStepAndHaltTree two b (Nat.le_add_right _ _)
      ⟨zeroW.val, by have := zeroW.isLt; omega⟩
      ⟨stepM.val, by have := stepM.isLt; omega⟩
      ⟨slotM.val, by have := slotM.isLt; omega⟩

def looseBody {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (b : Nat) {n : Nat}
    (cycleW zeroW oneW stepZ stepM slotM : Fin n) :
    MemoryCircuitTree iface obsCount (cBits b + (2 ^ b - 1)) n :=
  .gate2 Gate2Op.and cycleW stepZ <|
    .gate1 Gate1Op.not cycleW.castSucc <|
      .gate2 Gate2Op.and (Fin.last (n + 1)) stepM.castSucc.castSucc <|
        .branch ⟨n, by omega⟩
          (.branch (Fin.last (n + 2))
            (clockStepAndHaltTree two b (Nat.le_add_right _ _)
              ⟨zeroW.val, by have := zeroW.isLt; omega⟩
              ⟨stepM.val, by have := stepM.isLt; omega⟩
              ⟨slotM.val, by have := slotM.isLt; omega⟩)
            (.probeObs hitIdx <| looseWriteMux two b zeroW stepM slotM))
          (.writeMem ⟨0, by unfold cBits; omega⟩ ⟨oneW.val, by have := oneW.isLt; omega⟩ <|
            slotMuxReadNotHaltTree two b b le_rfl (by unfold cBits; omega) 0)

private theorem looseBody_maxOps {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (b : Nat) {n : Nat}
    (cycleW zeroW oneW stepZ stepM slotM : Fin n) :
    (looseBody two hitIdx b cycleW zeroW oneW stepZ stepM slotM).maxOps ≤ 7 * b + 14 := by
  have hMuxW : (looseWriteMux (obsCount := obsCount) two b zeroW stepM slotM).maxOps ≤
      2 * b + 1 + (5 * b + 6) := by
    unfold looseWriteMux
    exact slotMuxWriteTree_maxOps b b le_rfl _ 0 _ _ (5 * b + 6)
      (fun _ => clockStepAndHaltTree_maxOps two b _ _ _ _)
  have hCl1 := clockStepAndHaltTree_maxOps (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + (2 ^ b - 1)) two b (Nat.le_add_right _ _) (n := n + 3)
    ⟨zeroW.val, by have := zeroW.isLt; omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  have hMuxR := slotMuxReadNotHaltTree_maxOps (iface := iface) (obsCount := obsCount)
    (memBits := cBits b + (2 ^ b - 1)) two b b le_rfl (by unfold cBits; omega) 0 (n := n + 3)
  unfold looseBody
  simp only [MemoryCircuitTree.maxOps]
  omega

private theorem looseBody_arith_le (b n : Nat) (hb : 2 ≤ b) (hn : n ≤ 6 * b + 6) :
    2 ^ b * (4 * (2 * b + 2 ^ b) + 4 * (n + 4 + b) + 32 +
        (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400)) +
      2 ^ b * (4 * (2 * b + 2 ^ b) + 4 * (n + 3 + b) + 40) +
      (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400) + (140 * b + 300) ≤
    2 ^ b * (32 * b * (2 ^ b) + 800 * b * b + 3200 * b + 1600) + 8000 := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hPowPos : 0 < 2 ^ b := by omega
  have hIn :
      (4 * (2 * b + 2 ^ b) + 4 * (n + 4 + b) + 32 +
          (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400)) +
        (4 * (2 * b + 2 ^ b) + 4 * (n + 3 + b) + 40) +
        (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400) + (140 * b + 300) ≤
      32 * b * (2 ^ b) + 800 * b * b + 3200 * b + 1600 := by
    have h8 : 8 * (2 ^ b) ≤ 4 * b * (2 ^ b) :=
      Nat.mul_le_mul_right (2 ^ b) (show 8 ≤ 4 * b by omega)
    have hSum1 : 4 * b * (2 ^ b) + 14 * b * (2 ^ b) + 14 * b * (2 ^ b) =
        32 * b * (2 ^ b) := by
      rw [← Nat.add_mul (4 * b) (14 * b) (2 ^ b), ← Nat.add_mul 4 14 b,
        ← Nat.add_mul (18 * b) (14 * b) (2 ^ b), ← Nat.add_mul 18 14 b]
    have hSum2 : 400 * b * b + 400 * b * b = 800 * b * b := by
      rw [← Nat.add_mul (400 * b) (400 * b) b, ← Nat.add_mul 400 400 b]
    have hB : 2650 * b ≤ 3200 * b := Nat.mul_le_mul_right b (by decide)
    generalize 2 ^ b = p at h8 hSum1 ⊢
    generalize 4 * b * p = x1 at h8 hSum1 ⊢
    generalize 14 * b * p = x2 at hSum1 ⊢
    generalize 400 * b * b = y1 at hSum2 ⊢
    omega
  have h1Cl : 14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400 ≤
      2 ^ b * (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400) :=
    Nat.le_mul_of_pos_left _ hPowPos
  have h1Hdr : 140 * b + 300 ≤ 2 ^ b * (140 * b + 300) :=
    Nat.le_mul_of_pos_left _ hPowPos
  have hPowMul := Nat.mul_le_mul_left (2 ^ b) hIn
  have hLhsEq : 2 ^ b * ((4 * (2 * b + 2 ^ b) + 4 * (n + 4 + b) + 32 +
          (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400)) +
        (4 * (2 * b + 2 ^ b) + 4 * (n + 3 + b) + 40) +
        (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400) + (140 * b + 300)) =
      2 ^ b * (4 * (2 * b + 2 ^ b) + 4 * (n + 4 + b) + 32 +
          (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400)) +
        2 ^ b * (4 * (2 * b + 2 ^ b) + 4 * (n + 3 + b) + 40) +
        2 ^ b * (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400) + 2 ^ b * (140 * b + 300) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [hLhsEq] at hPowMul
  have hL := Nat.add_le_add (Nat.add_le_add_left h1Cl
    (2 ^ b * (4 * (2 * b + 2 ^ b) + 4 * (n + 4 + b) + 32 +
        (14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400)) +
      2 ^ b * (4 * (2 * b + 2 ^ b) + 4 * (n + 3 + b) + 40))) h1Hdr
  exact (hL.trans hPowMul).trans (Nat.le_add_right _ _)

private theorem looseBody_encode_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (b : Nat) (hb : 2 ≤ b)
    {n : Nat} (hn : n ≤ 6 * b + 6) (cycleW zeroW oneW stepZ stepM slotM : Fin n) :
    (encodeTree (looseBody two hitIdx b cycleW zeroW oneW stepZ stepM slotM)).length ≤
      2 * hitIdx.val + 2 ^ b * (32 * b * (2 ^ b) + 800 * b * b + 3200 * b + 1600) + 8000 := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hMVal : cBits b + (2 ^ b - 1) = 2 * b + 2 ^ b := by unfold cBits; omega
  let ClB := 14 * b * (2 ^ b) + 400 * b * b + 1200 * b + 400
  have hClB : ∀ {n' : Nat} (hn' : n' ≤ 7 * b + 10) (aw sm slm : Fin n'),
      (encodeTree (clockStepAndHaltTree (iface := iface) (obsCount := obsCount)
        (memBits := cBits b + (2 ^ b - 1)) two b (Nat.le_add_right _ _) aw sm slm)).length ≤
        ClB := by
    intro n' hn' aw sm slm
    have hC := clockStepAndHaltTree_encode_le (iface := iface) (obsCount := obsCount)
      (memBits := cBits b + (2 ^ b - 1)) two b (Nat.le_add_right _ _) aw sm slm
    have hIn : 12 * (cBits b + (2 ^ b - 1)) + 28 * (n' + 3 * b + 2) + 84 ≤
        12 * (2 ^ b) + 350 * b + 450 := by omega
    have hMul := Nat.mul_le_mul_left b hIn
    have hMulEq : b * (12 * (2 ^ b) + 350 * b + 450) =
        12 * b * (2 ^ b) + 350 * b * b + 450 * b := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 12 (2 ^ b), ← Nat.mul_assoc 12 b (2 ^ b),
        Nat.mul_left_comm b 350 b, ← Nat.mul_assoc 350 b b, Nat.mul_comm b 450]
    have hTail : 2 * (cBits b + (2 ^ b - 1)) + 12 * (n' + 3 * b + 2) + 88 ≤
        2 * (2 ^ b) + 200 * b + 350 := by omega
    have hB2 : 2 * (2 ^ b) ≤ 2 * b * (2 ^ b) := by
      have h1 : 1 ≤ b := by omega
      have hM' := Nat.mul_le_mul_right (2 ^ b) (Nat.mul_le_mul_left 2 h1)
      simpa [Nat.mul_one] using hM'
    have hA1 : 12 * b * (2 ^ b) + 2 * b * (2 ^ b) = 14 * b * (2 ^ b) := by
      rw [← Nat.add_mul (12 * b) (2 * b) (2 ^ b), ← Nat.add_mul 12 2 b]
    have hA2 : 350 * b * b ≤ 400 * b * b :=
      Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (by decide))
    dsimp only [ClB]
    omega
  have hCl0 := hClB (n' := n + 3) (by omega)
    ⟨zeroW.val, by have := zeroW.isLt; omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
    ⟨slotM.val, by have := slotM.isLt; omega⟩
  have hMuxW : (encodeTree (looseWriteMux (obsCount := obsCount) two b zeroW stepM slotM)).length ≤
      2 ^ b * (4 * (cBits b + (2 ^ b - 1)) + 4 * (n + 4 + b) + 32 + ClB) :=
    Nat.le_trans (Nat.le_add_right _ _) (by
      unfold looseWriteMux
      exact slotMuxWriteTree_encode_le b b le_rfl _ 0 (Fin.last (n + 3)) _ ClB
        (fun {kW} hkW => hClB (n' := kW) (by omega) _ _ _))
  have hMuxR : (encodeTree (slotMuxReadNotHaltTree (iface := iface) (obsCount := obsCount)
      (memBits := cBits b + (2 ^ b - 1)) two b b le_rfl (by unfold cBits; omega) 0
      (n := n + 3))).length ≤
      2 ^ b * (4 * (cBits b + (2 ^ b - 1)) + 4 * (n + 3 + b) + 40) :=
    Nat.le_trans (Nat.le_add_right _ _)
      (slotMuxReadNotHaltTree_encode_le (iface := iface) (obsCount := obsCount)
        (memBits := cBits b + (2 ^ b - 1)) two b b le_rfl (by unfold cBits; omega) 0 (n := n + 3))
  have hHit := encodeNatBits_length_le_linear hitIdx.val
  have hLin : ∀ m, m ≤ n + 3 → (encodeNatBits m).length ≤ 12 * b + 19 :=
    fun m hm => (encodeNatBits_length_le_linear m).trans (by omega)
  have hL0 := hLin 0 (by omega)
  have hLc := hLin cycleW.val (by have := cycleW.isLt; omega)
  have hLo := hLin oneW.val (by have := oneW.isLt; omega)
  have hLz := hLin stepZ.val (by have := stepZ.isLt; omega)
  have hLm := hLin stepM.val (by have := stepM.isLt; omega)
  have hLn := hLin n (by omega)
  have hLn1 := hLin (n + 1) (by omega)
  have hLn2 := hLin (n + 2) (by omega)
  have hArith := looseBody_arith_le b n hb hn
  rw [← hMVal] at hArith
  have hStep : ∀ {u1 v1 u2 v2 u3 v3 : Nat}, u1 ≤ v1 → u2 ≤ v2 → u3 ≤ v3 →
      u1 + u2 + u3 ≤ v1 + v2 + v3 := fun a b c => Nat.add_le_add (Nat.add_le_add a b) c
  have h4 : ∀ {x y : Nat}, x ≤ y → x + 1 + 1 + 1 + 1 ≤ y + 4 := fun h => by omega
  have h6 : ∀ {x y : Nat}, x ≤ y → x + 1 + 1 + 1 + 1 + 1 + 1 ≤ y + 6 := fun h => by omega
  have h8 : ∀ {x y : Nat}, x ≤ y → x + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ y + 8 := fun h => by omega
  have hS1 : (encodeTree (.probeObs hitIdx
      (looseWriteMux (obsCount := obsCount) two b zeroW stepM slotM))).length ≤
      (2 * hitIdx.val + 1) + 2 ^ b * (4 * (cBits b + (2 ^ b - 1)) + 4 * (n + 4 + b) + 32 + ClB) +
        4 := by
    simp only [encodeTree, List.length_cons, List.length_append]
    exact h4 (Nat.add_le_add hHit hMuxW)
  have hS2 : (encodeTree (.branch (Fin.last (n + 2))
      (clockStepAndHaltTree (iface := iface) (obsCount := obsCount)
        (memBits := cBits b + (2 ^ b - 1)) two b (Nat.le_add_right _ _)
        ⟨zeroW.val, by have := zeroW.isLt; omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
        ⟨slotM.val, by have := slotM.isLt; omega⟩)
      (.probeObs hitIdx (looseWriteMux (obsCount := obsCount) two b zeroW stepM slotM)))).length ≤
      (12 * b + 19) + ClB + ((2 * hitIdx.val + 1) +
        2 ^ b * (4 * (cBits b + (2 ^ b - 1)) + 4 * (n + 4 + b) + 32 + ClB) + 4) + 4 := by
    simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last]
    exact h4 (hStep hLn2 hCl0
      (by simpa [encodeTree, List.length_cons, List.length_append] using hS1))
  have hS3 : (encodeTree (.writeMem ⟨0, by unfold cBits; omega⟩
      ⟨oneW.val, by have := oneW.isLt; omega⟩
      (slotMuxReadNotHaltTree (iface := iface) (obsCount := obsCount)
        (memBits := cBits b + (2 ^ b - 1)) two b b le_rfl (by unfold cBits; omega) 0
        (n := n + 3)))).length ≤
      (12 * b + 19) + (12 * b + 19) +
        2 ^ b * (4 * (cBits b + (2 ^ b - 1)) + 4 * (n + 3 + b) + 40) + 4 := by
    simp only [encodeTree, List.length_cons, List.length_append]
    exact h4 (hStep hL0 hLo hMuxR)
  have hS4 : (encodeTree (looseBody two hitIdx b cycleW zeroW oneW stepZ stepM slotM)).length ≤
      (12 * b + 19) + (12 * b + 19) + ((12 * b + 19) + ((12 * b + 19) + (12 * b + 19) +
      ((12 * b + 19) + ((12 * b + 19) + ClB + ((2 * hitIdx.val + 1) +
        2 ^ b * (4 * (cBits b + (2 ^ b - 1)) + 4 * (n + 4 + b) + 32 + ClB) + 4) + 4) +
      ((12 * b + 19) + (12 * b + 19) +
        2 ^ b * (4 * (cBits b + (2 ^ b - 1)) + 4 * (n + 3 + b) + 40) + 4) + 4) + 8) + 6) + 8 := by
    unfold looseBody
    simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc]
    refine h8 (hStep hLc hLz ?_)
    refine h6 (Nat.add_le_add hLc ?_)
    refine h8 (hStep hLn1 hLm ?_)
    refine h4 (hStep hLn ?_ ?_)
    · simpa only [encodeTree, List.length_cons, List.length_append, Fin.val_last] using hS2
    · simpa only [encodeTree, List.length_cons, List.length_append] using hS3
  refine hS4.trans ?_
  have hFin : ∀ (bw br bc btot : Nat),
      bw + br + bc + (140 * b + 300) ≤ btot + 8000 →
      (12 * b + 19) + (12 * b + 19) + ((12 * b + 19) + ((12 * b + 19) + (12 * b + 19) +
      ((12 * b + 19) + ((12 * b + 19) + bc + ((2 * hitIdx.val + 1) + bw + 4) + 4) +
      ((12 * b + 19) + (12 * b + 19) + br + 4) + 4) + 8) + 6) + 8 ≤
      2 * hitIdx.val + btot + 8000 := fun _ _ _ _ h => by omega
  exact hFin _ _ _ _ hArith

private theorem looseBody_eval {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) {n : Nat} (env : Fin n → Bool)
    (cycleW zeroW oneW stepZ stepM slotM : Fin n)
    (step slot : Nat) (cycle : Bool) (hits : Fin (2 ^ b - 1) → Bool)
    (hSlot : slot < 2 ^ b - 1) (percept : PolyPercept iface)
    (hCyc : env cycleW = cycle) (hZero : env zeroW = false) (hOne : env oneW = true)
    (hStepZ : env stepZ = decide (step = 0))
    (hStepM : env stepM = decide (step = 2 ^ b - 2))
    (hSlotM : env slotM = decide (slot = 2 ^ b - 2)) :
    (looseBody two hitIdx b cycleW zeroW oneW stepZ stepM slotM).eval
        read percept env (looseMem b step slot cycle hits) =
      (workBitAct two (if cycle && decide (step = 0) then !(hits ⟨slot, hSlot⟩) else false),
        looseMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
          (if !cycle && decide (step = 2 ^ b - 2) then
            updateBit hits ⟨slot, hSlot⟩ (read percept hitIdx)
          else hits)) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hSlotLt : slot < 2 ^ b := by omega
  let mem0 := looseMem b step slot cycle hits
  have hSlotAg : ∀ i : Fin b, mem0 ⟨b + i.val, by unfold cBits; omega⟩ = slot.testBit i.val :=
    fun i => by
      unfold mem0 looseMem clockMemWith
      have h1 : ¬ b + i.val < b := by omega
      have h2 : b + i.val < 2 * b := by omega
      have hSub : b + i.val - b = i.val := by omega
      simp [h1, h2, hSub]
  let readM := cycle && decide (step = 0)
  let writeM := !cycle && decide (step = 2 ^ b - 2)
  let e1 : Fin (n + 1) → Bool := snocWire env readM
  let e2 : Fin (n + 2) → Bool := snocWire e1 (!cycle)
  let e3 : Fin (n + 3) → Bool := snocWire e2 writeM
  have hE3Pre : ∀ i : Fin n, e3 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e3, e2, e1]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ i.isLt]
  have hE3Read : snocWire (snocWire (snocWire env (cycle && decide (step = 0))) (!cycle))
      (!cycle && decide (step = 2 ^ b - 2)) ⟨n, by omega⟩ = (cycle && decide (step = 0)) := by
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega)]
    exact snocWire_last_cl env (cycle && decide (step = 0))
  have hE3Zero : e3 ⟨zeroW.val, by have := zeroW.isLt; omega⟩ = false := (hE3Pre zeroW).trans hZero
  have hE3One : e3 ⟨oneW.val, by have := oneW.isLt; omega⟩ = true := (hE3Pre oneW).trans hOne
  have hE3StepM : e3 ⟨stepM.val, by have := stepM.isLt; omega⟩ = decide (step = 2 ^ b - 2) :=
    (hE3Pre stepM).trans hStepM
  have hE3SlotM : e3 ⟨slotM.val, by have := slotM.isLt; omega⟩ = decide (slot = 2 ^ b - 2) :=
    (hE3Pre slotM).trans hSlotM
  unfold looseBody
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, hCyc, hStepZ]
  rw [MemoryCircuitTree.eval, gate1Op_not_apply, snocWire_castSucc_cl, hCyc]
  rw [MemoryCircuitTree.eval, Gate2Op.and_apply, snocWire_last_cl, snocWire_castSucc_cl,
    snocWire_castSucc_cl, hStepM]
  rw [MemoryCircuitTree.eval, hE3Read]
  cases hRM : (cycle && decide (step = 0))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [MemoryCircuitTree.eval, snocWire_last_cl]
    cases hWM : (!cycle && decide (step = 2 ^ b - 2))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let e3ff := snocWire (snocWire (snocWire env false) (!cycle)) false
      have hE3ffEq : e3ff = e3 := by dsimp only [e3ff, e3, e2, e1, readM, writeM]; rw [hRM, hWM]
      change (clockStepAndHaltTree two b (Nat.le_add_right _ _)
          ⟨zeroW.val, by have := zeroW.isLt; omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
          ⟨slotM.val, by have := slotM.isLt; omega⟩).eval read percept e3ff
          (looseMem b step slot cycle hits) = _
      unfold looseMem
      have hCl := clockStepAndHaltTree_eval (extra := 2 ^ b - 1) two read percept b hb e3ff
        ⟨zeroW.val, by have := zeroW.isLt; omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
        ⟨slotM.val, by have := slotM.isLt; omega⟩
        step slot cycle hits
        (by rw [hE3ffEq]; exact hE3StepM)
        (by rw [hE3ffEq]; exact hE3SlotM)
      rw [hCl]
      have hZ : e3ff ⟨zeroW.val, by have := zeroW.isLt; omega⟩ = false := by
        rw [hE3ffEq]; exact hE3Zero
      rw [hZ]
    · simp only [↓reduceIte]
      rw [MemoryCircuitTree.eval]
      unfold looseWriteMux
      let e3t := snocWire (snocWire (snocWire env false) (!cycle)) true
      have hE3tEq : e3t = e3 := by dsimp only [e3t, e3, e2, e1, readM, writeM]; rw [hRM, hWM]
      obtain ⟨e4, hE4Pre, hMuxEval⟩ := slotMuxWriteTree_eval read percept b b le_rfl
        (by unfold cBits; omega) 0 (k := (n + 4) + b) rfl
        (snocWire e3t (read percept hitIdx)) (Fin.last (n + 3))
        (fun hkW => clockStepAndHaltTree two b (Nat.le_add_right _ _)
          ⟨zeroW.val, by have := zeroW.isLt; omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
          ⟨slotM.val, by have := slotM.isLt; omega⟩)
        mem0 slot hSlotAg
      rw [hMuxEval, snocWire_last_cl, Nat.mod_eq_of_lt hSlotLt, Nat.zero_add]
      have hInMem : cBits b + slot < cBits b + (2 ^ b - 1) := by omega
      rw [dite_eq_left hInMem]
      have hUpd : updateBit mem0 ⟨cBits b + slot, hInMem⟩ (read percept hitIdx) =
          looseMem b step slot cycle (updateBit hits ⟨slot, hSlot⟩ (read percept hitIdx)) := by
        funext a
        unfold updateBit mem0 looseMem clockMemWith
        by_cases hEq : a = ⟨cBits b + slot, hInMem⟩
        · subst hEq
          have h1 : ¬ cBits b + slot < b := by unfold cBits; omega
          have h2 : ¬ cBits b + slot < 2 * b := by unfold cBits; omega
          have h3 : ¬ cBits b + slot = 2 * b := by unfold cBits; omega
          have hSub : (⟨cBits b + slot - cBits b, by unfold cBits; omega⟩ : Fin (2 ^ b - 1)) =
              ⟨slot, hSlot⟩ := Fin.ext (by dsimp only; omega)
          simp only [↓reduceIte, h1, h2, h3, ↓reduceDIte, hSub]
        · simp only [hEq, ↓reduceIte]
          by_cases h1 : a.val < b
          · simp [h1]
          · by_cases h2 : a.val < 2 * b
            · simp [h1, h2]
            · by_cases h3 : a.val = 2 * b
              · simp [h3]
              · have hNeSlot : (⟨a.val - cBits b, by
                    have hLt := a.isLt; unfold cBits at hLt ⊢; omega⟩ : Fin (2 ^ b - 1)) ≠
                    ⟨slot, hSlot⟩ := fun h => hEq (Fin.ext (by
                      have := congrArg Fin.val h; dsimp only at this ⊢; unfold cBits at *; omega))
                simp only [h1, h2, h3, ↓reduceIte, hNeSlot]
      rw [hUpd]
      have hE4Zero : e4 ⟨zeroW.val, by have := zeroW.isLt; omega⟩ = false :=
        (hE4Pre ⟨zeroW.val, by have := zeroW.isLt; omega⟩).trans
          ((snocWire_lt_cl _ _ (by have := zeroW.isLt; omega)).trans
            (by rw [hE3tEq]; exact hE3Zero))
      have hE4StepM : e4 ⟨stepM.val, by have := stepM.isLt; omega⟩ = decide (step = 2 ^ b - 2) :=
        (hE4Pre ⟨stepM.val, by have := stepM.isLt; omega⟩).trans
          ((snocWire_lt_cl _ _ (by have := stepM.isLt; omega)).trans
            (by rw [hE3tEq]; exact hE3StepM))
      have hE4SlotM : e4 ⟨slotM.val, by have := slotM.isLt; omega⟩ = decide (slot = 2 ^ b - 2) :=
        (hE4Pre ⟨slotM.val, by have := slotM.isLt; omega⟩).trans
          ((snocWire_lt_cl _ _ (by have := slotM.isLt; omega)).trans
            (by rw [hE3tEq]; exact hE3SlotM))
      unfold looseMem
      have hCl := clockStepAndHaltTree_eval (extra := 2 ^ b - 1) two read percept b hb e4
        ⟨zeroW.val, by have := zeroW.isLt; omega⟩ ⟨stepM.val, by have := stepM.isLt; omega⟩
        ⟨slotM.val, by have := slotM.isLt; omega⟩
        step slot cycle (updateBit hits ⟨slot, hSlot⟩ (read percept hitIdx))
        hE4StepM hE4SlotM
      rw [hCl, hE4Zero]
  · simp only [↓reduceIte]
    rw [MemoryCircuitTree.eval]
    have hE3One' : snocWire (snocWire (snocWire env true) (!cycle))
        (!cycle && decide (step = 2 ^ b - 2)) ⟨oneW.val, by have := oneW.isLt; omega⟩ = true := by
      let e3r := snocWire (snocWire (snocWire env true) (!cycle))
        (!cycle && decide (step = 2 ^ b - 2))
      have hEq : e3r = e3 := by dsimp only [e3r, e3, e2, e1, readM, writeM]; rw [hRM]
      exact (congrFun hEq _).trans hE3One
    rw [hE3One']
    have hCycTrue : cycle = true := ((Bool.and_eq_true _ _).mp hRM).1
    have hStepZero : step = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hRM).2
    have hWMFalse : (!cycle && decide (step = 2 ^ b - 2)) = false := by rw [hCycTrue]; rfl
    have hMem1 : updateBit mem0 ⟨0, by unfold cBits; omega⟩ true =
        looseMem b 1 slot true hits := by
      funext a
      unfold updateBit mem0 looseMem clockMemWith
      rw [hCycTrue, hStepZero]
      by_cases hEq : a = ⟨0, by unfold cBits; omega⟩
      · subst hEq
        have hLt : 0 < b := by omega
        simp [hLt]
      · have hNe0 : a.val ≠ 0 := fun h => hEq (Fin.ext h)
        simp only [hEq, ↓reduceIte]
        by_cases h1 : a.val < b
        · have hTB : (1 : Nat).testBit a.val = false := by
            have hS : a.val = (a.val - 1) + 1 := by omega
            rw [hS, nat_testBit_succ]
            simp
          simp [h1, hTB]
        · simp [h1]
    rw [hMem1]
    have hSlotAg1 : ∀ i : Fin b,
        looseMem b 1 slot true hits ⟨b + i.val, by unfold cBits; omega⟩ = slot.testBit i.val :=
      fun i => by
        unfold looseMem clockMemWith
        have h1 : ¬ b + i.val < b := by omega
        have h2 : b + i.val < 2 * b := by omega
        have hSub : b + i.val - b = i.val := by omega
        simp [h1, h2, hSub]
    rw [slotMuxReadNotHaltTree_eval two read percept b b le_rfl (by unfold cBits; omega) 0
      (snocWire (snocWire (snocWire env true) (!cycle)) (!cycle && decide (step = 2 ^ b - 2)))
      (looseMem b 1 slot true hits) slot hSlotAg1,
      Nat.mod_eq_of_lt hSlotLt, Nat.zero_add]
    have hInMem : cBits b + slot < cBits b + (2 ^ b - 1) := by omega
    rw [dite_eq_left hInMem]
    have hReadSlot : looseMem b 1 slot true hits ⟨cBits b + slot, hInMem⟩ = hits ⟨slot, hSlot⟩ := by
      unfold looseMem clockMemWith
      have h1 : ¬ cBits b + slot < b := by unfold cBits; omega
      have h2 : ¬ cBits b + slot < 2 * b := by unfold cBits; omega
      have h3 : ¬ cBits b + slot = 2 * b := by unfold cBits; omega
      have hSub : (⟨cBits b + slot - cBits b, by unfold cBits; omega⟩ : Fin (2 ^ b - 1)) =
          ⟨slot, hSlot⟩ := Fin.ext (by dsimp only; omega)
      simp only [h1, h2, h3, ↓reduceDIte, hSub]
    rw [hReadSlot]
    have hNS : nextStep b step = 1 := by
      unfold nextStep; rw [hStepZero]; simp [show (0 : Nat) ≠ 2 ^ b - 2 by omega]
    have hNSl : nextSlot b step slot = slot := by
      unfold nextSlot; rw [hStepZero]; simp [show (0 : Nat) ≠ 2 ^ b - 2 by omega]
    have hNC : nextCycle b step slot cycle = true := by unfold nextCycle; rw [hCycTrue]; rfl
    rw [hNS, hNSl, hNC, hWMFalse]
    simp

def looseInnerTree {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) : MemoryCircuitTree iface obsCount (cBits b + (2 ^ b - 1)) 3 :=
  isZeroRange 0 b (by unfold cBits; omega) fun hk1 stepZeroW =>
    isMaxMinusTwoRange 0 b hb (by unfold cBits; omega) fun hk2 stepMaxW =>
      isMaxMinusTwoRange b b hb (by unfold cBits; omega) fun hk3 slotMaxW =>
        looseBody two hitIdx b
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
          ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩
          slotMaxW

def looseStoredCode {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) : StoredCircuitCode iface obsCount where
  memBits := cBits b + (2 ^ b - 1)
  program :=
    .readMem ⟨2 * b, by unfold cBits; omega⟩ <|
      .const false <|
        .const true <|
          looseInnerTree two hitIdx b hb

def looseCodeBitsBound (b hitIdxVal : Nat) : Nat :=
  2 * hitIdxVal + 2 ^ b * (40 * b * (2 ^ b) + 1000 * b * b + 4800 * b + 2400) + 12000

theorem looseStoredCode_workWithin {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) :
    WorkWithin ((looseStoredCode two hitIdx b hb).toCostedPolyAgent read)
      (iface.maxActions.word.toNat + 13 * b + 24) := by
  have hInner : (looseInnerTree two hitIdx b hb).maxOps ≤ 13 * b + 16 := by
    unfold looseInnerTree
    refine (isZeroRange_maxOps 0 b _ _ (11 * b + 14) fun hk1 stepZeroW => ?_).trans (by omega)
    refine (isMaxMinusTwoRange_maxOps 0 b hb _ _ (9 * b + 14) fun hk2 stepMaxW => ?_).trans
      (by omega)
    refine (isMaxMinusTwoRange_maxOps b b hb _ _ (7 * b + 14) fun hk3 slotMaxW =>
      looseBody_maxOps two hitIdx b _ _ _ _ _ _).trans (by omega)
  have hOps : (looseStoredCode two hitIdx b hb).program.maxOps ≤ 13 * b + 23 := by
    unfold looseStoredCode
    simp only [MemoryCircuitTree.maxOps]
    omega
  exact ((looseStoredCode two hitIdx b hb).workWithin_maxOps read).mono (by omega)

theorem looseStoredCode_codeBits_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) :
    (looseStoredCode two hitIdx b hb).codeBits ≤ looseCodeBitsBound b hitIdx.val := by
  unfold StoredCircuitCode.codeBits encodeStoredCode looseStoredCode looseCodeBitsBound
  let M := cBits b + (2 ^ b - 1)
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hMVal : M = 2 * b + 2 ^ b := by dsimp only [M, cBits]; omega
  have hMEnc : (encodeNatBits M).length ≤ 4 * b + 2 * (2 ^ b) + 1 :=
    (encodeNatBits_length_le_linear M).trans (by omega)
  have h2b : (encodeNatBits (2 * b)).length ≤ 4 * b + 1 :=
    (encodeNatBits_length_le_linear _).trans (by omega)
  let B3 := 2 * hitIdx.val + 2 ^ b * (32 * b * (2 ^ b) + 800 * b * b + 3200 * b + 1600) + 8000
  let B2 := B3 + b * (2 * M + 4 * (6 * b + 5) + 18)
  let B1 := B2 + b * (2 * M + 4 * (4 * b + 5) + 18)
  have hInner : (encodeTree (looseInnerTree two hitIdx b hb)).length ≤
      b * (2 * M + 4 * (3 + 2 * b + 2) + 18) + (2 * (3 + 2 * b + 2) + 16) + B1 := by
    unfold looseInnerTree
    refine isZeroRange_encode_le 0 b _ _ B1 fun {k1} hk1 stepZeroW => ?_
    refine (isMaxMinusTwoRange_encode_le 0 b hb _ _ B2 fun {k2} hk2 stepMaxW => ?_).trans ?_
    · refine (isMaxMinusTwoRange_encode_le b b hb _ _ B3 fun {k3} hk3 slotMaxW =>
        looseBody_encode_le two hitIdx b hb (n := k3) (by omega) _ _ _ _ _ _).trans ?_
      have hEq : b * (2 * M + 4 * (k2 + 2 * b) + 18) =
          b * (2 * M + 4 * (6 * b + 5) + 18) := by congr 1; omega
      rw [hEq]; dsimp only [B2]; omega
    · have hEq : b * (2 * M + 4 * (k1 + 2 * b) + 18) =
          b * (2 * M + 4 * (4 * b + 5) + 18) := by congr 1; omega
      rw [hEq]; dsimp only [B1]; omega
  have hPrePoly :
      b * (2 * M + 4 * (3 + 2 * b + 2) + 18) + (2 * (3 + 2 * b + 2) + 16) +
      b * (2 * M + 4 * (4 * b + 5) + 18) +
      b * (2 * M + 4 * (6 * b + 5) + 18) + 8 * b ≤
      2 ^ b * (4 * b * (2 ^ b) + 100 * b * b + 1200 * b + 700) := by
    have hSumB :
        b * (2 * M + 4 * (3 + 2 * b + 2) + 18) +
        b * (2 * M + 4 * (4 * b + 5) + 18) +
        b * (2 * M + 4 * (6 * b + 5) + 18) ≤
        6 * b * (2 ^ b) + 100 * b * b + 200 * b := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      have hIn : (2 * M + 4 * (3 + 2 * b + 2) + 18) +
          (2 * M + 4 * (4 * b + 5) + 18) +
          (2 * M + 4 * (6 * b + 5) + 18) ≤ 6 * (2 ^ b) + 100 * b + 200 := by omega
      have hMul := Nat.mul_le_mul_left b hIn
      have hEq : b * (6 * (2 ^ b) + 100 * b + 200) =
          6 * b * (2 ^ b) + 100 * b * b + 200 * b := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 6 (2 ^ b), ← Nat.mul_assoc 6 b (2 ^ b),
          Nat.mul_left_comm b 100 b, ← Nat.mul_assoc 100 b b, Nat.mul_comm b 200]
      exact hMul.trans_eq hEq
    have h24 : 6 * b * (2 ^ b) ≤ 4 * (4 * b * (2 ^ b)) := by
      have h1 : 6 * (b * 2 ^ b) ≤ 16 * (b * 2 ^ b) :=
        Nat.mul_le_mul_right (b * 2 ^ b) (show 6 ≤ 16 by decide)
      have hL : 6 * b * 2 ^ b = 6 * (b * 2 ^ b) := Nat.mul_assoc 6 b (2 ^ b)
      have hR : 4 * (4 * b * 2 ^ b) = 16 * (b * 2 ^ b) := by
        rw [Nat.mul_assoc 4 b (2 ^ b), ← Nat.mul_assoc 4 4 (b * 2 ^ b)]
      rw [hL, hR]
      exact h1
    have h4Le : 4 * (4 * b * (2 ^ b) + 100 * b * b + 1200 * b + 700) ≤
        2 ^ b * (4 * b * (2 ^ b) + 100 * b * b + 1200 * b + 700) :=
      Nat.mul_le_mul_right _ hPowGe
    omega
  have hDist :
      2 ^ b * (4 * b * (2 ^ b) + 100 * b * b + 1200 * b + 700) +
      2 ^ b * (32 * b * (2 ^ b) + 800 * b * b + 3200 * b + 1600) +
      2 * (2 ^ b) ≤
      2 ^ b * (40 * b * (2 ^ b) + 1000 * b * b + 4800 * b + 2400) := by
    have h2 : 2 * (2 ^ b) = 2 ^ b * 2 := Nat.mul_comm _ _
    rw [h2, ← Nat.mul_add, ← Nat.mul_add]
    refine Nat.mul_le_mul_left (2 ^ b) ?_
    have hA1 : 4 * b * 2 ^ b + 32 * b * 2 ^ b ≤ 40 * b * 2 ^ b := by
      rw [← Nat.add_mul (4 * b) (32 * b) (2 ^ b), ← Nat.add_mul 4 32 b]
      exact Nat.mul_le_mul_right (2 ^ b) (Nat.mul_le_mul_right b (by decide))
    have hA2 : 100 * b * b + 800 * b * b ≤ 1000 * b * b := by
      rw [← Nat.add_mul (100 * b) (800 * b) b, ← Nat.add_mul 100 800 b]
      exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (by decide))
    omega
  simp only [encodeTree, List.length_cons, List.length_append]
  dsimp only [B1, B2, B3] at hInner
  have hMEnc2 : (encodeNatBits (cBits b + (2 ^ b - 1))).length ≤ 4 * b + 2 * (2 ^ b) + 1 := hMEnc
  omega

theorem looseStoredCode_step {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) (step slot : Nat) (cycle : Bool) (hits : Fin (2 ^ b - 1) → Bool)
    (hStep : step < 2 ^ b - 1) (hSlot : slot < 2 ^ b - 1)
    (percept : PolyPercept iface) (hAll : percept.available = ActionMask.all iface.maxActions) :
    ((looseStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
        (looseMem b step slot cycle hits) percept =
      (workBitAct two (if cycle && decide (step = 0) then !(hits ⟨slot, hSlot⟩) else false),
        looseMem b (nextStep b step) (nextSlot b step slot) (nextCycle b step slot cycle)
          (if !cycle && decide (step = 2 ^ b - 2) then
            updateBit hits ⟨slot, hSlot⟩ (read percept hitIdx)
          else hits)) := by
  have hStepLt : step < 2 ^ b := by omega
  have hSlotLt : slot < 2 ^ b := by omega
  let mem0 := looseMem b step slot cycle hits
  have hCyc : mem0 ⟨2 * b, by unfold cBits; omega⟩ = cycle := by
    unfold mem0 looseMem clockMemWith
    have h1 : ¬ 2 * b < b := by omega
    simp [h1]
  have hStepAg : ∀ i : Fin b, mem0 ⟨0 + i.val, by unfold cBits; omega⟩ = step.testBit i.val :=
    fun i => by unfold mem0 looseMem clockMemWith; simp [i.isLt]
  have hSlotAg : ∀ i : Fin b, mem0 ⟨b + i.val, by unfold cBits; omega⟩ = slot.testBit i.val :=
    fun i => by
      unfold mem0 looseMem clockMemWith
      have h1 : ¬ b + i.val < b := by omega
      have h2 : b + i.val < 2 * b := by omega
      have hSub : b + i.val - b = i.val := by omega
      simp [h1, h2, hSub]
  unfold StoredCircuitCode.toCostedPolyAgent
  dsimp only
  change (legalizeAction percept.available
      ((looseStoredCode two hitIdx b hb).program.eval read percept Fin.elim0 mem0).1,
    ((looseStoredCode two hitIdx b hb).program.eval read percept Fin.elim0 mem0).2) = _
  unfold looseStoredCode looseInnerTree
  simp only [MemoryCircuitTree.eval, hCyc]
  let e0 : Fin 3 → Bool := snocWire (snocWire (snocWire Fin.elim0 cycle) false) true
  have hE00 : e0 ⟨0, by decide⟩ = cycle := by dsimp only [e0]; simp [snocWire]
  have hE01 : e0 ⟨1, by decide⟩ = false := by dsimp only [e0]; simp [snocWire]
  have hE02 : e0 ⟨2, by decide⟩ = true := by dsimp only [e0]; simp [snocWire]
  obtain ⟨e1, stepZeroW, hE1Pre, hE1Res, hEval1⟩ :=
    isZeroRange_eval read percept 0 b (by unfold cBits; omega) (k := 3 + 2 * b + 2) rfl e0 _
      mem0 step hStepLt hStepAg
  rw [hEval1]
  obtain ⟨e2, stepMaxW, hE2Pre, hE2Res, hEval2⟩ :=
    isMaxMinusTwoRange_eval read percept 0 b hb (by unfold cBits; omega)
      (k := (3 + 2 * b + 2) + 2 * b) rfl e1 _ mem0 step hStepLt hStepAg
  rw [hEval2]
  obtain ⟨e3, slotMaxW, hE3Pre, hE3Res, hEval3⟩ :=
    isMaxMinusTwoRange_eval read percept b b hb (by unfold cBits; omega)
      (k := ((3 + 2 * b + 2) + 2 * b) + 2 * b) rfl e2 _ mem0 slot hSlotLt hSlotAg
  rw [hEval3]
  have hBody := looseBody_eval two read hitIdx b hb e3
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩
    ⟨stepMaxW.val, by have := stepMaxW.isLt; omega⟩ slotMaxW
    step slot cycle hits hSlot percept
    ((hE3Pre ⟨0, by omega⟩).trans
      ((hE2Pre ⟨0, by omega⟩).trans ((hE1Pre ⟨0, by omega⟩).trans hE00)))
    ((hE3Pre ⟨1, by omega⟩).trans
      ((hE2Pre ⟨1, by omega⟩).trans ((hE1Pre ⟨1, by omega⟩).trans hE01)))
    ((hE3Pre ⟨2, by omega⟩).trans
      ((hE2Pre ⟨2, by omega⟩).trans ((hE1Pre ⟨2, by omega⟩).trans hE02)))
    ((hE3Pre ⟨stepZeroW.val, by have := stepZeroW.isLt; omega⟩).trans
      ((hE2Pre stepZeroW).trans hE1Res))
    ((hE3Pre stepMaxW).trans hE2Res)
    hE3Res
  rw [hBody, legalize_workBitAct_all two percept hAll]

end AcornVerif.PolyWorkMemoryWitnesses
