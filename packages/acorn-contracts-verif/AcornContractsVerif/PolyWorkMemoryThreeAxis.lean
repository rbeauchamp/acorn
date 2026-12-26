module

public import AcornContractsVerif.PolyWorkMemorySep

@[expose] public section

namespace AcornVerif.PolyWorkMemoryThreeAxis
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.Kernel AcornVerif.Targets.TrackBRung
open AcornVerif.PolyKernel (PolyAgent PolyWorld)
open AcornVerif.PolyWork AcornVerif.PolyWorkMemory AcornVerif.PolyWorkMemorySep

private theorem gate2Op_or_apply (a b : Bool) : Gate2Op.or.apply a b = (a || b) := by
  cases a <;> cases b <;> rfl

private theorem firstLegal_zero_of_allowed_zero_ta {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (mask : ActionMask iface.maxActions)
    (hZero : PolyAction.Legal mask (workBitAct two false)) :
    mask.firstLegal.val = 0 := by
  have h0 : mask.allowed[0] = true := by
    simpa [PolyAction.Legal, workBitAct] using hZero
  have hFind : findLegal mask.allowed = some ⟨0, iface.maxActions.positive⟩ := by
    unfold findLegal findLegalFrom
    simp [iface.maxActions.positive, h0]
  simp [ActionMask.firstLegal, hFind]

private theorem sourceParityStreamWorld_percept_lt_ta {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat) (stream : Fin T → Fin k → Bool)
    (state : Nat × Nat × Bool) (hLt : state.1 < T) :
    (sourceParityStreamWorld ch T stream).percept state =
      perceptWithReward (ch.cue (stream ⟨state.1, hLt⟩))
        (if state.2.2 then ⟨0x3f800000⟩ else .zero) := by
  dsimp only [sourceParityStreamWorld]
  rw [dite_eq_left hLt]

private theorem snocWire_castSucc_ta {α : Type} {n : Nat} (env : Fin n → α) (v : α) (i : Fin n) :
    snocWire env v i.castSucc = env i := by
  simp [snocWire, i.isLt]

private theorem snocWire_last_ta {α : Type} {n : Nat} (env : Fin n → α) (v : α) :
    snocWire env v (Fin.last n) = v := by
  simp [snocWire]

private theorem legalizeAction_all_ta {iface : PolyInterface} (a : PolyAction iface) :
    legalizeAction (ActionMask.all iface.maxActions) a = a := by
  unfold legalizeAction
  have hAll : (ActionMask.all iface.maxActions).allowed[a] = true := ActionMask.all_legal a
  simp only [hAll, ↓reduceIte]

private theorem exists_not_mem_finset_coord_ta {α : Type} {k : Nat}
    {coord : Fin k → α} (hInj : Function.Injective coord) (S : Finset α) (hLt : S.card < k) :
    ∃ j : Fin k, coord j ∉ S := by
  classical
  by_contra hNone
  have hAll : ∀ j : Fin k, coord j ∈ S := fun j =>
    Classical.byContradiction fun hNot => hNone ⟨j, hNot⟩
  have hSub : Finset.univ.image coord ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact hAll j
  have hCardImg : (Finset.univ.image coord).card = k := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hCardLe : k ≤ S.card := by
    calc k = (Finset.univ.image coord).card := hCardImg.symm
      _ ≤ S.card := Finset.card_le_card hSub
  omega

def innerProdLoadBranch (m : Nat) :
    (rem : Nat) → {n : Nat} → (h : m - rem ≤ m) → Fin n →
      MemoryCircuitTree (innerProdIface m) (m + 2) m n
  | 0, _, _, _ => .halt (workBitAct (innerProdIface_two m) false)
  | rem + 1, n, _, bitWire =>
    if hIdx : m - (rem + 1) < m then
      .probeObs ⟨m - (rem + 1), by omega⟩ <|
        .branch (Fin.last n)
          (innerProdLoadBranch m rem (by omega) bitWire.castSucc)
          (.writeMem ⟨m - (rem + 1), hIdx⟩ bitWire.castSucc
            (.halt (workBitAct (innerProdIface_two m) false)))
    else
      .halt (workBitAct (innerProdIface_two m) false)

private theorem innerProdLoadBranch_eval (m : Nat) (t : Fin m) (bit : Bool) :
    ∀ (rem : Nat) {n : Nat} (h : m - rem ≤ m) (env : Fin n → Bool) (bitWire : Fin n)
      (mem : Fin m → Bool),
      env bitWire = bit → m - rem ≤ t.val →
      (innerProdLoadBranch m rem h bitWire).eval
          (scalarMaskProbe (innerProdIface m) : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool)
          (innerProdLoadPercept m t bit) env mem =
        (workBitAct (innerProdIface_two m) false, updateBit mem t bit)
  | 0, _, _, _, _, _, _, hLe => by
    have hLt := t.isLt
    omega
  | rem + 1, n, h, env, bitWire, mem, hBit, hLe => by
    have hIdx : m - (rem + 1) < m := by have := t.isLt; omega
    have hIdx2 : m - (rem + 1) < m + 2 := by omega
    let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
      scalarMaskProbe (innerProdIface m)
    have hRead : read (innerProdLoadPercept m t bit) ⟨m - (rem + 1), hIdx2⟩ =
        decide (m - (rem + 1) = t.val) := by
      change (Vector.ofFn (fun idx : Fin (m + 2) =>
        if idx.val < m then decide (idx.val = t.val)
        else if idx.val = m then bit else false))[m - (rem + 1)]'hIdx2 = _
      rw [Vector.getElem_ofFn, ite_eq_left hIdx]
    change (innerProdLoadBranch m (rem + 1) h bitWire).eval read
        (innerProdLoadPercept m t bit) env mem = _
    unfold innerProdLoadBranch
    rw [dite_eq_left hIdx]
    simp only [MemoryCircuitTree.eval, snocWire_last_ta, hRead]
    by_cases hEq : m - (rem + 1) = t.val
    · simp only [hEq, decide_true, ↓reduceIte, snocWire_castSucc_ta, hBit]
    · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ih := innerProdLoadBranch_eval m t bit rem (by omega)
        (snocWire env false) bitWire.castSucc mem
        (by rw [snocWire_castSucc_ta, hBit]) (by omega)
      exact ih

private theorem innerProdLoadBranch_ops_le (m : Nat) (percept : PolyPercept (innerProdIface m)) :
    ∀ (rem : Nat) {n : Nat} (h : m - rem ≤ m) (env : Fin n → Bool) (bitWire : Fin n)
      (mem : Fin m → Bool),
      (innerProdLoadBranch m rem h bitWire).ops
          (scalarMaskProbe (innerProdIface m) : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool)
          percept env mem ≤ 2 * rem + 1
  | 0, _, _, _, _, _ => by
    simp only [innerProdLoadBranch, MemoryCircuitTree.ops]
    omega
  | rem + 1, n, h, env, bitWire, mem => by
    let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
      scalarMaskProbe (innerProdIface m)
    change (innerProdLoadBranch m (rem + 1) h bitWire).ops read percept env mem ≤
      2 * (rem + 1) + 1
    unfold innerProdLoadBranch
    by_cases hIdx : m - (rem + 1) < m
    · rw [dite_eq_left hIdx]
      simp only [MemoryCircuitTree.ops]
      split
      · omega
      · have ih : (innerProdLoadBranch m rem (by omega) bitWire.castSucc).ops read percept
            (snocWire env (read percept ⟨m - (rem + 1), by omega⟩)) mem ≤ 2 * rem + 1 :=
          innerProdLoadBranch_ops_le m percept rem (by omega)
            (snocWire env (read percept ⟨m - (rem + 1), by omega⟩)) bitWire.castSucc mem
        omega
    · rw [dite_eq_right hIdx]
      simp only [MemoryCircuitTree.ops]
      omega

def innerProdQueryAux (m : Nat) :
    (rem : Nat) → {n : Nat} → (h : m - rem ≤ m) → Fin n →
      MemoryCircuitTree (innerProdIface m) (m + 2) m n
  | 0, _, _, acc =>
    .branch acc (.halt (workBitAct (innerProdIface_two m) false))
      (.halt (workBitAct (innerProdIface_two m) true))
  | rem + 1, n, _, acc =>
    if hIdx : m - (rem + 1) < m then
      .probeObs ⟨m - (rem + 1), by omega⟩ <|
        .readMem ⟨m - (rem + 1), hIdx⟩ <|
          .gate2 Gate2Op.and (Fin.last n).castSucc (Fin.last (n + 1)) <|
            .gate2 Gate2Op.xor acc.castSucc.castSucc.castSucc (Fin.last (n + 2)) <|
              innerProdQueryAux m rem (by omega) (Fin.last (n + 3))
    else
      .branch acc (.halt (workBitAct (innerProdIface_two m) false))
        (.halt (workBitAct (innerProdIface_two m) true))

private theorem innerProdQueryAux_eval (m : Nat) (x q : Fin m → Bool) :
    ∀ (rem : Nat) (hRem : rem ≤ m) {n : Nat} (h : m - rem ≤ m) (env : Fin n → Bool) (acc : Fin n),
      (innerProdQueryAux m rem h acc).eval
          (scalarMaskProbe (innerProdIface m) : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool)
          (innerProdQueryPercept m q) env x =
        (workBitAct (innerProdIface_two m)
          (Bool.xor (env acc)
            (boolParity rem fun i : Fin rem =>
              x ⟨m - rem + i.val, by have := i.isLt; omega⟩ &&
                q ⟨m - rem + i.val, by have := i.isLt; omega⟩)), x)
  | 0, _, _, _, env, acc => by
    simp only [innerProdQueryAux, MemoryCircuitTree.eval, boolParity, Bool.xor_false]
    cases env acc <;> rfl
  | rem + 1, hRemLe, n, h, env, acc => by
    have hIdx : m - (rem + 1) < m := by omega
    have hIdx2 : m - (rem + 1) < m + 2 := by omega
    let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
      scalarMaskProbe (innerProdIface m)
    have hRead : read (innerProdQueryPercept m q) ⟨m - (rem + 1), hIdx2⟩ =
        q ⟨m - (rem + 1), hIdx⟩ := by
      change (Vector.ofFn (fun idx : Fin (m + 2) =>
        if h : idx.val < m then q ⟨idx.val, h⟩
        else if idx.val = m then false else true))[m - (rem + 1)]'hIdx2 = _
      rw [Vector.getElem_ofFn, dite_eq_left hIdx]
    change (innerProdQueryAux m (rem + 1) h acc).eval read (innerProdQueryPercept m q) env x = _
    unfold innerProdQueryAux
    rw [dite_eq_left hIdx]
    simp only [MemoryCircuitTree.eval, snocWire_castSucc_ta, snocWire_last_ta,
      Gate2Op.and_apply, Gate2Op.xor_apply, hRead]
    have ih := innerProdQueryAux_eval m x q rem (by omega) (by omega)
      (snocWire (snocWire (snocWire (snocWire env (q ⟨m - (rem + 1), hIdx⟩))
        (x ⟨m - (rem + 1), hIdx⟩)) (q ⟨m - (rem + 1), hIdx⟩ && x ⟨m - (rem + 1), hIdx⟩))
        (Bool.xor (env acc) (q ⟨m - (rem + 1), hIdx⟩ && x ⟨m - (rem + 1), hIdx⟩)))
      (Fin.last (n + 3))
    change (innerProdQueryAux m rem (by omega) (Fin.last (n + 3))).eval read
      (innerProdQueryPercept m q) _ x = _
    rw [show (innerProdQueryAux m rem (by omega) (Fin.last (n + 3))).eval read
      (innerProdQueryPercept m q) _ x = _ from ih]
    simp only [snocWire_last_ta, boolParity, Fin.val_zero]
    refine Prod.ext ?_ rfl
    congr 1
    have hHead : (q ⟨m - (rem + 1), hIdx⟩ && x ⟨m - (rem + 1), hIdx⟩) =
        (x ⟨m - (rem + 1) + 0, by omega⟩ && q ⟨m - (rem + 1) + 0, by omega⟩) := by
      have hComm : ∀ a b : Bool, (a && b) = (b && a) := fun a b => by
        cases a <;> cases b <;> rfl
      exact hComm _ _
    have hTail : (fun i : Fin rem =>
          x ⟨m - rem + i.val, by have := i.isLt; omega⟩ &&
            q ⟨m - rem + i.val, by have := i.isLt; omega⟩) =
        (fun i : Fin rem =>
          let idx : Fin m := ⟨m - (rem + 1) + i.succ.val, by
            have := i.isLt; simp only [Fin.val_succ]; omega⟩
          x idx && q idx) := by
      funext i
      congr 1 <;> exact congrArg _ (Fin.ext (by simp only [Fin.val_succ]; omega))
    rw [hHead, hTail]
    have hAssoc : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    rw [hAssoc]

private theorem innerProdQueryAux_ops_le (m : Nat) (percept : PolyPercept (innerProdIface m)) :
    ∀ (rem : Nat) {n : Nat} (h : m - rem ≤ m) (env : Fin n → Bool) (acc : Fin n)
      (mem : Fin m → Bool),
      (innerProdQueryAux m rem h acc).ops
          (scalarMaskProbe (innerProdIface m) : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool)
          percept env mem ≤ 4 * rem + 1
  | 0, _, _, _, _, _ => by
    simp only [innerProdQueryAux, MemoryCircuitTree.ops]
    split <;> omega
  | rem + 1, n, h, env, acc, mem => by
    let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
      scalarMaskProbe (innerProdIface m)
    change (innerProdQueryAux m (rem + 1) h acc).ops read percept env mem ≤ 4 * (rem + 1) + 1
    unfold innerProdQueryAux
    by_cases hIdx : m - (rem + 1) < m
    · rw [dite_eq_left hIdx]
      simp only [MemoryCircuitTree.ops]
      let e1 := snocWire env (read percept ⟨m - (rem + 1), by omega⟩)
      let e2 := snocWire e1 (mem ⟨m - (rem + 1), hIdx⟩)
      let e3 := snocWire e2 (Gate2Op.and.apply (e2 (Fin.last n).castSucc) (e2 (Fin.last (n + 1))))
      let e4 := snocWire e3
        (Gate2Op.xor.apply (e3 acc.castSucc.castSucc.castSucc) (e3 (Fin.last (n + 2))))
      have ih : (innerProdQueryAux m rem (by omega) (Fin.last (n + 3))).ops read percept e4 mem ≤
          4 * rem + 1 :=
        innerProdQueryAux_ops_le m percept rem (by omega) e4 (Fin.last (n + 3)) mem
      change (innerProdQueryAux m rem (by omega) (Fin.last (n + 3))).ops read percept e4 mem +
        1 + 1 + 1 + 1 ≤ 4 * (rem + 1) + 1
      omega
    · rw [dite_eq_right hIdx]
      simp only [MemoryCircuitTree.ops]
      split <;> omega

def innerProdStoredCode (m : Nat) : StoredCircuitCode (innerProdIface m) (m + 2) where
  memBits := m
  program :=
    .probeObs ⟨m + 1, by omega⟩ <|
      .branch ⟨0, Nat.zero_lt_one⟩
        (.probeObs ⟨m, by omega⟩ <|
          innerProdLoadBranch m m (by omega) (Fin.last 1))
        (.const false <|
          innerProdQueryAux m m (by omega) (Fin.last 1))

theorem innerProdStoredCode_workWithin {m : Nat} (hm : 1 ≤ m) :
    WorkWithin ((innerProdStoredCode m).toCostedPolyAgent (scalarMaskProbe (innerProdIface m)))
      (4 * m + 7) := by
  let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
    scalarMaskProbe (innerProdIface m)
  refine ((innerProdStoredCode m).workWithin_iff read _).mpr fun mem percept => ?_
  have hOps : (innerProdStoredCode m).program.ops read percept Fin.elim0 mem ≤ 4 * m + 4 := by
    simp only [innerProdStoredCode, MemoryCircuitTree.ops]
    split
    · have hQ : (innerProdQueryAux m m (by omega) (Fin.last 1)).ops read percept
          (snocWire (snocWire Fin.elim0 (read percept ⟨m + 1, by omega⟩)) false) mem ≤ 4 * m + 1 :=
        innerProdQueryAux_ops_le m percept m (by omega)
          (snocWire (snocWire Fin.elim0 (read percept ⟨m + 1, by omega⟩)) false) (Fin.last 1) mem
      exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hQ 1) 1) 1).trans
        (by omega)
    · have hL : (innerProdLoadBranch m m (by omega) (Fin.last 1)).ops read percept
          (snocWire (snocWire Fin.elim0 (read percept ⟨m + 1, by omega⟩))
            (read percept ⟨m, by omega⟩)) mem ≤ 2 * m + 1 :=
        innerProdLoadBranch_ops_le m percept m (by omega)
          (snocWire (snocWire Fin.elim0 (read percept ⟨m + 1, by omega⟩))
            (read percept ⟨m, by omega⟩)) (Fin.last 1) mem
      exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hL 1) 1) 1).trans
        (by omega)
  have hLeg := legalizeReads_le_succ percept.available
    ((innerProdStoredCode m).program.eval read percept Fin.elim0 mem).1
  have hMax : (innerProdIface m).maxActions.word.toNat + 1 = 3 := rfl
  exact (Nat.add_le_add hOps (hLeg.trans hMax.le)).trans (by omega)

theorem innerProdStoredCode_score (m : Nat) :
    innerProdStreamScore m
      ((innerProdStoredCode m).toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent =
      2 ^ (2 * m) := by
  let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
    scalarMaskProbe (innerProdIface m)
  let agent := ((innerProdStoredCode m).toCostedPolyAgent read).agent
  have hStateFst : ∀ (x q : Fin m → Bool) (t : Nat),
      (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).1 = t := by
    intro x q t
    induction t with
    | zero => rfl
    | succ t ih =>
      change ((innerProdStreamWorld m x q).step _ _).1 = t + 1
      dsimp only [innerProdStreamWorld]
      split
      · exact congrArg Nat.succ ih
      · split <;> exact congrArg Nat.succ ih
  have hLoad : ∀ (x q : Fin m → Bool) (t : Nat) (ht : t ≤ m),
      PolyKernel.memoryAt (innerProdStreamWorld m x q) agent (0, 0) t =
        (fun i : Fin m => if i.val < t then x i else false) := by
    intro x q t
    induction t with
    | zero =>
      intro _
      funext i
      rfl
    | succ t ih =>
      intro ht
      have hPrev := ih (Nat.le_of_succ_le ht)
      have hFst := hStateFst x q t
      have hTLt : t < m := by omega
      have hPercept : PolyKernel.perceptAt (innerProdStreamWorld m x q) agent (0, 0) t =
          innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩) := by
        change (if h : (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).1 < m then
            innerProdLoadPercept m ⟨_, h⟩ (x ⟨_, h⟩) else _) = _
        simp only [hFst, hTLt, ↓reduceDIte]
      change (agent.act (PolyKernel.memoryAt (innerProdStreamWorld m x q) agent (0, 0) t)
        (PolyKernel.perceptAt (innerProdStreamWorld m x q) agent (0, 0) t)).2 = _
      rw [hPrev, hPercept]
      have hMode : read (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩)) ⟨m + 1, by omega⟩ =
          false := by
        change (Vector.ofFn (fun idx : Fin (m + 2) =>
          if idx.val < m then decide (idx.val = t)
          else if idx.val = m then x ⟨t, hTLt⟩ else false))[m + 1]'(by omega) = false
        rw [Vector.getElem_ofFn]
        simp
      have hBit : read (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩)) ⟨m, by omega⟩ =
          x ⟨t, hTLt⟩ := by
        change (Vector.ofFn (fun idx : Fin (m + 2) =>
          if idx.val < m then decide (idx.val = t)
          else if idx.val = m then x ⟨t, hTLt⟩ else false))[m]'(by omega) = x ⟨t, hTLt⟩
        rw [Vector.getElem_ofFn]
        simp
      change ((innerProdStoredCode m).program.eval read
        (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩)) Fin.elim0
        (fun i : Fin m => if i.val < t then x i else false)).2 = _
      simp only [innerProdStoredCode, MemoryCircuitTree.eval, snocWire, Nat.not_lt_zero,
        ↓reduceDIte, hMode, Bool.false_eq_true, ↓reduceIte]
      have hEval : (innerProdLoadBranch m m (by omega) (Fin.last 1)).eval read
          (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩))
          (snocWire (snocWire Fin.elim0 false) (x ⟨t, hTLt⟩))
          (fun i : Fin m => if i.val < t then x i else false) =
          (workBitAct (innerProdIface_two m) false,
            updateBit (fun i : Fin m => if i.val < t then x i else false) ⟨t, hTLt⟩
              (x ⟨t, hTLt⟩)) :=
        innerProdLoadBranch_eval m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩) m (by omega)
          (snocWire (snocWire Fin.elim0 false) (x ⟨t, hTLt⟩)) (Fin.last 1)
          (fun i : Fin m => if i.val < t then x i else false) (by simp [snocWire]) (by omega)
      have hBit' : read (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩)) ⟨m, by omega⟩ =
          x ⟨t, hTLt⟩ := hBit
      rw [hBit']
      change ((innerProdLoadBranch m m (by omega) (Fin.last 1)).eval read
        (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩))
        (snocWire (snocWire Fin.elim0 false) (x ⟨t, hTLt⟩))
        (fun i : Fin m => if i.val < t then x i else false)).2 = _
      rw [hEval]
      funext i
      unfold updateBit
      by_cases hEq : i = ⟨t, hTLt⟩
      · subst hEq; simp
      · have hNe : i.val ≠ t := fun eq => hEq (Fin.ext eq)
        have hIff : i.val < t + 1 ↔ i.val < t := by omega
        simp [hEq, hIff]
  rw [innerProdStreamScore_eq_sum_hits]
  have hHit : ∀ (x q : Fin m → Bool),
      decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
        (workBitAct (innerProdIface_two m) (innerProd m x q)).val) = true := by
    intro x q
    refine decide_eq_true_eq.mpr ?_
    have hMem := hLoad x q m le_rfl
    have hFunEq : (fun i : Fin m => if i.val < m then x i else false) = x := by
      funext i; simp [i.isLt]
    rw [hFunEq] at hMem
    have hFst := hStateFst x q m
    have hPercept : PolyKernel.perceptAt (innerProdStreamWorld m x q) agent (0, 0) m =
        innerProdQueryPercept m q := by
      change (if h : (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).1 < m then
          innerProdLoadPercept m ⟨_, h⟩ (x ⟨_, h⟩)
        else if (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).1 = m then
          innerProdQueryPercept m q else _) = _
      simp only [hFst, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
    unfold PolyKernel.actionAt
    rw [hMem, hPercept]
    have hMode : read (innerProdQueryPercept m q) ⟨m + 1, by omega⟩ = true := by
      change (Vector.ofFn (fun idx : Fin (m + 2) =>
        if h : idx.val < m then q ⟨idx.val, h⟩
        else if idx.val = m then false else true))[m + 1]'(by omega) = true
      rw [Vector.getElem_ofFn]
      simp
    change (legalizeAction (ActionMask.all (innerProdIface m).maxActions)
      ((innerProdStoredCode m).program.eval read (innerProdQueryPercept m q) Fin.elim0 x).1).val = _
    rw [legalizeAction_all_ta]
    simp only [innerProdStoredCode, MemoryCircuitTree.eval, snocWire, Nat.not_lt_zero,
      ↓reduceDIte, hMode, ↓reduceIte]
    have hEval : (innerProdQueryAux m m (by omega) (Fin.last 1)).eval read
        (innerProdQueryPercept m q) (snocWire (snocWire Fin.elim0 true) false) x =
        (workBitAct (innerProdIface_two m)
          (Bool.xor (snocWire (snocWire Fin.elim0 true) false (Fin.last 1))
            (boolParity m fun i : Fin m =>
              x ⟨m - m + i.val, by have := i.isLt; omega⟩ &&
                q ⟨m - m + i.val, by have := i.isLt; omega⟩)), x) :=
      innerProdQueryAux_eval m x q m le_rfl (by omega)
        (snocWire (snocWire Fin.elim0 true) false) (Fin.last 1)
    change ((innerProdQueryAux m m (by omega) (Fin.last 1)).eval read (innerProdQueryPercept m q)
      (snocWire (snocWire Fin.elim0 true) false) x).1.val = _
    rw [hEval]
    simp only [snocWire_last_ta, Bool.false_xor]
    congr 2
    unfold innerProd
    congr 1
    funext i
    have hZ : m - m + i.val = i.val := by omega
    congr 1 <;> exact congrArg _ (Fin.ext hZ)
  calc ∑ x : Fin m → Bool, ∑ q : Fin m → Bool,
        (if decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
            (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
          then 1 else 0)
      = ∑ _ : Fin m → Bool, ∑ _ : Fin m → Bool, (1 : Nat) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
        rw [hHit x q]
        rfl
    _ = 2 ^ (2 * m) := by simp [← Nat.pow_add, Nat.two_mul]

theorem storedCircuit_innerProd_coldStart_vs_circuitWork {m : Nat} (hm : 5 ≤ m)
    {maxBytes maxEnc maxDec maxMem : Nat}
    (hFits : (m + 1) * 2 ^ m ≤ 256 ^ maxBytes)
    (hEnc : maxBytes + 1 ≤ maxEnc) (hDec : maxBytes + 1 ≤ maxDec) (hMem : maxBytes ≤ maxMem) :
    ¬ ClassResourceGap
      (circuitWorkClass (innerProdIface m) (Fin (m + 2)) (scalarMaskProbe (innerProdIface m)))
      (innerProdStreamScore m)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * m + 3⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, 4 * m + 7⟩ ∧
    (∃ bounded : StoredCircuitCode (innerProdIface m) (m + 2),
      StoredCodeWithin (scalarMaskProbe (innerProdIface m))
        ⟨m, (innerProdStoredCode m).codeBits, 2 * m + 4⟩ bounded) ∧
    StoredResourceGap (scalarMaskProbe (innerProdIface m)) (innerProdStreamScore m)
      ⟨m, (innerProdStoredCode m).codeBits, 2 * m + 4⟩
      ⟨m, (innerProdStoredCode m).codeBits, 4 * m + 7⟩ := by
  have hCodeGe : 5 + (encodeNatBits ((innerProdIface m).maxActions.word.toNat - 1)).length ≤
      (innerProdStoredCode m).codeBits := by
    have hLeft : 5 + (encodeNatBits ((innerProdIface m).maxActions.word.toNat - 1)).length ≤ 8 := by
      have h1 : (encodeNatBits 1).length ≤ 3 :=
        (encodeNatBits_length_le_linear 1).trans (by omega)
      change 5 + (encodeNatBits 1).length ≤ 8
      omega
    have hPos1 : 1 ≤ (encodeNatBits m).length := encodeNatBits_length_pos m
    have hPos2 : 1 ≤ (encodeNatBits (m + 1)).length := encodeNatBits_length_pos (m + 1)
    have hGe4 : 4 ≤ (encodeTree
        (.branch ⟨0, Nat.zero_lt_one⟩
          (.probeObs ⟨m, by omega⟩ (innerProdLoadBranch m m (by omega) (Fin.last 1)))
          (.const false (innerProdQueryAux m m (by omega) (Fin.last 1))))).length :=
      encodeTree_length_ge_four _
    simp only [StoredCircuitCode.codeBits, encodeStoredCode, innerProdStoredCode, encodeTree,
      List.length_append, List.length_cons] at hGe4 ⊢
    omega
  have hInhab : StoredCodeWithin (scalarMaskProbe (innerProdIface m))
      ⟨m, (innerProdStoredCode m).codeBits, 2 * m + 4⟩
      (constLastStoredCode (innerProdIface m) (m + 2)) :=
    constLastStoredCode_within (innerProdIface m) (m + 2) (scalarMaskProbe (innerProdIface m))
      hCodeGe (by change 2 ≤ 2 * m + 4; omega)
  refine ⟨circuitWork_innerProd_smuggle_no_gap (by omega) hFits hEnc hDec hMem,
    ⟨_, hInhab⟩,
    ⟨⟨le_rfl, le_rfl, show 2 * m + 4 ≤ 4 * m + 7 by omega⟩, innerProdStoredCode m,
      ⟨le_rfl, le_rfl, innerProdStoredCode_workWithin (by omega)⟩, ?_⟩⟩
  intro bounded hFitsB
  rw [innerProdStoredCode_score m]
  exact storedCircuit_innerProd_tightMem_refused hm bounded hFitsB.1 hFitsB.2.2

private theorem sourceParityStream_prefix_eq {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat) (agent : PolyAgent iface)
    (s₁ s₂ : Fin T → Fin k → Bool) :
    ∀ t : Nat, (∀ i : Fin T, i.val < t → s₁ i = s₂ i) →
      PolyKernel.loop (sourceParityStreamWorld ch T s₁) agent (0, 0, false) t =
        PolyKernel.loop (sourceParityStreamWorld ch T s₂) agent (0, 0, false) t
  | 0, _ => rfl
  | t + 1, hPre => by
    have ih := sourceParityStream_prefix_eq ch T agent s₁ s₂ t
      fun i hi => hPre i (Nat.lt_succ_of_lt hi)
    have hFst := sourceParityStream_state_fst ch T s₁ agent t
    change PolyKernel.interact (sourceParityStreamWorld ch T s₁) agent _ =
      PolyKernel.interact (sourceParityStreamWorld ch T s₂) agent _
    rw [← ih]
    generalize hL : PolyKernel.loop (sourceParityStreamWorld ch T s₁) agent (0, 0, false) t = pair
    have hFstP : pair.1.1 = t := by
      unfold PolyKernel.stateAt at hFst
      rw [hL] at hFst
      exact hFst
    by_cases hTLt : t < T
    · have hS : s₁ ⟨t, hTLt⟩ = s₂ ⟨t, hTLt⟩ := hPre ⟨t, hTLt⟩ (Nat.lt_succ_self t)
      have hP1 : (sourceParityStreamWorld ch T s₁).percept pair.1 =
          perceptWithReward (ch.cue (s₁ ⟨t, hTLt⟩))
            (if pair.1.2.2 then ⟨0x3f800000⟩ else .zero) := by
        have hStLt : pair.1.1 < T := by omega
        have hP := sourceParityStreamWorld_percept_lt_ta ch T s₁ pair.1 hStLt
        have hFin : (⟨pair.1.1, hStLt⟩ : Fin T) = ⟨t, hTLt⟩ := Fin.ext hFstP
        rwa [hFin] at hP
      have hP2 : (sourceParityStreamWorld ch T s₂).percept pair.1 =
          perceptWithReward (ch.cue (s₂ ⟨t, hTLt⟩))
            (if pair.1.2.2 then ⟨0x3f800000⟩ else .zero) := by
        have hStLt : pair.1.1 < T := by omega
        have hP := sourceParityStreamWorld_percept_lt_ta ch T s₂ pair.1 hStLt
        have hFin : (⟨pair.1.1, hStLt⟩ : Fin T) = ⟨t, hTLt⟩ := Fin.ext hFstP
        rwa [hFin] at hP
      dsimp only [PolyKernel.interact]
      rw [hP1, hP2, hS]
      have hStepEq : ∀ act,
          (sourceParityStreamWorld ch T s₁).step pair.1 act =
            (sourceParityStreamWorld ch T s₂).step pair.1 act := fun act => by
        unfold sourceParityStreamWorld
        have hStLt : pair.1.1 < T := by omega
        simp only [hStLt, ↓reduceDIte]
        have hFin : (⟨pair.1.1, hStLt⟩ : Fin T) = ⟨t, hTLt⟩ := Fin.ext hFstP
        rw [hFin, hS]
      exact Prod.ext (hStepEq _) rfl
    · have hNotLt : ¬ pair.1.1 < T := by omega
      unfold PolyKernel.interact sourceParityStreamWorld
      simp only [hNotLt, ↓reduceDIte]

theorem storedCircuit_sourceParity_score_le_half {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k T : Nat}
    (ch : SourceParityChannelCue read k)
    (code : StoredCircuitCode iface obsCount)
    (hWork : WorkWithin (code.toCostedPolyAgent read) (2 * k)) :
    2 * sourceParityStreamScore ch T (code.toCostedPolyAgent read).agent ≤ T * 2 ^ (k * T) := by
  classical
  let agent := (code.toCostedPolyAgent read).agent
  rw [sourceParityStream_score_eq_sum_hits]
  have hPerTime : ∀ t : Fin T,
      2 * (∑ stream : Fin T → Fin k → Bool,
        if parityStepHit ch.two (stream t)
            (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
        then 1 else 0) ≤ 2 ^ (k * T) := by
    intro t
    let memAt (stream : Fin T → Fin k → Bool) : Fin code.memBits → Bool :=
      PolyKernel.memoryAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val
    let rewAt (stream : Fin T → Fin k → Bool) : Binary32 :=
      if (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val).2.2
      then ⟨0x3f800000⟩ else .zero
    let pAt (stream : Fin T → Fin k → Bool) : PolyPercept iface :=
      perceptWithReward (ch.cue (stream t)) (rewAt stream)
    have hPerceptEq : ∀ stream,
        PolyKernel.perceptAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val =
          pAt stream := by
      intro stream
      have hFst := sourceParityStream_state_fst ch T stream agent t.val
      have hStLt : (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent
          (0, 0, false) t.val).1 < T := by rw [hFst]; exact t.isLt
      have hP := sourceParityStreamWorld_percept_lt_ta ch T stream
        (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val) hStLt
      have hFin : (⟨(PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent
          (0, 0, false) t.val).1, hStLt⟩ : Fin T) = t := Fin.ext hFst
      unfold PolyKernel.perceptAt pAt rewAt
      rw [hP, hFin]
    let depsAt (stream : Fin T → Fin k → Bool) : Finset (Fin obsCount ⊕ PolyAction iface) :=
      code.program.obsMaskBranchDeps read (pAt stream) (memAt stream)
    have hDepsLt : ∀ stream, (depsAt stream).card < k := fun stream => by
      have hTwo := code.program.two_mul_obsMaskBranchDeps_card_le_ops read
        (pAt stream) (memAt stream)
      have hB := (code.workWithin_iff read (2 * k)).mp hWork (memAt stream) (pAt stream)
      have hLeg := legalizeReads_ge_one (pAt stream).available
        (code.program.eval read (pAt stream) Fin.elim0 (memAt stream)).1
      dsimp only [depsAt]
      omega
    let chooseFree (S : Finset (Fin obsCount ⊕ PolyAction iface)) (hS : S.card < k) : Fin k :=
      Classical.choose (exists_not_mem_finset_coord_ta ch.coordInjective S hS)
    let freeCoord (stream : Fin T → Fin k → Bool) : Fin k :=
      chooseFree (depsAt stream) (hDepsLt stream)
    have hFreeNotDep : ∀ stream, ch.coord (freeCoord stream) ∉ depsAt stream := fun stream =>
      Classical.choose_spec
        (exists_not_mem_finset_coord_ta ch.coordInjective (depsAt stream) (hDepsLt stream))
    let partner (stream : Fin T → Fin k → Bool) : Fin T → Fin k → Bool :=
      fun t' => if t' = t then flipCoord (stream t) (freeCoord stream) else stream t'
    have hPreEq : ∀ stream,
        PolyKernel.loop (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val =
          PolyKernel.loop (sourceParityStreamWorld ch T (partner stream)) agent
            (0, 0, false) t.val := by
      intro stream
      refine sourceParityStream_prefix_eq ch T agent stream (partner stream) t.val fun i hi => ?_
      have hNe : i ≠ t := fun hEq => Nat.ne_of_lt hi (congrArg Fin.val hEq)
      simp [partner, hNe]
    have hMemEq : ∀ stream, memAt (partner stream) = memAt stream := fun stream =>
      (congrArg Prod.snd (hPreEq stream)).symm
    have hRewEq : ∀ stream, rewAt (partner stream) = rewAt stream := fun stream => by
      unfold rewAt PolyKernel.stateAt
      rw [hPreEq stream]
    have hAgree : ∀ stream s, s ∈ code.program.allBranchDeps read (pAt stream) (memAt stream) →
        readStoredSource read (pAt stream) (memAt stream) s =
          readStoredSource read (pAt (partner stream)) (memAt (partner stream)) s := by
      intro stream s hS
      rw [hMemEq stream]
      cases s with
      | inr a => rfl
      | inl src =>
        have hInObs : src ∈ depsAt stream := by
          unfold depsAt MemoryCircuitTree.obsMaskBranchDeps
          exact Finset.mem_biUnion.mpr ⟨.inl src, hS, Finset.mem_singleton_self src⟩
        have hSrcEq : ∀ (p : PolyPercept iface) (m : Fin code.memBits → Bool),
            readStoredSource read p m (.inl src) = readSource read p src := fun p m => by
          cases src <;> rfl
        rw [hSrcEq, hSrcEq]
        dsimp only [pAt]
        rw [hRewEq stream]
        have hPartT : partner stream t = flipCoord (stream t) (freeCoord stream) := by
          simp [partner]
        rw [hPartT]
        refine ch.nonLeaking (stream t) (flipCoord (stream t) (freeCoord stream))
          (rewAt stream) src fun j hCoord => ?_
        have hNe : j ≠ freeCoord stream := fun hEq =>
          hFreeNotDep stream (hEq ▸ hCoord.symm ▸ hInObs)
        exact (flipCoord_ne (stream t) hNe).symm
    have hTreeEq : ∀ stream,
        (code.program.eval read (pAt stream) Fin.elim0 (memAt stream)).1 =
          (code.program.eval read (pAt (partner stream)) Fin.elim0
            (memAt (partner stream))).1 ∧
        depsAt stream = depsAt (partner stream) := by
      intro stream
      obtain ⟨hEval, hAll, _⟩ := code.program.eq_of_agree_allBranchDeps read
        (pAt stream) (pAt (partner stream)) (memAt stream) (memAt (partner stream)) (hAgree stream)
      refine ⟨hEval, ?_⟩
      unfold depsAt MemoryCircuitTree.obsMaskBranchDeps
      rw [hAll]
    have hChooseCongr : ∀ (S₁ S₂ : Finset (Fin obsCount ⊕ PolyAction iface))
        (h₁ : S₁.card < k) (h₂ : S₂.card < k),
        S₁ = S₂ → chooseFree S₁ h₁ = chooseFree S₂ h₂ := by
      rintro S _ h₁ h₂ rfl
      rfl
    have hFreeEq : ∀ stream, freeCoord (partner stream) = freeCoord stream := fun stream =>
      hChooseCongr (depsAt (partner stream)) (depsAt stream)
        (hDepsLt (partner stream)) (hDepsLt stream) (hTreeEq stream).2.symm
    have hInvol : ∀ stream, partner (partner stream) = stream := fun stream => by
      funext t'
      by_cases hEq : t' = t
      · subst hEq
        simp only [partner, ↓reduceIte, hFreeEq stream, flipCoord_involutive]
      · simp [partner, hEq]
    let hitPred (stream : Fin T → Fin k → Bool) : Bool :=
      parityStepHit ch.two (stream t)
        (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
    have hFirstZero : ∀ x : Fin k → Bool,
        (ch.cue x).available.firstLegal.val = 0 := fun x =>
      firstLegal_zero_of_allowed_zero_ta ch.two (ch.cue x).available (ch.actFalseLegal x)
    have hHitFlip : ∀ stream, hitPred stream = true → hitPred (partner stream) = false := by
      intro stream hTrue
      have hActS : PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent
            (0, 0, false) t.val =
          legalizeAction (ch.cue (stream t)).available
            (code.program.eval read (pAt stream) Fin.elim0 (memAt stream)).1 := by
        unfold PolyKernel.actionAt
        rw [hPerceptEq stream]
        rfl
      have hActP : PolyKernel.actionAt (sourceParityStreamWorld ch T (partner stream)) agent
            (0, 0, false) t.val =
          legalizeAction (ch.cue (partner stream t)).available
            (code.program.eval read (pAt stream) Fin.elim0 (memAt stream)).1 := by
        unfold PolyKernel.actionAt
        rw [hPerceptEq (partner stream)]
        change legalizeAction (ch.cue (partner stream t)).available
          (code.program.eval read (pAt (partner stream)) Fin.elim0
            (memAt (partner stream))).1 = _
        rw [(hTreeEq stream).1]
      have hMatch := decide_eq_true_eq.mp hTrue
      rw [hActS] at hMatch
      have hFlipPar : boolParity k (partner stream t) = !(boolParity k (stream t)) := by
        have hPt : partner stream t = flipCoord (stream t) (freeCoord stream) := by
          simp [partner]
        rw [hPt, boolParity_flipCoord]
      change decide ((PolyKernel.actionAt (sourceParityStreamWorld ch T (partner stream)) agent
        (0, 0, false) t.val).val =
        (workBitAct ch.two (boolParity k (partner stream t))).val) = false
      rw [hActP, hFlipPar]
      let raw := (code.program.eval read (pAt stream) Fin.elim0 (memAt stream)).1
      change (legalizeAction (ch.cue (stream t)).available raw).val =
        (workBitAct ch.two (boolParity k (stream t))).val at hMatch
      change decide ((legalizeAction (ch.cue (partner stream t)).available raw).val =
        (workBitAct ch.two (!(boolParity k (stream t)))).val) = false
      by_cases h0 : raw.val = 0
      · have hRaw0 : raw = workBitAct ch.two false := Fin.ext h0
        have hLegS : legalizeAction (ch.cue (stream t)).available raw = raw := by
          unfold legalizeAction
          rw [hRaw0, ite_eq_left (show (ch.cue (stream t)).available.allowed[
            workBitAct ch.two false] = true from ch.actFalseLegal (stream t))]
        have hLegP : legalizeAction (ch.cue (partner stream t)).available raw = raw := by
          unfold legalizeAction
          rw [hRaw0, ite_eq_left (show (ch.cue (partner stream t)).available.allowed[
            workBitAct ch.two false] = true from ch.actFalseLegal (partner stream t))]
        rw [hLegS, h0] at hMatch
        rw [hLegP, h0]
        cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch ⊢
      · by_cases h1 : raw.val = 1
        · have hRaw1 : raw = workBitAct ch.two true := Fin.ext h1
          have hLegS : legalizeAction (ch.cue (stream t)).available raw = raw := by
            unfold legalizeAction
            rw [hRaw1, ite_eq_left (show (ch.cue (stream t)).available.allowed[
              workBitAct ch.two true] = true from ch.actTrueLegal (stream t))]
          have hLegP : legalizeAction (ch.cue (partner stream t)).available raw = raw := by
            unfold legalizeAction
            rw [hRaw1, ite_eq_left (show (ch.cue (partner stream t)).available.allowed[
              workBitAct ch.two true] = true from ch.actTrueLegal (partner stream t))]
          rw [hLegS, h1] at hMatch
          rw [hLegP, h1]
          cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch ⊢
        · have hParFalse : boolParity k (stream t) = false := by
            unfold legalizeAction at hMatch
            split at hMatch
            · cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch <;> omega
            · rw [hFirstZero (stream t)] at hMatch
              cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch ⊢
          rw [hParFalse]
          unfold legalizeAction
          split
          · simp [workBitAct]
            omega
          · rw [hFirstZero (partner stream t)]
            simp [workBitAct]
    let S := Finset.univ.filter (fun s : Fin T → Fin k → Bool => hitPred s = true)
    let M := Finset.univ.filter (fun s : Fin T → Fin k → Bool => hitPred s = false)
    have hSCard : (∑ stream : Fin T → Fin k → Bool, if hitPred stream then 1 else 0) = S.card := by
      simp [S, Finset.sum_boole]
    have hSLeM : S.card ≤ M.card := by
      refine Finset.card_le_card_of_injOn partner ?_ ?_
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHitFlip s (Finset.mem_filter.mp hs).2⟩
      · intro s₁ _ s₂ _ hEq
        have := congrArg partner hEq
        rwa [hInvol s₁, hInvol s₂] at this
    have hSumCard : S.card + M.card = 2 ^ (k * T) := by
      have hNeg : M = Finset.univ.filter (fun s : Fin T → Fin k → Bool => ¬ hitPred s = true) := by
        ext s; simp [M]
      rw [hNeg, Finset.card_filter_add_card_filter_not]
      simp [Nat.pow_mul]
    change 2 * (∑ stream : Fin T → Fin k → Bool, if hitPred stream then 1 else 0) ≤ 2 ^ (k * T)
    rw [hSCard]
    omega
  calc 2 * (∑ t : Fin T, ∑ stream : Fin T → Fin k → Bool,
        if parityStepHit ch.two (stream t)
            (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
        then 1 else 0)
      = ∑ t : Fin T, 2 * (∑ stream : Fin T → Fin k → Bool,
        if parityStepHit ch.two (stream t)
            (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
        then 1 else 0) := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : Fin T, 2 ^ (k * T) := Finset.sum_le_sum fun t _ => hPerTime t
    _ = T * 2 ^ (k * T) := by simp

def probeStoredSourceTree {iface : PolyInterface} {obsCount memBits n : Nat}
    (src : Fin obsCount ⊕ PolyAction iface)
    (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
    MemoryCircuitTree iface obsCount memBits n :=
  match src with
  | .inl idx => .probeObs idx next
  | .inr a => .probeMask a next

private theorem probeStoredSourceTree_eval {iface : PolyInterface} {obsCount memBits n : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (env : Fin n → Bool) (mem : Fin memBits → Bool)
    (src : Fin obsCount ⊕ PolyAction iface)
    (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
    (probeStoredSourceTree src next).eval read percept env mem =
      next.eval read percept (snocWire env (readSource read percept src)) mem := by
  cases src <;> rfl

private theorem probeStoredSourceTree_ops {iface : PolyInterface} {obsCount memBits n : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (env : Fin n → Bool) (mem : Fin memBits → Bool)
    (src : Fin obsCount ⊕ PolyAction iface)
    (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
    (probeStoredSourceTree src next).ops read percept env mem =
      next.ops read percept (snocWire env (readSource read percept src)) mem + 1 := by
  cases src <;> rfl

private theorem probeStoredSourceTree_encode_le {iface : PolyInterface} {obsCount memBits n : Nat}
    (src : Fin obsCount ⊕ PolyAction iface)
    (next : MemoryCircuitTree iface obsCount memBits (n + 1)) :
    (encodeTree (probeStoredSourceTree src next)).length ≤
      2 * max obsCount iface.maxActions.word.toNat + 5 + (encodeTree next).length := by
  cases src with
  | inl idx =>
    have hLt : idx.val ≤ max obsCount iface.maxActions.word.toNat :=
      Nat.le_trans (Nat.le_of_lt idx.isLt) (Nat.le_max_left _ _)
    have hEnc := (encodeNatBits_length_le_linear idx.val).trans (by omega : 2 * idx.val + 1 ≤
      2 * max obsCount iface.maxActions.word.toNat + 1)
    simp only [probeStoredSourceTree, encodeTree, List.length_cons, List.length_append]
    omega
  | inr a =>
    have hLt : a.val ≤ max obsCount iface.maxActions.word.toNat :=
      Nat.le_trans (Nat.le_of_lt a.isLt) (Nat.le_max_right _ _)
    have hEnc := (encodeNatBits_length_le_linear a.val).trans (by omega : 2 * a.val + 1 ≤
      2 * max obsCount iface.maxActions.word.toNat + 1)
    simp only [probeStoredSourceTree, encodeTree, List.length_cons, List.length_append]
    omega

def parityStoredAux {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) :
    (m : Nat) → {n : Nat} → Fin n → (Fin m → Fin obsCount ⊕ PolyAction iface) →
      MemoryCircuitTree iface obsCount 0 n
  | 0, _, acc, _ =>
    .branch acc (.halt (workBitAct two false)) (.halt (workBitAct two true))
  | m + 1, n, acc, coord =>
    probeStoredSourceTree (coord 0) <|
      .gate2 Gate2Op.xor acc.castSucc (Fin.last n) <|
        parityStoredAux two m (Fin.last (n + 1)) (fun i => coord i.succ)

private theorem parityStoredAux_eval {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (mem : Fin 0 → Bool) :
    ∀ (m : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n)
      (coord : Fin m → Fin obsCount ⊕ PolyAction iface),
      (parityStoredAux two m acc coord).eval read percept env mem =
        (workBitAct two (Bool.xor (env acc)
          (boolParity m fun i => readSource read percept (coord i))), mem)
  | 0, _, env, acc, _ => by
    simp only [parityStoredAux, MemoryCircuitTree.eval, boolParity, Bool.xor_false]
    cases env acc <;> rfl
  | m + 1, n, env, acc, coord => by
    simp only [parityStoredAux, probeStoredSourceTree_eval, MemoryCircuitTree.eval,
      snocWire_castSucc_ta, snocWire_last_ta, Gate2Op.xor_apply]
    rw [parityStoredAux_eval two read percept mem m]
    simp only [snocWire_last_ta, boolParity]
    have hAssoc : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    rw [hAssoc]

private theorem parityStoredAux_ops {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (mem : Fin 0 → Bool) :
    ∀ (m : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n)
      (coord : Fin m → Fin obsCount ⊕ PolyAction iface),
      (parityStoredAux two m acc coord).ops read percept env mem = 2 * m + 1
  | 0, _, _, _, _ => by
    simp only [parityStoredAux, MemoryCircuitTree.ops]
    split <;> rfl
  | m + 1, n, env, acc, coord => by
    simp only [parityStoredAux, probeStoredSourceTree_ops, MemoryCircuitTree.ops]
    rw [parityStoredAux_ops two read percept mem m]
    omega

private theorem parityStoredAux_encode_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (k : Nat) :
    ∀ (m : Nat) {n : Nat} (acc : Fin n) (coord : Fin m → Fin obsCount ⊕ PolyAction iface),
      n + 2 * m ≤ 2 * k →
      (encodeTree (parityStoredAux two m acc coord)).length ≤
        m * (2 * max obsCount iface.maxActions.word.toNat + 8 * k + 16) + (4 * k + 18)
  | 0, n, acc, _, hBound => by
    have hAcc : (encodeNatBits acc.val).length ≤ 4 * k + 1 :=
      (encodeNatBits_length_le_linear acc.val).trans (by have := acc.isLt; omega)
    have h0 : (encodeNatBits (workBitAct two false).val).length = 1 := by
      simp [workBitAct, encodeNatBits_zero]
    have h1 : (encodeNatBits (workBitAct two true).val).length ≤ 3 := by
      have := encodeNatBits_length_le_linear 1
      simpa [workBitAct] using this
    simp only [parityStoredAux, encodeTree, List.length_cons, List.length_append, Nat.zero_mul,
      Nat.zero_add]
    omega
  | m + 1, n, acc, coord, hBound => by
    have ih := parityStoredAux_encode_le two k m (Fin.last (n + 1)) (fun i => coord i.succ)
      (by omega)
    have hProbe := probeStoredSourceTree_encode_le (coord 0)
      (.gate2 Gate2Op.xor acc.castSucc (Fin.last n)
        (parityStoredAux two m (Fin.last (n + 1)) (fun i => coord i.succ)))
    have hU : (encodeNatBits acc.castSucc.val).length ≤ 4 * k + 1 :=
      (encodeNatBits_length_le_linear acc.val).trans (by have := acc.isLt; omega)
    have hV : (encodeNatBits (Fin.last n).val).length ≤ 4 * k + 1 :=
      (encodeNatBits_length_le_linear n).trans (by omega)
    have hGate : (encodeTree (.gate2 Gate2Op.xor acc.castSucc (Fin.last n)
        (parityStoredAux two m (Fin.last (n + 1)) (fun i => coord i.succ)))).length =
        8 + (encodeNatBits acc.castSucc.val).length + (encodeNatBits (Fin.last n).val).length +
          (encodeTree (parityStoredAux two m (Fin.last (n + 1))
            (fun i => coord i.succ))).length := by
      simp only [encodeTree, List.length_cons, List.length_append]
      omega
    have hMul : (m + 1) * (2 * max obsCount iface.maxActions.word.toNat + 8 * k + 16) =
        m * (2 * max obsCount iface.maxActions.word.toNat + 8 * k + 16) +
          (2 * max obsCount iface.maxActions.word.toNat + 8 * k + 16) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hMul]
    change (encodeTree (probeStoredSourceTree (coord 0) _)).length ≤ _
    omega

def parityStoredCode {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) : StoredCircuitCode iface obsCount where
  memBits := 0
  program :=
    match k, ch.coord with
    | 0, _ => .halt (workBitAct ch.two false)
    | j + 1, coord =>
      probeStoredSourceTree (coord 0) <|
        parityStoredAux ch.two j ⟨0, Nat.zero_lt_one⟩ (fun i => coord i.succ)

def parityCodeBitsBound (sMax k : Nat) : Nat :=
  k * (2 * sMax + 8 * k + 16) + (4 * k + 24)

theorem parityStoredCode_codeBits_le {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) :
    (parityStoredCode ch).codeBits ≤
      parityCodeBitsBound (max obsCount iface.maxActions.word.toNat) k := by
  unfold StoredCircuitCode.codeBits encodeStoredCode parityStoredCode parityCodeBitsBound
  cases k with
  | zero =>
    simp only [encodeNatBits_zero, encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_cons, List.length_nil]
    omega
  | succ j =>
    simp only [encodeNatBits_zero, List.length_append, List.length_cons, List.length_nil]
    have hProbe := probeStoredSourceTree_encode_le (ch.coord 0)
      (parityStoredAux ch.two j ⟨0, Nat.zero_lt_one⟩ (fun i => ch.coord i.succ))
    have hAux := parityStoredAux_encode_le ch.two (j + 1) j ⟨0, Nat.zero_lt_one⟩
      (fun i => ch.coord i.succ) (by omega)
    have hMul : (j + 1) * (2 * max obsCount iface.maxActions.word.toNat + 8 * (j + 1) + 16) =
        j * (2 * max obsCount iface.maxActions.word.toNat + 8 * (j + 1) + 16) +
          (2 * max obsCount iface.maxActions.word.toNat + 8 * (j + 1) + 16) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hMul]
    omega

theorem parityStoredCode_ops {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k : Nat} (hk : 1 ≤ k)
    (ch : SourceParityChannelCue read k) (mem : Fin 0 → Bool) (percept : PolyPercept iface) :
    (parityStoredCode ch).program.ops read percept Fin.elim0 mem = 2 * k := by
  cases k with
  | zero => omega
  | succ j =>
    unfold parityStoredCode
    dsimp only
    rw [probeStoredSourceTree_ops, parityStoredAux_ops]
    omega

theorem parityStoredCode_eval {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (mem : Fin 0 → Bool) (percept : PolyPercept iface) :
    (parityStoredCode ch).program.eval read percept Fin.elim0 mem =
      (workBitAct ch.two (boolParity k fun i => readSource read percept (ch.coord i)), mem) := by
  cases k with
  | zero => rfl
  | succ j =>
    unfold parityStoredCode
    dsimp only
    rw [probeStoredSourceTree_eval, parityStoredAux_eval]
    simp only [snocWire, Nat.not_lt_zero, ↓reduceDIte, boolParity]

theorem parityStoredCode_workWithin {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k : Nat} (hk : 1 ≤ k)
    (ch : SourceParityChannelCue read k) :
    WorkWithin ((parityStoredCode ch).toCostedPolyAgent read)
      (2 * k + iface.maxActions.word.toNat + 1) := by
  refine ((parityStoredCode ch).workWithin_iff read _).mpr fun mem percept => ?_
  have hOps := parityStoredCode_ops hk ch mem percept
  have hLeg := legalizeReads_le_succ percept.available
    ((parityStoredCode ch).program.eval read percept Fin.elim0 mem).1
  exact (Nat.add_le_add hOps.le hLeg).trans (by omega)

theorem parityStoredCode_score {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat) :
    sourceParityStreamScore ch T ((parityStoredCode ch).toCostedPolyAgent read).agent =
      T * 2 ^ (k * T) := by
  let agent := ((parityStoredCode ch).toCostedPolyAgent read).agent
  rw [sourceParityStream_score_eq_sum_hits]
  have hHit : ∀ (t : Fin T) (stream : Fin T → Fin k → Bool),
      parityStepHit ch.two (stream t)
        (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent
          (0, 0, false) t.val) = true := by
    intro t stream
    have hFst := sourceParityStream_state_fst ch T stream agent t.val
    have hStLt : (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent
        (0, 0, false) t.val).1 < T := by rw [hFst]; exact t.isLt
    have hP := sourceParityStreamWorld_percept_lt_ta ch T stream
      (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val) hStLt
    have hFin : (⟨(PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent
        (0, 0, false) t.val).1, hStLt⟩ : Fin T) = t := Fin.ext hFst
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hP, hFin]
    let mem := PolyKernel.memoryAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val
    let rew : Binary32 :=
      if (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val).2.2
      then ⟨0x3f800000⟩ else .zero
    change parityStepHit ch.two (stream t)
      (legalizeAction (ch.cue (stream t)).available
        ((parityStoredCode ch).program.eval read
          (perceptWithReward (ch.cue (stream t)) rew) Fin.elim0 mem).1) = true
    have hEv := parityStoredCode_eval ch mem (perceptWithReward (ch.cue (stream t)) rew)
    rw [show (parityStoredCode ch).program.eval read
      (perceptWithReward (ch.cue (stream t)) rew) Fin.elim0 mem = _ from hEv]
    have hCoords : (fun i => readSource read
        (perceptWithReward (ch.cue (stream t)) rew) (ch.coord i)) = stream t := by
      funext i
      exact ch.readsCoord (stream t) rew i
    rw [hCoords]
    have hLegal : PolyAction.Legal (ch.cue (stream t)).available
        (workBitAct ch.two (boolParity k (stream t))) := by
      cases boolParity k (stream t)
      · exact ch.actFalseLegal (stream t)
      · exact ch.actTrueLegal (stream t)
    unfold legalizeAction
    rw [ite_eq_left (show (ch.cue (stream t)).available.allowed[
      workBitAct ch.two (boolParity k (stream t))] = true from hLegal)]
    simp [parityStepHit]
  have hCard : Fintype.card (Fin T → Fin k → Bool) = 2 ^ (k * T) := by
    simp [Nat.pow_mul]
  dsimp only [agent] at hHit
  simp [hHit, hCard]

theorem storedCircuit_sourceParity_gap {iface : PolyInterface} {obsCount : Nat}
    {read : PolyPercept iface → Fin obsCount → Bool} {k T M C : Nat}
    (hk : 1 ≤ k) (hT : 1 ≤ T) (ch : SourceParityChannelCue read k)
    (hCode : parityCodeBitsBound (max obsCount iface.maxActions.word.toNat) k ≤ C)
    (hFloor : iface.maxActions.word.toNat ≤ 2 * k) :
    (∃ bounded : StoredCircuitCode iface obsCount,
      StoredCodeWithin read ⟨M, C, 2 * k⟩ bounded) ∧
    (∀ (M' C' : Nat) (bounded : StoredCircuitCode iface obsCount),
      StoredCodeWithin read ⟨M', C', 2 * k⟩ bounded →
      2 * sourceParityStreamScore ch T (bounded.toCostedPolyAgent read).agent ≤ T * 2 ^ (k * T)) ∧
    StoredResourceGap read (sourceParityStreamScore ch T)
      ⟨M, C, 2 * k⟩ ⟨M, C, 2 * k + iface.maxActions.word.toNat + 1⟩ ∧
    ∃ target : Nat, WorkDependent
      (fun w => ∀ code : StoredCircuitCode iface obsCount,
        StoredCodeWithin read ⟨M, C, w⟩ code →
        sourceParityStreamScore ch T (code.toCostedPolyAgent read).agent < target)
      (2 * k) (2 * k + iface.maxActions.word.toNat + 1) := by
  have hConstCode : 5 + (encodeNatBits (iface.maxActions.word.toNat - 1)).length ≤ C := by
    have hEnc := encodeNatBits_length_le_linear (iface.maxActions.word.toNat - 1)
    have hMax : iface.maxActions.word.toNat - 1 ≤ max obsCount iface.maxActions.word.toNat :=
      Nat.le_trans (Nat.sub_le _ 1) (Nat.le_max_right _ _)
    have hBound : parityCodeBitsBound (max obsCount iface.maxActions.word.toNat) k ≥
        2 * max obsCount iface.maxActions.word.toNat + 24 := by
      unfold parityCodeBitsBound
      have h1 : 1 * (2 * max obsCount iface.maxActions.word.toNat + 8 * k + 16) ≤
          k * (2 * max obsCount iface.maxActions.word.toNat + 8 * k + 16) :=
        Nat.mul_le_mul_right _ hk
      simp only [Nat.one_mul] at h1
      omega
    omega
  have hInhab : StoredCodeWithin read ⟨M, C, 2 * k⟩ (constLastStoredCode iface obsCount) :=
    constLastStoredCode_within iface obsCount read hConstCode hFloor
  have hGap : StoredResourceGap read (sourceParityStreamScore ch T)
      ⟨M, C, 2 * k⟩ ⟨M, C, 2 * k + iface.maxActions.word.toNat + 1⟩ := by
    refine ⟨⟨le_rfl, le_rfl, show 2 * k ≤ 2 * k + iface.maxActions.word.toNat + 1 by omega⟩,
      parityStoredCode ch,
      ⟨Nat.zero_le M, (parityStoredCode_codeBits_le ch).trans hCode,
        parityStoredCode_workWithin hk ch⟩, ?_⟩
    intro bounded hFits
    rw [parityStoredCode_score ch T]
    have hHalf := storedCircuit_sourceParity_score_le_half (T := T) ch bounded hFits.2.2
    have hPos : 0 < T * 2 ^ (k * T) := Nat.mul_pos hT (Nat.pow_pos (by decide))
    omega
  exact ⟨⟨_, hInhab⟩,
    fun _ _ bounded hFits => storedCircuit_sourceParity_score_le_half ch bounded hFits.2.2,
    hGap, hGap.workDependent Nat.lt_irrefl⟩

theorem storedCircuit_scalarMask_parity_family (k T M C : Nat) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hCode : parityCodeBitsBound (max k 2) k ≤ C) :
    let ch := parityChannelToSource (parityIface_two k)
      (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)) rfl
    (∃ bounded : StoredCircuitCode (parityIface k) k,
      StoredCodeWithin (scalarMaskProbe (parityIface k)) ⟨M, C, 2 * k⟩ bounded) ∧
    (∀ (M' C' : Nat) (bounded : StoredCircuitCode (parityIface k) k),
      StoredCodeWithin (scalarMaskProbe (parityIface k)) ⟨M', C', 2 * k⟩ bounded →
      2 * sourceParityStreamScore ch T
        (bounded.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent ≤ T * 2 ^ (k * T)) ∧
    StoredResourceGap (scalarMaskProbe (parityIface k)) (sourceParityStreamScore ch T)
      ⟨M, C, 2 * k⟩ ⟨M, C, 2 * k + 3⟩ ∧
    ∃ target : Nat, WorkDependent
      (fun w => ∀ code : StoredCircuitCode (parityIface k) k,
        StoredCodeWithin (scalarMaskProbe (parityIface k)) ⟨M, C, w⟩ code →
        sourceParityStreamScore ch T
          (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent < target)
      (2 * k) (2 * k + 3) := by
  let ch := parityChannelToSource (parityIface_two k)
    (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)) rfl
  exact storedCircuit_sourceParity_gap hk hT ch hCode (by change 2 ≤ 2 * k; omega)

theorem storedCircuit_nonAvailAll_scalarMask_parity_family (k T M C : Nat)
    (hk : 2 ≤ k) (hT : 1 ≤ T) (hCode : parityCodeBitsBound (max k 3) k ≤ C) :
    (∀ x, ((nonAvailAllScalarMaskCue k).cue x).available ≠
      ActionMask.all (nonAvailAllParityIface k).maxActions) ∧
    (∃ bounded : StoredCircuitCode (nonAvailAllParityIface k) k,
      StoredCodeWithin (scalarMaskProbe (nonAvailAllParityIface k)) ⟨M, C, 2 * k⟩ bounded) ∧
    StoredResourceGap (scalarMaskProbe (nonAvailAllParityIface k))
      (sourceParityStreamScore (nonAvailAllScalarMaskCue k) T)
      ⟨M, C, 2 * k⟩ ⟨M, C, 2 * k + 4⟩ ∧
    ∃ target : Nat, WorkDependent
      (fun w => ∀ code : StoredCircuitCode (nonAvailAllParityIface k) k,
        StoredCodeWithin (scalarMaskProbe (nonAvailAllParityIface k)) ⟨M, C, w⟩ code →
        sourceParityStreamScore (nonAvailAllScalarMaskCue k) T
          (code.toCostedPolyAgent (scalarMaskProbe (nonAvailAllParityIface k))).agent < target)
      (2 * k) (2 * k + 4) := by
  have ⟨hInhab, _, hGap, hWD⟩ := storedCircuit_sourceParity_gap (M := M)
    (Nat.le_trans (by decide) hk) hT (nonAvailAllScalarMaskCue k) hCode (by change 3 ≤ 2 * k; omega)
  exact ⟨fun _ => nonAvailAllActionMask_ne_all, hInhab, hGap, hWD⟩

def maskParityStoredCue (k : Nat) (hSmall : k + 2 < UInt64.size) :
    SourceParityChannelCue
      (fun (_ : PolyPercept (maskParityIface k hSmall)) (idx : Fin 0) => Fin.elim0 idx) k where
  two := (maskParityCue k hSmall).two
  coord := (maskParityCue k hSmall).coord |> fun f i => match f i with
    | .inl e => Empty.elim e
    | .inr a => .inr a
  coordInjective i j hEq := by
    apply (maskParityCue k hSmall).coordInjective
    cases hi : (maskParityCue k hSmall).coord i with
    | inl e => exact Empty.elim e
    | inr a =>
      cases hj : (maskParityCue k hSmall).coord j with
      | inl e => exact Empty.elim e
      | inr b =>
        simp only [hi, hj] at hEq
        exact congrArg Sum.inr (Sum.inr.inj hEq)
  cue := (maskParityCue k hSmall).cue
  actFalseLegal := (maskParityCue k hSmall).actFalseLegal
  actTrueLegal := (maskParityCue k hSmall).actTrueLegal
  nonLeaking x y r s hAgree := by
    cases s with
    | inl idx => exact Fin.elim0 idx
    | inr a =>
      refine (maskParityCue k hSmall).nonLeaking x y r (.inr a) fun i hCoord => ?_
      apply hAgree i
      dsimp only
      rw [← hCoord]
  readsCoord x r i := by
    have hR := (maskParityCue k hSmall).readsCoord x r i
    cases hi : (maskParityCue k hSmall).coord i with
    | inl e => exact Empty.elim e
    | inr a => simpa [hi, readSource] using hR

theorem storedCircuit_maskParity_family (k T M C : Nat) (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hSmall : k + 2 < UInt64.size) (hCode : parityCodeBitsBound (k + 2) k ≤ C) :
    let read : PolyPercept (maskParityIface k hSmall) → Fin 0 → Bool := fun _ idx => Fin.elim0 idx
    (∃ x : Fin k → Bool,
      ((maskParityStoredCue k hSmall).cue x).available ≠
        ActionMask.all (maskParityIface k hSmall).maxActions) ∧
    (∃ bounded : StoredCircuitCode (maskParityIface k hSmall) 0,
      StoredCodeWithin read ⟨M, C, 2 * k⟩ bounded) ∧
    StoredResourceGap read (sourceParityStreamScore (maskParityStoredCue k hSmall) T)
      ⟨M, C, 2 * k⟩ ⟨M, C, 3 * k + 3⟩ ∧
    ∃ target : Nat, WorkDependent
      (fun w => ∀ code : StoredCircuitCode (maskParityIface k hSmall) 0,
        StoredCodeWithin read ⟨M, C, w⟩ code →
        sourceParityStreamScore (maskParityStoredCue k hSmall) T
          (code.toCostedPolyAgent read).agent < target)
      (2 * k) (3 * k + 3) := by
  have hActs : (maskParityIface k hSmall).maxActions.word.toNat = k + 2 := by
    change (UInt64.ofNat (k + 2)).toNat = k + 2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  have hMaxEq : max 0 (maskParityIface k hSmall).maxActions.word.toNat = k + 2 := by omega
  have hCode' :
      parityCodeBitsBound (max 0 (maskParityIface k hSmall).maxActions.word.toNat) k ≤ C :=
    hMaxEq ▸ hCode
  have ⟨hInhab, _, hGap, hWD⟩ := storedCircuit_sourceParity_gap (M := M)
    (Nat.le_trans (by decide) hk) hT (maskParityStoredCue k hSmall) hCode' (by omega)
  have hLoose : 2 * k + (maskParityIface k hSmall).maxActions.word.toNat + 1 = 3 * k + 3 := by
    omega
  rw [hLoose] at hGap hWD
  exact ⟨maskParityCue_not_availAll (Nat.le_trans (by decide) hk) hSmall, hInhab, hGap, hWD⟩

def learnerMem (w p : Nat) (locked : Bool) (cand : Nat) : Fin (2 * w + 1) → Bool :=
  fun i =>
    if i.val < w then decide (i.val < p)
    else if i.val = w then locked
    else cand.testBit (i.val - (w + 1))

theorem learnerMem_initial (w : Nat) :
    learnerMem w 0 false 0 = fun _ => false := by
  funext i
  unfold learnerMem
  split
  · simp
  · split
    · rfl
    · simp

def resetThermTree {iface : PolyInterface} {obsCount : Nat} (w : Nat) :
    (rem : Nat) → {n : Nat} → Fin n → MemoryCircuitTree iface obsCount (2 * w + 1) n →
      MemoryCircuitTree iface obsCount (2 * w + 1) n
  | 0, _, _, cont => cont
  | rem + 1, _, zeroWire, cont =>
    if h : rem < w then
      .writeMem ⟨rem, by omega⟩ zeroWire (resetThermTree w rem zeroWire cont)
    else
      resetThermTree w rem zeroWire cont

private theorem resetThermTree_eval {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) (w : Nat) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (zeroWire : Fin n)
      (cont : MemoryCircuitTree iface obsCount (2 * w + 1) n) (mem : Fin (2 * w + 1) → Bool),
      env zeroWire = false → rem ≤ w →
      (resetThermTree w rem zeroWire cont).eval read percept env mem =
        cont.eval read percept env (fun i => if i.val < rem then false else mem i)
  | 0, _, env, _, cont, mem, _, _ => by
    have hEq : (fun i : Fin (2 * w + 1) => if i.val < 0 then false else mem i) = mem := by
      funext i; simp
    simp only [resetThermTree, hEq]
  | rem + 1, n, env, zeroWire, cont, mem, hZ, hLe => by
    have hLt : rem < w := by omega
    unfold resetThermTree
    rw [dite_eq_left hLt]
    simp only [MemoryCircuitTree.eval, hZ]
    rw [resetThermTree_eval read percept w rem env zeroWire cont
      (updateBit mem ⟨rem, by omega⟩ false) hZ (by omega)]
    congr 1
    funext i
    unfold updateBit
    by_cases hI : i.val < rem
    · have hI2 : i.val < rem + 1 := by omega
      simp [hI, hI2]
    · by_cases hEq : i.val = rem
      · have hFin : i = ⟨rem, by omega⟩ := Fin.ext hEq
        simp [hFin]
      · have hNe : i ≠ ⟨rem, by omega⟩ := fun eq => hEq (congrArg Fin.val eq)
        have hNot2 : ¬ i.val < rem + 1 := by omega
        simp [hI, hNot2, hNe]

private theorem resetThermTree_ops {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) (w : Nat) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (zeroWire : Fin n)
      (cont : MemoryCircuitTree iface obsCount (2 * w + 1) n) (mem : Fin (2 * w + 1) → Bool),
      env zeroWire = false → rem ≤ w →
      (resetThermTree w rem zeroWire cont).ops read percept env mem =
        rem + cont.ops read percept env (fun i => if i.val < rem then false else mem i)
  | 0, _, env, _, cont, mem, _, _ => by
    have hEq : (fun i : Fin (2 * w + 1) => if i.val < 0 then false else mem i) = mem := by
      funext i; simp
    simp only [resetThermTree, Nat.zero_add, hEq]
  | rem + 1, n, env, zeroWire, cont, mem, hZ, hLe => by
    have hLt : rem < w := by omega
    unfold resetThermTree
    rw [dite_eq_left hLt]
    simp only [MemoryCircuitTree.ops, hZ]
    rw [resetThermTree_ops read percept w rem env zeroWire cont
      (updateBit mem ⟨rem, by omega⟩ false) hZ (by omega)]
    have hMemEq : (fun i : Fin (2 * w + 1) =>
          if i.val < rem then false else updateBit mem ⟨rem, by omega⟩ false i) =
        (fun i : Fin (2 * w + 1) => if i.val < rem + 1 then false else mem i) := by
      funext i
      unfold updateBit
      by_cases hI : i.val < rem
      · have hI2 : i.val < rem + 1 := by omega
        simp [hI, hI2]
      · by_cases hEq : i.val = rem
        · have hFin : i = ⟨rem, by omega⟩ := Fin.ext hEq
          simp [hFin]
        · have hNe : i ≠ ⟨rem, by omega⟩ := fun eq => hEq (congrArg Fin.val eq)
          have hNot2 : ¬ i.val < rem + 1 := by omega
          simp [hI, hNot2, hNe]
    rw [hMemEq]
    omega

private theorem resetThermTree_encode_le {iface : PolyInterface} {obsCount : Nat} (w : Nat) :
    ∀ (rem : Nat) {n : Nat} (zeroWire : Fin n)
      (cont : MemoryCircuitTree iface obsCount (2 * w + 1) n),
      zeroWire.val ≤ w → rem ≤ w →
      (encodeTree (resetThermTree w rem zeroWire cont)).length ≤
        rem * (4 * w + 6) + (encodeTree cont).length
  | 0, _, _, _, _, _ => by simp [resetThermTree]
  | rem + 1, n, zeroWire, cont, hZ, hLe => by
    have hLt : rem < w := by omega
    unfold resetThermTree
    rw [dite_eq_left hLt]
    have ih := resetThermTree_encode_le w rem zeroWire cont hZ (by omega)
    have hA : (encodeNatBits rem).length ≤ 2 * w + 1 :=
      (encodeNatBits_length_le_linear rem).trans (by omega)
    have hW : (encodeNatBits zeroWire.val).length ≤ 2 * w + 1 :=
      (encodeNatBits_length_le_linear zeroWire.val).trans (by omega)
    have hMul : (rem + 1) * (4 * w + 6) = rem * (4 * w + 6) + (4 * w + 6) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [encodeTree, List.length_cons, List.length_append]
    rw [hMul]
    omega

private theorem testBit_add_pow_of_false (n j i : Nat) (hF : n.testBit j = false) :
    (n + 2 ^ j).testBit i = if i = j then true else n.testBit i := by
  have hBit : n / 2 ^ j % 2 = 0 := by
    have hTB : n.testBit j = decide (n / 2 ^ j % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hF] at hTB
    have hMod2 : n / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h0 : n / 2 ^ j % 2 = 1
    · simp [h0] at hTB
    · omega
  by_cases hEq : i = j
  · subst hEq
    rw [ite_eq_left rfl, Nat.testBit_eq_decide_div_mod_eq]
    have hDiv : (n + 2 ^ i) / 2 ^ i = n / 2 ^ i + 1 := by
      rw [Nat.add_div_right _ (Nat.pow_pos (by decide))]
    rw [hDiv, Nat.add_mod, hBit]
    decide
  · rw [ite_eq_right hEq]
    by_cases hLt : i < j
    · have hPow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hLt)]
      have hEven : 2 ∣ 2 ^ (j - i) := by
        have hS : j - i = (j - i - 1) + 1 := by omega
        rw [hS, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hPow,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
      obtain ⟨q, hq⟩ := hEven
      rw [hq, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    · have hGt : j < i := by omega
      have hPow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hGt)]
      have hDivEq : (n + 2 ^ j) / 2 ^ i = n / 2 ^ i := by
        rw [hPow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right _ (Nat.pow_pos (by decide))]
        have hD : 2 ^ (i - j) = 2 * 2 ^ (i - j - 1) := by
          have hS : i - j = (i - j - 1) + 1 := by omega
          conv_lhs => rw [hS, Nat.pow_succ, Nat.mul_comm]
        rw [hD, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hDivEq]

private theorem testBit_add_pow_of_true (n j i : Nat) (hT : n.testBit j = true) :
    (n + 2 ^ j).testBit i =
      if i = j then false
      else if i < j then n.testBit i
      else ((n - 2 ^ j) + 2 ^ (j + 1)).testBit i := by
  have hBit : n / 2 ^ j % 2 = 1 := by
    have hTB : n.testBit j = decide (n / 2 ^ j % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hT] at hTB
    exact decide_eq_true_eq.mp hTB.symm
  have hGe : 2 ^ j ≤ n := by
    by_contra hLt
    have hZ : n / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
    rw [hZ] at hBit
    omega
  have hEqAdd : (n - 2 ^ j) + 2 ^ (j + 1) = n + 2 ^ j := by
    rw [Nat.pow_succ]
    omega
  by_cases hEq : i = j
  · subst hEq
    rw [ite_eq_left rfl, Nat.testBit_eq_decide_div_mod_eq,
      Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.add_mod, hBit]
    decide
  · rw [ite_eq_right hEq]
    by_cases hLt : i < j
    · rw [ite_eq_left hLt]
      have hPow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hLt)]
      have hEven : 2 ∣ 2 ^ (j - i) := by
        have hS : j - i = (j - i - 1) + 1 := by omega
        rw [hS, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hPow,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
      obtain ⟨q, hq⟩ := hEven
      rw [hq, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    · rw [ite_eq_right hLt, hEqAdd]

private theorem testBit_sub_pow_of_true (n j i : Nat) (hT : n.testBit j = true) (hGt : j < i) :
    (n - 2 ^ j).testBit i = n.testBit i := by
  have hBit : n / 2 ^ j % 2 = 1 := by
    have hTB : n.testBit j = decide (n / 2 ^ j % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hT] at hTB
    exact decide_eq_true_eq.mp hTB.symm
  have hGe : 2 ^ j ≤ n := by
    by_contra hLt
    have hZ : n / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
    rw [hZ] at hBit
    omega
  have hSubFalse : (n - 2 ^ j).testBit j = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hAdd : (n - 2 ^ j) + 2 ^ j = n := Nat.sub_add_cancel hGe
    have hDiv : n / 2 ^ j = (n - 2 ^ j) / 2 ^ j + 1 := by
      conv_lhs => rw [← hAdd]
      rw [Nat.add_div_right _ (Nat.pow_pos (by decide))]
    have hMod2 : (n - 2 ^ j) / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
    have hMod0 : (n - 2 ^ j) / 2 ^ j % 2 = 0 := by omega
    simp [hMod0]
  have hAdd := testBit_add_pow_of_false (n - 2 ^ j) j i hSubFalse
  rw [Nat.sub_add_cancel hGe, ite_eq_right (Nat.ne_of_gt hGt)] at hAdd
  exact hAdd.symm

def rippleIncTree {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (w : Nat) :
    (rem : Nat) → {n : Nat} → Fin n → MemoryCircuitTree iface obsCount (2 * w + 1) n
  | 0, _, _ => .halt (workBitAct two false)
  | rem + 1, n, carryWire =>
    if hIdx : w - (rem + 1) < w then
      let addr : Fin (2 * w + 1) := ⟨w + 1 + (w - (rem + 1)), by omega⟩
      .readMem addr <|
        .gate2 Gate2Op.xor (Fin.last n) carryWire.castSucc <|
          .writeMem addr (Fin.last (n + 1)) <|
            .gate2 Gate2Op.and (Fin.last n).castSucc carryWire.castSucc.castSucc <|
              rippleIncTree two w rem (Fin.last (n + 2))
    else
      .halt (workBitAct two false)

private theorem rippleIncTree_eval {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) (w : Nat) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (carryWire : Fin n)
      (mem : Fin (2 * w + 1) → Bool) (cand : Nat),
      rem ≤ w →
      (∀ i : Fin w, w - rem ≤ i.val → mem ⟨w + 1 + i.val, by omega⟩ = cand.testBit i.val) →
      (rippleIncTree two w rem carryWire).eval read percept env mem =
        (workBitAct two false,
          fun a : Fin (2 * w + 1) =>
            if w + 1 + (w - rem) ≤ a.val then
              (if env carryWire then cand + 2 ^ (w - rem) else cand).testBit (a.val - (w + 1))
            else mem a)
  | 0, _, env, carryWire, mem, cand, _, _ => by
    simp only [rippleIncTree, MemoryCircuitTree.eval]
    congr 1
    funext a
    have hNot : ¬ w + 1 + (w - 0) ≤ a.val := by have := a.isLt; omega
    exact (ite_eq_right hNot).symm
  | rem + 1, n, env, carryWire, mem, cand, hRemLe, hAgree => by
    have hIdx : w - (rem + 1) < w := by omega
    let j := w - (rem + 1)
    let addr : Fin (2 * w + 1) := ⟨w + 1 + j, by omega⟩
    have hBitJ : mem addr = cand.testBit j :=
      hAgree ⟨j, hIdx⟩ (le_refl j)
    unfold rippleIncTree
    rw [dite_eq_left hIdx]
    simp only [MemoryCircuitTree.eval, snocWire_last_ta, snocWire_castSucc_ta,
      Gate2Op.xor_apply, Gate2Op.and_apply]
    change (rippleIncTree two w rem (Fin.last (n + 2))).eval read percept
        (snocWire (snocWire (snocWire env (mem addr)) (Bool.xor (mem addr) (env carryWire)))
          (mem addr && env carryWire))
        (updateBit mem addr (Bool.xor (mem addr) (env carryWire))) = _
    cases hC : env carryWire
    · have hMemEq : updateBit mem addr (Bool.xor (mem addr) false) = mem := by
        funext a
        unfold updateBit
        by_cases hEq : a = addr
        · subst hEq; simp
        · simp [hEq]
      rw [hMemEq]
      have hNextCarry : (mem addr && false) = false := Bool.and_false _
      rw [rippleIncTree_eval two read percept w rem _ (Fin.last (n + 2)) mem cand (by omega)
        (fun i hi => hAgree i (by omega))]
      simp only [snocWire_last_ta, hNextCarry, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext a
      by_cases hHi : w + 1 + (w - rem) ≤ a.val
      · have hHi' : w + 1 + (w - (rem + 1)) ≤ a.val := by omega
        simp [hHi, hHi']
      · by_cases hHi' : w + 1 + (w - (rem + 1)) ≤ a.val
        · have hA : a.val = w + 1 + j := by omega
          have hFin : a = addr := Fin.ext hA
          have hSub : a.val - (w + 1) = j := by omega
          rw [ite_eq_right hHi, ite_eq_left hHi', hSub, hFin, hBitJ]
        · simp [hHi, hHi']
    · cases hB : cand.testBit j
      · have hBitF : mem addr = false := by rw [hBitJ, hB]
        have hNextCarry : (mem addr && true) = false := by rw [hBitF]; rfl
        let cand' := cand + 2 ^ j
        have hAgree' : ∀ i : Fin w, w - rem ≤ i.val →
            updateBit mem addr (Bool.xor (mem addr) true) ⟨w + 1 + i.val, by omega⟩ =
              cand'.testBit i.val := by
          intro i hi
          have hNe : (⟨w + 1 + i.val, by omega⟩ : Fin (2 * w + 1)) ≠ addr := by
            intro hEq
            have := congrArg Fin.val hEq
            dsimp only [addr, j] at this
            omega
          simp only [updateBit, hNe, ↓reduceIte, cand', testBit_add_pow_of_false cand j i.val hB]
          have hINe : i.val ≠ j := by dsimp only [j]; omega
          rw [ite_eq_right hINe]
          exact hAgree i (by omega)
        rw [rippleIncTree_eval two read percept w rem _ (Fin.last (n + 2)) _ cand' (by omega)
          hAgree']
        simp only [snocWire_last_ta, hNextCarry, Bool.false_eq_true, ↓reduceIte]
        congr 1
        funext a
        by_cases hHi : w + 1 + (w - rem) ≤ a.val
        · have hHi' : w + 1 + (w - (rem + 1)) ≤ a.val := by omega
          simp [hHi, hHi', cand', j]
        · by_cases hHi' : w + 1 + (w - (rem + 1)) ≤ a.val
          · have hA : a.val = w + 1 + j := by dsimp only [j]; omega
            have hFin : a = addr := Fin.ext hA
            have hSub : a.val - (w + 1) = j := by omega
            rw [ite_eq_right hHi, ite_eq_left hHi', hSub,
              testBit_add_pow_of_false cand j j hB, ite_eq_left rfl, hFin]
            simp [updateBit, hBitF]
          · have hNe : a ≠ addr := by
              intro hEq; have := congrArg Fin.val hEq; dsimp only [addr, j] at this; omega
            simp [hHi, hHi', updateBit, hNe]
      · have hBitT : mem addr = true := by rw [hBitJ, hB]
        have hNextCarry : (mem addr && true) = true := by rw [hBitT]; rfl
        let cand' := cand - 2 ^ j
        have hAgree' : ∀ i : Fin w, w - rem ≤ i.val →
            updateBit mem addr (Bool.xor (mem addr) true) ⟨w + 1 + i.val, by omega⟩ =
              cand'.testBit i.val := by
          intro i hi
          have hNe : (⟨w + 1 + i.val, by omega⟩ : Fin (2 * w + 1)) ≠ addr := by
            intro hEq
            have := congrArg Fin.val hEq
            dsimp only [addr, j] at this
            omega
          simp only [updateBit, hNe, ↓reduceIte, cand']
          rw [testBit_sub_pow_of_true cand j i.val hB (by dsimp only [j]; omega)]
          exact hAgree i (by omega)
        rw [rippleIncTree_eval two read percept w rem _ (Fin.last (n + 2)) _ cand' (by omega)
          hAgree']
        simp only [snocWire_last_ta, hNextCarry, ↓reduceIte]
        have hGe : 2 ^ j ≤ cand := by
          have hBit : cand / 2 ^ j % 2 = 1 := by
            have hTB : cand.testBit j = decide (cand / 2 ^ j % 2 = 1) :=
              Nat.testBit_eq_decide_div_mod_eq
            rw [hB] at hTB
            exact decide_eq_true_eq.mp hTB.symm
          by_contra hLt
          have hZ : cand / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
          rw [hZ] at hBit
          omega
        have hPowEq : cand' + 2 ^ (w - rem) = cand + 2 ^ j := by
          have hJSucc : w - rem = j + 1 := by dsimp only [j]; omega
          rw [hJSucc, Nat.pow_succ]
          dsimp only [cand']
          omega
        rw [hPowEq]
        congr 1
        funext a
        by_cases hHi : w + 1 + (w - rem) ≤ a.val
        · have hHi' : w + 1 + (w - (rem + 1)) ≤ a.val := by omega
          simp [hHi, hHi', j]
        · by_cases hHi' : w + 1 + (w - (rem + 1)) ≤ a.val
          · have hA : a.val = w + 1 + j := by dsimp only [j]; omega
            have hFin : a = addr := Fin.ext hA
            have hSub : a.val - (w + 1) = j := by omega
            rw [ite_eq_right hHi, ite_eq_left hHi', hSub,
              testBit_add_pow_of_true cand j j hB, ite_eq_left rfl, hFin]
            simp [updateBit, hBitT]
          · have hNe : a ≠ addr := by
              intro hEq; have := congrArg Fin.val hEq; dsimp only [addr, j] at this; omega
            simp [hHi, hHi', updateBit, hNe]

private theorem rippleIncTree_ops_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) (w : Nat) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (carryWire : Fin n)
      (mem : Fin (2 * w + 1) → Bool),
      (rippleIncTree two w rem carryWire).ops read percept env mem ≤ 4 * rem
  | 0, _, _, _, _ => by simp [rippleIncTree, MemoryCircuitTree.ops]
  | rem + 1, n, env, carryWire, mem => by
    unfold rippleIncTree
    by_cases hIdx : w - (rem + 1) < w
    · rw [dite_eq_left hIdx]
      simp only [MemoryCircuitTree.ops]
      let addr : Fin (2 * w + 1) := ⟨w + 1 + (w - (rem + 1)), by omega⟩
      let e1 := snocWire env (mem addr)
      let e2 := snocWire e1 (Gate2Op.xor.apply (e1 (Fin.last n)) (e1 carryWire.castSucc))
      let m1 := updateBit mem addr (e2 (Fin.last (n + 1)))
      let e3 := snocWire e2
        (Gate2Op.and.apply (e2 (Fin.last n).castSucc) (e2 carryWire.castSucc.castSucc))
      have ih := rippleIncTree_ops_le two read percept w rem e3 (Fin.last (n + 2)) m1
      change (rippleIncTree two w rem (Fin.last (n + 2))).ops read percept e3 m1 +
        1 + 1 + 1 + 1 ≤ 4 * (rem + 1)
      omega
    · rw [dite_eq_right hIdx]
      simp only [MemoryCircuitTree.ops]
      omega

private theorem rippleIncTree_encode_le {iface : PolyInterface} (obsCount : Nat)
    (two : 2 ≤ iface.maxActions.word.toNat) (w : Nat) :
    ∀ (rem : Nat) {n : Nat} (carryWire : Fin n),
      n + 3 * rem ≤ 4 * w + 6 →
      (encodeTree (rippleIncTree (obsCount := obsCount) two w rem carryWire)).length ≤
        rem * (48 * w + 100) + 6
  | 0, _, _, _ => by
    simp only [rippleIncTree, encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte,
      encodeNatBits_zero, List.length_cons, List.length_nil, Nat.zero_mul, Nat.zero_add]
    omega
  | rem + 1, n, carryWire, hBound => by
    unfold rippleIncTree
    by_cases hIdx : w - (rem + 1) < w
    · rw [dite_eq_left hIdx]
      have ih := rippleIncTree_encode_le obsCount two w rem (Fin.last (n + 2)) (by omega)
      have hAddr : (encodeNatBits (w + 1 + (w - (rem + 1)))).length ≤ 4 * w + 3 :=
        (encodeNatBits_length_le_linear _).trans (by omega)
      have hN : (encodeNatBits n).length ≤ 8 * w + 13 :=
        (encodeNatBits_length_le_linear n).trans (by omega)
      have hN1 : (encodeNatBits (n + 1)).length ≤ 8 * w + 13 :=
        (encodeNatBits_length_le_linear (n + 1)).trans (by omega)
      have hCW : (encodeNatBits carryWire.val).length ≤ 8 * w + 13 :=
        (encodeNatBits_length_le_linear carryWire.val).trans (by have := carryWire.isLt; omega)
      have hMul : (rem + 1) * (48 * w + 100) = rem * (48 * w + 100) + (48 * w + 100) := by
        rw [Nat.add_mul, Nat.one_mul]
      simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc]
      rw [hMul]
      omega
    · rw [dite_eq_right hIdx]
      simp only [encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte,
        encodeNatBits_zero, List.length_cons, List.length_nil]
      omega

def hitCodeDoorsEndStep {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (w n : Nat) :
    MemoryCircuitTree iface obsCount (2 * w + 1) n :=
  .const false <|
    resetThermTree w w (Fin.last n) <|
      .readMem ⟨w, by omega⟩ <|
        .probeObs hitIdx <|
          .gate2 Gate2Op.or (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) <|
            .writeMem ⟨w, by omega⟩ (Fin.last (n + 3)) <|
              .branch (Fin.last (n + 3))
                (.const true <| rippleIncTree two w w (Fin.last (n + 4)))
                (.halt (workBitAct two false))

def hitCodeDoorsScanTree {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (w : Nat) :
    (rem : Nat) → {n : Nat} → MemoryCircuitTree iface obsCount (2 * w + 1) n
  | 0, n => hitCodeDoorsEndStep two hitIdx w n
  | rem + 1, n =>
    if hIdx : w - (rem + 1) < w then
      let j := w - (rem + 1)
      .readMem ⟨j, by omega⟩ <|
        .branch (Fin.last n)
          (.const true <|
            .writeMem ⟨j, by omega⟩ (Fin.last (n + 1)) <|
              .readMem ⟨w + 1 + j, by omega⟩ <|
                .branch (Fin.last (n + 2))
                  (.halt (workBitAct two false))
                  (.halt (workBitAct two true)))
          (hitCodeDoorsScanTree two hitIdx w rem (n := n + 1))
    else
      hitCodeDoorsEndStep two hitIdx w n

def hitCodeDoorsLearnerCode {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (w : Nat) :
    StoredCircuitCode iface obsCount where
  memBits := 2 * w + 1
  program := hitCodeDoorsScanTree two hitIdx w w

private theorem hitCodeDoorsEndStep_eval {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat)
    {n : Nat} (env : Fin n → Bool) (percept : PolyPercept iface) (locked : Bool) (cand : Nat) :
    (hitCodeDoorsEndStep two hitIdx w n).eval read percept env (learnerMem w w locked cand) =
      (workBitAct two false,
        learnerMem w 0 (locked || read percept hitIdx)
          (if locked || read percept hitIdx then cand else cand + 1)) := by
  unfold hitCodeDoorsEndStep
  simp only [MemoryCircuitTree.eval]
  rw [resetThermTree_eval read percept w w (snocWire env false) (Fin.last n) _
    (learnerMem w w locked cand) (snocWire_last_ta env false) le_rfl]
  have hReset : (fun i : Fin (2 * w + 1) =>
      if i.val < w then false else learnerMem w w locked cand i) =
      learnerMem w 0 locked cand := by
    funext i
    unfold learnerMem
    by_cases hW : i.val < w <;> simp [hW]
  rw [hReset]
  have hReadLock : learnerMem w 0 locked cand ⟨w, by omega⟩ = locked := by
    simp [learnerMem]
  simp only [MemoryCircuitTree.eval, snocWire_last_ta, snocWire_castSucc_ta, hReadLock,
    gate2Op_or_apply]
  have hWriteLock :
      updateBit (learnerMem w 0 locked cand) ⟨w, by omega⟩ (locked || read percept hitIdx) =
        learnerMem w 0 (locked || read percept hitIdx) cand := by
    funext i
    unfold updateBit learnerMem
    by_cases hEq : i = ⟨w, by omega⟩
    · subst hEq; simp
    · have hNe : i.val ≠ w := fun eq => hEq (Fin.ext eq)
      simp [hEq, hNe]
  rw [hWriteLock]
  cases hNew : (locked || read percept hitIdx)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rippleIncTree_eval two read percept w w _ (Fin.last (n + 4))
      (learnerMem w 0 false cand) cand le_rfl (fun i _ => by
        unfold learnerMem
        have hNotLt : ¬ w + 1 + i.val < w := by omega
        have hNe : w + 1 + i.val ≠ w := by omega
        simp [hNotLt, hNe])]
    simp only [snocWire_last_ta, ↓reduceIte, Nat.sub_self, Nat.pow_zero]
    congr 1
    funext a
    unfold learnerMem
    by_cases hW : a.val < w
    · have hNotHi : ¬ w + 1 + 0 ≤ a.val := by omega
      simp [hW, hNotHi]
    · by_cases hEq : a.val = w
      · simp [hEq]
      · have hHi : w + 1 + 0 ≤ a.val := by omega
        simp [hW, hEq, hHi]
  · simp only [↓reduceIte]

private theorem hitCodeDoorsScanTree_eval_lt {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat)
    (percept : PolyPercept iface) (locked : Bool) (cand : Nat) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (p : Nat),
      rem ≤ w → w - rem ≤ p → p < w →
      (hitCodeDoorsScanTree two hitIdx w rem (n := n)).eval read percept env
          (learnerMem w p locked cand) =
        (workBitAct two (cand.testBit p), learnerMem w (p + 1) locked cand)
  | 0, _, _, p, _, hGe, hLt => by omega
  | rem + 1, n, env, p, hRemLe, hGe, hLt => by
    have hIdx : w - (rem + 1) < w := by omega
    unfold hitCodeDoorsScanTree
    rw [dite_eq_left hIdx]
    have hReadJ : learnerMem w p locked cand ⟨w - (rem + 1), by omega⟩ =
        decide (w - (rem + 1) < p) := by
      simp [learnerMem, hIdx]
    simp only [MemoryCircuitTree.eval, snocWire_last_ta, hReadJ]
    by_cases hEq : w - (rem + 1) = p
    · have hNotLt : ¬ w - (rem + 1) < p := by omega
      have hFin : (⟨w - (rem + 1), by omega⟩ : Fin (2 * w + 1)) = ⟨p, by omega⟩ := Fin.ext hEq
      have hFin2 : (⟨w + 1 + (w - (rem + 1)), by omega⟩ : Fin (2 * w + 1)) =
          ⟨w + 1 + p, by omega⟩ := Fin.ext (by dsimp only; omega)
      simp only [hNotLt, decide_false, Bool.false_eq_true, ↓reduceIte, hFin, hFin2]
      have hUpd : updateBit (learnerMem w p locked cand) ⟨p, by omega⟩ true =
          learnerMem w (p + 1) locked cand := by
        funext i
        unfold updateBit learnerMem
        by_cases hI : i = ⟨p, by omega⟩
        · subst hI; simp [hLt]
        · have hNe : i.val ≠ p := fun eq => hI (Fin.ext eq)
          by_cases hW : i.val < w
          · have hIff : i.val < p + 1 ↔ i.val < p := by omega
            simp [hI, hW, hIff]
          · simp [hI, hW]
      rw [hUpd]
      have hBit : learnerMem w (p + 1) locked cand ⟨w + 1 + p, by omega⟩ = cand.testBit p := by
        unfold learnerMem
        have hNotLt : ¬ w + 1 + p < w := by omega
        have hNe : w + 1 + p ≠ w := by omega
        have hSub : w + 1 + p - (w + 1) = p := by omega
        simp [hNotLt, hNe, hSub]
      rw [hBit]
      cases cand.testBit p <;> rfl
    · have hJLt : w - (rem + 1) < p := by omega
      simp only [hJLt, decide_true, ↓reduceIte]
      exact hitCodeDoorsScanTree_eval_lt two read hitIdx w percept locked cand rem _ p
        (by omega) (by omega) hLt

private theorem hitCodeDoorsScanTree_eval_end {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat)
    (percept : PolyPercept iface) (locked : Bool) (cand : Nat) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool),
      rem ≤ w →
      (hitCodeDoorsScanTree two hitIdx w rem (n := n)).eval read percept env
          (learnerMem w w locked cand) =
        (workBitAct two false,
          learnerMem w 0 (locked || read percept hitIdx)
            (if locked || read percept hitIdx then cand else cand + 1))
  | 0, _, env, _ => hitCodeDoorsEndStep_eval two read hitIdx w env percept locked cand
  | rem + 1, n, env, hRemLe => by
    have hIdx : w - (rem + 1) < w := by omega
    unfold hitCodeDoorsScanTree
    rw [dite_eq_left hIdx]
    have hReadJ : learnerMem w w locked cand ⟨w - (rem + 1), by omega⟩ = true := by
      simp [learnerMem, hIdx]
    simp only [MemoryCircuitTree.eval, snocWire_last_ta, hReadJ, ↓reduceIte]
    exact hitCodeDoorsScanTree_eval_end two read hitIdx w percept locked cand rem _ (by omega)

theorem hitCodeDoorsLearnerCode_step_phase_lt {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat)
    (percept : PolyPercept iface) (hAll : percept.available = ActionMask.all iface.maxActions)
    (p : Nat) (hp : p < w) (locked : Bool) (cand : Nat) :
    ((hitCodeDoorsLearnerCode two hitIdx w).toCostedPolyAgent read).agent.act
        (learnerMem w p locked cand) percept =
      (workBitAct two (cand.testBit p), learnerMem w (p + 1) locked cand) := by
  change (legalizeAction percept.available
      ((hitCodeDoorsScanTree two hitIdx w w (n := 0)).eval read percept Fin.elim0
        (learnerMem w p locked cand)).1,
    ((hitCodeDoorsScanTree two hitIdx w w (n := 0)).eval read percept Fin.elim0
      (learnerMem w p locked cand)).2) = _
  rw [hitCodeDoorsScanTree_eval_lt two read hitIdx w percept locked cand w Fin.elim0 p
    le_rfl (by omega) hp, hAll, legalizeAction_all_ta]

theorem hitCodeDoorsLearnerCode_step_phase_end {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat)
    (percept : PolyPercept iface) (hAll : percept.available = ActionMask.all iface.maxActions)
    (locked : Bool) (cand : Nat) :
    ((hitCodeDoorsLearnerCode two hitIdx w).toCostedPolyAgent read).agent.act
        (learnerMem w w locked cand) percept =
      (workBitAct two false,
        learnerMem w 0 (locked || read percept hitIdx)
          (if locked || read percept hitIdx then cand else cand + 1)) := by
  change (legalizeAction percept.available
      ((hitCodeDoorsScanTree two hitIdx w w (n := 0)).eval read percept Fin.elim0
        (learnerMem w w locked cand)).1,
    ((hitCodeDoorsScanTree two hitIdx w w (n := 0)).eval read percept Fin.elim0
      (learnerMem w w locked cand)).2) = _
  rw [hitCodeDoorsScanTree_eval_end two read hitIdx w percept locked cand w Fin.elim0 le_rfl,
    hAll, legalizeAction_all_ta]

private theorem hitCodeDoorsEndStep_ops_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat)
    {n : Nat} (env : Fin n → Bool) (percept : PolyPercept iface) (mem : Fin (2 * w + 1) → Bool) :
    (hitCodeDoorsEndStep two hitIdx w n).ops read percept env mem ≤ 5 * w + 7 := by
  unfold hitCodeDoorsEndStep
  simp only [MemoryCircuitTree.ops]
  rw [resetThermTree_ops read percept w w (snocWire env false) (Fin.last n) _ mem
    (snocWire_last_ta env false) le_rfl]
  have hNotLt : ¬ w < w := Nat.lt_irrefl w
  simp only [MemoryCircuitTree.ops, hNotLt, ↓reduceIte]
  split
  · omega
  · let m0 : Fin (2 * w + 1) → Bool := fun i => if i.val < w then false else mem i
    let e1 := snocWire (snocWire env false) (mem ⟨w, by omega⟩)
    let e2 := snocWire e1 (read percept hitIdx)
    let e3 := snocWire e2
      (Gate2Op.or.apply (e2 (Fin.last (n + 1)).castSucc) (e2 (Fin.last (n + 2))))
    let m1 := updateBit m0 ⟨w, by omega⟩ (e3 (Fin.last (n + 3)))
    have hR := rippleIncTree_ops_le two read percept w w (snocWire e3 true) (Fin.last (n + 4)) m1
    change (w + (((rippleIncTree two w w (Fin.last (n + 4))).ops read percept
      (snocWire e3 true) m1 + 1) + 1 + 1 + 1 + 1 + 1)) + 1 ≤ 5 * w + 7
    omega

private theorem hitCodeDoorsScanTree_ops_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat)
    (percept : PolyPercept iface) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (mem : Fin (2 * w + 1) → Bool),
      (hitCodeDoorsScanTree two hitIdx w rem (n := n)).ops read percept env mem ≤
        2 * rem + 5 * w + 7
  | 0, _, env, mem => by
    unfold hitCodeDoorsScanTree
    have hE := hitCodeDoorsEndStep_ops_le two read hitIdx w env percept mem
    omega
  | rem + 1, n, env, mem => by
    unfold hitCodeDoorsScanTree
    by_cases hIdx : w - (rem + 1) < w
    · rw [dite_eq_left hIdx]
      simp only [MemoryCircuitTree.ops]
      split
      · have ih := hitCodeDoorsScanTree_ops_le two read hitIdx w percept rem
          (snocWire env (mem ⟨w - (rem + 1), by omega⟩)) mem
        omega
      · split <;> omega
    · rw [dite_eq_right hIdx]
      have hE := hitCodeDoorsEndStep_ops_le two read hitIdx w env percept mem
      omega

theorem hitCodeDoorsLearnerCode_workWithin {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) (w : Nat) :
    WorkWithin ((hitCodeDoorsLearnerCode two hitIdx w).toCostedPolyAgent read)
      (7 * w + iface.maxActions.word.toNat + 8) := by
  refine ((hitCodeDoorsLearnerCode two hitIdx w).workWithin_iff read _).mpr fun mem percept => ?_
  have hOps := hitCodeDoorsScanTree_ops_le two read hitIdx w percept w Fin.elim0 mem
  have hLeg := legalizeReads_le_succ percept.available
    ((hitCodeDoorsLearnerCode two hitIdx w).program.eval read percept Fin.elim0 mem).1
  exact (Nat.add_le_add hOps hLeg).trans (by omega)

private theorem hitCodeDoorsEndStep_encode_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (w n : Nat) (hn : n ≤ w) :
    (encodeTree (hitCodeDoorsEndStep two hitIdx w n)).length ≤
      w * (52 * w + 118) + 2 * hitIdx.val + 90 := by
  unfold hitCodeDoorsEndStep
  have hReset := resetThermTree_encode_le w w (Fin.last n)
    (.readMem ⟨w, by omega⟩ <|
      .probeObs hitIdx <|
        .gate2 Gate2Op.or (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) <|
          .writeMem ⟨w, by omega⟩ (Fin.last (n + 3)) <|
            .branch (Fin.last (n + 3))
              (.const true <| rippleIncTree two w w (Fin.last (n + 4)))
              (.halt (workBitAct two false)))
    (by simp [hn]) le_rfl
  have hRip := rippleIncTree_encode_le obsCount two w w (Fin.last (n + 4)) (by omega)
  have hW : (encodeNatBits w).length ≤ 2 * w + 1 := encodeNatBits_length_le_linear w
  have hHit : (encodeNatBits hitIdx.val).length ≤ 2 * hitIdx.val + 1 :=
    encodeNatBits_length_le_linear hitIdx.val
  have hN1 : (encodeNatBits (n + 1)).length ≤ 2 * w + 3 :=
    (encodeNatBits_length_le_linear (n + 1)).trans (by omega)
  have hN2 : (encodeNatBits (n + 2)).length ≤ 2 * w + 5 :=
    (encodeNatBits_length_le_linear (n + 2)).trans (by omega)
  have hN3 : (encodeNatBits (n + 3)).length ≤ 2 * w + 7 :=
    (encodeNatBits_length_le_linear (n + 3)).trans (by omega)
  have hMul : w * (52 * w + 118) = w * (4 * w + 6) + w * (48 * w + 100) + 12 * w := by
    have h1 : w * (4 * w + 6) + w * (48 * w + 100) = w * (52 * w + 106) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [h1]
    have h2 : 12 * w = w * 12 := Nat.mul_comm 12 w
    rw [h2, ← Nat.mul_add]
  have hCont : (encodeTree (.readMem ⟨w, by omega⟩ <|
      .probeObs hitIdx <|
        .gate2 Gate2Op.or (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) <|
          .writeMem ⟨w, by omega⟩ (Fin.last (n + 3)) <|
            .branch (Fin.last (n + 3))
              (.const true <| rippleIncTree two w w (Fin.last (n + 4)))
              (.halt (workBitAct two false)))).length ≤
      w * (48 * w + 100) + 2 * hitIdx.val + 76 + 12 * w := by
    simp only [encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte, encodeNatBits_zero,
      List.length_cons, List.length_append, List.length_nil, Fin.val_last, Fin.val_castSucc]
    omega
  simp only [encodeTree, List.length_cons]
  have hBase : (encodeTree (resetThermTree w w (Fin.last n) _)).length ≤
      w * (4 * w + 6) + (w * (48 * w + 100) + 2 * hitIdx.val + 76 + 12 * w) :=
    hReset.trans (Nat.add_le_add_left hCont _)
  omega

private theorem hitCodeDoorsScanTree_encode_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (w : Nat) :
    ∀ (rem n : Nat), n + rem = w →
      (encodeTree (hitCodeDoorsScanTree two hitIdx w rem (n := n))).length ≤
        rem * (16 * w + 50) + (w * (52 * w + 118) + 2 * hitIdx.val + 90)
  | 0, n, hEq => by
    simp only [hitCodeDoorsScanTree, Nat.zero_mul, Nat.zero_add]
    exact hitCodeDoorsEndStep_encode_le two hitIdx w n (by omega)
  | rem + 1, n, hEq => by
    have hIdx : w - (rem + 1) < w := by omega
    unfold hitCodeDoorsScanTree
    rw [dite_eq_left hIdx]
    have ih := hitCodeDoorsScanTree_encode_le two hitIdx w rem (n + 1) (by omega)
    have hJ : (encodeNatBits (w - (rem + 1))).length ≤ 2 * w + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hAddr : (encodeNatBits (w + 1 + (w - (rem + 1)))).length ≤ 4 * w + 3 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hN : (encodeNatBits n).length ≤ 2 * w + 1 :=
      (encodeNatBits_length_le_linear n).trans (by omega)
    have hN1 : (encodeNatBits (n + 1)).length ≤ 2 * w + 3 :=
      (encodeNatBits_length_le_linear (n + 1)).trans (by omega)
    have hN2 : (encodeNatBits (n + 2)).length ≤ 2 * w + 5 :=
      (encodeNatBits_length_le_linear (n + 2)).trans (by omega)
    have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
    have hMul : (rem + 1) * (16 * w + 50) = rem * (16 * w + 50) + (16 * w + 50) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte, encodeNatBits_zero,
      List.length_cons, List.length_append, List.length_nil, Fin.val_last]
    rw [hMul]
    omega

def hitCodeDoorsCodeBitsBoundFull (hitIdxVal w : Nat) : Nat :=
  w * (68 * w + 182) + 2 * hitIdxVal + 100

theorem hitCodeDoorsLearnerCode_codeBits_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) (w : Nat) :
    (hitCodeDoorsLearnerCode two hitIdx w).codeBits ≤
      hitCodeDoorsCodeBitsBoundFull hitIdx.val w := by
  unfold StoredCircuitCode.codeBits encodeStoredCode hitCodeDoorsLearnerCode
    hitCodeDoorsCodeBitsBoundFull
  simp only [List.length_append]
  have hMem : (encodeNatBits (2 * w + 1)).length ≤ 4 * w + 3 :=
    (encodeNatBits_length_le_linear (2 * w + 1)).trans (by omega)
  have hTree := hitCodeDoorsScanTree_encode_le two hitIdx w w 0 (Nat.zero_add w)
  have hMul : w * (68 * w + 182) = w * (16 * w + 50) + w * (52 * w + 118) + 14 * w := by
    have h1 : w * (16 * w + 50) + w * (52 * w + 118) = w * (68 * w + 168) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [h1]
    have h2 : 14 * w = w * 14 := Nat.mul_comm 14 w
    rw [h2, ← Nat.mul_add]
  omega

def codeDoorsKernelIface : Features.Interface where
  symbols := ⟨1, by decide, by decide⟩
  signals := []
  actions := ⟨2, by decide⟩
  words := 0
  feedback := 0
  timing := .synchronized

def codeDoorsQuietFrame : Features.Frame codeDoorsKernelIface where
  words := []
  bounded := Nat.le_refl 0
  clear _ h := nomatch h
  symbols := #v[0]
  signals := .nil
  potentials := Vector.replicate Acorn.FeatureConstants.skillCount false
  achieved := false

def codeDoorsQuietPercept : Features.Percept codeDoorsKernelIface where
  frame := codeDoorsQuietFrame
  reward := .zero

def codeDoorsHitPercept : Features.Percept codeDoorsKernelIface where
  frame := codeDoorsQuietFrame
  reward := ⟨0x3f800000⟩

def rewardHitProbe (fixed : Features.Interface) :
    PolyPercept (PolyInterface.ofFixed fixed) → Fin 1 → Bool :=
  fun percept _ => decide (percept.reward = ⟨0x3f800000⟩)

theorem rewardHitProbe_quiet :
    rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed codeDoorsQuietPercept) 0 = false := by
  decide

theorem rewardHitProbe_hit :
    rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed codeDoorsHitPercept) 0 = true := by
  decide

theorem rewardHitProbe_maskIndependent (fixed : Features.Interface) :
    MaskIndependentProbe (rewardHitProbe fixed) :=
  fun _ _ _ hRew _ _ => by unfold rewardHitProbe; rw [hRew]

theorem codeDoors_storedCircuit_beyondCapacity
    (fixed : Features.Interface) (two : 2 ≤ fixed.actions.word.toNat)
    (shown : Features.Percept fixed) {obsCount : Nat}
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (bits C W cycle : Nat) (hBits : 1 ≤ bits)
    (code : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount)
    (hFits : StoredCodeWithin read ⟨bits, C, W⟩ code) :
    ∃ assignment : Fin (bits + 2) → Fin (2 ^ (bits + 4)),
      ¬ ∀ slot, SolvesSlot (codeDoors fixed shown (bits + 4))
        (codeDoorsGoals shown (bits + 4)) (bits + 4) (bits + 1) assignment
        (code.toCostedPolyAgent read).toKernel.agent cycle slot := by
  have hBeyond := (codeDoors_beyondCapacityFamily two shown).beyond bits hBits
  obtain ⟨assignment, _, hFail⟩ :=
    hBeyond.toBeyondCapacity.unsolved (code.toCostedPolyAgent read).toKernel.agent
      hFits.toKernel_memoryWithin cycle
  exact ⟨assignment, hFail⟩

def hitCodeDoors_concealed10 (fixed : Features.Interface) (two : 2 ≤ fixed.actions.word.toNat)
    (quiet hit : Features.Percept fixed) (w : Nat) (hw : 4 ≤ w) :
    ConcealedClass10 (hitCodeDoors quiet hit w) (hitCodeDoorsGoals quiet hit w) w 1 where
  reference := codeWorld fixed quiet
  origin := (0, 0)
  conceals := hitCodeDoors_conceals quiet hit (by omega)
  covered := hitCodeDoors_covered quiet hit w
  feasible := hitCodeDoors_feasible two quiet hit (by omega)
  members := Finset.univ
  distinct := hitCodeDoors_distinct two quiet hit (by omega)
  large := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h16 : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  smallShare := by
    refine ⟨by decide, ?_, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_pos (by decide)
    · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one]
      have h16 : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      unfold defaultShareDenom
      omega

def hitCodeDoors_feasibleBeyondCapacity (fixed : Features.Interface)
    (two : 2 ≤ fixed.actions.word.toNat) (quiet hit : Features.Percept fixed) (bits : Nat) :
    FeasibleBeyondCapacity (hitCodeDoors quiet hit (bits + 4))
      (hitCodeDoorsGoals quiet hit (bits + 4)) (bits + 4) 0 bits 1 where
  reference := codeWorld fixed quiet
  origin := (0, 0)
  conceals := hitCodeDoors_conceals quiet hit (by omega)
  cover := 1
  covered := hitCodeDoors_covered quiet hit (bits + 4)
  members := Finset.univ
  distinct := hitCodeDoors_distinct two quiet hit (by omega)
  beyond := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.pow_one, Nat.pow_one, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  feasible := fun target _ => hitCodeDoors_feasible two quiet hit (by omega) target

noncomputable def hitCodeDoorsSolvedScore {fixed : Features.Interface}
    (quiet hit : Features.Percept fixed) (w cycle : Nat) (agent : Agent fixed) : Nat := by
  classical
  exact (Finset.univ.filter fun target : Fin (2 ^ w) =>
    SolvesSlot (hitCodeDoors quiet hit w) (hitCodeDoorsGoals quiet hit w) w 0
      (fun _ => target) agent cycle 0).card

theorem hitCodeDoorsSolvedScore_le_of_memoryWithin {fixed : Features.Interface}
    (two : 2 ≤ fixed.actions.word.toNat) (quiet hit : Features.Percept fixed)
    (bits cycle : Nat) (agent : Agent fixed) (hMem : MemoryWithin agent bits) :
    hitCodeDoorsSolvedScore quiet hit (bits + 4) cycle agent ≤ 2 ^ bits := by
  classical
  let fbc := hitCodeDoors_feasibleBeyondCapacity fixed two quiet hit bits
  let S : Finset (Fin 1 → Fin (2 ^ (bits + 4))) :=
    Finset.univ.filter fun assign =>
      ∀ slot : Fin 1, SolvesSlot (hitCodeDoors quiet hit (bits + 4))
        (hitCodeDoorsGoals quiet hit (bits + 4)) (bits + 4) 0 assign agent cycle slot
  have hBound := (fbc.toBeyondCapacity.solved_bound agent hMem cycle S
    (fun assign hA => (Finset.mem_filter.mp hA).2)).1
  have hCardEq : hitCodeDoorsSolvedScore quiet hit (bits + 4) cycle agent = S.card := by
    unfold hitCodeDoorsSolvedScore
    let emb : Fin (2 ^ (bits + 4)) → (Fin 1 → Fin (2 ^ (bits + 4))) := fun target _ => target
    have hInj : Function.Injective emb := fun a b hEq => congrFun hEq 0
    have hImg : (Finset.univ.filter fun target : Fin (2 ^ (bits + 4)) =>
        SolvesSlot (hitCodeDoors quiet hit (bits + 4)) (hitCodeDoorsGoals quiet hit (bits + 4))
          (bits + 4) 0 (fun _ => target) agent cycle 0).image emb = S := by
      ext assign
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨target, hSol, rfl⟩ slot
        have hS0 : slot = 0 := Fin.ext (by omega)
        subst hS0
        exact hSol
      · intro hAll
        refine ⟨assign 0, ?_, ?_⟩
        · have hEqA : (fun _ : Fin 1 => assign 0) = assign := funext fun s => by
            have hS0 : s = 0 := Fin.ext (by omega)
            rw [hS0]
          rw [hEqA]
          exact hAll 0
        · funext s
          have hS0 : s = 0 := Fin.ext (by omega)
          rw [hS0]
    rw [← hImg, Finset.card_image_of_injective _ hInj]
  rw [hCardEq]
  simpa [fbc, hitCodeDoors_feasibleBeyondCapacity] using hBound

private theorem hitCodeDoorsLearner_visit {fixed : Features.Interface}
    (two : 2 ≤ fixed.actions.word.toNat) (quiet hit : Features.Percept fixed)
    {obsCount : Nat} (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (w : Nat) (target : Fin (2 ^ w)) (locked : Bool) (cand : Nat) :
    let agent := ((hitCodeDoorsLearnerCode (iface := PolyInterface.ofFixed fixed)
      two hitIdx w).toCostedPolyAgent read).toKernel.agent
    (∀ step : Nat, step ≤ w →
      loop (hitCodeWorld quiet hit w target) (agent.resume (learnerMem w 0 locked cand))
        (0, 0) step =
      ((step, cand % 2 ^ step), learnerMem w step locked cand)) ∧
    visitEnd agent (hitCodeDoors quiet hit w) (learnerMem w 0 locked cand) target w =
      learnerMem w 0 (locked || decide (cand % 2 ^ w = target.val))
        (if locked || decide (cand % 2 ^ w = target.val) then cand else cand + 1) := by
  let agent := ((hitCodeDoorsLearnerCode (iface := PolyInterface.ofFixed fixed)
    two hitIdx w).toCostedPolyAgent read).toKernel.agent
  have hLoop : ∀ step : Nat, step ≤ w →
      loop (hitCodeWorld quiet hit w target) (agent.resume (learnerMem w 0 locked cand))
        (0, 0) step =
      ((step, cand % 2 ^ step), learnerMem w step locked cand) := by
    intro step
    induction step with
    | zero =>
      intro _
      simp only [Nat.pow_zero, Nat.mod_one]
      rfl
    | succ s ih =>
      intro hs
      have hPrev := ih (Nat.le_of_succ_le hs)
      have hSLt : s < w := by omega
      change interact (hitCodeWorld quiet hit w target)
        (agent.resume (learnerMem w 0 locked cand)) _ = _
      rw [hPrev]
      unfold interact
      have hPer : (hitCodeWorld quiet hit w target).percept (s, cand % 2 ^ s) = quiet := by
        dsimp only [hitCodeWorld]
        exact ite_eq_right (fun ⟨hEq, _⟩ => Nat.ne_of_lt hSLt hEq)
      rw [hPer]
      have hAct : agent.act (learnerMem w s locked cand) quiet =
          (workBitAct (iface := PolyInterface.ofFixed fixed) two (cand.testBit s),
            learnerMem w (s + 1) locked cand) :=
        hitCodeDoorsLearnerCode_step_phase_lt (iface := PolyInterface.ofFixed fixed)
          two read hitIdx w (PolyPercept.ofFixed quiet) rfl s hSLt locked cand
      change ((hitCodeWorld quiet hit w target).step (s, cand % 2 ^ s)
          (agent.act (learnerMem w s locked cand) quiet).1,
        (agent.act (learnerMem w s locked cand) quiet).2) = _
      rw [hAct]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      dsimp only [hitCodeWorld]
      have hMod : cand % 2 ^ (s + 1) =
          cand % 2 ^ s + (if cand.testBit s then 2 ^ s else 0) := by
        have hBit : cand.testBit s = decide (cand / 2 ^ s % 2 = 1) :=
          Nat.testBit_eq_decide_div_mod_eq
        have hDivMod : cand % 2 ^ (s + 1) = cand % 2 ^ s + 2 ^ s * (cand / 2 ^ s % 2) :=
          Nat.mod_pow_succ (x := cand) (b := 2) (k := s)
        rw [hDivMod, hBit]
        have hMod2 : cand / 2 ^ s % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : cand / 2 ^ s % 2 = 1
        · simp [h1, Nat.add_comm]
        · have h0 : cand / 2 ^ s % 2 = 0 := by omega
          simp [h0]
      cases hTB : cand.testBit s
      · simp only [workBitAct, Bool.false_eq_true, ↓reduceIte]
        rw [hMod, hTB]
        simp
      · simp only [workBitAct, ↓reduceIte]
        rw [hMod, hTB]
        simp
  refine ⟨hLoop, ?_⟩
  unfold visitEnd memoryAt perceptAt stateAt
  rw [hLoop w le_rfl]
  have hPerW : (hitCodeWorld quiet hit w target).percept (w, cand % 2 ^ w) =
      if cand % 2 ^ w = target.val then hit else quiet := by
    dsimp only [hitCodeWorld]
    simp
  rw [hPerW]
  have hEnd := hitCodeDoorsLearnerCode_step_phase_end (iface := PolyInterface.ofFixed fixed)
    two read hitIdx w
    (PolyPercept.ofFixed (if cand % 2 ^ w = target.val then hit else quiet)) rfl locked cand
  have hReadW : read (PolyPercept.ofFixed (if cand % 2 ^ w = target.val then hit else quiet))
      hitIdx = decide (cand % 2 ^ w = target.val) := by
    by_cases hEq : cand % 2 ^ w = target.val
    · simp [hEq, hHit]
    · simp [hEq, hQuiet]
  change (((hitCodeDoorsLearnerCode (iface := PolyInterface.ofFixed fixed)
    two hitIdx w).toCostedPolyAgent read).agent.act (learnerMem w w locked cand)
    (PolyPercept.ofFixed (if cand % 2 ^ w = target.val then hit else quiet))).2 = _
  rw [hEnd, hReadW]

theorem hitCodeDoorsLearner_solves_all {fixed : Features.Interface}
    (two : 2 ≤ fixed.actions.word.toNat) (quiet hit : Features.Percept fixed)
    {obsCount : Nat} (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    {w : Nat} (hw : 1 ≤ w) :
    hitCodeDoorsSolvedScore quiet hit w (2 ^ w)
      ((hitCodeDoorsLearnerCode (iface := PolyInterface.ofFixed fixed)
        two hitIdx w).toCostedPolyAgent read).toKernel.agent = 2 ^ w := by
  classical
  let agent := ((hitCodeDoorsLearnerCode (iface := PolyInterface.ofFixed fixed)
    two hitIdx w).toCostedPolyAgent read).toKernel.agent
  have hCycleMem : ∀ (target : Fin (2 ^ w)) (c : Nat),
      memoryAt (campaign (hitCodeDoors quiet hit w) w 0 (fun _ => target)) agent
        (campaignStart (hitCodeDoors quiet hit w) w 0 (fun _ => target)) (c * (w + 1)) =
      learnerMem w 0 (decide (target.val < c)) (min c target.val) := by
    intro target c
    induction c with
    | zero =>
      simp only [Nat.zero_mul, memoryAt, loop, Nat.not_lt_zero, decide_false, Nat.zero_min]
      exact (learnerMem_initial w).symm
    | succ c ih =>
      rw [Nat.add_mul, Nat.one_mul]
      have hSplit : memoryAt (campaign (hitCodeDoors quiet hit w) w 0 (fun _ => target)) agent
          (campaignStart (hitCodeDoors quiet hit w) w 0 (fun _ => target))
          (c * (w + 1) + (w + 1)) =
        (loop (campaign (hitCodeDoors quiet hit w) w 0 (fun _ => target))
          (agent.resume (memoryAt (campaign (hitCodeDoors quiet hit w) w 0 (fun _ => target)) agent
            (campaignStart (hitCodeDoors quiet hit w) w 0 (fun _ => target)) (c * (w + 1))))
          (stateAt (campaign (hitCodeDoors quiet hit w) w 0 (fun _ => target)) agent
            (campaignStart (hitCodeDoors quiet hit w) w 0 (fun _ => target)) (c * (w + 1)))
          (w + 1)).2 := by
        unfold memoryAt
        rw [loop_add]
        rfl
      rw [hSplit, ih, campaign_period]
      have hRet := congrArg Prod.snd (campaign_return (family := hitCodeDoors quiet hit w)
        (length := w) (slots := 0) (assignment := fun _ => target) agent
        ⟨c % 1, Nat.mod_lt _ (by decide)⟩
        (learnerMem w 0 (decide (target.val < c)) (min c target.val)))
      rw [hRet]
      have hV := (hitCodeDoorsLearner_visit two quiet hit read hitIdx hQuiet hHit w target
        (decide (target.val < c)) (min c target.val)).2
      change visitEnd agent (hitCodeDoors quiet hit w)
        (learnerMem w 0 (decide (target.val < c)) (min c target.val)) target w = _
      rw [hV]
      have hModMin : min c target.val % 2 ^ w = min c target.val :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right c target.val) target.isLt)
      rw [hModMin]
      by_cases hLt : c < target.val
      · have hNot1 : ¬ target.val < c := by omega
        have hMin1 : min c target.val = c := Nat.min_eq_left (Nat.le_of_lt hLt)
        have hNe : c ≠ target.val := by omega
        have hNot2 : ¬ target.val < c + 1 := by omega
        have hMin2 : min (c + 1) target.val = c + 1 := Nat.min_eq_left hLt
        rw [hMin1, hMin2, decide_eq_false hNot1, decide_eq_false hNe, decide_eq_false hNot2]
        rfl
      · by_cases hEq : c = target.val
        · have hNot1 : ¬ target.val < c := by omega
          have hSucc : target.val < c + 1 := by omega
          have hMin1 : min c target.val = target.val := by rw [hEq]; exact Nat.min_self _
          have hMin2 : min (c + 1) target.val = target.val := Nat.min_eq_right (by omega)
          rw [hMin1, hMin2, decide_eq_false hNot1, decide_eq_true rfl, decide_eq_true hSucc]
          rfl
        · have hGt : target.val < c := by omega
          have hGt2 : target.val < c + 1 := by omega
          have hMin1 : min c target.val = target.val := Nat.min_eq_right (by omega)
          have hMin2 : min (c + 1) target.val = target.val := Nat.min_eq_right (by omega)
          rw [hMin1, hMin2, decide_eq_true hGt, decide_eq_true hGt2]
          rfl
  have hAll : ∀ target : Fin (2 ^ w),
      SolvesSlot (hitCodeDoors quiet hit w) (hitCodeDoorsGoals quiet hit w) w 0
        (fun _ => target) agent (2 ^ w) 0 := by
    intro target
    refine ⟨w, hw, le_rfl, ?_⟩
    dsimp only
    have hTime : campaignTime w 0 (2 ^ w) 0 = 2 ^ w * (w + 1) := by
      unfold campaignTime
      simp
    rw [hTime, stateAt_add, campaign_period, hCycleMem target (2 ^ w)]
    have hSlot0 : (⟨2 ^ w % 1, Nat.mod_lt _ (by decide)⟩ : Fin 1) = 0 := Fin.ext (Nat.mod_one _)
    rw [hSlot0]
    have hMinT : min (2 ^ w) target.val = target.val := Nat.min_eq_right (Nat.le_of_lt target.isLt)
    rw [hMinT]
    have hCamp : stateAt (campaign (hitCodeDoors quiet hit w) w 0 (fun _ => target))
        (agent.resume (learnerMem w 0 (decide (target.val < 2 ^ w)) target.val))
        (slotStart (hitCodeDoors quiet hit w) w 0 (fun _ => target) 0) w =
        ⟨0, (loop (hitCodeWorld quiet hit w target)
          (agent.resume (learnerMem w 0 (decide (target.val < 2 ^ w)) target.val)) (0, 0) w).1,
          ⟨w, Nat.lt_succ_self w⟩⟩ :=
      congrArg Prod.fst (campaign_loop (family := hitCodeDoors quiet hit w)
        (length := w) (slots := 0) (assignment := fun _ => target)
        (agent.resume (learnerMem w 0 (decide (target.val < 2 ^ w)) target.val)) 0 w le_rfl)
    rw [hCamp]
    have hV1 := (hitCodeDoorsLearner_visit two quiet hit read hitIdx hQuiet hHit w target
      (decide (target.val < 2 ^ w)) target.val).1 w le_rfl
    change (0 : Fin 1) = 0 ∧
      (loop (hitCodeWorld quiet hit w target)
        (agent.resume (learnerMem w 0 (decide (target.val < 2 ^ w)) target.val)) (0, 0) w).1.1 = w ∧
      (loop (hitCodeWorld quiet hit w target)
        (agent.resume (learnerMem w 0 (decide (target.val < 2 ^ w)) target.val)) (0, 0) w).1.2 %
        2 ^ w = target.val
    rw [hV1, Nat.mod_eq_of_lt target.isLt, Nat.mod_eq_of_lt target.isLt]
    exact ⟨rfl, rfl, rfl⟩
  unfold hitCodeDoorsSolvedScore
  have hFilt : (Finset.univ.filter fun target : Fin (2 ^ w) =>
      SolvesSlot (hitCodeDoors quiet hit w) (hitCodeDoorsGoals quiet hit w) w 0
        (fun _ => target) agent (2 ^ w) 0) = Finset.univ := by
    ext target
    simp [hAll target]
  rw [hFilt, Finset.card_univ, Fintype.card_fin]

theorem hitCodeDoors_storedCircuit_memoryAxis_gap (bits C W : Nat)
    (hCode : hitCodeDoorsCodeBitsBoundFull 0 (bits + 4) ≤ C)
    (hWork : 7 * (bits + 4) + 10 ≤ W) :
    let iface := PolyInterface.ofFixed codeDoorsKernelIface
    let read := rewardHitProbe codeDoorsKernelIface
    let score := hitCodeDoorsSolvedScore codeDoorsQuietPercept codeDoorsHitPercept
      (bits + 4) (2 ^ (bits + 4))
    let arch := (storedCircuitKernelClass codeDoorsKernelIface 1 read).toParameterizedClass
    Nonempty (ConcealedClass10
      (hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept (bits + 4))
      (hitCodeDoorsGoals codeDoorsQuietPercept codeDoorsHitPercept (bits + 4)) (bits + 4) 1) ∧
    Nonempty (FeasibleBeyondCapacity
      (hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept (bits + 4))
      (hitCodeDoorsGoals codeDoorsQuietPercept codeDoorsHitPercept (bits + 4))
      (bits + 4) 0 bits 1) ∧
    (∃ bounded : StoredCircuitCode iface 1, StoredCodeWithin read ⟨bits, C, W⟩ bounded) ∧
    (∀ (C' W' : Nat) (bounded : StoredCircuitCode iface 1),
      StoredCodeWithin read ⟨bits, C', W'⟩ bounded →
      score (bounded.toCostedPolyAgent read).toKernel.agent ≤ 2 ^ bits) ∧
    StoredResourceGap read (fun a => score a.toKernel)
      ⟨bits, C, W⟩ ⟨2 * (bits + 4) + 1, C, W⟩ ∧
    ResourceGap ResourceBudget.le (WithinResourceBudget arch) score
      ⟨bits, C, W⟩ ⟨2 * (bits + 4) + 1, C, W⟩ := by
  let iface := PolyInterface.ofFixed codeDoorsKernelIface
  let read := rewardHitProbe codeDoorsKernelIface
  let score := hitCodeDoorsSolvedScore codeDoorsQuietPercept codeDoorsHitPercept
    (bits + 4) (2 ^ (bits + 4))
  let arch := (storedCircuitKernelClass codeDoorsKernelIface 1 read).toParameterizedClass
  let learner := hitCodeDoorsLearnerCode (iface := iface)
    (by decide : 2 ≤ iface.maxActions.word.toNat) (0 : Fin 1) (bits + 4)
  have hConstCode : 5 + (encodeNatBits (iface.maxActions.word.toNat - 1)).length ≤ C := by
    have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
    change 5 + (encodeNatBits 1).length ≤ C
    unfold hitCodeDoorsCodeBitsBoundFull at hCode
    omega
  have hInhab : StoredCodeWithin read ⟨bits, C, W⟩ (constLastStoredCode iface 1) :=
    constLastStoredCode_within iface 1 read hConstCode (by change 2 ≤ W; omega)
  have hLearnerFits : StoredCodeWithin read ⟨2 * (bits + 4) + 1, C, W⟩ learner := by
    refine ⟨le_rfl, (hitCodeDoorsLearnerCode_codeBits_le _ _ _).trans hCode, ?_⟩
    exact (hitCodeDoorsLearnerCode_workWithin (iface := iface)
      (by decide) read (0 : Fin 1) (bits + 4)).mono (by change 7 * (bits + 4) + 2 + 8 ≤ W; omega)
  have hLearnerScore : score (learner.toCostedPolyAgent read).toKernel.agent = 2 ^ (bits + 4) :=
    hitCodeDoorsLearner_solves_all (fixed := codeDoorsKernelIface) (by decide)
      codeDoorsQuietPercept codeDoorsHitPercept read (0 : Fin 1)
      rewardHitProbe_quiet rewardHitProbe_hit (by omega)
  have hPowLt : 2 ^ bits < 2 ^ (bits + 4) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hTightLe : ∀ (C' W' : Nat) (bounded : StoredCircuitCode iface 1),
      StoredCodeWithin read ⟨bits, C', W'⟩ bounded →
      score (bounded.toCostedPolyAgent read).toKernel.agent ≤ 2 ^ bits := fun _ _ bounded hB =>
    hitCodeDoorsSolvedScore_le_of_memoryWithin (fixed := codeDoorsKernelIface) (by decide)
      codeDoorsQuietPercept codeDoorsHitPercept bits (2 ^ (bits + 4)) _ hB.toKernel_memoryWithin
  have hStoredGap : StoredResourceGap read (fun a => score a.toKernel)
      ⟨bits, C, W⟩ ⟨2 * (bits + 4) + 1, C, W⟩ := by
    refine ⟨⟨show bits ≤ 2 * (bits + 4) + 1 by omega, le_rfl, le_rfl⟩,
      learner, hLearnerFits, fun bounded hB => ?_⟩
    have hLe := hTightLe C W bounded hB
    change score (bounded.toCostedPolyAgent read).toKernel.agent <
      score (learner.toCostedPolyAgent read).toKernel.agent
    rw [hLearnerScore]
    exact Nat.lt_of_le_of_lt hLe hPowLt
  have hResGap : ResourceGap ResourceBudget.le (WithinResourceBudget arch) score
      ⟨bits, C, W⟩ ⟨2 * (bits + 4) + 1, C, W⟩ := by
    refine ⟨⟨show bits ≤ 2 * (bits + 4) + 1 by omega, le_rfl, le_rfl⟩,
      fun _ _ _ hOrd hFit => hFit.mono hOrd,
      (learner.toCostedPolyAgent read).toKernel.agent,
      storedCircuitKernelClass_withinResourceBudget_of_storedCodeWithin hLearnerFits, ?_⟩
    intro bounded hFit
    have hLe : score bounded ≤ 2 ^ bits :=
      hitCodeDoorsSolvedScore_le_of_memoryWithin (fixed := codeDoorsKernelIface)
        (by decide) codeDoorsQuietPercept codeDoorsHitPercept bits (2 ^ (bits + 4))
        bounded hFit.memoryWithin
    rw [hLearnerScore]
    exact Nat.lt_of_le_of_lt hLe hPowLt
  exact ⟨⟨hitCodeDoors_concealed10 codeDoorsKernelIface (by decide)
      codeDoorsQuietPercept codeDoorsHitPercept (bits + 4) (by omega)⟩,
    ⟨hitCodeDoors_feasibleBeyondCapacity codeDoorsKernelIface (by decide)
      codeDoorsQuietPercept codeDoorsHitPercept bits⟩,
    ⟨_, hInhab⟩, hTightLe, hStoredGap, hResGap⟩

def truthTablePaddedPercept (k d : Nat) (x : Fin d → Bool) : PolyPercept (parityIface k) :=
  scalarMaskParityPercept (parityIface k) d x

def truthTablePaddedScore (k d : Nat) (f : (Fin d → Bool) → Bool)
    (agent : PolyAgent (parityIface k)) : Nat :=
  ∑ x : Fin d → Bool,
    if (agent.act agent.initial (truthTablePaddedPercept k d x)).1.val =
        (workBitAct (parityIface_two k) (f x)).val
    then 1 else 0

theorem truthTablePaddedScore_le_full (k d : Nat) (f : (Fin d → Bool) → Bool)
    (agent : PolyAgent (parityIface k)) :
    truthTablePaddedScore k d f agent ≤ 2 ^ d := by
  unfold truthTablePaddedScore
  calc ∑ x : Fin d → Bool,
        (if (agent.act agent.initial (truthTablePaddedPercept k d x)).1.val =
            (workBitAct (parityIface_two k) (f x)).val
          then 1 else 0)
      ≤ ∑ _ : Fin d → Bool, 1 := Finset.sum_le_sum fun _ _ => by split <;> decide
    _ = 2 ^ d := by simp

def truthTablePaddedTreeAux (k d : Nat) (hd : d ≤ k) :
    (rem : Nat) → {n : Nat} → (h : n + rem = d) →
      ((Fin rem → Bool) → Bool) → MemoryCircuitTree (parityIface k) k 0 n
  | 0, _, _, f => .halt (workBitAct (parityIface_two k) (f Fin.elim0))
  | rem + 1, n, h, f =>
    .probeObs ⟨n, by omega⟩ <|
      .branch (Fin.last n)
        (truthTablePaddedTreeAux k d hd rem (by omega) (fun tail => f (Fin.cons false tail)))
        (truthTablePaddedTreeAux k d hd rem (by omega) (fun tail => f (Fin.cons true tail)))

private theorem truthTablePaddedTreeAux_eval (k d : Nat) (hd : d ≤ k) (x : Fin d → Bool) :
    ∀ (rem : Nat) {n : Nat} (h : n + rem = d) (env : Fin n → Bool)
      (f : (Fin rem → Bool) → Bool),
      (truthTablePaddedTreeAux k d hd rem h f).eval (scalarMaskProbe (parityIface k))
          (truthTablePaddedPercept k d x) env Fin.elim0 =
        (workBitAct (parityIface_two k)
          (f (fun i => x ⟨n + i.val, by have := i.isLt; omega⟩)), Fin.elim0)
  | 0, _, _, _, f => by
    simp only [truthTablePaddedTreeAux, MemoryCircuitTree.eval]
    congr 2
    apply congrArg f
    funext i
    exact Fin.elim0 i
  | rem + 1, n, h, env, f => by
    have hnLt : n < d := by omega
    have hnK : n < k := by omega
    let read : PolyPercept (parityIface k) → Fin k → Bool := scalarMaskProbe (parityIface k)
    have hRead : read (truthTablePaddedPercept k d x) ⟨n, hnK⟩ = x ⟨n, hnLt⟩ := by
      change (Vector.ofFn (fun j : Fin (parityIface k).maxScalars =>
        if h : j.val < d then x ⟨j.val, h⟩ else false))[n]'(by change n < k; exact hnK) =
        x ⟨n, hnLt⟩
      rw [Vector.getElem_ofFn, dite_eq_left hnLt]
    change (truthTablePaddedTreeAux k d hd (rem + 1) h f).eval read
        (truthTablePaddedPercept k d x) env Fin.elim0 = _
    simp only [truthTablePaddedTreeAux, MemoryCircuitTree.eval, snocWire_last_ta, hRead]
    cases hx : x ⟨n, hnLt⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := truthTablePaddedTreeAux_eval k d hd x rem (n := n + 1) (by omega)
        (snocWire env false) (fun tail => f (Fin.cons false tail))
      rw [show (truthTablePaddedTreeAux k d hd rem (by omega)
          (fun tail => f (Fin.cons false tail))).eval read
          (truthTablePaddedPercept k d x) (snocWire env false) Fin.elim0 = _ from ih]
      congr 2
      apply congrArg f
      funext i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
        exact hx.symm
      | succ j =>
        simp only [Fin.cons_succ]
        exact congrArg x (Fin.ext (by simp only [Fin.val_succ]; omega))
    · simp only [↓reduceIte]
      have ih := truthTablePaddedTreeAux_eval k d hd x rem (n := n + 1) (by omega)
        (snocWire env true) (fun tail => f (Fin.cons true tail))
      rw [show (truthTablePaddedTreeAux k d hd rem (by omega)
          (fun tail => f (Fin.cons true tail))).eval read
          (truthTablePaddedPercept k d x) (snocWire env true) Fin.elim0 = _ from ih]
      congr 2
      apply congrArg f
      funext i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
        exact hx.symm
      | succ j =>
        simp only [Fin.cons_succ]
        exact congrArg x (Fin.ext (by simp only [Fin.val_succ]; omega))

private theorem truthTablePaddedTreeAux_ops (k d : Nat) (hd : d ≤ k)
    (percept : PolyPercept (parityIface k)) :
    ∀ (rem : Nat) {n : Nat} (h : n + rem = d) (env : Fin n → Bool)
      (f : (Fin rem → Bool) → Bool),
      (truthTablePaddedTreeAux k d hd rem h f).ops (scalarMaskProbe (parityIface k))
          percept env Fin.elim0 = 2 * rem
  | 0, _, _, _, _ => rfl
  | rem + 1, n, h, env, f => by
    simp only [truthTablePaddedTreeAux, MemoryCircuitTree.ops]
    split
    · rw [truthTablePaddedTreeAux_ops k d hd percept rem (n := n + 1) (by omega)]
      omega
    · rw [truthTablePaddedTreeAux_ops k d hd percept rem (n := n + 1) (by omega)]
      omega

private theorem truthTablePaddedTreeAux_encode_le (k d : Nat) (hd : d ≤ k) :
    ∀ (rem : Nat) {n : Nat} (h : n + rem = d) (f : (Fin rem → Bool) → Bool),
      (encodeTree (truthTablePaddedTreeAux k d hd rem h f)).length + (4 * d + 10) ≤
        (4 * d + 20) * 2 ^ rem
  | 0, _, _, f => by
    simp only [truthTablePaddedTreeAux, encodeTree, Nat.pow_zero, Nat.mul_one, List.length_cons]
    cases f Fin.elim0
    · simp only [workBitAct, Bool.false_eq_true, ↓reduceIte, encodeNatBits_zero,
        List.length_cons, List.length_nil]
      omega
    · have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
      simp only [workBitAct, ↓reduceIte]
      omega
  | rem + 1, n, h, f => by
    have ihF := truthTablePaddedTreeAux_encode_le k d hd rem (n := n + 1) (by omega)
      (fun tail => f (Fin.cons false tail))
    have ihT := truthTablePaddedTreeAux_encode_le k d hd rem (n := n + 1) (by omega)
      (fun tail => f (Fin.cons true tail))
    have hNat : (encodeNatBits n).length ≤ 2 * d + 1 :=
      (encodeNatBits_length_le_linear n).trans (by omega)
    have hMul : (4 * d + 20) * (2 ^ rem * 2) =
        (4 * d + 20) * 2 ^ rem + (4 * d + 20) * 2 ^ rem := by
      rw [← Nat.mul_assoc, Nat.mul_two]
    have hStep : (encodeTree (truthTablePaddedTreeAux k d hd (rem + 1) h f)).length =
        8 + 2 * (encodeNatBits n).length +
          (encodeTree (truthTablePaddedTreeAux k d hd rem (n := n + 1) (by omega)
            (fun tail => f (Fin.cons false tail)))).length +
          (encodeTree (truthTablePaddedTreeAux k d hd rem (n := n + 1) (by omega)
            (fun tail => f (Fin.cons true tail)))).length := by
      simp only [truthTablePaddedTreeAux, encodeTree, List.length_cons, List.length_append,
        Fin.val_last]
      omega
    rw [hStep, Nat.pow_succ, hMul]
    omega

def truthTablePaddedStoredCode (k d : Nat) (hd : d ≤ k) (f : (Fin d → Bool) → Bool) :
    StoredCircuitCode (parityIface k) k where
  memBits := 0
  program := truthTablePaddedTreeAux k d hd d (Nat.zero_add d) f

theorem truthTablePaddedStoredCode_codeBits_le (k d : Nat) (hd : d ≤ k)
    (f : (Fin d → Bool) → Bool) :
    (truthTablePaddedStoredCode k d hd f).codeBits ≤ truthTableCodeBitsBound d := by
  unfold StoredCircuitCode.codeBits encodeStoredCode truthTablePaddedStoredCode
    truthTableCodeBitsBound
  simp only [encodeNatBits_zero, List.length_append, List.length_cons, List.length_nil]
  have hTree := truthTablePaddedTreeAux_encode_le k d hd d (Nat.zero_add d) f
  omega

theorem truthTablePaddedStoredCode_workWithin (k d : Nat) (hd : d ≤ k)
    (f : (Fin d → Bool) → Bool) :
    WorkWithin ((truthTablePaddedStoredCode k d hd f).toCostedPolyAgent
      (scalarMaskProbe (parityIface k))) (2 * d + 3) := by
  refine ((truthTablePaddedStoredCode k d hd f).workWithin_iff
    (scalarMaskProbe (parityIface k)) _).mpr fun mem percept => ?_
  have hMem : mem = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hMem
  have hOps := truthTablePaddedTreeAux_ops k d hd percept d (Nat.zero_add d) Fin.elim0 f
  have hLeg := legalizeReads_le_succ percept.available
    ((truthTablePaddedStoredCode k d hd f).program.eval (scalarMaskProbe (parityIface k))
      percept Fin.elim0 Fin.elim0).1
  have hMax : (parityIface k).maxActions.word.toNat + 1 = 3 := rfl
  exact Nat.add_le_add hOps.le (hLeg.trans hMax.le)

theorem truthTablePaddedStoredCode_score (k d : Nat) (hd : d ≤ k) (f : (Fin d → Bool) → Bool) :
    truthTablePaddedScore k d f
      ((truthTablePaddedStoredCode k d hd f).toCostedPolyAgent
        (scalarMaskProbe (parityIface k))).agent = 2 ^ d := by
  unfold truthTablePaddedScore
  have hEach : ∀ x : Fin d → Bool,
      (((truthTablePaddedStoredCode k d hd f).toCostedPolyAgent
          (scalarMaskProbe (parityIface k))).agent.act
        ((truthTablePaddedStoredCode k d hd f).toCostedPolyAgent
          (scalarMaskProbe (parityIface k))).agent.initial
        (truthTablePaddedPercept k d x)).1.val =
        (workBitAct (parityIface_two k) (f x)).val := fun x => by
    have hInit : (fun _ : Fin 0 => false) = Fin.elim0 := funext fun i => Fin.elim0 i
    change (legalizeAction (ActionMask.all (parityIface k).maxActions)
      ((truthTablePaddedTreeAux k d hd d (Nat.zero_add d) f).eval (scalarMaskProbe (parityIface k))
        (truthTablePaddedPercept k d x) Fin.elim0 (fun _ : Fin 0 => false)).1).val =
      (workBitAct (parityIface_two k) (f x)).val
    rw [legalizeAction_all_ta, hInit, truthTablePaddedTreeAux_eval]
    dsimp only
    congr 2
    apply congrArg f
    funext i
    exact congrArg x (Fin.ext (Nat.zero_add i.val))
  simp [hEach]

theorem exists_truthTablePadded_defeating_codeBits (k d C : Nat) (hLt : C < 2 ^ d) :
    ∃ f : (Fin d → Bool) → Bool,
      ∀ code : StoredCircuitCode (parityIface k) k, code.codeBits ≤ C →
        truthTablePaddedScore k d f
          (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent < 2 ^ d := by
  let evalFn : StoredCircuitCode (parityIface k) k → ((Fin d → Bool) → Bool) := fun code x =>
    decide (((code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent.act
      (fun _ => false) (truthTablePaddedPercept k d x)).1.val = 1)
  have hCard : Fintype.card ((Fin d → Bool) → Bool) = 2 ^ (2 ^ d) := by simp
  have hPowLt : 2 ^ C < Fintype.card ((Fin d → Bool) → Bool) := by
    rw [hCard]
    exact Nat.pow_lt_pow_right (by decide) hLt
  obtain ⟨f, hf⟩ := exists_not_in_image_of_codeBits_lt evalFn C hPowLt
  refine ⟨f, fun code hCode => ?_⟩
  have hLe := truthTablePaddedScore_le_full k d f
    (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent
  by_contra hNotLt
  have hFull : truthTablePaddedScore k d f
      (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent = 2 ^ d := by omega
  apply hf code hCode
  funext x
  have hHit : ((code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent.act
      (fun _ => false) (truthTablePaddedPercept k d x)).1.val =
      (workBitAct (parityIface_two k) (f x)).val := by
    by_contra hMiss
    have hSumLt : truthTablePaddedScore k d f
        (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent <
        ∑ _ : Fin d → Bool, (1 : Nat) := by
      unfold truthTablePaddedScore
      refine Finset.sum_lt_sum (fun y _ => by split <;> decide) ?_
      refine ⟨x, Finset.mem_univ x, ?_⟩
      change (if _ then 1 else 0) < 1
      have hMiss' : ¬ ((code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent.act
          (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent.initial
          (truthTablePaddedPercept k d x)).1.val =
          (workBitAct (parityIface_two k) (f x)).val := hMiss
      rw [ite_eq_right hMiss']
      decide
    have hCardX : ∑ _ : Fin d → Bool, (1 : Nat) = 2 ^ d := by simp
    omega
  dsimp only [evalFn]
  rw [hHit]
  cases f x <;> rfl

def polyQuietPercept (k : Nat) : PolyPercept (parityIface k) :=
  defaultPolyPercept (parityIface k)

def polyHitPercept (k : Nat) : PolyPercept (parityIface k) where
  obs :=
    { tokens := []
      tokensBounded := Nat.zero_le 0
      scalars := Vector.replicate k (Bounded32.project unitSigned .zero)
      scalarMask := Vector.ofFn fun i : Fin k => decide (i.val = 0) }
  available := ActionMask.all (parityIface k).maxActions
  reward := .zero
  signals := #v[]

def polyHitDoorWorld (k w : Nat) (target : Fin (2 ^ w)) : PolyWorld (parityIface k) where
  State := Nat × Nat
  step state action :=
    if state.1 < w then
      (state.1 + 1, state.2 + if action.val = 1 then 2 ^ state.1 else 0)
    else
      (0, 0)
  percept state :=
    if state.1 = w ∧ state.2 % 2 ^ w = target.val then polyHitPercept k else polyQuietPercept k

def polyHitDoorSolvedScore (k w cycle : Nat) (agent : PolyAgent (parityIface k)) : Nat :=
  ∑ target : Fin (2 ^ w),
    if (PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0)
        (cycle * (w + 1) + w)).2 % 2 ^ w = target.val
    then 1 else 0

private theorem polyHitDoor_state_fst (k w : Nat) (target : Fin (2 ^ w))
    (agent : PolyAgent (parityIface k)) :
    ∀ t : Nat, (PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0) t).1 = t % (w + 1)
  | 0 => rfl
  | t + 1 => by
    have ih := polyHitDoor_state_fst k w target agent t
    change (if (PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0) t).1 < w then
        ((PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0) t).1 + 1, _)
      else (0, 0)).1 = (t + 1) % (w + 1)
    rw [ih]
    have hModLt : t % (w + 1) < w + 1 := Nat.mod_lt t (Nat.succ_pos w)
    by_cases hLt : t % (w + 1) < w
    · simp only [hLt, ↓reduceIte]
      have h1 : 1 % (w + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (t % (w + 1) + 1) % (w + 1) = t % (w + 1) + 1 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod, h1, h2]
    · have hEq : t % (w + 1) = w := by omega
      simp only [hLt, ↓reduceIte]
      rw [Nat.add_mod, hEq]
      simp

private theorem polyHitDoor_state_cycle_start (k w : Nat) (target : Fin (2 ^ w))
    (agent : PolyAgent (parityIface k)) (cycle : Nat) :
    PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0) (cycle * (w + 1)) = (0, 0) := by
  cases cycle with
  | zero =>
    simp only [Nat.zero_mul, PolyKernel.stateAt, PolyKernel.loop]
    rfl
  | succ c =>
    have hPrev : (PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0)
        (c * (w + 1) + w)).1 = w := by
      rw [polyHitDoor_state_fst]
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (Nat.lt_succ_self w)]
    have hEq : (c + 1) * (w + 1) = (c * (w + 1) + w) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hEq]
    change (if (PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0)
        (c * (w + 1) + w)).1 < w then _ else (0, 0)) = (0, 0)
    rw [hPrev]
    simp

private theorem polyHitDoor_within_cycle_indep (k w : Nat) (t₁ t₂ : Fin (2 ^ w))
    (agent : PolyAgent (parityIface k)) (mem : agent.Memory) :
    ∀ step : Nat, step ≤ w →
      PolyKernel.loop (polyHitDoorWorld k w t₁) (agent.resume mem) (0, 0) step =
        PolyKernel.loop (polyHitDoorWorld k w t₂) (agent.resume mem) (0, 0) step
  | 0, _ => rfl
  | step + 1, hs => by
    have ih := polyHitDoor_within_cycle_indep k w t₁ t₂ agent mem step (Nat.le_of_succ_le hs)
    have hFst : (PolyKernel.loop (polyHitDoorWorld k w t₁) (agent.resume mem) (0, 0) step).1.1 =
        step := by
      change (PolyKernel.stateAt (polyHitDoorWorld k w t₁) (agent.resume mem) (0, 0) step).1 = step
      rw [polyHitDoor_state_fst, Nat.mod_eq_of_lt (by omega)]
    change PolyKernel.interact (polyHitDoorWorld k w t₁) (agent.resume mem) _ =
      PolyKernel.interact (polyHitDoorWorld k w t₂) (agent.resume mem) _
    rw [← ih]
    generalize hL : PolyKernel.loop (polyHitDoorWorld k w t₁) (agent.resume mem) (0, 0) step = pair
    rw [hL] at hFst
    have hLt : pair.1.1 < w := by omega
    unfold PolyKernel.interact polyHitDoorWorld
    have hNe : ¬ pair.1.1 = w := by omega
    simp [hLt, hNe]

theorem polyHitDoorSolvedScore_le_of_code (k w cycle : Nat)
    (code : StoredCircuitCode (parityIface k) k) :
    polyHitDoorSolvedScore k w cycle
      (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent ≤ 2 ^ code.memBits := by
  classical
  let agent := (code.toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent
  let S := Finset.univ.filter fun target : Fin (2 ^ w) =>
    (PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0)
      (cycle * (w + 1) + w)).2 % 2 ^ w = target.val
  let memAt (target : Fin (2 ^ w)) : Fin code.memBits → Bool :=
    PolyKernel.memoryAt (polyHitDoorWorld k w target) agent (0, 0) (cycle * (w + 1))
  have hScore : polyHitDoorSolvedScore k w cycle agent = S.card := by
    unfold polyHitDoorSolvedScore
    simp [S, Finset.sum_boole]
  have hInj : Set.InjOn memAt (S : Set (Fin (2 ^ w))) := by
    intro t₁ ht₁ t₂ ht₂ hMemEq
    have hS₁ : (PolyKernel.stateAt (polyHitDoorWorld k w t₁) agent (0, 0)
        (cycle * (w + 1) + w)).2 % 2 ^ w = t₁.val := (Finset.mem_filter.mp ht₁).2
    have hS₂ : (PolyKernel.stateAt (polyHitDoorWorld k w t₂) agent (0, 0)
        (cycle * (w + 1) + w)).2 % 2 ^ w = t₂.val := (Finset.mem_filter.mp ht₂).2
    have hLoop1 : PolyKernel.stateAt (polyHitDoorWorld k w t₁) agent (0, 0)
        (cycle * (w + 1) + w) =
        (PolyKernel.loop (polyHitDoorWorld k w t₁) (agent.resume (memAt t₁)) (0, 0) w).1 := by
      unfold PolyKernel.stateAt
      rw [PolyKernel.loop_add (polyHitDoorWorld k w t₁) agent (0, 0) (cycle * (w + 1)) w,
        polyHitDoor_state_cycle_start]
    have hLoop2 : PolyKernel.stateAt (polyHitDoorWorld k w t₂) agent (0, 0)
        (cycle * (w + 1) + w) =
        (PolyKernel.loop (polyHitDoorWorld k w t₂) (agent.resume (memAt t₂)) (0, 0) w).1 := by
      unfold PolyKernel.stateAt
      rw [PolyKernel.loop_add (polyHitDoorWorld k w t₂) agent (0, 0) (cycle * (w + 1)) w,
        polyHitDoor_state_cycle_start]
    rw [hLoop1] at hS₁
    rw [hLoop2, ← hMemEq] at hS₂
    have hSame := congrArg Prod.fst
      (polyHitDoor_within_cycle_indep k w t₁ t₂ agent (memAt t₁) w le_rfl)
    rw [hSame] at hS₁
    exact Fin.ext (hS₁.symm.trans hS₂)
  have hCardLe : S.card ≤ (Finset.univ : Finset (Fin code.memBits → Bool)).card :=
    Finset.card_le_card_of_injOn memAt (fun _ _ => Finset.mem_univ _) hInj
  rw [hScore]
  simpa using hCardLe

theorem polyHitDoorLearner_solves_all {k w : Nat} (hk : 1 ≤ k) :
    polyHitDoorSolvedScore k w (2 ^ w)
      ((hitCodeDoorsLearnerCode (iface := parityIface k)
        (parityIface_two k) ⟨0, hk⟩ w).toCostedPolyAgent
        (scalarMaskProbe (parityIface k))).agent = 2 ^ w := by
  let read : PolyPercept (parityIface k) → Fin k → Bool := scalarMaskProbe (parityIface k)
  let agent := ((hitCodeDoorsLearnerCode (iface := parityIface k) (parityIface_two k)
    ⟨0, hk⟩ w).toCostedPolyAgent read).agent
  have hReadQuiet : read (polyQuietPercept k) ⟨0, hk⟩ = false := by
    change (Vector.replicate k false)[0]'hk = false
    simp
  have hReadHit : read (polyHitPercept k) ⟨0, hk⟩ = true := by
    change (Vector.ofFn (fun i : Fin k => decide (i.val = 0)))[0]'hk = true
    rw [Vector.getElem_ofFn]
    simp
  have hInner : ∀ (target : Fin (2 ^ w)) (locked : Bool) (cand : Nat) (step : Nat),
      step ≤ w →
      PolyKernel.loop (polyHitDoorWorld k w target)
        (agent.resume (learnerMem w 0 locked cand)) (0, 0) step =
      ((step, cand % 2 ^ step), learnerMem w step locked cand) := by
    intro target locked cand step
    induction step with
    | zero => intro _; simp only [Nat.pow_zero, Nat.mod_one]; rfl
    | succ s ih =>
      intro hs
      have hPrev := ih (Nat.le_of_succ_le hs)
      have hSLt : s < w := by omega
      change PolyKernel.interact (polyHitDoorWorld k w target)
        (agent.resume (learnerMem w 0 locked cand)) _ = _
      rw [hPrev]
      unfold PolyKernel.interact
      have hPer : (polyHitDoorWorld k w target).percept (s, cand % 2 ^ s) =
          polyQuietPercept k := by
        dsimp only [polyHitDoorWorld]
        exact ite_eq_right (fun ⟨hEq, _⟩ => Nat.ne_of_lt hSLt hEq)
      rw [hPer]
      have hAct := hitCodeDoorsLearnerCode_step_phase_lt (iface := parityIface k)
        (parityIface_two k) read ⟨0, hk⟩ w (polyQuietPercept k) rfl s hSLt locked cand
      change ((polyHitDoorWorld k w target).step (s, cand % 2 ^ s)
          (agent.act (learnerMem w s locked cand) (polyQuietPercept k)).1,
        (agent.act (learnerMem w s locked cand) (polyQuietPercept k)).2) = _
      rw [hAct]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · dsimp only [polyHitDoorWorld]; simp [hSLt]
      · dsimp only [polyHitDoorWorld]
        rw [ite_eq_left hSLt]
        have hMod : cand % 2 ^ (s + 1) =
            cand % 2 ^ s + (if cand.testBit s then 2 ^ s else 0) := by
          have hBit : cand.testBit s = decide (cand / 2 ^ s % 2 = 1) :=
            Nat.testBit_eq_decide_div_mod_eq
          have hDivMod : cand % 2 ^ (s + 1) = cand % 2 ^ s + 2 ^ s * (cand / 2 ^ s % 2) :=
          Nat.mod_pow_succ (x := cand) (b := 2) (k := s)
          rw [hDivMod, hBit]
          have hMod2 : cand / 2 ^ s % 2 < 2 := Nat.mod_lt _ (by decide)
          by_cases h1 : cand / 2 ^ s % 2 = 1
          · simp [h1, Nat.add_comm]
          · have h0 : cand / 2 ^ s % 2 = 0 := by omega
            simp [h0]
        cases hTB : cand.testBit s
        · simp only [workBitAct, Bool.false_eq_true, ↓reduceIte]
          rw [hMod, hTB]; simp
        · simp only [workBitAct, ↓reduceIte]
          rw [hMod, hTB]; simp
  have hCycleMem : ∀ (target : Fin (2 ^ w)) (c : Nat),
      PolyKernel.memoryAt (polyHitDoorWorld k w target) agent (0, 0) (c * (w + 1)) =
        learnerMem w 0 (decide (target.val < c)) (min c target.val) := by
    intro target c
    induction c with
    | zero =>
      simp only [Nat.zero_mul, PolyKernel.memoryAt, PolyKernel.loop, Nat.not_lt_zero,
        decide_false, Nat.zero_min]
      exact (learnerMem_initial w).symm
    | succ c ih =>
      have hStepEq : (c + 1) * (w + 1) = (c * (w + 1) + w) + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hStepEq]
      have hMid : PolyKernel.loop (polyHitDoorWorld k w target) agent (0, 0) (c * (w + 1) + w) =
          ((w, min c target.val % 2 ^ w),
            learnerMem w w (decide (target.val < c)) (min c target.val)) := by
        rw [PolyKernel.loop_add (polyHitDoorWorld k w target) agent (0, 0) (c * (w + 1)) w]
        have hStartSt : PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0)
            (c * (w + 1)) = (0, 0) := polyHitDoor_state_cycle_start k w target agent c
        have hStartMem : PolyKernel.memoryAt (polyHitDoorWorld k w target) agent (0, 0)
            (c * (w + 1)) = learnerMem w 0 (decide (target.val < c)) (min c target.val) := ih
        rw [hStartSt, hStartMem]
        exact hInner target (decide (target.val < c)) (min c target.val) w le_rfl
      change (PolyKernel.interact (polyHitDoorWorld k w target) agent
        (PolyKernel.loop (polyHitDoorWorld k w target) agent (0, 0) (c * (w + 1) + w))).2 = _
      rw [hMid]
      unfold PolyKernel.interact
      have hPer : (polyHitDoorWorld k w target).percept (w, min c target.val % 2 ^ w) =
          if min c target.val % 2 ^ w = target.val then polyHitPercept k
          else polyQuietPercept k := by
        dsimp only [polyHitDoorWorld]; simp
      rw [hPer]
      have hAllP : (if min c target.val % 2 ^ w = target.val then polyHitPercept k
          else polyQuietPercept k).available = ActionMask.all (parityIface k).maxActions := by
        split <;> rfl
      have hEnd := hitCodeDoorsLearnerCode_step_phase_end (iface := parityIface k)
        (parityIface_two k) read ⟨0, hk⟩ w _ hAllP
        (decide (target.val < c)) (min c target.val)
      have hReadW : read (if min c target.val % 2 ^ w = target.val then polyHitPercept k
          else polyQuietPercept k) ⟨0, hk⟩ = decide (min c target.val % 2 ^ w = target.val) := by
        by_cases hEq : min c target.val % 2 ^ w = target.val
        · simp [hEq, hReadHit]
        · simp [hEq, hReadQuiet]
      rw [hEnd, hReadW]
      have hModMin : min c target.val % 2 ^ w = min c target.val :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right c target.val) target.isLt)
      rw [hModMin]
      by_cases hLt : c < target.val
      · have hNot1 : ¬ target.val < c := by omega
        have hMin1 : min c target.val = c := Nat.min_eq_left (Nat.le_of_lt hLt)
        have hNe : c ≠ target.val := by omega
        have hNot2 : ¬ target.val < c + 1 := by omega
        have hMin2 : min (c + 1) target.val = c + 1 := Nat.min_eq_left hLt
        rw [hMin1, hMin2, decide_eq_false hNot1, decide_eq_false hNe, decide_eq_false hNot2]
        rfl
      · by_cases hEq : c = target.val
        · have hNot1 : ¬ target.val < c := by omega
          have hSucc : target.val < c + 1 := by omega
          have hMin1 : min c target.val = target.val := by rw [hEq]; exact Nat.min_self _
          have hMin2 : min (c + 1) target.val = target.val := Nat.min_eq_right (by omega)
          rw [hMin1, hMin2, decide_eq_false hNot1, decide_eq_true rfl, decide_eq_true hSucc]
          rfl
        · have hGt : target.val < c := by omega
          have hGt2 : target.val < c + 1 := by omega
          have hMin1 : min c target.val = target.val := Nat.min_eq_right (by omega)
          have hMin2 : min (c + 1) target.val = target.val := Nat.min_eq_right (by omega)
          rw [hMin1, hMin2, decide_eq_true hGt, decide_eq_true hGt2]
          rfl
  unfold polyHitDoorSolvedScore
  have hEach : ∀ target : Fin (2 ^ w),
      (PolyKernel.stateAt (polyHitDoorWorld k w target) agent (0, 0)
        (2 ^ w * (w + 1) + w)).2 % 2 ^ w = target.val := by
    intro target
    unfold PolyKernel.stateAt
    rw [PolyKernel.loop_add (polyHitDoorWorld k w target) agent (0, 0) (2 ^ w * (w + 1)) w]
    have hStartSt := polyHitDoor_state_cycle_start k w target agent (2 ^ w)
    have hStartMem := hCycleMem target (2 ^ w)
    rw [hStartSt, hStartMem]
    have hMinT : min (2 ^ w) target.val = target.val := Nat.min_eq_right (Nat.le_of_lt target.isLt)
    rw [hMinT, hInner target (decide (target.val < 2 ^ w)) target.val w le_rfl]
    simp only [Nat.mod_eq_of_lt target.isLt]
  have hEach' : ∀ target : Fin (2 ^ w),
      (PolyKernel.stateAt (polyHitDoorWorld k w target)
        ((hitCodeDoorsLearnerCode (iface := parityIface k) (parityIface_two k)
          ⟨0, hk⟩ w).toCostedPolyAgent (scalarMaskProbe (parityIface k))).agent
        (0, 0) (2 ^ w * (w + 1) + w)).2 % 2 ^ w = target.val := hEach
  simp [hEach']

private theorem quad_bound_lt_pow_four_mul_plus (n : Nat) :
    256 * (n + 6) * (n + 6) < 2 ^ (4 * n + 19) := by
  induction n with
  | zero =>
    have h8 : 2 ^ 8 = 256 := by decide
    have h6 : 2 ^ 6 = 64 := by decide
    have h36 : (0 + 6) * (0 + 6) < 64 := by decide
    have h14 : 2 ^ 8 * 2 ^ 6 = 2 ^ 14 := (Nat.pow_add 2 8 6).symm
    have hLe : 2 ^ 14 ≤ 2 ^ (4 * 0 + 19) := Nat.pow_le_pow_right (by decide) (by decide)
    calc 256 * (0 + 6) * (0 + 6)
        = 256 * ((0 + 6) * (0 + 6)) := Nat.mul_assoc 256 _ _
      _ < 256 * 64 := Nat.mul_lt_mul_of_pos_left h36 (by decide)
      _ = 2 ^ 8 * 2 ^ 6 := by rw [h8, h6]
      _ = 2 ^ 14 := h14
      _ ≤ 2 ^ (4 * 0 + 19) := hLe
  | succ m ih =>
    have hPow : 2 ^ (4 * (m + 1) + 19) = 16 * 2 ^ (4 * m + 19) := by
      have hE : 4 * (m + 1) + 19 = (4 * m + 19) + 4 := by omega
      rw [hE, Nat.pow_add, Nat.mul_comm]
    have hQuad : 256 * (m + 1 + 6) * (m + 1 + 6) ≤ 16 * (256 * (m + 6) * (m + 6)) := by
      have h7 : m + 1 + 6 = m + 7 := by omega
      rw [h7]
      have h1 : (m + 7) * (m + 7) ≤ 16 * ((m + 6) * (m + 6)) := by
        have hL : m + 7 ≤ 4 * (m + 6) := by omega
        have h16 : 4 * 4 = 16 := by decide
        have hSq : (4 * (m + 6)) * (4 * (m + 6)) = 16 * ((m + 6) * (m + 6)) := by
          rw [Nat.mul_assoc 4 (m + 6) (4 * (m + 6)), Nat.mul_left_comm (m + 6) 4 (m + 6),
            ← Nat.mul_assoc 4 4, h16]
        exact (Nat.mul_le_mul hL hL).trans_eq hSq
      calc 256 * (m + 7) * (m + 7)
          = 256 * ((m + 7) * (m + 7)) := Nat.mul_assoc 256 (m + 7) (m + 7)
        _ ≤ 256 * (16 * ((m + 6) * (m + 6))) := Nat.mul_le_mul_left 256 h1
        _ = 16 * (256 * (m + 6) * (m + 6)) := by
          rw [Nat.mul_left_comm 256 16, ← Nat.mul_assoc 256]
    have hMulLt : 16 * (256 * (m + 6) * (m + 6)) < 16 * 2 ^ (4 * m + 19) :=
      Nat.mul_lt_mul_of_pos_left ih (by decide)
    exact (hQuad.trans_lt hMulLt).trans_eq hPow.symm

private theorem parityCodeBitsBound_le_quad (M : Nat) :
    parityCodeBitsBound (max (4 * M + 21) 2) (4 * M + 21) ≤ 256 * (M + 6) * (M + 6) := by
  have hMax : max (4 * M + 21) 2 = 4 * M + 21 := Nat.max_eq_left (by omega)
  have hK : 4 * M + 21 ≤ 4 * (M + 6) := by omega
  have hInner : 2 * (4 * M + 21) + 8 * (4 * M + 21) + 16 ≤ 48 * (M + 6) := by omega
  have hLin : 4 * (4 * M + 21) + 24 ≤ 64 * (M + 6) := by omega
  have hGe1 : 1 ≤ M + 6 := by omega
  rw [hMax]
  unfold parityCodeBitsBound
  have hProd : (4 * M + 21) * (2 * (4 * M + 21) + 8 * (4 * M + 21) + 16) ≤
      (4 * (M + 6)) * (48 * (M + 6)) := Nat.mul_le_mul hK hInner
  have h4x48 : 4 * 48 = 192 := by decide
  have hEq1 : (4 * (M + 6)) * (48 * (M + 6)) = 192 * (M + 6) * (M + 6) := by
    rw [Nat.mul_assoc 4 (M + 6) (48 * (M + 6)), Nat.mul_left_comm (M + 6) 48 (M + 6),
      ← Nat.mul_assoc 4 48, h4x48, ← Nat.mul_assoc 192]
  have hRem : 4 * (4 * M + 21) + 24 ≤ 64 * (M + 6) * (M + 6) :=
    hLin.trans (Nat.le_mul_of_pos_right _ hGe1)
  have hAddC : 192 + 64 = 256 := by decide
  have hSum : 192 * (M + 6) * (M + 6) + 64 * (M + 6) * (M + 6) =
      256 * (M + 6) * (M + 6) := by
    rw [← Nat.add_mul (192 * (M + 6)) (64 * (M + 6)) (M + 6),
      ← Nat.add_mul 192 64 (M + 6), hAddC]
  exact (Nat.add_le_add (hProd.trans_eq hEq1) hRem).trans_eq hSum

private theorem hitCodeDoorsCodeBitsBound_le_quad (M : Nat) :
    hitCodeDoorsCodeBitsBoundFull 0 (M + 4) ≤ 256 * (M + 6) * (M + 6) := by
  have h1 : M + 4 ≤ M + 6 := by omega
  have h2 : 68 * (M + 4) + 182 ≤ 128 * (M + 6) := by omega
  have hLin : 2 * 0 + 100 ≤ 128 * (M + 6) := by omega
  have hGe1 : 1 ≤ M + 6 := by omega
  unfold hitCodeDoorsCodeBitsBoundFull
  have hProd : (M + 4) * (68 * (M + 4) + 182) ≤ (M + 6) * (128 * (M + 6)) :=
    Nat.mul_le_mul h1 h2
  have hEq1 : (M + 6) * (128 * (M + 6)) = 128 * (M + 6) * (M + 6) := by
    rw [Nat.mul_left_comm (M + 6) 128, ← Nat.mul_assoc]
  have hRem : 2 * 0 + 100 ≤ 128 * (M + 6) * (M + 6) :=
    hLin.trans (Nat.le_mul_of_pos_right _ hGe1)
  have hAddC : 128 + 128 = 256 := by decide
  have hSum : 128 * (M + 6) * (M + 6) + 128 * (M + 6) * (M + 6) =
      256 * (M + 6) * (M + 6) := by
    rw [← Nat.add_mul (128 * (M + 6)) (128 * (M + 6)) (M + 6),
      ← Nat.add_mul 128 128 (M + 6), hAddC]
  have hAssoc : (M + 4) * (68 * (M + 4) + 182) + 2 * 0 + 100 =
      (M + 4) * (68 * (M + 4) + 182) + (2 * 0 + 100) := Nat.add_assoc _ _ _
  rw [hAssoc]
  exact (Nat.add_le_add (hProd.trans_eq hEq1) hRem).trans_eq hSum

private theorem quadratic_lt_pow_four_mul_plus (M : Nat) :
    max (parityCodeBitsBound (max (4 * M + 21) 2) (4 * M + 21))
      (hitCodeDoorsCodeBitsBoundFull 0 (M + 4)) < 2 ^ (4 * M + 19) := by
  have hMain := quad_bound_lt_pow_four_mul_plus M
  exact Nat.max_lt.mpr
    ⟨Nat.lt_of_le_of_lt (parityCodeBitsBound_le_quad M) hMain,
     Nat.lt_of_le_of_lt (hitCodeDoorsCodeBitsBound_le_quad M) hMain⟩

theorem storedCircuit_unified_threeAxis_separation (M T : Nat) (hT : 1 ≤ T) :
    let k := 4 * M + 21
    let d := 4 * M + 19
    let w := M + 4
    let W := 2 * k
    let C := max (parityCodeBitsBound (max k 2) k) (hitCodeDoorsCodeBitsBoundFull 0 w)
    let read := scalarMaskProbe (parityIface k)
    let ch := parityChannelToSource (parityIface_two k)
      (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)) rfl
    (∃ bounded : StoredCircuitCode (parityIface k) k,
      StoredCodeWithin read ⟨M, C, W⟩ bounded) ∧
    ((∀ (M' C' : Nat) (bounded : StoredCircuitCode (parityIface k) k),
        StoredCodeWithin read ⟨M', C', W⟩ bounded →
        2 * sourceParityStreamScore ch T (bounded.toCostedPolyAgent read).agent ≤
          T * 2 ^ (k * T)) ∧
      StoredResourceGap read (sourceParityStreamScore ch T) ⟨M, C, W⟩ ⟨M, C, W + 3⟩ ∧
      ∃ targetW : Nat, WorkDependent
        (fun work => ∀ code : StoredCircuitCode (parityIface k) k,
          StoredCodeWithin read ⟨M, C, work⟩ code →
          sourceParityStreamScore ch T (code.toCostedPolyAgent read).agent < targetW)
        W (W + 3)) ∧
    (∃ f : (Fin d → Bool) → Bool,
      (∀ (M' W' : Nat) (bounded : StoredCircuitCode (parityIface k) k),
        StoredCodeWithin read ⟨M', C, W'⟩ bounded →
        truthTablePaddedScore k d f (bounded.toCostedPolyAgent read).agent < 2 ^ d) ∧
      StoredResourceGap read (truthTablePaddedScore k d f)
        ⟨M, C, W⟩ ⟨M, truthTableCodeBitsBound d, W⟩ ∧
      ∃ targetC : Nat, CapacityDependent
        (fun c => ∀ code : StoredCircuitCode (parityIface k) k,
          StoredCodeWithin read ⟨M, c, W⟩ code →
          truthTablePaddedScore k d f (code.toCostedPolyAgent read).agent < targetC)
        C (truthTableCodeBitsBound d)) ∧
    ((∀ (C' W' : Nat) (bounded : StoredCircuitCode (parityIface k) k),
        StoredCodeWithin read ⟨M, C', W'⟩ bounded →
        polyHitDoorSolvedScore k w (2 ^ w) (bounded.toCostedPolyAgent read).agent ≤ 2 ^ M) ∧
      StoredResourceGap read (polyHitDoorSolvedScore k w (2 ^ w))
        ⟨M, C, W⟩ ⟨2 * w + 1, C, W⟩ ∧
      ∃ targetM : Nat, CapacityDependent
        (fun m => ∀ code : StoredCircuitCode (parityIface k) k,
          StoredCodeWithin read ⟨m, C, W⟩ code →
          polyHitDoorSolvedScore k w (2 ^ w) (code.toCostedPolyAgent read).agent < targetM)
        M (2 * w + 1)) := by
  let k := 4 * M + 21
  let d := 4 * M + 19
  let w := M + 4
  let W := 2 * k
  let C := max (parityCodeBitsBound (max k 2) k) (hitCodeDoorsCodeBitsBoundFull 0 w)
  let read := scalarMaskProbe (parityIface k)
  let ch := parityChannelToSource (parityIface_two k)
    (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)) rfl
  have hParC : parityCodeBitsBound (max k 2) k ≤ C := Nat.le_max_left _ _
  have hHitC : hitCodeDoorsCodeBitsBoundFull 0 w ≤ C := Nat.le_max_right _ _
  have hCLtPow : C < 2 ^ d := quadratic_lt_pow_four_mul_plus M
  have ⟨hInhab, hWorkAll, hWorkGap, hWorkDep⟩ :=
    storedCircuit_scalarMask_parity_family k T M C (by omega) hT hParC
  obtain ⟨f, hf⟩ := exists_truthTablePadded_defeating_codeBits k d C hCLtPow
  have hdLeK : d ≤ k := by omega
  have hCLtLoose : C ≤ truthTableCodeBitsBound d := by
    unfold truthTableCodeBitsBound
    have hPowLe : 2 ^ d ≤ (4 * d + 20) * 2 ^ d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hCodeGap : StoredResourceGap read (truthTablePaddedScore k d f)
      ⟨M, C, W⟩ ⟨M, truthTableCodeBitsBound d, W⟩ := by
    refine ⟨⟨le_rfl, hCLtLoose, le_rfl⟩, truthTablePaddedStoredCode k d hdLeK f,
      ⟨Nat.zero_le M, truthTablePaddedStoredCode_codeBits_le k d hdLeK f,
        (truthTablePaddedStoredCode_workWithin k d hdLeK f).mono
          (show 2 * d + 3 ≤ W by omega)⟩, ?_⟩
    intro bounded hB
    rw [truthTablePaddedStoredCode_score k d hdLeK f]
    exact hf bounded hB.2.1
  have hkPos : 1 ≤ k := by omega
  let learner : StoredCircuitCode (parityIface k) k :=
    hitCodeDoorsLearnerCode (iface := parityIface k) (obsCount := k)
      (parityIface_two k) ⟨0, hkPos⟩ w
  have hLearnerFits : StoredCodeWithin read ⟨2 * w + 1, C, W⟩ learner := by
    refine ⟨le_rfl, (hitCodeDoorsLearnerCode_codeBits_le _ _ _).trans hHitC, ?_⟩
    exact (hitCodeDoorsLearnerCode_workWithin (iface := parityIface k) (obsCount := k)
      (parityIface_two k) read ⟨0, hkPos⟩ w).mono
      (by change 7 * w + 2 + 8 ≤ W; omega)
  have hLearnerScore :
      polyHitDoorSolvedScore k w (2 ^ w) (learner.toCostedPolyAgent read).agent = 2 ^ w :=
    polyHitDoorLearner_solves_all (k := k) (w := w) hkPos
  have hMemAll : ∀ (C' W' : Nat) (bounded : StoredCircuitCode (parityIface k) k),
      StoredCodeWithin read ⟨M, C', W'⟩ bounded →
      polyHitDoorSolvedScore k w (2 ^ w) (bounded.toCostedPolyAgent read).agent ≤ 2 ^ M := by
    intro _ _ bounded hB
    exact (polyHitDoorSolvedScore_le_of_code k w (2 ^ w) bounded).trans
      (Nat.pow_le_pow_right (by decide) hB.1)
  have hMemGap : StoredResourceGap read (polyHitDoorSolvedScore k w (2 ^ w))
      ⟨M, C, W⟩ ⟨2 * w + 1, C, W⟩ := by
    refine ⟨⟨show M ≤ 2 * w + 1 by omega, le_rfl, le_rfl⟩, learner, hLearnerFits,
      fun bounded hB => ?_⟩
    have hLe := hMemAll C W bounded hB
    have hPowLt : 2 ^ M < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [hLearnerScore]
    omega
  exact ⟨hInhab, ⟨hWorkAll, hWorkGap, hWorkDep⟩,
    ⟨f, fun _ _ bounded hB => hf bounded hB.2.1, hCodeGap,
      hCodeGap.staticCodeDependent Nat.lt_irrefl⟩,
    ⟨hMemAll, hMemGap, hMemGap.memoryDependent Nat.lt_irrefl⟩⟩

theorem codeDoors_and_parity_threeAxis_separation (M T : Nat) (hT : 1 ≤ T) :
    let k := 4 * M + 21
    let d := 4 * M + 19
    let w := M + 4
    let W := 2 * k
    let C := max (parityCodeBitsBound (max k 2) k) (hitCodeDoorsCodeBitsBoundFull 0 w)
    let readK := rewardHitProbe codeDoorsKernelIface
    let archK := (storedCircuitKernelClass codeDoorsKernelIface 1 readK).toParameterizedClass
    let scoreK := hitCodeDoorsSolvedScore codeDoorsQuietPercept codeDoorsHitPercept w (2 ^ w)
    (∀ code : StoredCircuitCode (PolyInterface.ofFixed codeDoorsKernelIface) 1,
      StoredCodeWithin readK ⟨M, C, W⟩ code →
      ∃ assignment : Fin (M + 3) → Fin (2 ^ (M + 5)),
        ¬ ∀ slot, SolvesSlot (codeDoors codeDoorsKernelIface codeDoorsQuietPercept (M + 5))
          (codeDoorsGoals codeDoorsQuietPercept (M + 5)) (M + 5) (M + 2) assignment
          (code.toCostedPolyAgent readK).toKernel.agent (2 ^ w) slot) ∧
    ResourceGap ResourceBudget.le (WithinResourceBudget archK) scoreK
      ⟨M, C, W⟩ ⟨2 * w + 1, C, W⟩ ∧
    StoredResourceGap (scalarMaskProbe (parityIface k))
      (sourceParityStreamScore
        (parityChannelToSource (parityIface_two k)
          (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)) rfl) T)
      ⟨M, C, W⟩ ⟨M, C, W + 3⟩ ∧
    ∃ f : (Fin d → Bool) → Bool,
      StoredResourceGap (scalarMaskProbe (parityIface k)) (truthTablePaddedScore k d f)
        ⟨M, C, W⟩ ⟨M, truthTableCodeBitsBound d, W⟩ := by
  let k := 4 * M + 21
  let d := 4 * M + 19
  let w := M + 4
  let W := 2 * k
  let C := max (parityCodeBitsBound (max k 2) k) (hitCodeDoorsCodeBitsBoundFull 0 w)
  have hHitC : hitCodeDoorsCodeBitsBoundFull 0 w ≤ C := Nat.le_max_right _ _
  have hHitW : 7 * w + 10 ≤ W := by omega
  have hMemPart := hitCodeDoors_storedCircuit_memoryAxis_gap M C W hHitC hHitW
  have hThree := storedCircuit_unified_threeAxis_separation M T hT
  obtain ⟨_, ⟨_, hWorkGap, _⟩, ⟨f, _, hCodeGap, _⟩, _⟩ := hThree
  exact ⟨fun code hFits =>
      codeDoors_storedCircuit_beyondCapacity codeDoorsKernelIface (by decide)
        codeDoorsQuietPercept (rewardHitProbe codeDoorsKernelIface) (M + 1) C W (2 ^ w)
        (by omega) code
        (hFits.mono (tight := ⟨M, C, W⟩) (loose := ⟨M + 1, C, W⟩) ⟨Nat.le_succ M, le_rfl, le_rfl⟩),
    hMemPart.2.2.2.2.2, hWorkGap, ⟨f, hCodeGap⟩⟩

end AcornVerif.PolyWorkMemoryThreeAxis
