module

public import AcornContractsVerif.PolyWorkMemory

@[expose] public section

namespace AcornVerif.PolyWorkMemorySep
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Targets.TrackBRung
open AcornVerif.PolyWork AcornVerif.PolyWorkMemory

private theorem snocWire_castSucc_sep {α : Type} {n : Nat} (env : Fin n → α) (v : α) (i : Fin n) :
    snocWire env v i.castSucc = env i := by
  simp [snocWire, i.isLt]

private theorem snocWire_last_sep {α : Type} {n : Nat} (env : Fin n → α) (v : α) :
    snocWire env v (Fin.last n) = v := by
  simp [snocWire]

private theorem legalizeAction_all_sep {iface : PolyInterface} (a : PolyAction iface) :
    legalizeAction (ActionMask.all iface.maxActions) a = a := by
  unfold legalizeAction
  have hAll : (ActionMask.all iface.maxActions).allowed[a] = true := ActionMask.all_legal a
  simp only [hAll, ↓reduceIte]

private theorem exists_not_mem_finset_coord_sep {α : Type} {k : Nat}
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

def memParityEvalScore (m : Nat)
    (act : (Fin m → Bool) → PolyPercept (parityIface 0) → PolyAction (parityIface 0)) : Nat :=
  ∑ mem : Fin m → Bool,
    if (act mem (defaultPolyPercept (parityIface 0))).val =
        (workBitAct (parityIface_two 0) (boolParity m mem)).val
    then 1 else 0

def smuggleMemParityCircuitAgent (m : Nat) :
    CircuitWorkAgent (parityIface 0) (Fin 0) (scalarMaskProbe (parityIface 0)) where
  Memory := Fin m → Bool
  initial := fun _ => false
  step mem := .halt (workBitAct (parityIface_two 0) (boolParity m mem), mem)
  maxWorkPerStep := 3
  workBounded mem percept := by
    change 0 + legalizeReads percept.available
      (workBitAct (parityIface_two 0) (boolParity m mem)) ≤ 3
    rw [Nat.zero_add]
    exact legalizeReads_le_succ percept.available _

theorem smuggleMemParityCircuitAgent_score (m : Nat) :
    memParityEvalScore m (fun mem p =>
      ((smuggleMemParityCircuitAgent m).toCostedPolyAgent.agent.act mem p).1) = 2 ^ m := by
  unfold memParityEvalScore
  have hEach : ∀ mem : Fin m → Bool,
      (((smuggleMemParityCircuitAgent m).toCostedPolyAgent.agent.act mem
        (defaultPolyPercept (parityIface 0))).1.val =
        (workBitAct (parityIface_two 0) (boolParity m mem)).val) := fun mem => by
    change (legalizeAction (ActionMask.all (parityIface 0).maxActions)
      (workBitAct (parityIface_two 0) (boolParity m mem))).val = _
    rw [legalizeAction_all_sep]
  simp [hEach]

theorem smuggleMemParityCircuitAgent_workWithin (m : Nat) :
    WorkWithin (smuggleMemParityCircuitAgent m).toCostedPolyAgent 3 :=
  (smuggleMemParityCircuitAgent m).toCostedPolyAgent_workWithin

theorem storedCircuit_memParity_score_le_half (m : Nat)
    (code : StoredCircuitCode (parityIface 0) 0) (hMem : code.memBits = m)
    (hWork : WorkWithin (code.toCostedPolyAgent (scalarMaskProbe (parityIface 0))) (2 * m)) :
    2 * memParityEvalScore m (fun mem p =>
      ((code.toCostedPolyAgent (scalarMaskProbe (parityIface 0))).agent.act
        (fun i => mem (i.cast hMem)) p).1) ≤ 2 ^ m := by
  classical
  subst hMem
  let read := scalarMaskProbe (parityIface 0)
  let p0 := defaultPolyPercept (parityIface 0)
  let hitPred : (Fin code.memBits → Bool) → Bool := fun mem =>
    decide (((code.toCostedPolyAgent read).agent.act mem p0).1.val =
      (workBitAct (parityIface_two 0) (boolParity code.memBits mem)).val)
  let depsAt : (Fin code.memBits → Bool) → Finset (Fin code.memBits) := fun mem =>
    code.program.memBranchDeps read p0 mem
  have hDepsLt : ∀ mem, (depsAt mem).card < code.memBits := fun mem => by
    have hTwo := code.program.two_mul_memBranchDeps_card_le_ops read p0 mem
    have hB := (code.workWithin_iff read (2 * code.memBits)).mp hWork mem p0
    have hLeg := legalizeReads_ge_one p0.available (code.program.eval read p0 Fin.elim0 mem).1
    dsimp only [depsAt]
    omega
  let chooseFree (S : Finset (Fin code.memBits)) (hS : S.card < code.memBits) :
      Fin code.memBits :=
    Classical.choose (exists_not_mem_finset_coord_sep Function.injective_id S hS)
  let freeCoord : (Fin code.memBits → Bool) → Fin code.memBits := fun mem =>
    chooseFree (depsAt mem) (hDepsLt mem)
  have hFreeNotDep : ∀ mem, freeCoord mem ∉ depsAt mem := fun mem =>
    Classical.choose_spec
      (exists_not_mem_finset_coord_sep Function.injective_id (depsAt mem) (hDepsLt mem))
  let partner : (Fin code.memBits → Bool) → (Fin code.memBits → Bool) := fun mem =>
    flipCoord mem (freeCoord mem)
  have hAgree : ∀ mem s, s ∈ code.program.allBranchDeps read p0 mem →
      readStoredSource read p0 mem s = readStoredSource read p0 (partner mem) s := by
    intro mem s hS
    cases s with
    | inl x => cases x <;> rfl
    | inr a =>
      have hInMem : a ∈ depsAt mem := by
        unfold depsAt MemoryCircuitTree.memBranchDeps
        exact Finset.mem_biUnion.mpr ⟨.inr a, hS, Finset.mem_singleton_self a⟩
      have hNe : a ≠ freeCoord mem := fun hEq => hFreeNotDep mem (hEq ▸ hInMem)
      exact (flipCoord_ne mem hNe).symm
  have hTreeEq : ∀ mem,
      (code.program.eval read p0 Fin.elim0 mem).1 =
        (code.program.eval read p0 Fin.elim0 (partner mem)).1 ∧
      depsAt mem = depsAt (partner mem) := by
    intro mem
    obtain ⟨hEval, hAll, _⟩ :=
      code.program.eq_of_agree_allBranchDeps read p0 p0 mem (partner mem) (hAgree mem)
    refine ⟨hEval, ?_⟩
    unfold depsAt MemoryCircuitTree.memBranchDeps
    rw [hAll]
  have hChooseCongr : ∀ (S₁ S₂ : Finset (Fin code.memBits))
      (h₁ : S₁.card < code.memBits) (h₂ : S₂.card < code.memBits),
      S₁ = S₂ → chooseFree S₁ h₁ = chooseFree S₂ h₂ := by
    rintro S _ h₁ h₂ rfl
    rfl
  have hFreeEq : ∀ mem, freeCoord (partner mem) = freeCoord mem := fun mem =>
    hChooseCongr (depsAt (partner mem)) (depsAt mem)
      (hDepsLt (partner mem)) (hDepsLt mem) (hTreeEq mem).2.symm
  have hInvol : ∀ mem, partner (partner mem) = mem := fun mem => by
    dsimp only [partner]
    rw [hFreeEq mem, flipCoord_involutive]
  have hHitFlip : ∀ mem, hitPred mem = true → hitPred (partner mem) = false := by
    intro mem hTrue
    have hActEq : ((code.toCostedPolyAgent read).agent.act (partner mem) p0).1 =
        ((code.toCostedPolyAgent read).agent.act mem p0).1 := by
      simp only [StoredCircuitCode.toCostedPolyAgent, (hTreeEq mem).1]
    have hMatch := decide_eq_true_eq.mp hTrue
    change decide (((code.toCostedPolyAgent read).agent.act (partner mem) p0).1.val =
      (workBitAct (parityIface_two 0) (boolParity code.memBits (partner mem))).val) = false
    rw [hActEq, hMatch]
    dsimp only [partner]
    rw [boolParity_flipCoord]
    cases boolParity code.memBits mem <;> simp [workBitAct]
  let S := Finset.univ.filter (fun mem : Fin code.memBits → Bool => hitPred mem = true)
  let M := Finset.univ.filter (fun mem : Fin code.memBits → Bool => hitPred mem = false)
  have hSCard : memParityEvalScore code.memBits (fun mem p =>
      ((code.toCostedPolyAgent read).agent.act (fun i => mem (i.cast rfl)) p).1) = S.card := by
    unfold memParityEvalScore
    simp [S, hitPred, p0, Finset.sum_boole]
  have hSLeM : S.card ≤ M.card := by
    refine Finset.card_le_card_of_injOn partner ?_ ?_
    · intro mem hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHitFlip mem (Finset.mem_filter.mp hM).2⟩
    · intro m₁ _ m₂ _ hEq
      have := congrArg partner hEq
      rwa [hInvol m₁, hInvol m₂] at this
  have hSumCard : S.card + M.card = 2 ^ code.memBits := by
    have hNeg : M = Finset.univ.filter (fun mem : Fin code.memBits → Bool =>
        ¬ hitPred mem = true) := by
      ext mem
      simp [M]
    rw [hNeg, Finset.card_filter_add_card_filter_not]
    simp
  rw [hSCard]
  omega

def parityMemStoredAux {m : Nat} :
    (rem : Nat) → {n : Nat} → Fin n → (Fin rem → Fin m) →
      MemoryCircuitTree (parityIface 0) 0 m n
  | 0, _, acc, _ =>
    .branch acc (.halt (workBitAct (parityIface_two 0) false))
      (.halt (workBitAct (parityIface_two 0) true))
  | rem + 1, n, acc, addrs =>
    .readMem (addrs 0) <|
      .gate2 Gate2Op.xor acc.castSucc (Fin.last n) <|
        parityMemStoredAux rem (Fin.last (n + 1)) (fun i => addrs i.succ)

private theorem parityMemStoredAux_eval {m : Nat} (percept : PolyPercept (parityIface 0))
    (mem : Fin m → Bool) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n) (addrs : Fin rem → Fin m),
      (parityMemStoredAux rem acc addrs).eval (scalarMaskProbe (parityIface 0)) percept env mem =
        (workBitAct (parityIface_two 0)
          (Bool.xor (env acc) (boolParity rem (fun i => mem (addrs i)))), mem)
  | 0, _, env, acc, _ => by
    simp only [parityMemStoredAux, MemoryCircuitTree.eval, boolParity, Bool.xor_false]
    cases env acc <;> rfl
  | rem + 1, n, env, acc, addrs => by
    simp only [parityMemStoredAux, MemoryCircuitTree.eval, snocWire_castSucc_sep,
      snocWire_last_sep, Gate2Op.xor_apply]
    rw [parityMemStoredAux_eval percept mem rem]
    simp only [snocWire_last_sep, boolParity]
    have hAssoc : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
      intro a b c
      cases a <;> cases b <;> cases c <;> rfl
    rw [hAssoc]

private theorem parityMemStoredAux_ops {m : Nat} (percept : PolyPercept (parityIface 0))
    (mem : Fin m → Bool) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n) (addrs : Fin rem → Fin m),
      (parityMemStoredAux rem acc addrs).ops (scalarMaskProbe (parityIface 0)) percept env mem =
        2 * rem + 1
  | 0, _, _, _, _ => by
    simp only [parityMemStoredAux, MemoryCircuitTree.ops]
    split <;> rfl
  | rem + 1, n, env, acc, addrs => by
    simp only [parityMemStoredAux, MemoryCircuitTree.ops]
    rw [parityMemStoredAux_ops percept mem rem]
    omega

def parityMemStoredCode (m : Nat) : StoredCircuitCode (parityIface 0) 0 where
  memBits := m
  program :=
    match m with
    | 0 => .halt (workBitAct (parityIface_two 0) false)
    | j + 1 =>
      .readMem ⟨0, Nat.zero_lt_succ j⟩ <|
        parityMemStoredAux j ⟨0, Nat.zero_lt_one⟩ (fun i => i.succ)

theorem parityMemStoredCode_eval (m : Nat) (percept : PolyPercept (parityIface 0))
    (mem : Fin m → Bool) :
    (parityMemStoredCode m).program.eval (scalarMaskProbe (parityIface 0)) percept Fin.elim0 mem =
      (workBitAct (parityIface_two 0) (boolParity m mem), mem) := by
  cases m with
  | zero => rfl
  | succ j =>
    simp only [parityMemStoredCode, MemoryCircuitTree.eval]
    rw [parityMemStoredAux_eval]
    simp only [snocWire, Nat.not_lt_zero, ↓reduceDIte, boolParity]
    rfl

theorem parityMemStoredCode_ops {m : Nat} (hm : 1 ≤ m) (percept : PolyPercept (parityIface 0))
    (mem : Fin m → Bool) :
    (parityMemStoredCode m).program.ops (scalarMaskProbe (parityIface 0)) percept Fin.elim0 mem =
      2 * m := by
  cases m with
  | zero => omega
  | succ j =>
    simp only [parityMemStoredCode, MemoryCircuitTree.ops]
    rw [parityMemStoredAux_ops]
    omega

theorem parityMemStoredCode_workWithin {m : Nat} (hm : 1 ≤ m) :
    WorkWithin ((parityMemStoredCode m).toCostedPolyAgent (scalarMaskProbe (parityIface 0)))
      (2 * m + 3) := by
  refine ((parityMemStoredCode m).workWithin_iff (scalarMaskProbe (parityIface 0)) _).mpr
    fun mem percept => ?_
  have hOps : (parityMemStoredCode m).program.ops (scalarMaskProbe (parityIface 0))
      percept Fin.elim0 mem = 2 * m := parityMemStoredCode_ops hm percept mem
  have hLeg := legalizeReads_le_succ percept.available
    ((parityMemStoredCode m).program.eval (scalarMaskProbe (parityIface 0)) percept Fin.elim0 mem).1
  have hMax : (parityIface 0).maxActions.word.toNat + 1 = 3 := rfl
  exact Nat.add_le_add hOps.le (hLeg.trans hMax.le)

theorem parityMemStoredCode_score (m : Nat) :
    memParityEvalScore m (fun mem p =>
      (((parityMemStoredCode m).toCostedPolyAgent
        (scalarMaskProbe (parityIface 0))).agent.act mem p).1) = 2 ^ m := by
  unfold memParityEvalScore
  have hEach : ∀ mem : Fin m → Bool,
      ((((parityMemStoredCode m).toCostedPolyAgent
        (scalarMaskProbe (parityIface 0))).agent.act mem
        (defaultPolyPercept (parityIface 0))).1.val =
        (workBitAct (parityIface_two 0) (boolParity m mem)).val) := fun mem => by
    change (legalizeAction (ActionMask.all (parityIface 0).maxActions)
      ((parityMemStoredCode m).program.eval (scalarMaskProbe (parityIface 0))
        (defaultPolyPercept (parityIface 0)) Fin.elim0 mem).1).val = _
    rw [legalizeAction_all_sep]
    exact congrArg (fun p => p.1.val)
      (parityMemStoredCode_eval m (defaultPolyPercept (parityIface 0)) mem)
  simp [hEach]

theorem storedCircuit_memParity_vs_circuitWork_separation {m : Nat} (hm : 1 ≤ m) :
    (WorkWithin (smuggleMemParityCircuitAgent m).toCostedPolyAgent 3 ∧
      memParityEvalScore m (fun mem p =>
        ((smuggleMemParityCircuitAgent m).toCostedPolyAgent.agent.act mem p).1) = 2 ^ m) ∧
    (∀ code : StoredCircuitCode (parityIface 0) 0, (hMem : code.memBits = m) →
      WorkWithin (code.toCostedPolyAgent (scalarMaskProbe (parityIface 0))) (2 * m) →
      2 * memParityEvalScore m (fun mem p =>
        ((code.toCostedPolyAgent (scalarMaskProbe (parityIface 0))).agent.act
          (fun i => mem (i.cast hMem)) p).1) ≤ 2 ^ m) ∧
    (WorkWithin ((parityMemStoredCode m).toCostedPolyAgent (scalarMaskProbe (parityIface 0)))
        (2 * m + 3) ∧
      memParityEvalScore m (fun mem p =>
        (((parityMemStoredCode m).toCostedPolyAgent
          (scalarMaskProbe (parityIface 0))).agent.act mem p).1) = 2 ^ m) :=
  ⟨⟨smuggleMemParityCircuitAgent_workWithin m, smuggleMemParityCircuitAgent_score m⟩,
    fun code hMem hWork => storedCircuit_memParity_score_le_half m code hMem hWork,
    ⟨parityMemStoredCode_workWithin hm, parityMemStoredCode_score m⟩⟩

def innerProd (m : Nat) (x q : Fin m → Bool) : Bool :=
  boolParity m (fun i => x i && q i)

theorem innerProd_xor_left (m : Nat) (x y q : Fin m → Bool) :
    innerProd m (fun i => Bool.xor (x i) (y i)) q =
      Bool.xor (innerProd m x q) (innerProd m y q) := by
  unfold innerProd
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [boolParity]
    have hDist : ((Bool.xor (x 0) (y 0)) && q 0) = Bool.xor (x 0 && q 0) (y 0 && q 0) := by
      cases x 0 <;> cases y 0 <;> cases q 0 <;> rfl
    rw [hDist, ih (fun i => x i.succ) (fun i => y i.succ) (fun i => q i.succ)]
    cases (x 0 && q 0) <;> cases (y 0 && q 0) <;>
      cases boolParity k (fun i => x i.succ && q i.succ) <;>
      cases boolParity k (fun i => y i.succ && q i.succ) <;> rfl

theorem innerProd_flipCoord_right {m : Nat} (x q : Fin m → Bool) (j : Fin m)
    (hx : x j = true) :
    innerProd m x (flipCoord q j) = !(innerProd m x q) := by
  unfold innerProd
  have hFun : (fun i => x i && flipCoord q j i) = flipCoord (fun i => x i && q i) j := by
    funext i
    unfold flipCoord
    by_cases hEq : i = j
    · subst hEq
      simp [hx]
    · simp [hEq]
  rw [hFun, boolParity_flipCoord]

private def boolSign (b : Bool) : Int :=
  if b then -1 else 1

private theorem boolSign_xor (a b : Bool) :
    boolSign (Bool.xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> decide

private theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> decide

private theorem sum_innerProd_sign_eq_zero {m : Nat} (d : Fin m → Bool)
    (hNe : ∃ j : Fin m, d j = true) :
    ∑ q : Fin m → Bool, boolSign (innerProd m d q) = 0 := by
  obtain ⟨j, hj⟩ := hNe
  have hNeg : (∑ q : Fin m → Bool, boolSign (innerProd m d q)) =
      -(∑ q : Fin m → Bool, boolSign (innerProd m d q)) := by
    calc (∑ q : Fin m → Bool, boolSign (innerProd m d q))
        = ∑ q : Fin m → Bool, boolSign (innerProd m d (flipCoord q j)) := by
          refine (Fintype.sum_equiv
            ⟨fun q => flipCoord q j, fun q => flipCoord q j,
              fun q => flipCoord_involutive q j, fun q => flipCoord_involutive q j⟩
            _ _ (fun _ => rfl)).symm
      _ = ∑ q : Fin m → Bool, -boolSign (innerProd m d q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [innerProd_flipCoord_right d q j hj, boolSign_not]
      _ = -(∑ q : Fin m → Bool, boolSign (innerProd m d q)) :=
          Finset.sum_neg_distrib (f := fun q => boolSign (innerProd m d q))
  omega

theorem innerProd_ortho_card_mul_le (m : Nat) (A Q : Finset (Fin m → Bool))
    (hOrtho : ∀ x ∈ A, ∀ q ∈ Q, innerProd m x q = false) :
    A.card * Q.card ≤ 2 ^ m := by
  by_cases hA : A.card = 0
  · simp [hA]
  · let S : (Fin m → Bool) → Int := fun q => ∑ x ∈ A, boolSign (innerProd m x q)
    have hLow : (Q.card : Int) * ((A.card : Int) * (A.card : Int)) ≤
        ∑ q : Fin m → Bool, S q * S q := by
      have hOnQ : ∀ q ∈ Q, S q * S q = (A.card : Int) * (A.card : Int) := fun q hq => by
        have hSq : S q = (A.card : Int) := by
          unfold S
          calc ∑ x ∈ A, boolSign (innerProd m x q)
              = ∑ _ ∈ A, (1 : Int) := Finset.sum_congr rfl fun x hx => by
                rw [hOrtho x hx q hq]; rfl
            _ = (A.card : Int) := by simp
        rw [hSq]
      calc (Q.card : Int) * ((A.card : Int) * (A.card : Int))
          = ∑ _ ∈ Q, ((A.card : Int) * (A.card : Int)) := by simp
        _ = ∑ q ∈ Q, S q * S q := Finset.sum_congr rfl fun q hq => (hOnQ q hq).symm
        _ ≤ ∑ q : Fin m → Bool, S q * S q := by
          refine Finset.sum_le_univ_sum_of_nonneg fun q => ?_
          cases S q with
          | ofNat n => exact Int.natCast_nonneg (n * n)
          | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))
    have hHigh : ∑ q : Fin m → Bool, S q * S q = (A.card : Int) * (2 ^ m : Int) := by
      have hExpand : ∀ q : Fin m → Bool,
          S q * S q = ∑ x ∈ A, ∑ y ∈ A, boolSign (innerProd m (fun i => Bool.xor (x i) (y i)) q) :=
        fun q => by
          unfold S
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [innerProd_xor_left, boolSign_xor]
      simp_rw [hExpand]
      rw [Finset.sum_comm]
      have hMid : ∑ x ∈ A, ∑ q : Fin m → Bool, ∑ y ∈ A,
            boolSign (innerProd m (fun i => Bool.xor (x i) (y i)) q) =
          ∑ x ∈ A, ∑ y ∈ A, ∑ q : Fin m → Bool,
            boolSign (innerProd m (fun i => Bool.xor (x i) (y i)) q) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hMid]
      have hInner : ∀ x ∈ A,
          ∑ y ∈ A, ∑ q : Fin m → Bool,
            boolSign (innerProd m (fun i => Bool.xor (x i) (y i)) q) = (2 ^ m : Int) := by
        intro x hx
        have hTerm : ∀ y ∈ A,
            (∑ q : Fin m → Bool, boolSign (innerProd m (fun i => Bool.xor (x i) (y i)) q)) =
              if y = x then (2 ^ m : Int) else 0 := by
          intro y _
          by_cases hEq : y = x
          · subst hEq
            simp only [ite_true]
            have hZero : ∀ q : Fin m → Bool,
                boolSign (innerProd m (fun i => Bool.xor (y i) (y i)) q) = 1 := fun q => by
              have hF : (fun i => Bool.xor (y i) (y i) && q i) = fun _ => false := by
                funext i
                cases y i <;> rfl
              have hPar : ∀ k : Nat, boolParity k (fun _ => false) = false := fun k => by
                induction k with
                | zero => rfl
                | succ k ih => simpa [boolParity] using ih
              unfold innerProd
              rw [hF, hPar]
              rfl
            simp_rw [hZero]
            simp
          · simp only [hEq, ite_false]
            apply sum_innerProd_sign_eq_zero
            by_contra hAllFalse
            apply hEq
            funext j
            have hNotTrue : Bool.xor (x j) (y j) ≠ true := fun hT => hAllFalse ⟨j, hT⟩
            cases hxJ : x j <;> cases hyJ : y j <;> simp [hxJ, hyJ] at hNotTrue ⊢
        rw [Finset.sum_congr rfl hTerm, Finset.sum_ite_eq' A x]
        simp [hx]
      rw [Finset.sum_congr rfl hInner]
      simp
    have hInt : (Q.card : Int) * ((A.card : Int) * (A.card : Int)) ≤
        (A.card : Int) * (2 ^ m : Int) := hLow.trans_eq hHigh
    have hAPos : (0 : Int) < (A.card : Int) := by omega
    have hMul : (A.card : Int) * ((A.card : Int) * (Q.card : Int)) ≤
        (A.card : Int) * (2 ^ m : Int) := by
      have hComm : (A.card : Int) * ((A.card : Int) * (Q.card : Int)) =
          (Q.card : Int) * ((A.card : Int) * (A.card : Int)) := by
        rw [Int.mul_comm (Q.card : Int), Int.mul_assoc]
      rwa [hComm]
    have hCancel : (A.card : Int) * (Q.card : Int) ≤ (2 ^ m : Int) :=
      Int.le_of_mul_le_mul_left hMul hAPos
    exact_mod_cast hCancel

def innerProdIface (m : Nat) : PolyInterface := parityIface (m + 2)

theorem innerProdIface_two (m : Nat) : 2 ≤ (innerProdIface m).maxActions.word.toNat :=
  parityIface_two (m + 2)

def innerProdLoadPercept (m : Nat) (t : Fin m) (bit : Bool) : PolyPercept (innerProdIface m) where
  obs :=
    { tokens := []
      tokensBounded := Nat.zero_le 0
      scalars := Vector.replicate (m + 2) (Bounded32.project unitSigned .zero)
      scalarMask := Vector.ofFn fun idx : Fin (m + 2) =>
        if idx.val < m then decide (idx.val = t.val)
        else if idx.val = m then bit
        else false }
  available := ActionMask.all (innerProdIface m).maxActions
  reward := .zero
  signals := #v[]

def innerProdQueryPercept (m : Nat) (q : Fin m → Bool) : PolyPercept (innerProdIface m) where
  obs :=
    { tokens := []
      tokensBounded := Nat.zero_le 0
      scalars := Vector.replicate (m + 2) (Bounded32.project unitSigned .zero)
      scalarMask := Vector.ofFn fun idx : Fin (m + 2) =>
        if h : idx.val < m then q ⟨idx.val, h⟩
        else if idx.val = m then false
        else true }
  available := ActionMask.all (innerProdIface m).maxActions
  reward := .zero
  signals := #v[]

def innerProdStreamWorld (m : Nat) (x q : Fin m → Bool) : PolyWorld (innerProdIface m) where
  State := Nat × Nat
  step state action :=
    if state.1 < m then
      (state.1 + 1, state.2)
    else if state.1 = m then
      let hit := decide (action.val = (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
      (state.1 + 1, state.2 + if hit then 1 else 0)
    else
      (state.1 + 1, state.2)
  percept state :=
    if h : state.1 < m then
      innerProdLoadPercept m ⟨state.1, h⟩ (x ⟨state.1, h⟩)
    else if state.1 = m then
      innerProdQueryPercept m q
    else
      defaultPolyPercept (innerProdIface m)

def innerProdStreamScore (m : Nat) (agent : PolyAgent (innerProdIface m)) : Nat :=
  ∑ x : Fin m → Bool, ∑ q : Fin m → Bool,
    (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) (m + 1)).2

private theorem innerProdStream_state_fst (m : Nat) (x q : Fin m → Bool)
    (agent : PolyAgent (innerProdIface m)) :
    ∀ t : Nat, (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := innerProdStream_state_fst m x q agent t
    change ((innerProdStreamWorld m x q).step _ _).1 = t + 1
    dsimp only [innerProdStreamWorld]
    split
    · exact congrArg Nat.succ ih
    · split <;> exact congrArg Nat.succ ih

private theorem innerProdStream_hits_zero_le (m : Nat) (x q : Fin m → Bool)
    (agent : PolyAgent (innerProdIface m)) :
    ∀ t : Nat, t ≤ m →
      (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).2 = 0
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := innerProdStream_hits_zero_le m x q agent t (Nat.le_of_succ_le ht)
    have hFst := innerProdStream_state_fst m x q agent t
    have hLt : (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).1 < m := by
      rw [hFst]; omega
    change (if (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).1 < m then
        ((PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).1 + 1,
          (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).2)
      else _).2 = 0
    simp only [hLt, ↓reduceIte]
    exact ih

private theorem innerProdStream_hits_at_succ (m : Nat) (x q : Fin m → Bool)
    (agent : PolyAgent (innerProdIface m)) :
    (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) (m + 1)).2 =
      if decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
          (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
      then 1 else 0 := by
  have hFst := innerProdStream_state_fst m x q agent m
  have hSnd := innerProdStream_hits_zero_le m x q agent m le_rfl
  change (if (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).1 < m then _
    else if (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).1 = m then
      ((PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).1 + 1,
        (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).2 +
          if decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
            (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
          then 1 else 0)
    else _).2 = _
  simp only [hFst, Nat.lt_irrefl, ↓reduceIte, hSnd, Nat.zero_add]

theorem innerProdStreamScore_eq_sum_hits (m : Nat) (agent : PolyAgent (innerProdIface m)) :
    innerProdStreamScore m agent =
      ∑ x : Fin m → Bool, ∑ q : Fin m → Bool,
        if decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
            (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
        then 1 else 0 := by
  unfold innerProdStreamScore
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
  exact innerProdStream_hits_at_succ m x q agent

theorem innerProdStreamScore_le_full (m : Nat) (agent : PolyAgent (innerProdIface m)) :
    innerProdStreamScore m agent ≤ 2 ^ (2 * m) := by
  rw [innerProdStreamScore_eq_sum_hits]
  calc ∑ x : Fin m → Bool, ∑ q : Fin m → Bool,
        (if decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
            (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
          then 1 else 0)
      ≤ ∑ _ : Fin m → Bool, ∑ _ : Fin m → Bool, 1 := by
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
        split <;> decide
    _ = 2 ^ m * 2 ^ m := by simp
    _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]

private theorem innerProdStream_loop_q_indep (m : Nat) (x q₁ q₂ : Fin m → Bool)
    (agent : PolyAgent (innerProdIface m)) :
    ∀ t : Nat, t ≤ m →
      PolyKernel.loop (innerProdStreamWorld m x q₁) agent (0, 0) t =
        PolyKernel.loop (innerProdStreamWorld m x q₂) agent (0, 0) t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := innerProdStream_loop_q_indep m x q₁ q₂ agent t (Nat.le_of_succ_le ht)
    have hFst := innerProdStream_state_fst m x q₁ agent t
    change PolyKernel.interact (innerProdStreamWorld m x q₁) agent _ =
      PolyKernel.interact (innerProdStreamWorld m x q₂) agent _
    rw [← ih]
    generalize hL : PolyKernel.loop (innerProdStreamWorld m x q₁) agent (0, 0) t = pair
    have hFstP : pair.1.1 = t := by
      unfold PolyKernel.stateAt at hFst
      rw [hL] at hFst
      exact hFst
    have hLt : pair.1.1 < m := by omega
    simp only [PolyKernel.interact, innerProdStreamWorld, hLt, ↓reduceDIte, ↓reduceIte]

private theorem innerProdStream_percept_at_m (m : Nat) (x q : Fin m → Bool)
    (agent : PolyAgent (innerProdIface m)) :
    PolyKernel.perceptAt (innerProdStreamWorld m x q) agent (0, 0) m =
      innerProdQueryPercept m q := by
  have hFst := innerProdStream_state_fst m x q agent m
  change (if h : (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).1 < m then
      innerProdLoadPercept m ⟨_, h⟩ (x ⟨_, h⟩)
    else if (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) m).1 = m then
      innerProdQueryPercept m q
    else defaultPolyPercept (innerProdIface m)) = innerProdQueryPercept m q
  simp only [hFst, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]

def maskedParityCircuitAux {m : Nat} (Ans : Type) (onFalse onTrue : Ans) :
    (rem : Nat) → {n : Nat} → Fin n → (Fin rem → Bool) → (Fin rem → Fin (m + 2)) →
      CircuitTree (innerProdIface m) (Fin (m + 2)) Ans n
  | 0, _, acc, _, _ => .branch acc (.halt onFalse) (.halt onTrue)
  | rem + 1, n, acc, mask, coords =>
    if mask 0 then
      .probeObs (coords 0) <|
        .gate2 Bool.xor acc.castSucc (Fin.last n) <|
          maskedParityCircuitAux Ans onFalse onTrue rem (Fin.last (n + 1))
            (fun i => mask i.succ) (fun i => coords i.succ)
    else
      maskedParityCircuitAux Ans onFalse onTrue rem acc
        (fun i => mask i.succ) (fun i => coords i.succ)

private theorem maskedParityCircuitAux_eval {m : Nat} (Ans : Type) (onFalse onTrue : Ans)
    (percept : PolyPercept (innerProdIface m)) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n)
      (mask : Fin rem → Bool) (coords : Fin rem → Fin (m + 2)),
      (maskedParityCircuitAux Ans onFalse onTrue rem acc mask coords).eval
          (scalarMaskProbe (innerProdIface m)) percept env =
        if Bool.xor (env acc)
            (boolParity rem fun i =>
              mask i && scalarMaskProbe (innerProdIface m) percept (coords i))
        then onTrue else onFalse
  | 0, _, env, acc, _, _ => by
    simp only [maskedParityCircuitAux, CircuitTree.eval, boolParity, Bool.xor_false]
  | rem + 1, n, env, acc, mask, coords => by
    unfold maskedParityCircuitAux
    by_cases hM : mask 0 = true
    · simp only [hM, ↓reduceIte, CircuitTree.eval, snocWire_castSucc_sep, snocWire_last_sep]
      rw [maskedParityCircuitAux_eval Ans onFalse onTrue percept rem]
      simp only [snocWire_last_sep, boolParity, hM, Bool.true_and]
      have hAssoc : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      rw [hAssoc]
    · have hF : mask 0 = false := Bool.eq_false_iff.mpr hM
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      rw [maskedParityCircuitAux_eval Ans onFalse onTrue percept rem]
      simp only [boolParity, hF, Bool.false_and, Bool.false_xor]

private theorem maskedParityCircuitAux_ops_le {m : Nat} (Ans : Type) (onFalse onTrue : Ans)
    (percept : PolyPercept (innerProdIface m)) :
    ∀ (rem : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n)
      (mask : Fin rem → Bool) (coords : Fin rem → Fin (m + 2)),
      (maskedParityCircuitAux Ans onFalse onTrue rem acc mask coords).ops
          (scalarMaskProbe (innerProdIface m)) percept env ≤ 2 * rem + 1
  | 0, _, _, _, _, _ => by
    simp only [maskedParityCircuitAux, CircuitTree.ops]
    split <;> omega
  | rem + 1, n, env, acc, mask, coords => by
    unfold maskedParityCircuitAux
    split
    · simp only [CircuitTree.ops]
      have hSub := maskedParityCircuitAux_ops_le Ans onFalse onTrue percept rem
        (snocWire
          (snocWire env (scalarMaskProbe (innerProdIface m) percept (coords 0)))
          (Bool.xor
            (snocWire env (scalarMaskProbe (innerProdIface m) percept (coords 0)) acc.castSucc)
            (snocWire env (scalarMaskProbe (innerProdIface m) percept (coords 0)) (Fin.last n))))
        (Fin.last (n + 1)) (fun i => mask i.succ) (fun i => coords i.succ)
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hSub 1) 1) (by omega)
    · have ih := maskedParityCircuitAux_ops_le Ans onFalse onTrue percept rem env acc
        (fun i => mask i.succ) (fun i => coords i.succ)
      omega

def maskedParityCircuit {m : Nat} (Ans : Type) (onFalse onTrue : Ans)
    (mask : Fin m → Bool) : CircuitTree (innerProdIface m) (Fin (m + 2)) Ans 0 :=
  match m, mask with
  | 0, _ => .halt onFalse
  | k + 1, mask =>
    if mask 0 then
      .probeObs ⟨0, by omega⟩ <|
        maskedParityCircuitAux Ans onFalse onTrue k ⟨0, Nat.zero_lt_one⟩
          (fun i => mask i.succ) (fun i => ⟨i.val + 1, by omega⟩)
    else
      .const false <|
        maskedParityCircuitAux Ans onFalse onTrue k ⟨0, Nat.zero_lt_one⟩
          (fun i => mask i.succ) (fun i => ⟨i.val + 1, by omega⟩)

private theorem maskedParityCircuit_eval {m : Nat} (Ans : Type) (onFalse onTrue : Ans)
    (percept : PolyPercept (innerProdIface m)) (mask : Fin m → Bool) :
    (maskedParityCircuit Ans onFalse onTrue mask).eval
        (scalarMaskProbe (innerProdIface m)) percept Fin.elim0 =
      if boolParity m (fun i => mask i &&
          scalarMaskProbe (innerProdIface m) percept
            ⟨i.val, by change i.val < m + 2; omega⟩)
      then onTrue else onFalse := by
  cases m with
  | zero => rfl
  | succ k =>
    dsimp only [maskedParityCircuit]
    by_cases h0 : mask 0 = true
    · simp only [h0, ↓reduceIte, CircuitTree.eval]
      rw [maskedParityCircuitAux_eval]
      simp only [snocWire, Nat.not_lt_zero, ↓reduceDIte, boolParity, h0, Bool.true_and]
      rfl
    · have hF : mask 0 = false := Bool.eq_false_iff.mpr h0
      simp only [hF, Bool.false_eq_true, ↓reduceIte, CircuitTree.eval]
      rw [maskedParityCircuitAux_eval]
      simp only [snocWire, Nat.not_lt_zero, ↓reduceDIte, boolParity, hF, Bool.false_and,
        Bool.false_xor]
      rfl

private theorem maskedParityCircuit_ops_le {m : Nat} (hm : 1 ≤ m) (Ans : Type)
    (onFalse onTrue : Ans) (percept : PolyPercept (innerProdIface m)) (mask : Fin m → Bool) :
    (maskedParityCircuit Ans onFalse onTrue mask).ops
        (scalarMaskProbe (innerProdIface m)) percept Fin.elim0 ≤ 2 * m := by
  cases m with
  | zero => omega
  | succ k =>
    dsimp only [maskedParityCircuit]
    split
    · simp only [CircuitTree.ops]
      have hSub := maskedParityCircuitAux_ops_le Ans onFalse onTrue percept k
        (snocWire Fin.elim0
          (scalarMaskProbe (innerProdIface (k + 1)) percept ⟨0, by change 0 < k + 1 + 2; omega⟩))
        ⟨0, Nat.zero_lt_one⟩ (fun i => mask i.succ) (fun i => ⟨i.val + 1, by omega⟩)
      exact Nat.le_trans (Nat.add_le_add_right hSub 1) (by omega)
    · simp only [CircuitTree.ops]
      have hSub := maskedParityCircuitAux_ops_le Ans onFalse onTrue percept k
        (snocWire Fin.elim0 false) ⟨0, Nat.zero_lt_one⟩ (fun i => mask i.succ)
        (fun i => ⟨i.val + 1, by omega⟩)
      exact Nat.le_trans (Nat.add_le_add_right hSub 1) (by omega)

def innerProdMemEquiv (m : Nat) :
    (Fin (m + 1) × (Fin m → Bool)) ≃ Fin ((m + 1) * 2 ^ m) where
  toFun p := ⟨p.1.val * 2 ^ m + bitVecToNat m p.2, by
    have h1 := p.1.isLt
    have h2 := bitVecToNat_lt m p.2
    have hLe : (p.1.val + 1) * 2 ^ m ≤ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at hLe
    omega⟩
  invFun s :=
    (⟨s.val / 2 ^ m, by
        have hLt : s.val < 2 ^ m * (m + 1) := by
          simpa only [Nat.mul_comm (m + 1) (2 ^ m)] using s.isLt
        exact Nat.div_lt_of_lt_mul hLt⟩,
      natToBitVec m (s.val % 2 ^ m))
  left_inv p := by
    have h2 := bitVecToNat_lt m p.2
    have hPow : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have hDiv : (p.1.val * 2 ^ m + bitVecToNat m p.2) / 2 ^ m = p.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hPow, Nat.div_eq_of_lt h2, Nat.add_zero]
    have hMod : (p.1.val * 2 ^ m + bitVecToNat m p.2) % 2 ^ m = bitVecToNat m p.2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    exact Prod.ext (Fin.ext hDiv) (by simp only [hMod, natToBitVec_bitVecToNat])
  right_inv s := by
    have hModLt : s.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by decide))
    refine Fin.ext ?_
    simp only [bitVecToNat_natToBitVec m (s.val % 2 ^ m) hModLt]
    have hEq := Nat.div_add_mod s.val (2 ^ m)
    rw [Nat.mul_comm] at hEq
    exact hEq

def smuggleInnerProdStep (m : Nat)
    (state : Fin (m + 1) × (Fin m → Bool)) (self : Fin (((m + 1) * 2 ^ m - 1) + 1)) :
    CircuitTree (innerProdIface m) (Fin (m + 2))
      (PolyAction (innerProdIface m) × Fin (((m + 1) * 2 ^ m - 1) + 1)) 0 :=
  have hSz : ((m + 1) * 2 ^ m - 1) + 1 = (m + 1) * 2 ^ m := by
    have hPos : 0 < (m + 1) * 2 ^ m := Nat.mul_pos (Nat.succ_pos m) (Nat.pow_pos (by decide))
    omega
  let toState (p : Fin (m + 1) × (Fin m → Bool)) : Fin (((m + 1) * 2 ^ m - 1) + 1) :=
    Fin.cast hSz.symm (innerProdMemEquiv m p)
  if ht : state.1.val < m then
    .probeObs ⟨m, by omega⟩ <|
      .branch ⟨0, Nat.zero_lt_one⟩
        (.halt (workBitAct (innerProdIface_two m) false,
          toState (⟨state.1.val + 1, by omega⟩, updateBit state.2 ⟨state.1.val, ht⟩ false)))
        (.halt (workBitAct (innerProdIface_two m) false,
          toState (⟨state.1.val + 1, by omega⟩, updateBit state.2 ⟨state.1.val, ht⟩ true)))
  else
    maskedParityCircuit
      (PolyAction (innerProdIface m) × Fin (((m + 1) * 2 ^ m - 1) + 1))
      (workBitAct (innerProdIface_two m) false, self)
      (workBitAct (innerProdIface_two m) true, self)
      state.2

def smuggleInnerProdCircuitCode (m : Nat) :
    CircuitCode (innerProdIface m) (Fin (m + 2)) where
  memStates := (m + 1) * 2 ^ m - 1
  initial := ⟨0, by
    have hPos : 0 < (m + 1) * 2 ^ m := Nat.mul_pos (Nat.succ_pos m) (Nat.pow_pos (by decide))
    omega⟩
  step s :=
    have hSz : ((m + 1) * 2 ^ m - 1) + 1 = (m + 1) * 2 ^ m := by
      have hPos : 0 < (m + 1) * 2 ^ m := Nat.mul_pos (Nat.succ_pos m) (Nat.pow_pos (by decide))
      omega
    smuggleInnerProdStep m ((innerProdMemEquiv m).symm (Fin.cast hSz s)) s

theorem smuggleInnerProdCircuitCode_workWithin {m : Nat} (hm : 1 ≤ m) :
    WorkWithin
      ((smuggleInnerProdCircuitCode m).toCostedPolyAgent (scalarMaskProbe (innerProdIface m)))
      (2 * m + 3) := by
  refine ((smuggleInnerProdCircuitCode m).workWithin_iff
    (scalarMaskProbe (innerProdIface m)) _).mpr fun s percept => ?_
  have hLeg := legalizeReads_le_succ percept.available
    (((smuggleInnerProdCircuitCode m).step s).eval (scalarMaskProbe (innerProdIface m))
      percept Fin.elim0).1
  have hMax : (innerProdIface m).maxActions.word.toNat + 1 = 3 := rfl
  have hOps : ((smuggleInnerProdCircuitCode m).step s).ops (scalarMaskProbe (innerProdIface m))
      percept Fin.elim0 ≤ 2 * m := by
    dsimp only [smuggleInnerProdCircuitCode, smuggleInnerProdStep]
    split
    · simp only [CircuitTree.ops]
      split <;> omega
    · exact maskedParityCircuit_ops_le hm _ _ _ percept _
  omega

theorem smuggleInnerProdCircuitCode_score (m : Nat) :
    innerProdStreamScore m
      ((smuggleInnerProdCircuitCode m).toCostedPolyAgent
        (scalarMaskProbe (innerProdIface m))).agent = 2 ^ (2 * m) := by
  have hPos : 0 < (m + 1) * 2 ^ m := Nat.mul_pos (Nat.succ_pos m) (Nat.pow_pos (by decide))
  have hSz : ((m + 1) * 2 ^ m - 1) + 1 = (m + 1) * 2 ^ m := by omega
  let toState (p : Fin (m + 1) × (Fin m → Bool)) : Fin (((m + 1) * 2 ^ m - 1) + 1) :=
    Fin.cast hSz.symm (innerProdMemEquiv m p)
  have hCastCancel : ∀ s : Fin ((m + 1) * 2 ^ m), Fin.cast hSz (Fin.cast hSz.symm s) = s :=
    fun _ => Fin.ext rfl
  let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
    scalarMaskProbe (innerProdIface m)
  let agent := ((smuggleInnerProdCircuitCode m).toCostedPolyAgent read).agent
  have hLoad : ∀ (x q : Fin m → Bool) (t : Nat) (ht : t ≤ m),
      PolyKernel.memoryAt (innerProdStreamWorld m x q) agent (0, 0) t =
        toState (⟨t, by omega⟩, fun i : Fin m => if i.val < t then x i else false) := by
    intro x q t
    induction t with
    | zero =>
      intro _
      refine Fin.ext ?_
      change 0 = 0 * 2 ^ m + bitVecToNat m (fun _ => false)
      have hZ : ∀ k, bitVecToNat k (fun _ => false) = 0 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => simpa [bitVecToNat] using ih
      simp [hZ]
    | succ t ih =>
      intro ht
      have hPrev := ih (Nat.le_of_succ_le ht)
      have hFst := innerProdStream_state_fst m x q agent t
      have hTLt : t < m := by omega
      have hPercept : PolyKernel.perceptAt (innerProdStreamWorld m x q) agent (0, 0) t =
          innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩) := by
        change (if h : (PolyKernel.stateAt (innerProdStreamWorld m x q) agent (0, 0) t).1 < m then
            innerProdLoadPercept m ⟨_, h⟩ (x ⟨_, h⟩)
          else _) = _
        simp only [hFst, hTLt, ↓reduceDIte]
      change (agent.act (PolyKernel.memoryAt (innerProdStreamWorld m x q) agent (0, 0) t)
        (PolyKernel.perceptAt (innerProdStreamWorld m x q) agent (0, 0) t)).2 = _
      rw [hPrev, hPercept]
      have hSymm : (innerProdMemEquiv m).symm (Fin.cast hSz (toState
          (⟨t, by omega⟩, fun i : Fin m => if i.val < t then x i else false))) =
          (⟨t, by omega⟩, fun i : Fin m => if i.val < t then x i else false) := by
        dsimp only [toState]
        rw [hCastCancel, Equiv.symm_apply_apply]
      have hRead : read (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩)) ⟨m, by omega⟩ =
          x ⟨t, hTLt⟩ := by
        change (Vector.ofFn (fun idx : Fin (m + 2) =>
          if idx.val < m then decide (idx.val = t)
          else if idx.val = m then x ⟨t, hTLt⟩
          else false))[m] = x ⟨t, hTLt⟩
        rw [Vector.getElem_ofFn]
        simp
      have hUpd : updateBit (fun i : Fin m => if i.val < t then x i else false)
            ⟨t, hTLt⟩ (x ⟨t, hTLt⟩) =
          (fun i : Fin m => if i.val < t + 1 then x i else false) := by
        funext i
        unfold updateBit
        by_cases hEq : i = ⟨t, hTLt⟩
        · subst hEq; simp
        · have hNe : i.val ≠ t := fun eq => hEq (Fin.ext eq)
          have hIff : i.val < t + 1 ↔ i.val < t := by omega
          simp [hEq, hIff]
      change ((smuggleInnerProdStep m
        ((innerProdMemEquiv m).symm (Fin.cast hSz (toState
          (⟨t, by omega⟩, fun i : Fin m => if i.val < t then x i else false))))
        (toState (⟨t, by omega⟩, fun i : Fin m => if i.val < t then x i else false))).eval
        read (innerProdLoadPercept m ⟨t, hTLt⟩ (x ⟨t, hTLt⟩)) Fin.elim0).2 = _
      rw [hSymm]
      dsimp only [smuggleInnerProdStep]
      rw [dite_eq_left hTLt]
      simp only [CircuitTree.eval, snocWire, Nat.not_lt_zero, ↓reduceDIte, hRead]
      cases hX : x ⟨t, hTLt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hX] at hUpd
        exact congrArg toState (Prod.ext rfl hUpd)
      · simp only [↓reduceIte]
        rw [hX] at hUpd
        exact congrArg toState (Prod.ext rfl hUpd)
  rw [innerProdStreamScore_eq_sum_hits]
  have hHit : ∀ (x q : Fin m → Bool),
      decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
        (workBitAct (innerProdIface_two m) (innerProd m x q)).val) = true := by
    intro x q
    have hMem := hLoad x q m le_rfl
    have hFunEq : (fun i : Fin m => if i.val < m then x i else false) = x := by
      funext i; simp [i.isLt]
    rw [hFunEq] at hMem
    have hPercept := innerProdStream_percept_at_m m x q agent
    have hSymm : (innerProdMemEquiv m).symm (Fin.cast hSz (toState (⟨m, by omega⟩, x))) =
        (⟨m, by omega⟩, x) := by
      dsimp only [toState]
      rw [hCastCancel, Equiv.symm_apply_apply]
    unfold PolyKernel.actionAt
    rw [hMem, hPercept]
    have hReadQ : ∀ i : Fin m,
        read (innerProdQueryPercept m q) ⟨i.val, by omega⟩ = q i := fun i => by
      change (Vector.ofFn (fun idx : Fin (m + 2) =>
        if h : idx.val < m then q ⟨idx.val, h⟩
        else if idx.val = m then false
        else true))[i.val] = q i
      rw [Vector.getElem_ofFn, dite_eq_left i.isLt]
    refine decide_eq_true_eq.mpr ?_
    change (legalizeAction (ActionMask.all (innerProdIface m).maxActions)
      ((smuggleInnerProdStep m
        ((innerProdMemEquiv m).symm (Fin.cast hSz (toState (⟨m, by omega⟩, x))))
        (toState (⟨m, by omega⟩, x))).eval
        read (innerProdQueryPercept m q) Fin.elim0).1).val =
      (workBitAct (innerProdIface_two m) (innerProd m x q)).val
    rw [legalizeAction_all_sep, hSymm]
    dsimp only [smuggleInnerProdStep]
    rw [dite_eq_right (Nat.lt_irrefl m)]
    have hEval :
        (maskedParityCircuit
          (PolyAction (innerProdIface m) × Fin (((m + 1) * 2 ^ m - 1) + 1))
          (workBitAct (innerProdIface_two m) false, toState (⟨m, by omega⟩, x))
          (workBitAct (innerProdIface_two m) true, toState (⟨m, by omega⟩, x))
          x).eval read (innerProdQueryPercept m q) Fin.elim0 =
        if boolParity m (fun i => x i && read (innerProdQueryPercept m q) ⟨i.val, by omega⟩)
        then (workBitAct (innerProdIface_two m) true, toState (⟨m, by omega⟩, x))
        else (workBitAct (innerProdIface_two m) false, toState (⟨m, by omega⟩, x)) :=
      maskedParityCircuit_eval
        (PolyAction (innerProdIface m) × Fin (((m + 1) * 2 ^ m - 1) + 1))
        (workBitAct (innerProdIface_two m) false, toState (⟨m, by omega⟩, x))
        (workBitAct (innerProdIface_two m) true, toState (⟨m, by omega⟩, x))
        (innerProdQueryPercept m q) x
    rw [hEval]
    have hParEq : boolParity m (fun i =>
        x i && read (innerProdQueryPercept m q) ⟨i.val, by omega⟩) = innerProd m x q := by
      unfold innerProd
      congr 1
      funext i
      rw [hReadQ i]
    rw [hParEq]
    cases innerProd m x q <;> rfl
  calc ∑ x : Fin m → Bool, ∑ q : Fin m → Bool,
        (if decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
            (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
          then 1 else 0)
      = ∑ _ : Fin m → Bool, ∑ _ : Fin m → Bool, (1 : Nat) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
        rw [hHit x q]
        rfl
    _ = 2 ^ (2 * m) := by simp [← Nat.pow_add, Nat.two_mul]

theorem circuitWork_innerProd_smuggle_no_gap {m : Nat} (hm : 1 ≤ m)
    {maxBytes maxEnc maxDec maxMem looseWork : Nat}
    (hFits : (m + 1) * 2 ^ m ≤ 256 ^ maxBytes)
    (hEnc : maxBytes + 1 ≤ maxEnc) (hDec : maxBytes + 1 ≤ maxDec) (hMem : maxBytes ≤ maxMem) :
    ¬ ClassResourceGap
      (circuitWorkClass (innerProdIface m) (Fin (m + 2)) (scalarMaskProbe (innerProdIface m)))
      (innerProdStreamScore m)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * m + 3⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, looseWork⟩ := by
  intro gap
  obtain ⟨costed, _, hBetter⟩ := gap.strictlyBetter
  have hPos : 0 < (m + 1) * 2 ^ m := Nat.mul_pos (Nat.succ_pos m) (Nat.pow_pos (by decide))
  have hSz : ((smuggleInnerProdCircuitCode m).memStates + 1) = (m + 1) * 2 ^ m := by
    dsimp only [smuggleInnerProdCircuitCode]
    omega
  have hFitsCode : (smuggleInnerProdCircuitCode m).memStates + 1 ≤ 256 ^ maxBytes := by
    rw [hSz]; exact hFits
  have hCodec : PolyCodecWithin
      ((smuggleInnerProdCircuitCode m).toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent
      maxBytes maxEnc maxDec maxMem :=
    ⟨Unit, finExactCodec maxBytes ((smuggleInnerProdCircuitCode m).memStates + 1) hFitsCode,
      le_rfl, hEnc, hDec, hMem, le_rfl⟩
  have hLt := hBetter
    ((smuggleInnerProdCircuitCode m).toCostedPolyAgent (scalarMaskProbe (innerProdIface m)))
    ⟨⟨hCodec, smuggleInnerProdCircuitCode_workWithin hm⟩, smuggleInnerProdCircuitCode m, rfl⟩
  rw [smuggleInnerProdCircuitCode_score m] at hLt
  have hMax := innerProdStreamScore_le_full m costed.agent
  omega

private theorem innerProdScore_full_iff_all_hit (m : Nat)
    (agent : PolyAgent (innerProdIface m)) :
    innerProdStreamScore m agent = 2 ^ (2 * m) ↔
      ∀ x q : Fin m → Bool,
        (PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
          (workBitAct (innerProdIface_two m) (innerProd m x q)).val := by
  rw [innerProdStreamScore_eq_sum_hits]
  have hCard : ∑ _ : Fin m → Bool, ∑ _ : Fin m → Bool, (1 : Nat) = 2 ^ (2 * m) := by
    simp [← Nat.pow_add, Nat.two_mul]
  constructor
  · intro hFull x q
    by_contra hMiss
    have hZero :
        (if decide ((PolyKernel.actionAt (innerProdStreamWorld m x q) agent (0, 0) m).val =
            (workBitAct (innerProdIface_two m) (innerProd m x q)).val)
          then 1 else 0) = 0 := by
      simp [hMiss]
    have hLt :
        ∑ x' : Fin m → Bool, ∑ q' : Fin m → Bool,
          (if decide ((PolyKernel.actionAt (innerProdStreamWorld m x' q') agent (0, 0) m).val =
              (workBitAct (innerProdIface_two m) (innerProd m x' q')).val)
            then 1 else 0) <
        ∑ _ : Fin m → Bool, ∑ _ : Fin m → Bool, (1 : Nat) := by
      refine Finset.sum_lt_sum (fun x' _ => Finset.sum_le_sum fun q' _ => by split <;> decide) ?_
      refine ⟨x, Finset.mem_univ x, ?_⟩
      refine Finset.sum_lt_sum (fun q' _ => by split <;> decide) ?_
      refine ⟨q, Finset.mem_univ q, ?_⟩
      omega
    omega
  · intro hAll
    rw [← hCard]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
    simp [hAll x q]

private theorem storedCircuitCode_act_fst_val_all {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (code : StoredCircuitCode iface obsCount) (mem : Fin code.memBits → Bool)
    (p : PolyPercept iface) (hAll : p.available = ActionMask.all iface.maxActions) :
    ((code.toCostedPolyAgent read).agent.act mem p).1.val =
      (code.program.eval read p Fin.elim0 mem).1.val := by
  change (legalizeAction p.available (code.program.eval read p Fin.elim0 mem).1).val = _
  rw [hAll, legalizeAction_all_sep]

private theorem innerProdQueryPercept_available_all (m : Nat) (q : Fin m → Bool) :
    (innerProdQueryPercept m q).available = ActionMask.all (innerProdIface m).maxActions := rfl

private theorem storedCircuit_innerProd_obsDeps_ge {m : Nat}
    (code : StoredCircuitCode (innerProdIface m) (m + 2))
    (hFull : innerProdStreamScore m
      (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent = 2 ^ (2 * m))
    (q : Fin m → Bool) :
    m ≤ (code.program.obsMaskBranchDeps (scalarMaskProbe (innerProdIface m))
      (innerProdQueryPercept m q)
      (PolyKernel.memoryAt (innerProdStreamWorld m (fun _ => true) q)
        (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent (0, 0) m)).card := by
  let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
    scalarMaskProbe (innerProdIface m)
  let agent := (code.toCostedPolyAgent read).agent
  let ones : Fin m → Bool := fun _ => true
  have hAllHit := (innerProdScore_full_iff_all_hit m agent).mp hFull
  change m ≤ (code.program.obsMaskBranchDeps read (innerProdQueryPercept m q)
    (PolyKernel.memoryAt (innerProdStreamWorld m ones q) agent (0, 0) m)).card
  generalize hMem1 : PolyKernel.memoryAt (innerProdStreamWorld m ones q) agent (0, 0) m = mem1
  let coord : Fin m → (Fin (m + 2) ⊕ PolyAction (innerProdIface m)) := fun i =>
    .inl ⟨i.val, by omega⟩
  have hInj : Function.Injective coord := fun i j hEq => by
    dsimp only [coord] at hEq
    injection hEq with hFin
    exact Fin.ext (congrArg (fun u : Fin (m + 2) => u.val) hFin)
  by_contra hLt
  have hCardLt : (code.program.obsMaskBranchDeps read (innerProdQueryPercept m q) mem1).card < m :=
    Nat.lt_of_not_ge hLt
  obtain ⟨j, hjNot⟩ := exists_not_mem_finset_coord_sep hInj _ hCardLt
  let q' := flipCoord q j
  have hAgree : ∀ s ∈ code.program.allBranchDeps read (innerProdQueryPercept m q) mem1,
      readStoredSource read (innerProdQueryPercept m q) mem1 s =
        readStoredSource read (innerProdQueryPercept m q') mem1 s := by
    intro s hS
    cases s with
    | inr a => rfl
    | inl src =>
      cases src with
      | inr a => rfl
      | inl idx =>
        change (Vector.ofFn (fun i : Fin (m + 2) =>
            if h : i.val < m then q ⟨i.val, h⟩
            else if i.val = m then false else true))[idx.val] =
          (Vector.ofFn (fun i : Fin (m + 2) =>
            if h : i.val < m then q' ⟨i.val, h⟩
            else if i.val = m then false else true))[idx.val]
        rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
        by_cases hM : idx.val < m
        · rw [dite_eq_left hM, dite_eq_left hM]
          have hNe : (⟨idx.val, hM⟩ : Fin m) ≠ j := by
            intro hEq
            apply hjNot
            have hIdxEq : coord j = .inl idx := by
              unfold coord
              exact congrArg Sum.inl (Fin.ext (congrArg (fun u : Fin m => u.val) hEq.symm))
            rw [hIdxEq]
            unfold MemoryCircuitTree.obsMaskBranchDeps
            exact Finset.mem_biUnion.mpr ⟨.inl (.inl idx), hS, Finset.mem_singleton_self _⟩
          exact (flipCoord_ne q hNe).symm
        · rw [dite_eq_right hM, dite_eq_right hM]
  obtain ⟨hEvalEq, _, _⟩ := code.program.eq_of_agree_allBranchDeps read
    (innerProdQueryPercept m q) (innerProdQueryPercept m q') mem1 mem1 hAgree
  have hMemEq : PolyKernel.memoryAt (innerProdStreamWorld m ones q') agent (0, 0) m = mem1 :=
    (congrArg Prod.snd (innerProdStream_loop_q_indep m ones q' q agent m le_rfl)).trans hMem1
  have hAct1 := hAllHit ones q
  have hAct2 := hAllHit ones q'
  unfold PolyKernel.actionAt at hAct1 hAct2
  rw [innerProdStream_percept_at_m m ones q agent, hMem1] at hAct1
  rw [innerProdStream_percept_at_m m ones q' agent, hMemEq] at hAct2
  rw [storedCircuitCode_act_fst_val_all read code mem1 (innerProdQueryPercept m q)
    (innerProdQueryPercept_available_all m q)] at hAct1
  rw [storedCircuitCode_act_fst_val_all read code mem1 (innerProdQueryPercept m q')
    (innerProdQueryPercept_available_all m q')] at hAct2
  rw [← hEvalEq, hAct1] at hAct2
  have hFlip : innerProd m ones q' = !(innerProd m ones q) :=
    innerProd_flipCoord_right ones q j rfl
  rw [hFlip] at hAct2
  cases hP : innerProd m ones q <;> simp [hP, workBitAct] at hAct2

private theorem boolParity_allFalse_sep : ∀ r : Nat, boolParity r (fun _ => false) = false
  | 0 => rfl
  | r + 1 => by simpa [boolParity] using boolParity_allFalse_sep r

private theorem innerProd_ones_e0_sep {m : Nat} (hm : 1 ≤ m) :
    innerProd m (fun _ => true) (fun i => decide (i.val = 0)) = true := by
  cases m with
  | zero => omega
  | succ k =>
    unfold innerProd
    simp only [boolParity, Fin.val_zero, decide_true, Bool.true_and]
    have hF : (fun i : Fin k => decide (i.succ.val = 0)) = fun _ => false := by
      funext i; simp
    rw [hF, boolParity_allFalse_sep k]
    rfl

private theorem innerProd_zeros_sep (m : Nat) (q : Fin m → Bool) :
    innerProd m (fun _ => false) q = false := by
  unfold innerProd
  simp only [Bool.false_and]
  exact boolParity_allFalse_sep m

private theorem innerProd_basis_right_sep : ∀ (k : Nat) (v : Fin k → Bool) (j : Fin k),
    boolParity k (fun i => v i && decide (i = j)) = v j
  | 0, _, j => Fin.elim0 j
  | k + 1, v, j => by
    cases j using Fin.cases with
    | zero =>
      simp only [boolParity, decide_true, Bool.and_true]
      have hZ : (fun i : Fin k => v i.succ && decide (i.succ = 0)) = fun _ => false := by
        funext i; simp
      rw [hZ, boolParity_allFalse_sep k, Bool.xor_false]
    | succ j' =>
      simp only [boolParity, show (0 : Fin (k + 1)) ≠ j'.succ from (Fin.succ_ne_zero j').symm,
        decide_false, Bool.and_false, Bool.false_xor]
      have hS : (fun i : Fin k => v i.succ && decide (i.succ = j'.succ)) =
          (fun i : Fin k => v i.succ && decide (i = j')) := by
        funext i; simp
      rw [hS, innerProd_basis_right_sep k (fun i => v i.succ) j']

private theorem memDeps_pos_of_diff_eval {iface : PolyInterface} {obsCount : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool)
    (code : StoredCircuitCode iface obsCount) (p : PolyPercept iface)
    (mem1 mem0 : Fin code.memBits → Bool)
    (hDiff : (code.program.eval read p Fin.elim0 mem1).1.val ≠
      (code.program.eval read p Fin.elim0 mem0).1.val) :
    1 ≤ (code.program.memBranchDeps read p mem1).card := by
  by_contra hZero
  have hEmpty : code.program.memBranchDeps read p mem1 = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hAgree : ∀ s ∈ code.program.allBranchDeps read p mem1,
      readStoredSource read p mem1 s = readStoredSource read p mem0 s := by
    intro s hS
    cases s with
    | inl x => cases x <;> rfl
    | inr a =>
      exfalso
      have hIn : a ∈ code.program.memBranchDeps read p mem1 := by
        unfold MemoryCircuitTree.memBranchDeps
        exact Finset.mem_biUnion.mpr ⟨.inr a, hS, Finset.mem_singleton_self a⟩
      rw [hEmpty] at hIn
      exact Finset.notMem_empty a hIn
  obtain ⟨hEvalEq, _, _⟩ := code.program.eq_of_agree_allBranchDeps read p p mem1 mem0 hAgree
  exact hDiff (congrArg Fin.val hEvalEq)

private theorem two_mul_succ_lt_pow_sep : ∀ k : Nat, 5 ≤ k → (k + 1) * 2 < 2 ^ k
  | 0, hk => by omega
  | n + 1, hk => by
    by_cases hn : n = 4
    · subst hn; decide
    · have hPrev := two_mul_succ_lt_pow_sep n (by omega)
      rw [Nat.pow_succ]
      omega

theorem storedCircuit_innerProd_anyMem_refused {m : Nat} (hm : 1 ≤ m)
    (code : StoredCircuitCode (innerProdIface m) (m + 2))
    (hWork : WorkWithin (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))) (2 * m + 2)) :
    innerProdStreamScore m
      (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent < 2 ^ (2 * m) := by
  have hLe := innerProdStreamScore_le_full m
    (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent
  by_contra hNotLt
  have hFull : innerProdStreamScore m
      (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent = 2 ^ (2 * m) := by omega
  let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
    scalarMaskProbe (innerProdIface m)
  let agent := (code.toCostedPolyAgent read).agent
  let ones : Fin m → Bool := fun _ => true
  let zeros : Fin m → Bool := fun _ => false
  let e0 : Fin m → Bool := fun i => decide (i.val = 0)
  have hObsGeRaw : m ≤ (code.program.obsMaskBranchDeps read (innerProdQueryPercept m e0)
      (PolyKernel.memoryAt (innerProdStreamWorld m ones e0) agent (0, 0) m)).card :=
    storedCircuit_innerProd_obsDeps_ge code hFull e0
  have hAllHit := (innerProdScore_full_iff_all_hit m agent).mp hFull
  have hA1 := hAllHit ones e0
  have hA0 := hAllHit zeros e0
  unfold PolyKernel.actionAt at hA1 hA0
  rw [innerProdStream_percept_at_m m ones e0 agent] at hA1
  rw [innerProdStream_percept_at_m m zeros e0 agent] at hA0
  generalize hM1 : PolyKernel.memoryAt (innerProdStreamWorld m ones e0) agent (0, 0) m = mem1
  generalize hM0 : PolyKernel.memoryAt (innerProdStreamWorld m zeros e0) agent (0, 0) m = mem0
  rw [hM1] at hObsGeRaw hA1
  rw [hM0] at hA0
  rw [storedCircuitCode_act_fst_val_all read code mem1 (innerProdQueryPercept m e0)
    (innerProdQueryPercept_available_all m e0)] at hA1
  rw [storedCircuitCode_act_fst_val_all read code mem0 (innerProdQueryPercept m e0)
    (innerProdQueryPercept_available_all m e0)] at hA0
  have hDiff : (code.program.eval read (innerProdQueryPercept m e0) Fin.elim0 mem1).1.val ≠
      (code.program.eval read (innerProdQueryPercept m e0) Fin.elim0 mem0).1.val := by
    rw [hA1, hA0, innerProd_ones_e0_sep hm, innerProd_zeros_sep m e0]
    simp [workBitAct]
  have hMemPos := memDeps_pos_of_diff_eval read code (innerProdQueryPercept m e0) mem1 mem0 hDiff
  have hSplit := code.program.obsMaskBranchDeps_add_memBranchDeps_eq read
    (innerProdQueryPercept m e0) mem1
  have hTwo := code.program.two_mul_allBranchDeps_card_le_ops read
    (innerProdQueryPercept m e0) mem1
  have hB := (code.workWithin_iff read (2 * m + 2)).mp hWork mem1 (innerProdQueryPercept m e0)
  have hLeg := legalizeReads_ge_one (innerProdQueryPercept m e0).available
    (code.program.eval read (innerProdQueryPercept m e0) Fin.elim0 mem1).1
  omega

private theorem enc_injective_of_eval_innerProd {m : Nat}
    (code : StoredCircuitCode (innerProdIface m) (m + 2))
    (enc : (Fin m → Bool) → (Fin code.memBits → Bool))
    (hEval : ∀ x q : Fin m → Bool,
      (code.program.eval (scalarMaskProbe (innerProdIface m)) (innerProdQueryPercept m q)
        Fin.elim0 (enc x)).1.val = (workBitAct (innerProdIface_two m) (innerProd m x q)).val) :
    Function.Injective enc := by
  intro x y hEq
  by_contra hNe
  have hDiff : ∃ j : Fin m, x j ≠ y j := by
    by_contra hAll
    apply hNe
    funext j
    exact Classical.byContradiction fun hD => hAll ⟨j, hD⟩
  obtain ⟨j, hj⟩ := hDiff
  let ej : Fin m → Bool := fun i => decide (i = j)
  have hActX := hEval x ej
  have hActY := hEval y ej
  rw [hEq, hActY] at hActX
  rw [show innerProd m x ej = x j from innerProd_basis_right_sep m x j,
    show innerProd m y ej = y j from innerProd_basis_right_sep m y j] at hActX
  cases hx : x j <;> cases hy : y j <;> simp [hx, hy, workBitAct] at hActX hj

private theorem exists_two_memDeps_of_bijective_enc {m : Nat} (hm : 5 ≤ m)
    (read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool)
    (code : StoredCircuitCode (innerProdIface m) (m + 2))
    (hMemEq : code.memBits = m)
    (enc : (Fin m → Bool) → (Fin code.memBits → Bool))
    (hEncBij : Function.Bijective enc)
    (hEval : ∀ x q : Fin m → Bool,
      (code.program.eval read (innerProdQueryPercept m q)
        Fin.elim0 (enc x)).1.val = (workBitAct (innerProdIface_two m) (innerProd m x q)).val) :
    ∃ q : Fin m → Bool,
      2 ≤ (code.program.memBranchDeps read
        (innerProdQueryPercept m q) (enc (fun _ => true))).card := by
  classical
  let ones : Fin m → Bool := fun _ => true
  let mem1 := enc ones
  by_contra hSmall
  have hLeOne : ∀ q : Fin m → Bool,
      (code.program.memBranchDeps read (innerProdQueryPercept m q) mem1).card ≤ 1 := fun q => by
    have hNot : ¬ 2 ≤ (code.program.memBranchDeps read (innerProdQueryPercept m q) mem1).card :=
      fun h => hSmall ⟨q, h⟩
    omega
  let labelOf (q : Fin m → Bool) : Option (Fin code.memBits) :=
    if h : (code.program.memBranchDeps read (innerProdQueryPercept m q) mem1).Nonempty then
      some (Classical.choose h)
    else
      none
  have hFiberLeTwo : ∀ lbl : Option (Fin code.memBits),
      (Finset.univ.filter fun q : Fin m → Bool => labelOf q = lbl).card ≤ 2 := by
    intro lbl
    let Q := Finset.univ.filter fun q : Fin m → Bool => labelOf q = lbl
    let D : Finset (Fin code.memBits) := match lbl with | none => ∅ | some a => {a}
    have hDSub : ∀ q ∈ Q,
        code.program.memBranchDeps read (innerProdQueryPercept m q) mem1 ⊆ D := by
      intro q hq
      have hLbl : labelOf q = lbl := (Finset.mem_filter.mp hq).2
      by_cases hNe : (code.program.memBranchDeps read (innerProdQueryPercept m q) mem1).Nonempty
      · have hEqLbl : lbl = some (Classical.choose hNe) := by
          rw [← hLbl]; simp [labelOf, hNe]
        subst hEqLbl
        have hCard1 := hLeOne q
        have hMem := Classical.choose_spec hNe
        intro a ha
        have hEqA : a = Classical.choose hNe :=
          Finset.card_le_one.mp hCard1 a ha (Classical.choose hNe) hMem
        exact hEqA ▸ Finset.mem_singleton_self _
      · have hEqLbl : lbl = none := by rw [← hLbl]; simp [labelOf, hNe]
        subst hEqLbl
        rw [Finset.not_nonempty_iff_eq_empty.mp hNe]
    let A : Finset (Fin m → Bool) :=
      Finset.univ.filter fun x : Fin m → Bool =>
        ∀ a ∈ D, enc (fun i => Bool.xor (x i) (ones i)) a = mem1 a
    have hOrtho : ∀ x ∈ A, ∀ q ∈ Q, innerProd m x q = false := by
      intro x hx q hq
      let x' : Fin m → Bool := fun i => Bool.xor (x i) (ones i)
      have hAgreeD : ∀ a ∈ D, enc x' a = mem1 a := (Finset.mem_filter.mp hx).2
      have hAgree : ∀ s ∈ code.program.allBranchDeps read (innerProdQueryPercept m q) mem1,
          readStoredSource read (innerProdQueryPercept m q) mem1 s =
            readStoredSource read (innerProdQueryPercept m q) (enc x') s := by
        intro s hS
        cases s with
        | inl u => cases u <;> rfl
        | inr a =>
          have hInM : a ∈ code.program.memBranchDeps read (innerProdQueryPercept m q) mem1 := by
            unfold MemoryCircuitTree.memBranchDeps
            exact Finset.mem_biUnion.mpr ⟨.inr a, hS, Finset.mem_singleton_self a⟩
          exact (hAgreeD a (hDSub q hq hInM)).symm
      obtain ⟨hEvalEq, _, _⟩ := code.program.eq_of_agree_allBranchDeps read
        (innerProdQueryPercept m q) (innerProdQueryPercept m q) mem1 (enc x') hAgree
      have hA1 := hEval ones q
      have hAX := hEval x' q
      rw [← hEvalEq, hA1] at hAX
      have hIpEq : innerProd m x' q = innerProd m ones q := by
        cases h1 : innerProd m ones q <;> cases h2 : innerProd m x' q <;>
          simp [h1, h2, workBitAct] at hAX ⊢
      have hXor := innerProd_xor_left m x ones q
      change innerProd m x' q = Bool.xor (innerProd m x q) (innerProd m ones q) at hXor
      rw [hIpEq] at hXor
      cases h1 : innerProd m ones q <;> cases h2 : innerProd m x q <;> simp [h1, h2] at hXor ⊢
    have hACard : 2 ^ (m - 1) ≤ A.card := by
      let shiftEquiv : (Fin m → Bool) ≃ (Fin code.memBits → Bool) :=
        ⟨fun x => enc (fun i => Bool.xor (x i) (ones i)),
          fun z => fun i => Bool.xor ((Equiv.ofBijective enc hEncBij).symm z i) (ones i),
          fun x => by
            funext i
            dsimp only
            have hL := (Equiv.ofBijective enc hEncBij).symm_apply_apply
              (fun j => Bool.xor (x j) (ones j))
            simp only [Equiv.ofBijective_apply] at hL
            rw [hL]
            dsimp only
            cases x i <;> cases ones i <;> rfl,
          fun z => by
            dsimp only
            have hFun : (fun i => Bool.xor (Bool.xor
                ((Equiv.ofBijective enc hEncBij).symm z i) (ones i)) (ones i)) =
                (Equiv.ofBijective enc hEncBij).symm z := by
              funext i
              cases (Equiv.ofBijective enc hEncBij).symm z i <;> cases ones i <;> rfl
            rw [hFun]
            exact (Equiv.ofBijective enc hEncBij).apply_symm_apply z⟩
      let B : Finset (Fin code.memBits → Bool) :=
        Finset.univ.filter fun z : Fin code.memBits → Bool => ∀ a ∈ D, z a = mem1 a
      have hImg : A.image shiftEquiv = B := by
        ext z
        simp only [Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hz
          refine ⟨shiftEquiv.symm z, ?_, shiftEquiv.apply_symm_apply z⟩
          have hEq : enc (fun i => Bool.xor (shiftEquiv.symm z i) (ones i)) = z :=
            shiftEquiv.apply_symm_apply z
          rwa [hEq]
      have hABEq : A.card = B.card := by
        rw [← hImg, Finset.card_image_of_injective A shiftEquiv.injective]
      rw [hABEq]
      cases lbl with
      | none =>
        have hAllB : B = Finset.univ := by
          ext z; simp [B, D]
        rw [hAllB]
        simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Fintype.card_fin, hMemEq]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1)
      | some a0 =>
        let B' : Finset (Fin code.memBits → Bool) :=
          Finset.univ.filter fun z : Fin code.memBits → Bool => z a0 ≠ mem1 a0
        have hBChar : B = Finset.univ.filter (fun z => z a0 = mem1 a0) := by
          ext z; simp [B, D]
        have hFlipBij : B.card = B'.card := by
          have hImgF : B.image (fun z => flipCoord z a0) = B' := by
            ext z
            simp only [Finset.mem_image, hBChar, B', Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨w, hw, rfl⟩
              simp [flipCoord, hw]
            · intro hz
              refine ⟨flipCoord z a0, ?_, flipCoord_involutive z a0⟩
              simp only [flipCoord, ↓reduceIte]
              cases hza : z a0 <;> cases hma : mem1 a0 <;> simp [hza, hma] at hz ⊢
          rw [← hImgF, Finset.card_image_of_injective B fun w₁ w₂ hEq => by
            have := congrArg (fun z => flipCoord z a0) hEq
            rwa [flipCoord_involutive, flipCoord_involutive] at this]
        have hSumB : B.card + B'.card = 2 ^ m := by
          rw [hBChar, Finset.card_filter_add_card_filter_not]
          simp [hMemEq]
        have hPow : 2 ^ m = 2 * 2 ^ (m - 1) := by
          have hM : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hM, Nat.pow_succ, Nat.mul_comm]
        omega
    have hMul := innerProd_ortho_card_mul_le m A Q hOrtho
    have hPow : 2 ^ m = 2 ^ (m - 1) * 2 := by
      have hM : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hM, Nat.pow_succ]
    have hPos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
    have hMulLe : 2 ^ (m - 1) * Q.card ≤ 2 ^ (m - 1) * 2 :=
      (Nat.mul_le_mul_right Q.card hACard).trans (hMul.trans_eq hPow)
    exact Nat.le_of_mul_le_mul_left hMulLe hPos
  have hSumAll : (2 ^ m : Nat) =
      ∑ lbl : Option (Fin code.memBits),
        (Finset.univ.filter fun q : Fin m → Bool => labelOf q = lbl).card := by
    have hPart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin m → Bool)))
      (t := (Finset.univ : Finset (Option (Fin code.memBits))))
      (f := labelOf) (fun _ _ => Finset.mem_univ _)
    simpa using hPart
  have hBound : (2 ^ m : Nat) ≤ (m + 1) * 2 := by
    calc (2 ^ m : Nat)
        = ∑ lbl : Option (Fin code.memBits),
            (Finset.univ.filter fun q : Fin m → Bool => labelOf q = lbl).card := hSumAll
      _ ≤ ∑ _ : Option (Fin code.memBits), 2 :=
          Finset.sum_le_sum fun lbl _ => hFiberLeTwo lbl
      _ = (m + 1) * 2 := by simp [hMemEq]
  have hGt := two_mul_succ_lt_pow_sep m hm
  omega

theorem storedCircuit_innerProd_tightMem_refused {m : Nat} (hm : 5 ≤ m)
    (code : StoredCircuitCode (innerProdIface m) (m + 2)) (hMemLe : code.memBits ≤ m)
    (hWork : WorkWithin (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))) (2 * m + 4)) :
    innerProdStreamScore m
      (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent < 2 ^ (2 * m) := by
  classical
  have hLe := innerProdStreamScore_le_full m
    (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent
  by_contra hNotLt
  have hFull : innerProdStreamScore m
      (code.toCostedPolyAgent (scalarMaskProbe (innerProdIface m))).agent = 2 ^ (2 * m) := by omega
  let read : PolyPercept (innerProdIface m) → Fin (m + 2) → Bool :=
    scalarMaskProbe (innerProdIface m)
  let agent := (code.toCostedPolyAgent read).agent
  have hAllHit := (innerProdScore_full_iff_all_hit m agent).mp hFull
  let q0 : Fin m → Bool := fun _ => false
  let enc : (Fin m → Bool) → (Fin code.memBits → Bool) := fun x =>
    PolyKernel.memoryAt (innerProdStreamWorld m x q0) agent (0, 0) m
  have hEncAtQ : ∀ x q, PolyKernel.memoryAt (innerProdStreamWorld m x q) agent (0, 0) m = enc x :=
    fun x q => congrArg Prod.snd (innerProdStream_loop_q_indep m x q q0 agent m le_rfl)
  have hEval : ∀ x q : Fin m → Bool,
      (code.program.eval read (innerProdQueryPercept m q) Fin.elim0 (enc x)).1.val =
        (workBitAct (innerProdIface_two m) (innerProd m x q)).val := by
    intro x q
    have hAct := hAllHit x q
    unfold PolyKernel.actionAt at hAct
    rw [innerProdStream_percept_at_m m x q agent, hEncAtQ x q] at hAct
    rwa [storedCircuitCode_act_fst_val_all read code (enc x) (innerProdQueryPercept m q)
      (innerProdQueryPercept_available_all m q)] at hAct
  have hEncInj : Function.Injective enc := enc_injective_of_eval_innerProd code enc hEval
  have hCardGe : 2 ^ m ≤ 2 ^ code.memBits := by
    have hC := Fintype.card_le_of_injective enc hEncInj
    simpa using hC
  have hMemEq : code.memBits = m := by
    have hGe : m ≤ code.memBits := by
      by_contra hLt
      have hPowLt : 2 ^ code.memBits < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    omega
  have hEncBij : Function.Bijective enc :=
    (Fintype.bijective_iff_injective_and_card enc).mpr ⟨hEncInj, by simp [hMemEq]⟩
  obtain ⟨q, hMemGe⟩ := exists_two_memDeps_of_bijective_enc hm read code hMemEq enc hEncBij hEval
  have hObsGeRaw : m ≤ (code.program.obsMaskBranchDeps read (innerProdQueryPercept m q)
      (PolyKernel.memoryAt (innerProdStreamWorld m (fun _ => true) q) agent (0, 0) m)).card :=
    storedCircuit_innerProd_obsDeps_ge code hFull q
  have hMemAtQ : PolyKernel.memoryAt (innerProdStreamWorld m (fun _ => true) q) agent (0, 0) m =
      enc (fun _ => true) := hEncAtQ (fun _ => true) q
  rw [hMemAtQ] at hObsGeRaw
  generalize hM1 : enc (fun _ => true) = mem1
  rw [hM1] at hMemGe hObsGeRaw
  have hSplit := code.program.obsMaskBranchDeps_add_memBranchDeps_eq read
    (innerProdQueryPercept m q) mem1
  have hTwo := code.program.two_mul_allBranchDeps_card_le_ops read
    (innerProdQueryPercept m q) mem1
  have hB := (code.workWithin_iff read (2 * m + 4)).mp hWork mem1 (innerProdQueryPercept m q)
  have hLeg := legalizeReads_ge_one (innerProdQueryPercept m q).available
    (code.program.eval read (innerProdQueryPercept m q) Fin.elim0 mem1).1
  omega

def truthTableScore (d : Nat) (f : (Fin d → Bool) → Bool)
    (agent : PolyAgent (parityIface d)) : Nat :=
  ∑ x : Fin d → Bool,
    if (agent.act agent.initial (scalarMaskParityPercept (parityIface d) d x)).1.val =
        (workBitAct (parityIface_two d) (f x)).val
    then 1 else 0

theorem truthTableScore_le_full (d : Nat) (f : (Fin d → Bool) → Bool)
    (agent : PolyAgent (parityIface d)) :
    truthTableScore d f agent ≤ 2 ^ d := by
  unfold truthTableScore
  calc ∑ x : Fin d → Bool,
        (if (agent.act agent.initial (scalarMaskParityPercept (parityIface d) d x)).1.val =
            (workBitAct (parityIface_two d) (f x)).val
          then 1 else 0)
      ≤ ∑ _ : Fin d → Bool, 1 := Finset.sum_le_sum fun _ _ => by split <;> decide
    _ = 2 ^ d := by simp

def truthTableTreeAux (d : Nat) :
    (rem : Nat) → {n : Nat} → (h : n + rem = d) →
      ((Fin rem → Bool) → Bool) → MemoryCircuitTree (parityIface d) d 0 n
  | 0, _, _, f => .halt (workBitAct (parityIface_two d) (f Fin.elim0))
  | rem + 1, n, h, f =>
    .probeObs ⟨n, by omega⟩ <|
      .branch (Fin.last n)
        (truthTableTreeAux d rem (by omega) (fun tail => f (Fin.cons false tail)))
        (truthTableTreeAux d rem (by omega) (fun tail => f (Fin.cons true tail)))

private theorem truthTableTreeAux_eval (d : Nat) (x : Fin d → Bool) :
    ∀ (rem : Nat) {n : Nat} (h : n + rem = d) (env : Fin n → Bool)
      (f : (Fin rem → Bool) → Bool),
      (truthTableTreeAux d rem h f).eval (scalarMaskProbe (parityIface d))
          (scalarMaskParityPercept (parityIface d) d x) env Fin.elim0 =
        (workBitAct (parityIface_two d)
          (f (fun i => x ⟨n + i.val, by have := i.isLt; omega⟩)), Fin.elim0)
  | 0, _, _, _, f => by
    simp only [truthTableTreeAux, MemoryCircuitTree.eval]
    congr 2
    apply congrArg f
    funext i
    exact Fin.elim0 i
  | rem + 1, n, h, env, f => by
    have hnLt : n < d := by omega
    have hRead : (scalarMaskProbe (parityIface d) : PolyPercept (parityIface d) → Fin d → Bool)
        (scalarMaskParityPercept (parityIface d) d x) (⟨n, hnLt⟩ : Fin d) = x ⟨n, hnLt⟩ := by
      change (Vector.ofFn (fun j : Fin (parityIface d).maxScalars =>
        if h : j.val < d then x ⟨j.val, h⟩ else false))[n]'(by change n < d; exact hnLt) =
        x ⟨n, hnLt⟩
      rw [Vector.getElem_ofFn, dite_eq_left hnLt]
    simp only [truthTableTreeAux, MemoryCircuitTree.eval, snocWire_last_sep]
    rw [hRead]
    cases hx : x ⟨n, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [truthTableTreeAux_eval d x rem (n := n + 1) (by omega)]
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
      rw [truthTableTreeAux_eval d x rem (n := n + 1) (by omega)]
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

private theorem truthTableTreeAux_ops (d : Nat) (percept : PolyPercept (parityIface d)) :
    ∀ (rem : Nat) {n : Nat} (h : n + rem = d) (env : Fin n → Bool)
      (f : (Fin rem → Bool) → Bool),
      (truthTableTreeAux d rem h f).ops (scalarMaskProbe (parityIface d)) percept env Fin.elim0 =
        2 * rem
  | 0, _, _, _, _ => rfl
  | rem + 1, n, h, env, f => by
    simp only [truthTableTreeAux, MemoryCircuitTree.ops]
    split
    · rw [truthTableTreeAux_ops d percept rem (n := n + 1) (by omega)]
      omega
    · rw [truthTableTreeAux_ops d percept rem (n := n + 1) (by omega)]
      omega

private theorem truthTableTreeAux_encode_le (d : Nat) :
    ∀ (rem : Nat) {n : Nat} (h : n + rem = d) (f : (Fin rem → Bool) → Bool),
      (encodeTree (truthTableTreeAux d rem h f)).length + (4 * d + 10) ≤ (4 * d + 20) * 2 ^ rem
  | 0, _, _, f => by
    simp only [truthTableTreeAux, encodeTree, Nat.pow_zero, Nat.mul_one, List.length_cons]
    cases f Fin.elim0
    · simp only [workBitAct, Bool.false_eq_true, ↓reduceIte, encodeNatBits_zero,
        List.length_cons, List.length_nil]
      omega
    · have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
      simp only [workBitAct, ↓reduceIte]
      omega
  | rem + 1, n, h, f => by
    have ihF := truthTableTreeAux_encode_le d rem (n := n + 1) (by omega)
      (fun tail => f (Fin.cons false tail))
    have ihT := truthTableTreeAux_encode_le d rem (n := n + 1) (by omega)
      (fun tail => f (Fin.cons true tail))
    have hNLt : n ≤ d := by omega
    have hNat : (encodeNatBits n).length ≤ 2 * d + 1 :=
      (encodeNatBits_length_le_linear n).trans (by omega)
    have hMul : (4 * d + 20) * (2 ^ rem * 2) =
        (4 * d + 20) * 2 ^ rem + (4 * d + 20) * 2 ^ rem := by
      rw [← Nat.mul_assoc, Nat.mul_two]
    have hStep : (encodeTree (truthTableTreeAux d (rem + 1) h f)).length =
        8 + 2 * (encodeNatBits n).length +
          (encodeTree (truthTableTreeAux d rem (n := n + 1) (by omega)
            (fun tail => f (Fin.cons false tail)))).length +
          (encodeTree (truthTableTreeAux d rem (n := n + 1) (by omega)
            (fun tail => f (Fin.cons true tail)))).length := by
      simp only [truthTableTreeAux, encodeTree, List.length_cons, List.length_append, Fin.val_last]
      omega
    rw [hStep, Nat.pow_succ, hMul]
    omega

def truthTableStoredCode (d : Nat) (f : (Fin d → Bool) → Bool) :
    StoredCircuitCode (parityIface d) d where
  memBits := 0
  program := truthTableTreeAux d d (Nat.zero_add d) f

def truthTableCodeBitsBound (d : Nat) : Nat := (4 * d + 20) * 2 ^ d + 1

theorem truthTableStoredCode_codeBits_le (d : Nat) (f : (Fin d → Bool) → Bool) :
    (truthTableStoredCode d f).codeBits ≤ truthTableCodeBitsBound d := by
  unfold StoredCircuitCode.codeBits encodeStoredCode truthTableStoredCode truthTableCodeBitsBound
  simp only [encodeNatBits_zero, List.length_append, List.length_cons, List.length_nil]
  have hTree := truthTableTreeAux_encode_le d d (Nat.zero_add d) f
  omega

theorem truthTableStoredCode_workWithin (d : Nat) (f : (Fin d → Bool) → Bool) :
    WorkWithin ((truthTableStoredCode d f).toCostedPolyAgent (scalarMaskProbe (parityIface d)))
      (2 * d + 3) := by
  refine ((truthTableStoredCode d f).workWithin_iff (scalarMaskProbe (parityIface d)) _).mpr
    fun mem percept => ?_
  have hMem : mem = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hMem
  have hOps := truthTableTreeAux_ops d percept d (Nat.zero_add d) Fin.elim0 f
  have hLeg := legalizeReads_le_succ percept.available
    ((truthTableStoredCode d f).program.eval (scalarMaskProbe (parityIface d)) percept Fin.elim0
      Fin.elim0).1
  have hMax : (parityIface d).maxActions.word.toNat + 1 = 3 := rfl
  exact Nat.add_le_add hOps.le (hLeg.trans hMax.le)

theorem truthTableStoredCode_score (d : Nat) (f : (Fin d → Bool) → Bool) :
    truthTableScore d f
      ((truthTableStoredCode d f).toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent =
      2 ^ d := by
  unfold truthTableScore
  let agent :=
    ((truthTableStoredCode d f).toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent
  have hEach : ∀ x : Fin d → Bool,
      (agent.act agent.initial (scalarMaskParityPercept (parityIface d) d x)).1.val =
        (workBitAct (parityIface_two d) (f x)).val := fun x => by
    have hInit : (fun _ : Fin 0 => false) = Fin.elim0 := funext fun i => Fin.elim0 i
    change (legalizeAction (ActionMask.all (parityIface d).maxActions)
      ((truthTableTreeAux d d (Nat.zero_add d) f).eval (scalarMaskProbe (parityIface d))
        (scalarMaskParityPercept (parityIface d) d x) Fin.elim0
        (fun _ : Fin 0 => false)).1).val =
      (workBitAct (parityIface_two d) (f x)).val
    rw [legalizeAction_all_sep, hInit, truthTableTreeAux_eval]
    dsimp only
    congr 2
    apply congrArg f
    funext i
    exact congrArg x (Fin.ext (Nat.zero_add i.val))
  dsimp only [agent] at hEach
  simp [hEach]

def unchargedCodeStoredClass (iface : PolyInterface) (obsCount : Nat)
    (read : PolyPercept iface → Fin obsCount → Bool) : CostedPolyClass iface where
  Code := StoredCircuitCode iface obsCount
  decode := StoredCircuitCode.toCostedPolyAgent read

theorem unchargedCodeBits_truthTable_no_gap (d : Nat) (f : (Fin d → Bool) → Bool)
    {maxBytes maxEnc maxDec maxMem looseWork : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ¬ ClassResourceGap
      (unchargedCodeStoredClass (parityIface d) d (scalarMaskProbe (parityIface d)))
      (truthTableScore d f)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * d + 3⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, looseWork⟩ := by
  intro gap
  obtain ⟨costed, _, hBetter⟩ := gap.strictlyBetter
  have hCodec0 : PolyCodecWithin
      ((truthTableStoredCode d f).toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent
      0 1 1 0 := by
    simpa [truthTableStoredCode, bytesForBits] using
      (truthTableStoredCode d f).polyCodecWithin (scalarMaskProbe (parityIface d))
  have hCodec : PolyCodecWithin
      ((truthTableStoredCode d f).toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent
      maxBytes maxEnc maxDec maxMem :=
    polyCodecWithin_mono (Nat.zero_le maxBytes) hEnc hDec (Nat.zero_le maxMem) hCodec0
  have hLt := hBetter
    ((truthTableStoredCode d f).toCostedPolyAgent (scalarMaskProbe (parityIface d)))
    ⟨⟨hCodec, truthTableStoredCode_workWithin d f⟩, truthTableStoredCode d f, rfl⟩
  rw [truthTableStoredCode_score d f] at hLt
  have hMax := truthTableScore_le_full d f costed.agent
  omega

theorem exists_truthTable_defeating_codeBits (d C : Nat) (hLt : C < 2 ^ d) :
    ∃ f : (Fin d → Bool) → Bool,
      ∀ code : StoredCircuitCode (parityIface d) d, code.codeBits ≤ C →
        truthTableScore d f
          (code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent < 2 ^ d := by
  let evalFn : StoredCircuitCode (parityIface d) d → ((Fin d → Bool) → Bool) := fun code x =>
    decide (((code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent.act
      (fun _ => false) (scalarMaskParityPercept (parityIface d) d x)).1.val = 1)
  have hCard : Fintype.card ((Fin d → Bool) → Bool) = 2 ^ (2 ^ d) := by
    simp
  have hPowLt : 2 ^ C < Fintype.card ((Fin d → Bool) → Bool) := by
    rw [hCard]
    exact Nat.pow_lt_pow_right (by decide) hLt
  obtain ⟨f, hf⟩ := exists_not_in_image_of_codeBits_lt evalFn C hPowLt
  refine ⟨f, fun code hCode => ?_⟩
  have hLe := truthTableScore_le_full d f
    (code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent
  by_contra hNotLt
  have hFull : truthTableScore d f
      (code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent = 2 ^ d := by omega
  apply hf code hCode
  funext x
  have hHit : ((code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent.act
      (fun _ => false) (scalarMaskParityPercept (parityIface d) d x)).1.val =
      (workBitAct (parityIface_two d) (f x)).val := by
    by_contra hMiss
    have hSumLt : truthTableScore d f
        (code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent <
        ∑ _ : Fin d → Bool, (1 : Nat) := by
      unfold truthTableScore
      refine Finset.sum_lt_sum (fun y _ => by split <;> decide) ?_
      refine ⟨x, Finset.mem_univ x, ?_⟩
      change (if _ then 1 else 0) < 1
      have hMiss' : ¬ ((code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent.act
          (code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent.initial
          (scalarMaskParityPercept (parityIface d) d x)).1.val =
          (workBitAct (parityIface_two d) (f x)).val := hMiss
      simp [hMiss']
    have hCardX : ∑ _ : Fin d → Bool, (1 : Nat) = 2 ^ d := by simp
    omega
  dsimp only [evalFn]
  rw [hHit]
  cases f x <;> rfl

theorem storedCircuit_staticCode_gap {d M C W : Nat}
    (hCodeLow : 8 ≤ C) (hCodeHigh : C < 2 ^ d) (hWork : 2 * d + 3 ≤ W) :
    ∃ f : (Fin d → Bool) → Bool,
      (∃ bounded : StoredCircuitCode (parityIface d) d,
        StoredCodeWithin (scalarMaskProbe (parityIface d)) ⟨M, C, W⟩ bounded) ∧
      (∀ (M' W' : Nat) (bounded : StoredCircuitCode (parityIface d) d),
        StoredCodeWithin (scalarMaskProbe (parityIface d)) ⟨M', C, W'⟩ bounded →
        truthTableScore d f
          (bounded.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent < 2 ^ d) ∧
      StoredResourceGap (scalarMaskProbe (parityIface d)) (truthTableScore d f)
        ⟨M, C, W⟩ ⟨M, truthTableCodeBitsBound d, W⟩ ∧
      ∃ target : Nat, CapacityDependent
        (fun c => ∀ code : StoredCircuitCode (parityIface d) d,
          StoredCodeWithin (scalarMaskProbe (parityIface d)) ⟨M, c, W⟩ code →
          truthTableScore d f
            (code.toCostedPolyAgent (scalarMaskProbe (parityIface d))).agent < target)
        C (truthTableCodeBitsBound d) := by
  obtain ⟨f, hf⟩ := exists_truthTable_defeating_codeBits d C hCodeHigh
  have hConstCode : 5 + (encodeNatBits ((parityIface d).maxActions.word.toNat - 1)).length ≤ C := by
    have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
    change 5 + (encodeNatBits 1).length ≤ C
    omega
  have hInhab : StoredCodeWithin (scalarMaskProbe (parityIface d)) ⟨M, C, W⟩
      (constLastStoredCode (parityIface d) d) :=
    constLastStoredCode_within (parityIface d) d (scalarMaskProbe (parityIface d))
      hConstCode (by change 2 ≤ W; omega)
  have hCLt : C ≤ truthTableCodeBitsBound d := by
    unfold truthTableCodeBitsBound
    have hPowLe : 2 ^ d ≤ (4 * d + 20) * 2 ^ d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hGap : StoredResourceGap (scalarMaskProbe (parityIface d)) (truthTableScore d f)
      ⟨M, C, W⟩ ⟨M, truthTableCodeBitsBound d, W⟩ := by
    refine ⟨⟨le_rfl, hCLt, le_rfl⟩, truthTableStoredCode d f,
      ⟨Nat.zero_le M, truthTableStoredCode_codeBits_le d f,
        (truthTableStoredCode_workWithin d f).mono hWork⟩, ?_⟩
    intro bounded hFits
    rw [truthTableStoredCode_score d f]
    exact hf bounded hFits.2.1
  exact ⟨f, ⟨_, hInhab⟩, fun _ _ bounded hFits => hf bounded hFits.2.1, hGap,
    hGap.staticCodeDependent Nat.lt_irrefl⟩

end AcornVerif.PolyWorkMemorySep
