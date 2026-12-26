module

public import AcornContractsVerif.PolyWorkMemoryThreeAxis

@[expose] public section

namespace AcornVerif.PolyWorkMemoryClock

open Acorn Acorn.Features Acorn.Poly AcornVerif.PolyKernel
open AcornVerif.PolyWork AcornVerif.PolyWorkMemory AcornVerif.PolyWorkMemoryThreeAxis

theorem snocWire_last_cl {α : Type} {n : Nat} (env : Fin n → α) (v : α) :
    snocWire env v (Fin.last n) = v := by
  simp [snocWire]

theorem snocWire_castSucc_cl {α : Type} {n : Nat} (env : Fin n → α) (v : α) (i : Fin n) :
    snocWire env v i.castSucc = env i := by
  simp [snocWire, i.isLt]

theorem snocWire_lt_cl {α : Type} {n : Nat} (env : Fin n → α) (v : α)
    {k : Nat} (hk : k < n) :
    snocWire env v ⟨k, Nat.lt_succ_of_lt hk⟩ = env ⟨k, hk⟩ := by
  simp [snocWire, hk]

theorem gate1Op_not_apply (b : Bool) : Gate1Op.not.apply b = !b := by
  cases b <;> rfl

theorem gate2Op_or_apply (a b : Bool) : Gate2Op.or.apply a b = (a || b) := by
  cases a <;> cases b <;> rfl

theorem nat_testBit_zero_iff (n : Nat) : n.testBit 0 = true ↔ n % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp

theorem nat_testBit_succ (n i : Nat) : n.testBit (i + 1) = (n / 2).testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.div_div_eq_div_mul]

theorem nat_all_testBit_false_iff_zero : ∀ (b n : Nat), n < 2 ^ b →
    ((∀ i, i < b → n.testBit i = false) ↔ n = 0)
  | 0, n, hLt => by
    constructor
    · intro _; omega
    · intro _ i hi; omega
  | b + 1, n, hLt => by
    have hHalf : n / 2 < 2 ^ b := by
      rw [Nat.pow_succ] at hLt
      omega
    have ih := nat_all_testBit_false_iff_zero b (n / 2) hHalf
    constructor
    · intro hAll
      have h0 : n.testBit 0 = false := hAll 0 (Nat.succ_pos b)
      have hMod : n % 2 = 0 := by
        have hMod2 : n % 2 < 2 := Nat.mod_lt n (by decide)
        by_contra hNe
        have h1 : n % 2 = 1 := by omega
        have hT := (nat_testBit_zero_iff n).mpr h1
        rw [h0] at hT
        exact Bool.noConfusion hT
      have hDiv : n / 2 = 0 := ih.mp fun i hi => by
        rw [← nat_testBit_succ]
        exact hAll (i + 1) (Nat.succ_lt_succ hi)
      omega
    · intro hEq i _
      subst hEq
      simp

theorem nat_all_testBit_true_iff_max : ∀ (b n : Nat), n < 2 ^ b →
    ((∀ i, i < b → n.testBit i = true) ↔ n = 2 ^ b - 1)
  | 0, n, hLt => by
    constructor
    · intro _; omega
    · intro _ i hi; omega
  | b + 1, n, hLt => by
    have hHalf : n / 2 < 2 ^ b := by
      rw [Nat.pow_succ] at hLt
      omega
    have ih := nat_all_testBit_true_iff_max b (n / 2) hHalf
    constructor
    · intro hAll
      have h0 : n % 2 = 1 := (nat_testBit_zero_iff n).mp (hAll 0 (Nat.succ_pos b))
      have hDiv : n / 2 = 2 ^ b - 1 := ih.mp fun i hi => by
        rw [← nat_testBit_succ]
        exact hAll (i + 1) (Nat.succ_lt_succ hi)
      have hPowPos : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
    · intro hEq i hi
      have hPowPos : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
      have hMod : n % 2 = 1 := by
        rw [hEq, Nat.pow_succ]
        omega
      have hDiv : n / 2 = 2 ^ b - 1 := by
        rw [hEq, Nat.pow_succ]
        omega
      cases i with
      | zero => exact (nat_testBit_zero_iff n).mpr hMod
      | succ j =>
        rw [nat_testBit_succ]
        exact ih.mpr hDiv j (Nat.lt_of_succ_lt_succ hi)

theorem nat_isMaxMinusTwo_iff {b n : Nat} (hb : 2 ≤ b) (hLt : n < 2 ^ b) :
    (n.testBit 0 = false ∧ ∀ i, 1 ≤ i → i < b → n.testBit i = true) ↔ n = 2 ^ b - 2 := by
  have hbSub : b = (b - 1) + 1 := by omega
  have hHalf : n / 2 < 2 ^ (b - 1) := by
    rw [hbSub, Nat.pow_succ] at hLt
    omega
  have hPowGe : 2 ≤ 2 ^ (b - 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa using h1
  have hMax := nat_all_testBit_true_iff_max (b - 1) (n / 2) hHalf
  constructor
  · rintro ⟨h0, hHi⟩
    have hMod : n % 2 = 0 := by
      have hMod2 : n % 2 < 2 := Nat.mod_lt n (by decide)
      by_contra hNe
      have h1 : n % 2 = 1 := by omega
      have hT := (nat_testBit_zero_iff n).mpr h1
      rw [h0] at hT
      exact Bool.noConfusion hT
    have hDiv : n / 2 = 2 ^ (b - 1) - 1 := hMax.mp fun j hj => by
      rw [← nat_testBit_succ]
      exact hHi (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) (by omega)
    rw [hbSub, Nat.pow_succ]
    omega
  · intro hEq
    have hMod : n % 2 = 0 := by
      rw [hEq, hbSub, Nat.pow_succ]
      omega
    have hDiv : n / 2 = 2 ^ (b - 1) - 1 := by
      rw [hEq, hbSub, Nat.add_sub_cancel, Nat.pow_succ]
      omega
    refine ⟨?_, fun i hi1 hiLt => ?_⟩
    · have hNotT : n.testBit 0 ≠ true := fun hT => by
        have h1 := (nat_testBit_zero_iff n).mp hT
        omega
      exact Bool.eq_false_iff.mpr hNotT
    · have hiEq : i = (i - 1) + 1 := by omega
      rw [hiEq, nat_testBit_succ]
      exact hMax.mpr hDiv (i - 1) (by omega)

private theorem testBit_add_pow_of_false_cl (n j i : Nat) (hF : n.testBit j = false) :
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
    rw [ite_eq_left rfl, Nat.testBit_eq_decide_div_mod_eq,
      Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.add_mod, hBit]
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

private theorem testBit_add_pow_of_true_cl (n j i : Nat) (hT : n.testBit j = true) :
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

private theorem testBit_sub_pow_of_true_cl (n j i : Nat) (hT : n.testBit j = true) (hGt : j < i) :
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
  have hAdd := testBit_add_pow_of_false_cl (n - 2 ^ j) j i hSubFalse
  rw [Nat.sub_add_cancel hGe, ite_eq_right (Nat.ne_of_gt hGt)] at hAdd
  exact hAdd.symm

def parityStoredLearnerCode {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) :
    StoredCircuitCode iface obsCount where
  memBits := 1
  program :=
    .readMem ⟨0, by decide⟩ <|
      .probeObs hitIdx <|
        .gate1 Gate1Op.not ⟨0, by decide⟩ <|
          .branch ⟨1, by decide⟩
            (.writeMem ⟨0, by decide⟩ ⟨2, by decide⟩ <|
              .branch ⟨0, by decide⟩
                (.halt (workBitAct two false))
                (.halt (workBitAct two true)))
            (.branch ⟨0, by decide⟩
              (.halt (workBitAct two false))
              (.halt (workBitAct two true)))

def parityStoredLearnerCodeBitsBound (hitIdxVal : Nat) : Nat :=
  2 * hitIdxVal + 80

theorem parityStoredLearnerCode_codeBits_le {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (hitIdx : Fin obsCount) :
    (parityStoredLearnerCode two hitIdx).codeBits ≤
      parityStoredLearnerCodeBitsBound hitIdx.val := by
  unfold StoredCircuitCode.codeBits encodeStoredCode parityStoredLearnerCode
    parityStoredLearnerCodeBitsBound
  have hIdx := encodeNatBits_length_le_linear hitIdx.val
  have h0 : (encodeNatBits 0).length ≤ 1 := encodeNatBits_length_le_linear 0
  have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
  have h2 : (encodeNatBits 2).length ≤ 5 := encodeNatBits_length_le_linear 2
  simp only [encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, List.length_append]
  omega

theorem parityStoredLearnerCode_workWithin {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount) :
    WorkWithin ((parityStoredLearnerCode two hitIdx).toCostedPolyAgent read)
      (iface.maxActions.word.toNat + 7) := by
  have hMax : (parityStoredLearnerCode two hitIdx).program.maxOps = 6 := rfl
  have hW := (parityStoredLearnerCode two hitIdx).workWithin_maxOps read
  rw [hMax] at hW
  exact hW.mono (by omega)

theorem parityStoredLearnerCode_step {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (mem : Fin 1 → Bool) (percept : PolyPercept iface)
    (hAll : percept.available = ActionMask.all iface.maxActions) :
    ((parityStoredLearnerCode two hitIdx).toCostedPolyAgent read).agent.act mem percept =
      (workBitAct two (mem 0),
        fun _ => if read percept hitIdx then mem 0 else !(mem 0)) := by
  have hLeg : ∀ b : Bool, legalizeAction percept.available (workBitAct two b) = workBitAct two b :=
    fun b => by
      rw [hAll]
      unfold legalizeAction
      have hA : (ActionMask.all iface.maxActions).allowed[workBitAct two b] = true :=
        ActionMask.all_legal (workBitAct two b)
      simp only [hA, ↓reduceIte]
  unfold StoredCircuitCode.toCostedPolyAgent parityStoredLearnerCode
  dsimp only
  simp only [MemoryCircuitTree.eval, snocWire, gate1Op_not_apply,
    show ¬ (0 : Nat) < 0 from by decide, show (0 : Nat) < 0 + 1 from by decide,
    show ¬ (1 : Nat) < 0 + 1 from by decide, show (0 : Nat) < 0 + 1 + 1 from by decide,
    show (1 : Nat) < 0 + 1 + 1 from by decide, show ¬ (2 : Nat) < 0 + 1 + 1 from by decide,
    ↓reduceDIte]
  have h0Fin : (0 : Fin 1) = ⟨0, by decide⟩ := rfl
  rw [h0Fin]
  cases hHit : read percept hitIdx <;> cases hM : mem ⟨0, by decide⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    refine Prod.ext (hLeg false) (funext fun i => ?_)
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    refine Prod.ext (hLeg true) (funext fun i => ?_)
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext (hLeg false) (funext fun i => ?_)
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact hM
  · simp only [↓reduceIte]
    refine Prod.ext (hLeg true) (funext fun i => ?_)
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact hM

def cBits (b : Nat) : Nat := 2 * b + 1

def writeFalseRange {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    (rem : Nat) → base + rem ≤ memBits → {n : Nat} → Fin n →
      MemoryCircuitTree iface obsCount memBits n →
      MemoryCircuitTree iface obsCount memBits n
  | 0, _, _, _, cont => cont
  | rem + 1, hMem, _, zeroWire, cont =>
    .writeMem ⟨base + rem, by omega⟩ zeroWire (writeFalseRange base rem (by omega) zeroWire cont)

theorem writeFalseRange_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n : Nat} (env : Fin n → Bool) (zeroWire : Fin n)
      (cont : MemoryCircuitTree iface obsCount memBits n) (mem : Fin memBits → Bool),
      env zeroWire = false →
      (writeFalseRange base rem hMem zeroWire cont).eval read percept env mem =
        cont.eval read percept env
          (fun a => if base ≤ a.val ∧ a.val < base + rem then false else mem a)
  | 0, _, _, env, _, cont, mem, _ => by
    have hEq : (fun a : Fin memBits => if base ≤ a.val ∧ a.val < base + 0 then false else mem a) =
        mem := by
      funext a
      have hNot : ¬ (base ≤ a.val ∧ a.val < base + 0) := by omega
      rw [ite_eq_right hNot]
    simp only [writeFalseRange, hEq]
  | rem + 1, hMem, n, env, zeroWire, cont, mem, hZ => by
    have hLt : base + rem < memBits := by omega
    unfold writeFalseRange
    simp only [MemoryCircuitTree.eval, hZ]
    rw [writeFalseRange_eval read percept base rem (by omega) env zeroWire cont
      (updateBit mem ⟨base + rem, hLt⟩ false) hZ]
    congr 1
    funext a
    unfold updateBit
    by_cases h1 : base ≤ a.val ∧ a.val < base + rem
    · have h2 : base ≤ a.val ∧ a.val < base + (rem + 1) := by omega
      simp [h1, h2]
    · by_cases hEq : a.val = base + rem
      · have hFin : a = ⟨base + rem, hLt⟩ := Fin.ext hEq
        have h2 : base ≤ a.val ∧ a.val < base + (rem + 1) := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hFin]
      · have hNe : a ≠ ⟨base + rem, hLt⟩ := fun e => hEq (congrArg Fin.val e)
        have hNot2 : ¬ (base ≤ a.val ∧ a.val < base + (rem + 1)) := by omega
        simp [h1, hNot2, hNe]

theorem writeFalseRange_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n : Nat} (zeroWire : Fin n)
      (cont : MemoryCircuitTree iface obsCount memBits n),
      (writeFalseRange base rem hMem zeroWire cont).maxOps ≤ rem + cont.maxOps
  | 0, _, _, _, _ => by simp [writeFalseRange]
  | rem + 1, hMem, _, zeroWire, cont => by
    unfold writeFalseRange
    simp only [MemoryCircuitTree.maxOps]
    have ih := writeFalseRange_maxOps base rem (by omega) zeroWire cont
    omega

theorem writeFalseRange_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n : Nat} (zeroWire : Fin n)
      (cont : MemoryCircuitTree iface obsCount memBits n),
      (encodeTree (writeFalseRange base rem hMem zeroWire cont)).length ≤
        rem * (2 * memBits + 2 * n + 6) + (encodeTree cont).length
  | 0, _, _, _, _ => by simp [writeFalseRange]
  | rem + 1, hMem, n, zeroWire, cont => by
    unfold writeFalseRange
    have ih := writeFalseRange_encode_le base rem (by omega) zeroWire cont
    have hA : (encodeNatBits (base + rem)).length ≤ 2 * memBits + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hW : (encodeNatBits zeroWire.val).length ≤ 2 * n + 1 :=
      (encodeNatBits_length_le_linear _).trans (by have := zeroWire.isLt; omega)
    have hMul : (rem + 1) * (2 * memBits + 2 * n + 6) =
        rem * (2 * memBits + 2 * n + 6) + (2 * memBits + 2 * n + 6) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [encodeTree, List.length_cons, List.length_append]
    rw [hMul]
    omega

def rippleIncRange {iface : PolyInterface} {obsCount memBits : Nat}
    (base len : Nat) (hMem : base + len ≤ memBits) :
    (rem : Nat) → rem ≤ len → {n : Nat} → Fin n →
      ({k : Nat} → k = n + 3 * rem → MemoryCircuitTree iface obsCount memBits k) →
      MemoryCircuitTree iface obsCount memBits n
  | 0, _, _, _, cont => cont rfl
  | rem + 1, hRem, n, carryWire, cont =>
    let addr : Fin memBits := ⟨base + (len - (rem + 1)), by omega⟩
    .readMem addr <|
      .gate2 Gate2Op.xor (Fin.last n) carryWire.castSucc <|
        .writeMem addr (Fin.last (n + 1)) <|
          .gate2 Gate2Op.and (Fin.last n).castSucc carryWire.castSucc.castSucc <|
            rippleIncRange base len hMem rem (by omega) (Fin.last (n + 2))
              (fun hk => cont (by omega))

theorem rippleIncRange_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (base len : Nat) (hMem : base + len ≤ memBits) :
    ∀ (rem : Nat) (hRem : rem ≤ len) {n k : Nat} (hk : k = n + 3 * rem)
      (env : Fin n → Bool) (carryWire : Fin n)
      (cont : {k' : Nat} → k' = n + 3 * rem → MemoryCircuitTree iface obsCount memBits k')
      (mem : Fin memBits → Bool) (val : Nat),
      (∀ i : Fin len, len - rem ≤ i.val → mem ⟨base + i.val, by omega⟩ = val.testBit i.val) →
      ∃ env' : Fin k → Bool,
        (∀ i : Fin n, env' ⟨i.val, by omega⟩ = env i) ∧
        (rippleIncRange base len hMem rem hRem carryWire cont).eval read percept env mem =
          (cont hk).eval read percept env'
            (fun a : Fin memBits =>
              if base + (len - rem) ≤ a.val ∧ a.val < base + len then
                (if env carryWire then val + 2 ^ (len - rem) else val).testBit (a.val - base)
              else mem a)
  | 0, _, n, k, hk, env, carryWire, cont, mem, val, _ => by
    have hk0 : k = n := by omega
    subst hk0
    refine ⟨env, fun _ => rfl, ?_⟩
    have hEq : (fun a : Fin memBits =>
        if base + (len - 0) ≤ a.val ∧ a.val < base + len then
          (if env carryWire then val + 2 ^ (len - 0) else val).testBit (a.val - base)
        else mem a) = mem := by
      funext a
      have hNot : ¬ (base + (len - 0) ≤ a.val ∧ a.val < base + len) := by omega
      rw [ite_eq_right hNot]
    simp only [rippleIncRange, hEq]
  | rem + 1, hRem, n, k, hk, env, carryWire, cont, mem, val, hAgree => by
    have hIdx : len - (rem + 1) < len := by omega
    have hMemLt : base + (len - (rem + 1)) < memBits := by omega
    let j := len - (rem + 1)
    let addr : Fin memBits := ⟨base + j, hMemLt⟩
    have hBitJ : mem addr = val.testBit j := hAgree ⟨j, hIdx⟩ (le_refl j)
    unfold rippleIncRange
    simp only [MemoryCircuitTree.eval, snocWire_last_cl, snocWire_castSucc_cl,
      Gate2Op.xor_apply, Gate2Op.and_apply]
    let e3 : Fin (n + 3) → Bool :=
      snocWire (snocWire (snocWire env (mem addr)) (Bool.xor (mem addr) (env carryWire)))
        (mem addr && env carryWire)
    have hE3Pre : ∀ i : Fin n, e3 ⟨i.val, by omega⟩ = env i := fun i => by
      dsimp only [e3]
      rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ (by omega),
        snocWire_lt_cl _ _ i.isLt]
    have hE3Last : e3 (Fin.last (n + 2)) = (mem addr && env carryWire) := by
      dsimp only [e3]
      exact snocWire_last_cl _ _
    let cont' : {k' : Nat} → k' = (n + 3) + 3 * rem → MemoryCircuitTree iface obsCount memBits k' :=
      fun hk' => cont (by omega)
    have hk' : k = (n + 3) + 3 * rem := by omega
    cases hC : env carryWire
    · have hMemEq : updateBit mem addr (Bool.xor (mem addr) false) = mem := by
        funext a; unfold updateBit
        by_cases hEq : a = addr
        · subst hEq; simp
        · simp [hEq]
      have hNextCarry : e3 (Fin.last (n + 2)) = false := by rw [hE3Last, hC, Bool.and_false]
      obtain ⟨env', hEnv', hEval⟩ := rippleIncRange_eval read percept base len hMem rem (by omega)
        hk' e3 (Fin.last (n + 2)) cont' mem val (fun i hi => hAgree i (by omega))
      refine ⟨env', fun i => (hEnv' ⟨i.val, by omega⟩).trans (hE3Pre i), ?_⟩
      rw [hNextCarry] at hEval
      have hE3Eq : e3 = snocWire (snocWire (snocWire env (mem addr)) (Bool.xor (mem addr) false))
          (mem addr && false) := by dsimp only [e3]; rw [hC]
      rw [hE3Eq] at hEval
      rw [hMemEq]
      refine hEval.trans ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hMemFin : (fun a : Fin memBits =>
          if base + (len - rem) ≤ a.val ∧ a.val < base + len then val.testBit (a.val - base)
          else mem a) =
        (fun a : Fin memBits =>
          if base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len then
            val.testBit (a.val - base)
          else mem a) := by
        funext a
        by_cases hHi : base + (len - rem) ≤ a.val ∧ a.val < base + len
        · have hHi' : base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len := by omega
          simp [hHi, hHi']
        · by_cases hHi' : base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len
          · have hA : a.val = base + j := by dsimp only [j]; omega
            have hFin : a = addr := Fin.ext hA
            have hSub : a.val - base = j := by omega
            rw [ite_eq_right hHi, ite_eq_left hHi', hSub, hFin, hBitJ]
          · simp [hHi, hHi']
      rw [hMemFin]
    · cases hB : val.testBit j
      · have hBitF : mem addr = false := by rw [hBitJ, hB]
        have hNextCarry : e3 (Fin.last (n + 2)) = false := by rw [hE3Last, hBitF]; rfl
        let val' := val + 2 ^ j
        have hAgree' : ∀ i : Fin len, len - rem ≤ i.val →
            updateBit mem addr (Bool.xor (mem addr) true) ⟨base + i.val, by omega⟩ =
              val'.testBit i.val := by
          intro i hi
          have hNe : (⟨base + i.val, by omega⟩ : Fin memBits) ≠ addr := by
            intro hEq; have := congrArg Fin.val hEq; dsimp only [addr, j] at this; omega
          simp only [updateBit, hNe, ↓reduceIte, val', testBit_add_pow_of_false_cl val j i.val hB]
          have hINe : i.val ≠ j := by dsimp only [j]; omega
          rw [ite_eq_right hINe]
          exact hAgree i (by omega)
        obtain ⟨env', hEnv', hEval⟩ := rippleIncRange_eval read percept base len hMem rem (by omega)
          hk' e3 (Fin.last (n + 2)) cont' _ val' hAgree'
        refine ⟨env', fun i => (hEnv' ⟨i.val, by omega⟩).trans (hE3Pre i), ?_⟩
        rw [hNextCarry] at hEval
        have hE3Eq : e3 = snocWire (snocWire (snocWire env (mem addr)) (Bool.xor (mem addr) true))
            (mem addr && true) := by dsimp only [e3]; rw [hC]
        rw [hE3Eq] at hEval
        refine hEval.trans ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hMemFin : (fun a : Fin memBits =>
            if base + (len - rem) ≤ a.val ∧ a.val < base + len then val'.testBit (a.val - base)
            else updateBit mem addr (Bool.xor (mem addr) true) a) =
          (fun a : Fin memBits =>
            if base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len then
              (val + 2 ^ (len - (rem + 1))).testBit (a.val - base)
            else mem a) := by
          funext a
          by_cases hHi : base + (len - rem) ≤ a.val ∧ a.val < base + len
          · have hHi' : base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len := by omega
            simp [hHi, hHi', val', j]
          · by_cases hHi' : base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len
            · have hA : a.val = base + j := by dsimp only [j]; omega
              have hFin : a = addr := Fin.ext hA
              have hSub : a.val - base = j := by omega
              rw [ite_eq_right hHi, ite_eq_left hHi', hSub,
                testBit_add_pow_of_false_cl val j j hB, ite_eq_left rfl, hFin]
              simp [updateBit, hBitF]
            · have hNe : a ≠ addr := by
                intro hEq; have := congrArg Fin.val hEq; dsimp only [addr, j] at this; omega
              simp [hHi, hHi', updateBit, hNe]
        rw [hMemFin]
      · have hBitT : mem addr = true := by rw [hBitJ, hB]
        have hNextCarry : e3 (Fin.last (n + 2)) = true := by rw [hE3Last, hBitT, hC]; rfl
        let val' := val - 2 ^ j
        have hAgree' : ∀ i : Fin len, len - rem ≤ i.val →
            updateBit mem addr (Bool.xor (mem addr) true) ⟨base + i.val, by omega⟩ =
              val'.testBit i.val := by
          intro i hi
          have hNe : (⟨base + i.val, by omega⟩ : Fin memBits) ≠ addr := by
            intro hEq; have := congrArg Fin.val hEq; dsimp only [addr, j] at this; omega
          simp only [updateBit, hNe, ↓reduceIte, val']
          rw [testBit_sub_pow_of_true_cl val j i.val hB (by dsimp only [j]; omega)]
          exact hAgree i (by omega)
        obtain ⟨env', hEnv', hEval⟩ := rippleIncRange_eval read percept base len hMem rem (by omega)
          hk' e3 (Fin.last (n + 2)) cont' _ val' hAgree'
        have hGe : 2 ^ j ≤ val := by
          have hBit : val / 2 ^ j % 2 = 1 := by
            have hTB : val.testBit j = decide (val / 2 ^ j % 2 = 1) :=
              Nat.testBit_eq_decide_div_mod_eq
            rw [hB] at hTB
            exact decide_eq_true_eq.mp hTB.symm
          by_contra hLt
          have hZ : val / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
          rw [hZ] at hBit
          omega
        have hPowEq : val' + 2 ^ (len - rem) = val + 2 ^ j := by
          have hJSucc : len - rem = j + 1 := by dsimp only [j]; omega
          rw [hJSucc, Nat.pow_succ]
          dsimp only [val']
          omega
        refine ⟨env', fun i => (hEnv' ⟨i.val, by omega⟩).trans (hE3Pre i), ?_⟩
        rw [hNextCarry] at hEval
        have hE3Eq : e3 = snocWire (snocWire (snocWire env (mem addr)) (Bool.xor (mem addr) true))
            (mem addr && true) := by dsimp only [e3]; rw [hC]
        rw [hE3Eq] at hEval
        refine hEval.trans ?_
        simp only [↓reduceIte, hPowEq]
        have hMemFin : (fun a : Fin memBits =>
            if base + (len - rem) ≤ a.val ∧ a.val < base + len then
              (val + 2 ^ j).testBit (a.val - base)
            else updateBit mem addr (Bool.xor (mem addr) true) a) =
          (fun a : Fin memBits =>
            if base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len then
              (val + 2 ^ (len - (rem + 1))).testBit (a.val - base)
            else mem a) := by
          funext a
          by_cases hHi : base + (len - rem) ≤ a.val ∧ a.val < base + len
          · have hHi' : base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len := by omega
            simp [hHi, hHi', j]
          · by_cases hHi' : base + (len - (rem + 1)) ≤ a.val ∧ a.val < base + len
            · have hA : a.val = base + j := by dsimp only [j]; omega
              have hFin : a = addr := Fin.ext hA
              have hSub : a.val - base = j := by omega
              rw [ite_eq_right hHi, ite_eq_left hHi', hSub,
                testBit_add_pow_of_true_cl val j j hB, ite_eq_left rfl, hFin]
              simp [updateBit, hBitT]
            · have hNe : a ≠ addr := by
                intro hEq; have := congrArg Fin.val hEq; dsimp only [addr, j] at this; omega
              simp [hHi, hHi', updateBit, hNe]
        rw [hMemFin]

theorem rippleIncRange_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (base len : Nat) (hMem : base + len ≤ memBits) :
    ∀ (rem : Nat) (hRem : rem ≤ len) {n : Nat} (carryWire : Fin n)
      (cont : {k : Nat} → k = n + 3 * rem → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + 3 * rem), (cont hk).maxOps ≤ bound) →
      (rippleIncRange base len hMem rem hRem carryWire cont).maxOps ≤ 4 * rem + bound
  | 0, _, _, _, _, _, hB => by
    simp only [rippleIncRange, Nat.mul_zero, Nat.zero_add]
    exact hB rfl
  | rem + 1, hRem, n, carryWire, cont, bound, hB => by
    unfold rippleIncRange
    simp only [MemoryCircuitTree.maxOps]
    have ih := rippleIncRange_maxOps base len hMem rem (by omega) (Fin.last (n + 2))
      (fun hk => cont (by omega)) bound (fun hk => hB (by omega))
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right ih 1) 1) 1) 1 |>.trans (by omega)

theorem rippleIncRange_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (base len : Nat) (hMem : base + len ≤ memBits) :
    ∀ (rem : Nat) (hRem : rem ≤ len) {n : Nat} (carryWire : Fin n)
      (cont : {k : Nat} → k = n + 3 * rem → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + 3 * rem), (encodeTree (cont hk)).length ≤ bound) →
      (encodeTree (rippleIncRange base len hMem rem hRem carryWire cont)).length ≤
        rem * (4 * memBits + 12 * (n + 3 * rem) + 32) + bound
  | 0, _, _, _, _, _, hB => by
    simp only [rippleIncRange, Nat.zero_mul, Nat.zero_add]
    exact hB rfl
  | rem + 1, hRem, n, carryWire, cont, bound, hB => by
    unfold rippleIncRange
    have ih := rippleIncRange_encode_le base len hMem rem (by omega) (Fin.last (n + 2))
      (fun hk => cont (by omega)) bound (fun hk => hB (by omega))
    have hA : (encodeNatBits (base + (len - (rem + 1)))).length ≤ 2 * memBits + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hN : (encodeNatBits n).length ≤ 2 * (n + 3 * (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hN1 : (encodeNatBits (n + 1)).length ≤ 2 * (n + 3 * (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hCW : (encodeNatBits carryWire.val).length ≤ 2 * (n + 3 * (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by have := carryWire.isLt; omega)
    have hRhs : rem * (4 * memBits + 12 * (n + 3 + 3 * rem) + 32) =
        rem * (4 * memBits + 12 * (n + 3 * (rem + 1)) + 32) := by
      congr 1; omega
    rw [hRhs] at ih
    have hMul : (rem + 1) * (4 * memBits + 12 * (n + 3 * (rem + 1)) + 32) =
        rem * (4 * memBits + 12 * (n + 3 * (rem + 1)) + 32) +
          (4 * memBits + 12 * (n + 3 * (rem + 1)) + 32) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc]
    rw [hMul]
    have ih' : (encodeTree (rippleIncRange base len hMem rem (by omega) (Fin.last (n + 2))
        (fun hk => cont (by omega)))).length ≤
        rem * (4 * memBits + 12 * (n + 3 * (rem + 1)) + 32) + bound := ih
    have hL : (encodeNatBits (base + (len - (rem + 1)))).length +
          ((encodeNatBits n).length + (encodeNatBits carryWire.val).length +
            ((encodeNatBits (base + (len - (rem + 1)))).length + (encodeNatBits (n + 1)).length +
              ((encodeNatBits n).length + (encodeNatBits carryWire.val).length +
                (encodeTree (rippleIncRange base len hMem rem (by omega) (Fin.last (n + 2))
                  (fun hk => cont (by omega)))).length +
                1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 + 1 + 1 + 1) +
            1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 + 1 + 1 + 1 =
        (encodeTree (rippleIncRange base len hMem rem (by omega) (Fin.last (n + 2))
          (fun hk => cont (by omega)))).length +
          (24 + 2 * (encodeNatBits (base + (len - (rem + 1)))).length +
            2 * (encodeNatBits n).length + 2 * (encodeNatBits carryWire.val).length +
            (encodeNatBits (n + 1)).length) := by omega
    refine Nat.le_trans (Nat.le_of_eq hL)
      ((Nat.add_le_add_right ih'
        (24 + 2 * (encodeNatBits (base + (len - (rem + 1)))).length +
          2 * (encodeNatBits n).length + 2 * (encodeNatBits carryWire.val).length +
          (encodeNatBits (n + 1)).length)).trans (by omega))

def orRangeAux {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    (rem : Nat) → base + rem ≤ memBits → {n : Nat} → Fin n →
      ({k : Nat} → k = n + 2 * rem → Fin k → MemoryCircuitTree iface obsCount memBits k) →
      MemoryCircuitTree iface obsCount memBits n
  | 0, _, _, acc, cont => cont rfl acc
  | rem + 1, hMem, n, acc, cont =>
    .readMem ⟨base + rem, by omega⟩ <|
      .gate2 Gate2Op.or acc.castSucc (Fin.last n) <|
        orRangeAux base rem (by omega) (Fin.last (n + 1)) (fun hk w => cont (by omega) w)

theorem orRangeAux_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n k : Nat} (hk : k = n + 2 * rem)
      (env : Fin n → Bool) (acc : Fin n)
      (cont : {k' : Nat} → k' = n + 2 * rem → Fin k' → MemoryCircuitTree iface obsCount memBits k')
      (mem : Fin memBits → Bool),
      ∃ (env' : Fin k → Bool) (resW : Fin k),
        (∀ i : Fin n, env' ⟨i.val, by omega⟩ = env i) ∧
        env' resW = (env acc || decide (∃ i : Fin rem, mem ⟨base + i.val, by omega⟩ = true)) ∧
        (orRangeAux base rem hMem acc cont).eval read percept env mem =
          (cont hk resW).eval read percept env' mem
  | 0, _, n, k, hk, env, acc, cont, mem => by
    have hk0 : k = n := by omega
    subst hk0
    refine ⟨env, acc, fun _ => rfl, ?_, rfl⟩
    have hF : decide (∃ i : Fin 0, mem ⟨base + i.val, by omega⟩ = true) = false :=
      decide_eq_false (fun ⟨i, _⟩ => Fin.elim0 i)
    rw [hF, Bool.or_false]
  | rem + 1, hMem, n, k, hk, env, acc, cont, mem => by
    have hLt : base + rem < memBits := by omega
    unfold orRangeAux
    simp only [MemoryCircuitTree.eval, snocWire_last_cl, snocWire_castSucc_cl, gate2Op_or_apply]
    let e2 : Fin (n + 2) → Bool :=
      snocWire (snocWire env (mem ⟨base + rem, hLt⟩)) (env acc || mem ⟨base + rem, hLt⟩)
    have hE2Pre : ∀ i : Fin n, e2 ⟨i.val, by omega⟩ = env i := fun i => by
      dsimp only [e2]
      rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ i.isLt]
    have hE2Last : e2 (Fin.last (n + 1)) = (env acc || mem ⟨base + rem, hLt⟩) := by
      dsimp only [e2]
      exact snocWire_last_cl _ _
    let cont' : {k' : Nat} → k' = (n + 2) + 2 * rem → Fin k' →
        MemoryCircuitTree iface obsCount memBits k' := fun hk' w => cont (by omega) w
    have hk' : k = (n + 2) + 2 * rem := by omega
    obtain ⟨env', resW, hPre, hVal, hEval⟩ :=
      orRangeAux_eval read percept base rem (by omega) hk' e2 (Fin.last (n + 1)) cont' mem
    refine ⟨env', resW, fun i => (hPre ⟨i.val, by omega⟩).trans (hE2Pre i), ?_, hEval⟩
    rw [hVal, hE2Last, Bool.or_assoc]
    congr 1
    have hIff : (mem ⟨base + rem, hLt⟩ = true ∨
          ∃ i : Fin rem, mem ⟨base + i.val, by omega⟩ = true) ↔
        ∃ i : Fin (rem + 1), mem ⟨base + i.val, by omega⟩ = true := by
      constructor
      · rintro (hLast | ⟨i, hi⟩)
        · exact ⟨⟨rem, Nat.lt_succ_self rem⟩, hLast⟩
        · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · rintro ⟨i, hi⟩
        by_cases hEq : i.val = rem
        · left
          have hFin : (⟨base + rem, hLt⟩ : Fin memBits) =
              ⟨base + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rwa [hFin]
        · right; exact ⟨⟨i.val, by have := i.isLt; omega⟩, hi⟩
    cases hM : mem ⟨base + rem, hLt⟩
    · simp only [Bool.false_or]
      by_cases hEx : ∃ i : Fin rem, mem ⟨base + i.val, by omega⟩ = true
      · rw [decide_eq_true hEx, decide_eq_true (hIff.mp (Or.inr hEx))]
      · have hNot : ¬ ∃ i : Fin (rem + 1), mem ⟨base + i.val, by omega⟩ = true := by
          intro hE
          rcases hIff.mpr hE with hT | hOld
          · rw [hM] at hT; exact Bool.noConfusion hT
          · exact hEx hOld
        rw [decide_eq_false hEx, decide_eq_false hNot]
    · simp only [Bool.true_or]
      rw [decide_eq_true (hIff.mp (Or.inl hM))]

theorem orRangeAux_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n : Nat} (acc : Fin n)
      (cont : {k : Nat} → k = n + 2 * rem → Fin k → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + 2 * rem) (w : Fin k), (cont hk w).maxOps ≤ bound) →
      (orRangeAux base rem hMem acc cont).maxOps ≤ 2 * rem + bound
  | 0, _, _, acc, cont, _, hB => by
    simp only [orRangeAux, Nat.mul_zero, Nat.zero_add]
    exact hB rfl acc
  | rem + 1, hMem, n, acc, cont, bound, hB => by
    unfold orRangeAux
    simp only [MemoryCircuitTree.maxOps]
    have ih := orRangeAux_maxOps base rem (by omega) (Fin.last (n + 1))
      (fun hk w => cont (by omega) w) bound (fun hk w => hB (by omega) w)
    omega

theorem orRangeAux_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n : Nat} (acc : Fin n)
      (cont : {k : Nat} → k = n + 2 * rem → Fin k → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + 2 * rem) (w : Fin k), (encodeTree (cont hk w)).length ≤ bound) →
      (encodeTree (orRangeAux base rem hMem acc cont)).length ≤
        rem * (2 * memBits + 4 * (n + 2 * rem) + 18) + bound
  | 0, _, _, acc, cont, _, hB => by
    simp only [orRangeAux, Nat.zero_mul, Nat.zero_add]
    exact hB rfl acc
  | rem + 1, hMem, n, acc, cont, bound, hB => by
    unfold orRangeAux
    have ih := orRangeAux_encode_le base rem (by omega) (Fin.last (n + 1))
      (fun hk w => cont (by omega) w) bound (fun hk w => hB (by omega) w)
    have hA : (encodeNatBits (base + rem)).length ≤ 2 * memBits + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hAcc : (encodeNatBits acc.val).length ≤ 2 * (n + 2 * (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by have := acc.isLt; omega)
    have hN : (encodeNatBits n).length ≤ 2 * (n + 2 * (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hRhs : rem * (2 * memBits + 4 * (n + 2 + 2 * rem) + 18) =
        rem * (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) := by
      congr 1; omega
    rw [hRhs] at ih
    have hMul : (rem + 1) * (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) =
        rem * (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) +
          (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc]
    rw [hMul]
    have hL : (encodeNatBits (base + rem)).length +
          ((encodeNatBits acc.val).length + (encodeNatBits n).length +
            (encodeTree (orRangeAux base rem (by omega) (Fin.last (n + 1))
              (fun hk w => cont (by omega) w))).length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) +
          1 + 1 =
        (encodeTree (orRangeAux base rem (by omega) (Fin.last (n + 1))
          (fun hk w => cont (by omega) w))).length +
          (12 + (encodeNatBits (base + rem)).length + (encodeNatBits acc.val).length +
            (encodeNatBits n).length) := by omega
    refine Nat.le_trans (Nat.le_of_eq hL) (Nat.add_le_add_right ih _ |>.trans (by omega))

def andRangeAux {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    (rem : Nat) → base + rem ≤ memBits → {n : Nat} → Fin n →
      ({k : Nat} → k = n + 2 * rem → Fin k → MemoryCircuitTree iface obsCount memBits k) →
      MemoryCircuitTree iface obsCount memBits n
  | 0, _, _, acc, cont => cont rfl acc
  | rem + 1, hMem, n, acc, cont =>
    .readMem ⟨base + rem, by omega⟩ <|
      .gate2 Gate2Op.and acc.castSucc (Fin.last n) <|
        andRangeAux base rem (by omega) (Fin.last (n + 1)) (fun hk w => cont (by omega) w)

theorem andRangeAux_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface) (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n k : Nat} (hk : k = n + 2 * rem)
      (env : Fin n → Bool) (acc : Fin n)
      (cont : {k' : Nat} → k' = n + 2 * rem → Fin k' → MemoryCircuitTree iface obsCount memBits k')
      (mem : Fin memBits → Bool),
      ∃ (env' : Fin k → Bool) (resW : Fin k),
        (∀ i : Fin n, env' ⟨i.val, by omega⟩ = env i) ∧
        env' resW = (env acc && decide (∀ i : Fin rem, mem ⟨base + i.val, by omega⟩ = true)) ∧
        (andRangeAux base rem hMem acc cont).eval read percept env mem =
          (cont hk resW).eval read percept env' mem
  | 0, _, n, k, hk, env, acc, cont, mem => by
    have hk0 : k = n := by omega
    subst hk0
    refine ⟨env, acc, fun _ => rfl, ?_, rfl⟩
    have hT : decide (∀ i : Fin 0, mem ⟨base + i.val, by omega⟩ = true) = true :=
      decide_eq_true (fun i => Fin.elim0 i)
    rw [hT, Bool.and_true]
  | rem + 1, hMem, n, k, hk, env, acc, cont, mem => by
    have hLt : base + rem < memBits := by omega
    unfold andRangeAux
    simp only [MemoryCircuitTree.eval, snocWire_last_cl, snocWire_castSucc_cl, Gate2Op.and_apply]
    let e2 : Fin (n + 2) → Bool :=
      snocWire (snocWire env (mem ⟨base + rem, hLt⟩)) (env acc && mem ⟨base + rem, hLt⟩)
    have hE2Pre : ∀ i : Fin n, e2 ⟨i.val, by omega⟩ = env i := fun i => by
      dsimp only [e2]
      rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ i.isLt]
    have hE2Last : e2 (Fin.last (n + 1)) = (env acc && mem ⟨base + rem, hLt⟩) := by
      dsimp only [e2]
      exact snocWire_last_cl _ _
    let cont' : {k' : Nat} → k' = (n + 2) + 2 * rem → Fin k' →
        MemoryCircuitTree iface obsCount memBits k' := fun hk' w => cont (by omega) w
    have hk' : k = (n + 2) + 2 * rem := by omega
    obtain ⟨env', resW, hPre, hVal, hEval⟩ :=
      andRangeAux_eval read percept base rem (by omega) hk' e2 (Fin.last (n + 1)) cont' mem
    refine ⟨env', resW, fun i => (hPre ⟨i.val, by omega⟩).trans (hE2Pre i), ?_, hEval⟩
    rw [hVal, hE2Last, Bool.and_assoc]
    congr 1
    have hIff : (mem ⟨base + rem, hLt⟩ = true ∧
          ∀ i : Fin rem, mem ⟨base + i.val, by omega⟩ = true) ↔
        ∀ i : Fin (rem + 1), mem ⟨base + i.val, by omega⟩ = true := by
      constructor
      · rintro ⟨hLast, hRest⟩ i
        by_cases hEq : i.val = rem
        · have hFin : (⟨base + i.val, by have := i.isLt; omega⟩ : Fin memBits) =
              ⟨base + rem, hLt⟩ := Fin.ext (by dsimp only; omega)
          rwa [hFin]
        · exact hRest ⟨i.val, by have := i.isLt; omega⟩
      · intro hAll
        exact ⟨hAll ⟨rem, Nat.lt_succ_self rem⟩, fun i => hAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    cases hM : mem ⟨base + rem, hLt⟩
    · simp only [Bool.false_and]
      have hNot : ¬ ∀ i : Fin (rem + 1), mem ⟨base + i.val, by omega⟩ = true := fun hA => by
        have hT := (hIff.mpr hA).1
        rw [hM] at hT
        exact Bool.noConfusion hT
      rw [decide_eq_false hNot]
    · simp only [Bool.true_and]
      by_cases hAll : ∀ i : Fin rem, mem ⟨base + i.val, by omega⟩ = true
      · rw [decide_eq_true hAll, decide_eq_true (hIff.mp ⟨hM, hAll⟩)]
      · have hNot : ¬ ∀ i : Fin (rem + 1), mem ⟨base + i.val, by omega⟩ = true :=
          fun hA => hAll (hIff.mpr hA).2
        rw [decide_eq_false hAll, decide_eq_false hNot]

theorem andRangeAux_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n : Nat} (acc : Fin n)
      (cont : {k : Nat} → k = n + 2 * rem → Fin k → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + 2 * rem) (w : Fin k), (cont hk w).maxOps ≤ bound) →
      (andRangeAux base rem hMem acc cont).maxOps ≤ 2 * rem + bound
  | 0, _, _, acc, cont, _, hB => by
    simp only [andRangeAux, Nat.mul_zero, Nat.zero_add]
    exact hB rfl acc
  | rem + 1, hMem, n, acc, cont, bound, hB => by
    unfold andRangeAux
    simp only [MemoryCircuitTree.maxOps]
    have ih := andRangeAux_maxOps base rem (by omega) (Fin.last (n + 1))
      (fun hk w => cont (by omega) w) bound (fun hk w => hB (by omega) w)
    omega

theorem andRangeAux_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (base : Nat) :
    ∀ (rem : Nat) (hMem : base + rem ≤ memBits) {n : Nat} (acc : Fin n)
      (cont : {k : Nat} → k = n + 2 * rem → Fin k → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + 2 * rem) (w : Fin k), (encodeTree (cont hk w)).length ≤ bound) →
      (encodeTree (andRangeAux base rem hMem acc cont)).length ≤
        rem * (2 * memBits + 4 * (n + 2 * rem) + 18) + bound
  | 0, _, _, acc, cont, _, hB => by
    simp only [andRangeAux, Nat.zero_mul, Nat.zero_add]
    exact hB rfl acc
  | rem + 1, hMem, n, acc, cont, bound, hB => by
    unfold andRangeAux
    have ih := andRangeAux_encode_le base rem (by omega) (Fin.last (n + 1))
      (fun hk w => cont (by omega) w) bound (fun hk w => hB (by omega) w)
    have hA : (encodeNatBits (base + rem)).length ≤ 2 * memBits + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hAcc : (encodeNatBits acc.val).length ≤ 2 * (n + 2 * (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by have := acc.isLt; omega)
    have hN : (encodeNatBits n).length ≤ 2 * (n + 2 * (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hRhs : rem * (2 * memBits + 4 * (n + 2 + 2 * rem) + 18) =
        rem * (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) := by
      congr 1; omega
    rw [hRhs] at ih
    have hMul : (rem + 1) * (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) =
        rem * (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) +
          (2 * memBits + 4 * (n + 2 * (rem + 1)) + 18) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc]
    rw [hMul]
    have hL : (encodeNatBits (base + rem)).length +
          ((encodeNatBits acc.val).length + (encodeNatBits n).length +
            (encodeTree (andRangeAux base rem (by omega) (Fin.last (n + 1))
              (fun hk w => cont (by omega) w))).length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) +
          1 + 1 =
        (encodeTree (andRangeAux base rem (by omega) (Fin.last (n + 1))
          (fun hk w => cont (by omega) w))).length +
          (12 + (encodeNatBits (base + rem)).length + (encodeNatBits acc.val).length +
            (encodeNatBits n).length) := by omega
    refine Nat.le_trans (Nat.le_of_eq hL) (Nat.add_le_add_right ih _ |>.trans (by omega))

def isZeroRange {iface : PolyInterface} {obsCount memBits : Nat}
    (base b : Nat) (hMem : base + b ≤ memBits) {n : Nat}
    (cont : {k : Nat} → k = n + 2 * b + 2 → Fin k → MemoryCircuitTree iface obsCount memBits k) :
    MemoryCircuitTree iface obsCount memBits n :=
  .const false <|
    orRangeAux base b hMem (Fin.last n) fun hk w =>
      .gate1 Gate1Op.not w (cont (by omega) (Fin.last _))

theorem isZeroRange_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (base b : Nat) (hMem : base + b ≤ memBits) {n k : Nat} (hk : k = n + 2 * b + 2)
    (env : Fin n → Bool)
    (cont : {k' : Nat} → k' = n + 2 * b + 2 → Fin k' → MemoryCircuitTree iface obsCount memBits k')
    (mem : Fin memBits → Bool) (val : Nat) (hValLt : val < 2 ^ b)
    (hAgree : ∀ i : Fin b, mem ⟨base + i.val, by omega⟩ = val.testBit i.val) :
    ∃ (env' : Fin k → Bool) (resW : Fin k),
      (∀ i : Fin n, env' ⟨i.val, by omega⟩ = env i) ∧
      env' resW = decide (val = 0) ∧
      (isZeroRange base b hMem cont).eval read percept env mem =
        (cont hk resW).eval read percept env' mem := by
  unfold isZeroRange
  simp only [MemoryCircuitTree.eval]
  obtain ⟨e1, resW, hPre, hRes, hEval⟩ :=
    orRangeAux_eval read percept base b hMem (k := n + 1 + 2 * b) rfl
      (snocWire env false) (Fin.last n)
      (fun hk1 w => .gate1 Gate1Op.not w (cont (by omega) (Fin.last _))) mem
  have hBit : (!(e1 resW)) = decide (val = 0) := by
    rw [hRes, snocWire_last_cl, Bool.false_or]
    have hZeroIff := nat_all_testBit_false_iff_zero b val hValLt
    by_cases hZ : val = 0
    · have hNo : ¬ ∃ i : Fin b, mem ⟨base + i.val, by omega⟩ = true := by
        rintro ⟨i, hi⟩
        rw [hAgree i, hZeroIff.mpr hZ i.val i.isLt] at hi
        exact Bool.noConfusion hi
      rw [decide_eq_false hNo, decide_eq_true hZ]
      rfl
    · have hEx : ∃ i : Fin b, mem ⟨base + i.val, by omega⟩ = true := by
        by_contra hNo
        apply hZ
        apply hZeroIff.mp
        intro i hi
        have hNotT : mem ⟨base + i, by omega⟩ ≠ true := fun hT => hNo ⟨⟨i, hi⟩, hT⟩
        rw [← hAgree ⟨i, hi⟩]
        exact Bool.eq_false_iff.mpr hNotT
      rw [decide_eq_true hEx, decide_eq_false hZ]
      rfl
  have hkEq : k = (n + 1 + 2 * b) + 1 := by omega
  subst hkEq
  refine ⟨snocWire e1 (!(e1 resW)), Fin.last (n + 1 + 2 * b), fun i => ?_, ?_, ?_⟩
  · rw [snocWire_lt_cl _ _ (by omega)]
    exact (hPre ⟨i.val, by omega⟩).trans (snocWire_lt_cl _ _ i.isLt)
  · rw [snocWire_last_cl, hBit]
  · rw [hEval]
    simp only [MemoryCircuitTree.eval, gate1Op_not_apply]

theorem isZeroRange_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (base b : Nat) (hMem : base + b ≤ memBits) {n : Nat}
    (cont : {k : Nat} → k = n + 2 * b + 2 → Fin k → MemoryCircuitTree iface obsCount memBits k)
    (bound : Nat)
    (hB : ∀ {k : Nat} (hk : k = n + 2 * b + 2) (w : Fin k), (cont hk w).maxOps ≤ bound) :
    (isZeroRange base b hMem cont).maxOps ≤ 2 * b + 2 + bound := by
  unfold isZeroRange
  simp only [MemoryCircuitTree.maxOps]
  have hOr : (orRangeAux base b hMem (Fin.last n) fun hk w =>
      .gate1 Gate1Op.not w (cont (by omega) (Fin.last _))).maxOps ≤ 2 * b + (bound + 1) :=
    orRangeAux_maxOps base b hMem (Fin.last n) _ (bound + 1)
      (fun {k} hk w => by
        simp only [MemoryCircuitTree.maxOps]
        have hC := hB (k := k + 1) (by omega) (Fin.last k)
        omega)
  exact Nat.add_le_add_right hOr 1 |>.trans (by omega)

theorem isZeroRange_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (base b : Nat) (hMem : base + b ≤ memBits) {n : Nat}
    (cont : {k : Nat} → k = n + 2 * b + 2 → Fin k → MemoryCircuitTree iface obsCount memBits k)
    (bound : Nat)
    (hB : ∀ {k : Nat} (hk : k = n + 2 * b + 2) (w : Fin k),
      (encodeTree (cont hk w)).length ≤ bound) :
    (encodeTree (isZeroRange base b hMem cont)).length ≤
      b * (2 * memBits + 4 * (n + 2 * b + 2) + 18) + (2 * (n + 2 * b + 2) + 16) + bound := by
  unfold isZeroRange
  simp only [encodeTree, List.length_cons]
  have hOr : (encodeTree (orRangeAux base b hMem (Fin.last n) fun hk w =>
      .gate1 Gate1Op.not w (cont (by omega) (Fin.last _)))).length ≤
      b * (2 * memBits + 4 * (n + 1 + 2 * b) + 18) + (2 * (n + 2 * b + 2) + 10 + bound) :=
    orRangeAux_encode_le base b hMem (Fin.last n) _
      (2 * (n + 2 * b + 2) + 10 + bound)
      (fun {k} hk w => by
        simp only [encodeTree, List.length_cons, List.length_append]
        have hW : (encodeNatBits w.val).length ≤ 2 * (n + 2 * b + 2) + 1 :=
          (encodeNatBits_length_le_linear w.val).trans (by have := w.isLt; omega)
        have hC := hB (k := k + 1) (by omega) (Fin.last k)
        omega)
  have hMono : b * (2 * memBits + 4 * (n + 1 + 2 * b) + 18) ≤
      b * (2 * memBits + 4 * (n + 2 * b + 2) + 18) :=
    Nat.mul_le_mul_left b (by omega)
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right hOr 1) 1) 1) 1) 1).trans (by omega)

def isMaxMinusTwoRange {iface : PolyInterface} {obsCount memBits : Nat}
    (base b : Nat) (hb : 2 ≤ b) (hMem : base + b ≤ memBits) {n : Nat}
    (cont : {k : Nat} → k = n + 2 * b → Fin k → MemoryCircuitTree iface obsCount memBits k) :
    MemoryCircuitTree iface obsCount memBits n :=
  .readMem ⟨base, by omega⟩ <|
    .gate1 Gate1Op.not (Fin.last n) <|
      andRangeAux (base + 1) (b - 1) (by omega) (Fin.last (n + 1)) fun hk w =>
        cont (by omega) w

theorem isMaxMinusTwoRange_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (base b : Nat) (hb : 2 ≤ b) (hMem : base + b ≤ memBits) {n k : Nat} (hk : k = n + 2 * b)
    (env : Fin n → Bool)
    (cont : {k' : Nat} → k' = n + 2 * b → Fin k' → MemoryCircuitTree iface obsCount memBits k')
    (mem : Fin memBits → Bool) (val : Nat) (hValLt : val < 2 ^ b)
    (hAgree : ∀ i : Fin b, mem ⟨base + i.val, by omega⟩ = val.testBit i.val) :
    ∃ (env' : Fin k → Bool) (resW : Fin k),
      (∀ i : Fin n, env' ⟨i.val, by omega⟩ = env i) ∧
      env' resW = decide (val = 2 ^ b - 2) ∧
      (isMaxMinusTwoRange base b hb hMem cont).eval read percept env mem =
        (cont hk resW).eval read percept env' mem := by
  unfold isMaxMinusTwoRange
  simp only [MemoryCircuitTree.eval, snocWire_last_cl, gate1Op_not_apply]
  let e2 : Fin (n + 2) → Bool :=
    snocWire (snocWire env (mem ⟨base, by omega⟩)) (!(mem ⟨base, by omega⟩))
  have hE2Pre : ∀ i : Fin n, e2 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e2]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ i.isLt]
  have hE2Last : e2 (Fin.last (n + 1)) = !(mem ⟨base, by omega⟩) := by
    dsimp only [e2]
    exact snocWire_last_cl _ _
  let cont' : {k' : Nat} → k' = (n + 2) + 2 * (b - 1) → Fin k' →
      MemoryCircuitTree iface obsCount memBits k' := fun hk' w => cont (by omega) w
  have hk' : k = (n + 2) + 2 * (b - 1) := by omega
  obtain ⟨env', resW, hPre, hVal, hEval⟩ :=
    andRangeAux_eval read percept (base + 1) (b - 1) (by omega) hk' e2 (Fin.last (n + 1)) cont' mem
  have hBit : env' resW = decide (val = 2 ^ b - 2) := by
    rw [hVal, hE2Last]
    have h0 : mem ⟨base, by omega⟩ = val.testBit 0 := hAgree ⟨0, by omega⟩
    rw [h0]
    have hIff := nat_isMaxMinusTwo_iff hb hValLt
    have hHiIff : (∀ i : Fin (b - 1), mem ⟨base + 1 + i.val, by omega⟩ = true) ↔
        (∀ i, 1 ≤ i → i < b → val.testBit i = true) := by
      constructor
      · intro hAll i hi1 hiLt
        have hA := hAll ⟨i - 1, by omega⟩
        have hEq : (⟨base + 1 + (i - 1), by omega⟩ : Fin memBits) = ⟨base + i, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hEq, hAgree ⟨i, hiLt⟩] at hA
        exact hA
      · intro hAll i
        have hiLt := i.isLt
        have hEq : (⟨base + 1 + i.val, by omega⟩ : Fin memBits) =
            ⟨base + (i.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hEq, hAgree ⟨i.val + 1, by omega⟩]
        exact hAll (i.val + 1) (by omega) (by omega)
    cases hTB0 : val.testBit 0
    · simp only [Bool.not_false, Bool.true_and]
      by_cases hHi : ∀ i : Fin (b - 1), mem ⟨base + 1 + i.val, by omega⟩ = true
      · rw [decide_eq_true hHi, decide_eq_true (hIff.mp ⟨hTB0, hHiIff.mp hHi⟩)]
      · have hNe : val ≠ 2 ^ b - 2 := fun hEq => hHi (hHiIff.mpr (hIff.mpr hEq).2)
        rw [decide_eq_false hHi, decide_eq_false hNe]
    · simp only [Bool.not_true, Bool.false_and]
      have hNe : val ≠ 2 ^ b - 2 := fun hEq => by
        have hF := (hIff.mpr hEq).1
        rw [hTB0] at hF
        exact Bool.noConfusion hF
      rw [decide_eq_false hNe]
  exact ⟨env', resW, fun i => (hPre ⟨i.val, by omega⟩).trans (hE2Pre i), hBit, hEval⟩

theorem isMaxMinusTwoRange_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (base b : Nat) (hb : 2 ≤ b) (hMem : base + b ≤ memBits) {n : Nat}
    (cont : {k : Nat} → k = n + 2 * b → Fin k → MemoryCircuitTree iface obsCount memBits k)
    (bound : Nat)
    (hB : ∀ {k : Nat} (hk : k = n + 2 * b) (w : Fin k), (cont hk w).maxOps ≤ bound) :
    (isMaxMinusTwoRange base b hb hMem cont).maxOps ≤ 2 * b + bound := by
  unfold isMaxMinusTwoRange
  simp only [MemoryCircuitTree.maxOps]
  have hAnd := andRangeAux_maxOps (base + 1) (b - 1) (by omega) (Fin.last (n + 1))
    (fun hk w => cont (by omega) w) bound (fun hk w => hB (by omega) w)
  omega

theorem isMaxMinusTwoRange_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (base b : Nat) (hb : 2 ≤ b) (hMem : base + b ≤ memBits) {n : Nat}
    (cont : {k : Nat} → k = n + 2 * b → Fin k → MemoryCircuitTree iface obsCount memBits k)
    (bound : Nat)
    (hB : ∀ {k : Nat} (hk : k = n + 2 * b) (w : Fin k), (encodeTree (cont hk w)).length ≤ bound) :
    (encodeTree (isMaxMinusTwoRange base b hb hMem cont)).length ≤
      b * (2 * memBits + 4 * (n + 2 * b) + 18) + bound := by
  unfold isMaxMinusTwoRange
  simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last]
  have hAnd := andRangeAux_encode_le (base + 1) (b - 1) (by omega) (Fin.last (n + 1))
    (fun hk w => cont (by omega) w) bound (fun hk w => hB (by omega) w)
  have hBase : (encodeNatBits base).length ≤ 2 * memBits + 1 :=
    (encodeNatBits_length_le_linear base).trans (by omega)
  have hN : (encodeNatBits n).length ≤ 2 * (n + 2 * b) + 1 :=
    (encodeNatBits_length_le_linear n).trans (by omega)
  have hRhs : (b - 1) * (2 * memBits + 4 * (n + 2 + 2 * (b - 1)) + 18) =
      (b - 1) * (2 * memBits + 4 * (n + 2 * b) + 18) := by
    congr 1; omega
  rw [hRhs] at hAnd
  have hMul : b * (2 * memBits + 4 * (n + 2 * b) + 18) =
      (b - 1) * (2 * memBits + 4 * (n + 2 * b) + 18) +
        (2 * memBits + 4 * (n + 2 * b) + 18) := by
    have hb1 : b = (b - 1) + 1 := by omega
    calc b * (2 * memBits + 4 * (n + 2 * b) + 18)
        = ((b - 1) + 1) * (2 * memBits + 4 * (n + 2 * b) + 18) := congrArg (· * _) hb1
      _ = (b - 1) * (2 * memBits + 4 * (n + 2 * b) + 18) +
            (2 * memBits + 4 * (n + 2 * b) + 18) := by rw [Nat.add_mul, Nat.one_mul]
  rw [hMul]
  omega

def clockMemWith (b extra : Nat) (step slot : Nat) (cycle : Bool)
    (payload : Fin extra → Bool) : Fin (cBits b + extra) → Bool := fun a =>
  if h1 : a.val < b then step.testBit a.val
  else if h2 : a.val < 2 * b then slot.testBit (a.val - b)
  else if h3 : a.val = 2 * b then cycle
  else payload ⟨a.val - cBits b, by have hLt := a.isLt; unfold cBits at hLt ⊢; omega⟩

theorem clockMemWith_initial (b extra : Nat) :
    clockMemWith b extra 0 0 false (fun _ => false) = fun _ => false := by
  funext a
  unfold clockMemWith
  split
  · simp
  · split
    · simp
    · split <;> rfl

def nextStep (b step : Nat) : Nat :=
  if step = 2 ^ b - 2 then 0 else step + 1

def nextSlot (b step slot : Nat) : Nat :=
  if step = 2 ^ b - 2 then (if slot = 2 ^ b - 2 then 0 else slot + 1) else slot

def nextCycle (b step slot : Nat) (cycle : Bool) : Bool :=
  cycle || (decide (step = 2 ^ b - 2) && decide (slot = 2 ^ b - 2))

theorem nextStep_lt {b step : Nat} (hb : 2 ≤ b) (hStep : step < 2 ^ b - 1) :
    nextStep b step < 2 ^ b - 1 := by
  unfold nextStep
  have hPow : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  split <;> omega

theorem nextSlot_lt {b step slot : Nat} (hb : 2 ≤ b) (hSlot : slot < 2 ^ b - 1) :
    nextSlot b step slot < 2 ^ b - 1 := by
  unfold nextSlot
  have hPow : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  split
  · split <;> omega
  · exact hSlot

theorem nextCycle_or_slot_pos {b step slot : Nat} {cycle : Bool}
    (hInv : cycle = true ∨ 0 < slot) :
    nextCycle b step slot cycle = true ∨ 0 < nextSlot b step slot := by
  unfold nextCycle nextSlot
  rcases hInv with hC | hPos
  · left; simp [hC]
  · by_cases hS : step = 2 ^ b - 2
    · by_cases hSl : slot = 2 ^ b - 2
      · left; simp [hS, hSl]
      · right; simp only [hS, hSl, ↓reduceIte]; omega
    · right; simp only [hS, ↓reduceIte]; exact hPos

def haltActWire {iface : PolyInterface} {obsCount memBits n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (actWire : Fin n) :
    MemoryCircuitTree iface obsCount memBits n :=
  .branch actWire (.halt (workBitAct two false)) (.halt (workBitAct two true))

theorem haltActWire_eval {iface : PolyInterface} {obsCount memBits n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (env : Fin n → Bool) (actWire : Fin n) (mem : Fin memBits → Bool) :
    (haltActWire two actWire).eval read percept env mem = (workBitAct two (env actWire), mem) := by
  unfold haltActWire
  cases h : env actWire <;> simp [MemoryCircuitTree.eval, h]

theorem haltActWire_maxOps {iface : PolyInterface} {obsCount memBits n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (actWire : Fin n) :
    (haltActWire (iface := iface) (obsCount := obsCount) (memBits := memBits) two actWire).maxOps =
      1 := by
  simp [haltActWire, MemoryCircuitTree.maxOps]

theorem haltActWire_encode_le {iface : PolyInterface} {obsCount memBits n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (actWire : Fin n) :
    (encodeTree (haltActWire (iface := iface) (obsCount := obsCount) (memBits := memBits)
      two actWire)).length ≤ 2 * n + 20 := by
  unfold haltActWire
  have hW : (encodeNatBits actWire.val).length ≤ 2 * n + 1 :=
    (encodeNatBits_length_le_linear _).trans (by have := actWire.isLt; omega)
  have h0 : (encodeNatBits 0).length ≤ 1 := encodeNatBits_length_le_linear 0
  have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
  simp only [encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, List.length_append]
  omega

def clockStepAndHaltTree {iface : PolyInterface} {obsCount memBits n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) (hMem : cBits b ≤ memBits)
    (actWire stepMaxWire slotMaxWire : Fin n) :
    MemoryCircuitTree iface obsCount memBits n :=
  .const false <|
    .const true <|
      .branch stepMaxWire.castSucc.castSucc
        (rippleIncRange 0 b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1)) fun hk =>
          haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
        (writeFalseRange 0 b (by unfold cBits at hMem; omega) (Fin.last n).castSucc <|
          .branch slotMaxWire.castSucc.castSucc
            (rippleIncRange b b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1))
              fun hk => haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
            (writeFalseRange b b (by unfold cBits at hMem; omega) (Fin.last n).castSucc <|
              .writeMem ⟨2 * b, by unfold cBits at hMem; omega⟩ (Fin.last (n + 1)) <|
                haltActWire two actWire.castSucc.castSucc))

theorem clockStepAndHaltTree_eval {iface : PolyInterface} {obsCount extra n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (b : Nat) (hb : 2 ≤ b) (env : Fin n → Bool)
    (actWire stepMaxWire slotMaxWire : Fin n)
    (step slot : Nat) (cycle : Bool) (payload : Fin extra → Bool)
    (hStepMax : env stepMaxWire = decide (step = 2 ^ b - 2))
    (hSlotMax : env slotMaxWire = decide (slot = 2 ^ b - 2)) :
    (clockStepAndHaltTree two b (Nat.le_add_right (cBits b) extra)
        actWire stepMaxWire slotMaxWire).eval read percept env
        (clockMemWith b extra step slot cycle payload) =
      (workBitAct two (env actWire),
        clockMemWith b extra (nextStep b step) (nextSlot b step slot)
          (nextCycle b step slot cycle) payload) := by
  unfold clockStepAndHaltTree
  simp only [MemoryCircuitTree.eval, snocWire_castSucc_cl]
  let e2 : Fin (n + 2) → Bool := snocWire (snocWire env false) true
  have hE2Pre : ∀ i : Fin n, e2 ⟨i.val, by omega⟩ = env i := fun i => by
    dsimp only [e2]
    rw [snocWire_lt_cl _ _ (by omega), snocWire_lt_cl _ _ i.isLt]
  have hE2Zero : e2 (Fin.last n).castSucc = false := by
    dsimp only [e2]
    rw [snocWire_castSucc_cl, snocWire_last_cl]
  have hE2One : e2 (Fin.last (n + 1)) = true := by
    dsimp only [e2]
    exact snocWire_last_cl _ _
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hStepAgree : ∀ i : Fin b, b - b ≤ i.val →
      clockMemWith b extra step slot cycle payload ⟨0 + i.val, by unfold cBits; omega⟩ =
        step.testBit i.val := fun i _ => by
    unfold clockMemWith
    simp [i.isLt]
  have hSlotAgree : ∀ i : Fin b, b - b ≤ i.val →
      clockMemWith b extra step slot cycle payload ⟨b + i.val, by unfold cBits; omega⟩ =
        slot.testBit i.val := fun i _ => by
    unfold clockMemWith
    have hNotLt : ¬ b + i.val < b := by omega
    have hLt2 : b + i.val < 2 * b := by omega
    have hSub : b + i.val - b = i.val := by omega
    simp [hNotLt, hLt2, hSub]
  by_cases hSM : step = 2 ^ b - 2
  · have hSMTrue : env stepMaxWire = true := by rw [hStepMax, decide_eq_true hSM]
    rw [hSMTrue]
    simp only [↓reduceIte]
    rw [writeFalseRange_eval read percept 0 b (by unfold cBits; omega) e2 (Fin.last n).castSucc _ _
      hE2Zero]
    have hZeroStep : (fun a : Fin (cBits b + extra) =>
        if 0 ≤ a.val ∧ a.val < 0 + b then false
        else clockMemWith b extra step slot cycle payload a) =
        clockMemWith b extra 0 slot cycle payload := by
      funext a
      unfold clockMemWith
      by_cases hLt : a.val < b <;> simp [hLt]
    rw [hZeroStep]
    change (MemoryCircuitTree.branch slotMaxWire.castSucc.castSucc _ _).eval read percept e2
      (clockMemWith b extra 0 slot cycle payload) = _
    simp only [MemoryCircuitTree.eval]
    have hSlE2 : e2 slotMaxWire.castSucc.castSucc = env slotMaxWire := hE2Pre slotMaxWire
    rw [hSlE2]
    by_cases hSlM : slot = 2 ^ b - 2
    · have hSlTrue : env slotMaxWire = true := by rw [hSlotMax, decide_eq_true hSlM]
      rw [hSlTrue]
      simp only [↓reduceIte]
      rw [writeFalseRange_eval read percept b b (by unfold cBits; omega) e2 (Fin.last n).castSucc
        _ _ hE2Zero]
      simp only [MemoryCircuitTree.eval, hE2One]
      rw [haltActWire_eval]
      have hActE2 : e2 actWire.castSucc.castSucc = env actWire := hE2Pre actWire
      rw [hActE2]
      refine Prod.ext rfl (funext fun a => ?_)
      unfold updateBit clockMemWith nextStep nextSlot nextCycle
      simp only [hSM, hSlM, ↓reduceIte, decide_true]
      by_cases hEq2b : a = ⟨2 * b, by unfold cBits; omega⟩
      · subst hEq2b
        have hNot1 : ¬ 2 * b < b := by omega
        simp [hNot1]
      · have hNeVal : a.val ≠ 2 * b := fun h => hEq2b (Fin.ext h)
        simp only [hEq2b, ↓reduceIte]
        by_cases hLt1 : a.val < b
        · have hNotR : ¬ (b ≤ a.val ∧ a.val < b + b) := by omega
          simp [hLt1, hNotR]
        · by_cases hLt2 : a.val < 2 * b
          · have hR : b ≤ a.val ∧ a.val < b + b := by omega
            simp [hLt1, hLt2, hR]
          · have hNotR : ¬ (b ≤ a.val ∧ a.val < b + b) := by omega
            simp [hLt1, hLt2, hNotR, hNeVal]
    · have hSlFalse : env slotMaxWire = false := by rw [hSlotMax, decide_eq_false hSlM]
      rw [hSlFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSlotAgree0 : ∀ i : Fin b, b - b ≤ i.val →
          clockMemWith b extra 0 slot cycle payload ⟨b + i.val, by unfold cBits; omega⟩ =
            slot.testBit i.val := fun i _ => by
        unfold clockMemWith
        have hNotLt : ¬ b + i.val < b := by omega
        have hLt2 : b + i.val < 2 * b := by omega
        have hSub : b + i.val - b = i.val := by omega
        simp [hNotLt, hLt2, hSub]
      obtain ⟨env', hPre, hEval⟩ := rippleIncRange_eval read percept b b (by unfold cBits; omega)
        b le_rfl (k := n + 2 + 3 * b) rfl e2 (Fin.last (n + 1))
        (fun hk => haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
        (clockMemWith b extra 0 slot cycle payload) slot hSlotAgree0
      rw [hEval, haltActWire_eval]
      have hAct' : env' ⟨actWire.val, by have := actWire.isLt; omega⟩ = env actWire :=
        (hPre actWire.castSucc.castSucc).trans (hE2Pre actWire)
      rw [hAct', hE2One]
      refine Prod.ext rfl (funext fun a => ?_)
      unfold clockMemWith nextStep nextSlot nextCycle
      simp only [hSM, hSlM, ↓reduceIte, decide_true, decide_false, Bool.and_false, Bool.or_false,
        Nat.sub_self, Nat.add_zero, Nat.pow_zero]
      by_cases hLt1 : a.val < b
      · have hNotR : ¬ (b ≤ a.val ∧ a.val < b + b) := by omega
        simp [hLt1, hNotR]
      · by_cases hLt2 : a.val < 2 * b
        · have hR : b ≤ a.val ∧ a.val < b + b := by omega
          simp [hLt1, hLt2, hR]
        · have hNotR : ¬ (b ≤ a.val ∧ a.val < b + b) := by omega
          simp [hLt1, hLt2, hNotR]
  · have hSMFalse : env stepMaxWire = false := by rw [hStepMax, decide_eq_false hSM]
    rw [hSMFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨env', hPre, hEval⟩ := rippleIncRange_eval read percept 0 b (by unfold cBits; omega)
      b le_rfl (k := n + 2 + 3 * b) rfl e2 (Fin.last (n + 1))
      (fun hk => haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
      (clockMemWith b extra step slot cycle payload) step hStepAgree
    rw [hEval, haltActWire_eval]
    have hAct' : env' ⟨actWire.val, by have := actWire.isLt; omega⟩ = env actWire :=
      (hPre actWire.castSucc.castSucc).trans (hE2Pre actWire)
    rw [hAct', hE2One]
    refine Prod.ext rfl (funext fun a => ?_)
    unfold clockMemWith nextStep nextSlot nextCycle
    simp only [hSM, ↓reduceIte, decide_false, Bool.false_and, Bool.or_false,
      Nat.sub_self, Nat.add_zero, Nat.pow_zero]
    by_cases hLt1 : a.val < b
    · have hR : 0 ≤ a.val ∧ a.val < b := ⟨Nat.zero_le _, hLt1⟩
      simp [hLt1, hR]
    · simp [hLt1]

theorem clockStepAndHaltTree_maxOps {iface : PolyInterface} {obsCount memBits n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) (hMem : cBits b ≤ memBits)
    (actWire stepMaxWire slotMaxWire : Fin n) :
    (clockStepAndHaltTree (iface := iface) (obsCount := obsCount) (memBits := memBits)
      two b hMem actWire stepMaxWire slotMaxWire).maxOps ≤ 5 * b + 6 := by
  unfold clockStepAndHaltTree
  simp only [MemoryCircuitTree.maxOps]
  have h1 := rippleIncRange_maxOps (iface := iface) (obsCount := obsCount) (memBits := memBits)
    0 b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1))
    (fun hk => haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩) 1
    (fun _ => (haltActWire_maxOps two _).le)
  have h2 := writeFalseRange_maxOps (iface := iface) (obsCount := obsCount) (memBits := memBits)
    0 b (by unfold cBits at hMem; omega) (Fin.last n).castSucc
    (.branch slotMaxWire.castSucc.castSucc
      (rippleIncRange b b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1)) fun hk =>
        haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
      (writeFalseRange b b (by unfold cBits at hMem; omega) (Fin.last n).castSucc <|
        .writeMem ⟨2 * b, by unfold cBits at hMem; omega⟩ (Fin.last (n + 1)) <|
          haltActWire two actWire.castSucc.castSucc))
  have h3 := rippleIncRange_maxOps (iface := iface) (obsCount := obsCount) (memBits := memBits)
    b b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1))
    (fun hk => haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩) 1
    (fun _ => (haltActWire_maxOps two _).le)
  have h4 := writeFalseRange_maxOps (iface := iface) (obsCount := obsCount) (memBits := memBits)
    b b (by unfold cBits at hMem; omega) (Fin.last n).castSucc
    (.writeMem ⟨2 * b, by unfold cBits at hMem; omega⟩ (Fin.last (n + 1)) <|
      haltActWire two actWire.castSucc.castSucc)
  simp only [MemoryCircuitTree.maxOps, haltActWire_maxOps] at h2 h4
  omega

theorem clockStepAndHaltTree_encode_le {iface : PolyInterface} {obsCount memBits n : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) (hMem : cBits b ≤ memBits)
    (actWire stepMaxWire slotMaxWire : Fin n) :
    (encodeTree (clockStepAndHaltTree (iface := iface) (obsCount := obsCount) (memBits := memBits)
      two b hMem actWire stepMaxWire slotMaxWire)).length ≤
      b * (12 * memBits + 28 * (n + 3 * b + 2) + 84) +
        (2 * memBits + 12 * (n + 3 * b + 2) + 88) := by
  unfold clockStepAndHaltTree
  have hHalt : ∀ {k : Nat} (hk : k = n + 2 + 3 * b),
      (encodeTree (haltActWire (iface := iface) (obsCount := obsCount) (memBits := memBits) two
        ⟨actWire.val, by have := actWire.isLt; omega⟩ :
          MemoryCircuitTree iface obsCount memBits k)).length ≤ 2 * (n + 3 * b + 2) + 20 := by
    intro k hk
    have hE := haltActWire_encode_le (iface := iface) (obsCount := obsCount) (memBits := memBits)
      two (⟨actWire.val, by have := actWire.isLt; omega⟩ : Fin k)
    omega
  have hR1 := rippleIncRange_encode_le (iface := iface) (obsCount := obsCount) (memBits := memBits)
    0 b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1))
    (fun hk => haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
    (2 * (n + 3 * b + 2) + 20) hHalt
  have hR2 := rippleIncRange_encode_le (iface := iface) (obsCount := obsCount) (memBits := memBits)
    b b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1))
    (fun hk => haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
    (2 * (n + 3 * b + 2) + 20) hHalt
  have hHalt2 := haltActWire_encode_le (iface := iface) (obsCount := obsCount) (memBits := memBits)
    two actWire.castSucc.castSucc
  have hW2 := writeFalseRange_encode_le (iface := iface) (obsCount := obsCount) (memBits := memBits)
    b b (by unfold cBits at hMem; omega) (Fin.last n).castSucc
    (.writeMem ⟨2 * b, by unfold cBits at hMem; omega⟩ (Fin.last (n + 1)) <|
      haltActWire two actWire.castSucc.castSucc)
  have hW1 := writeFalseRange_encode_le (iface := iface) (obsCount := obsCount) (memBits := memBits)
    0 b (by unfold cBits at hMem; omega) (Fin.last n).castSucc
    (.branch slotMaxWire.castSucc.castSucc
      (rippleIncRange b b (by unfold cBits at hMem; omega) b le_rfl (Fin.last (n + 1)) fun hk =>
        haltActWire two ⟨actWire.val, by have := actWire.isLt; omega⟩)
      (writeFalseRange b b (by unfold cBits at hMem; omega) (Fin.last n).castSucc <|
        .writeMem ⟨2 * b, by unfold cBits at hMem; omega⟩ (Fin.last (n + 1)) <|
          haltActWire two actWire.castSucc.castSucc))
  have hSM : (encodeNatBits stepMaxWire.val).length ≤ 2 * (n + 3 * b + 2) + 1 :=
    (encodeNatBits_length_le_linear _).trans (by have := stepMaxWire.isLt; omega)
  have hSlM : (encodeNatBits slotMaxWire.val).length ≤ 2 * (n + 3 * b + 2) + 1 :=
    (encodeNatBits_length_le_linear _).trans (by have := slotMaxWire.isLt; omega)
  have h2b : (encodeNatBits (2 * b)).length ≤ 2 * memBits + 1 :=
    (encodeNatBits_length_le_linear _).trans (by unfold cBits at hMem; omega)
  have hN1 : (encodeNatBits (n + 1)).length ≤ 2 * (n + 3 * b + 2) + 1 :=
    (encodeNatBits_length_le_linear _).trans (by omega)
  have hR1Eq : b * (4 * memBits + 12 * (n + 2 + 3 * b) + 32) =
      b * (4 * memBits + 12 * (n + 3 * b + 2) + 32) := by congr 1; omega
  rw [hR1Eq] at hR1 hR2
  have hW1M : b * (2 * memBits + 2 * (n + 1 + 1) + 6) ≤
      b * (2 * memBits + 2 * (n + 3 * b + 2) + 6) :=
    Nat.mul_le_mul_left b (by omega)
  have hSumB :
      b * (4 * memBits + 12 * (n + 3 * b + 2) + 32) +
        b * (2 * memBits + 2 * (n + 3 * b + 2) + 6) +
        b * (4 * memBits + 12 * (n + 3 * b + 2) + 32) +
        b * (2 * memBits + 2 * (n + 3 * b + 2) + 6) ≤
      b * (12 * memBits + 28 * (n + 3 * b + 2) + 84) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left b (by omega)
  simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last, Fin.val_castSucc] at *
  omega

def slotMuxWriteTree {iface : PolyInterface} {obsCount memBits : Nat}
    (b : Nat) :
    (rem : Nat) → rem ≤ b → 2 * b ≤ memBits → Nat → {n : Nat} → Fin n →
      ({k : Nat} → k = n + rem → MemoryCircuitTree iface obsCount memBits k) →
      MemoryCircuitTree iface obsCount memBits n
  | 0, _, _, acc, _, valWire, cont =>
    if h : cBits b + acc < memBits then
      .writeMem ⟨cBits b + acc, h⟩ valWire (cont rfl)
    else
      cont rfl
  | rem + 1, hRem, hMem, acc, n, valWire, cont =>
    .readMem ⟨b + rem, by omega⟩ <|
      .branch (Fin.last n)
        (slotMuxWriteTree b rem (by omega) hMem acc valWire.castSucc (fun hk => cont (by omega)))
        (slotMuxWriteTree b rem (by omega) hMem (acc + 2 ^ rem) valWire.castSucc
          (fun hk => cont (by omega)))

theorem slotMuxWriteTree_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (b : Nat) :
    ∀ (rem : Nat) (hRem : rem ≤ b) (hMem : 2 * b ≤ memBits) (acc : Nat)
      {n k : Nat} (hk : k = n + rem) (env : Fin n → Bool) (valWire : Fin n)
      (cont : {k' : Nat} → k' = n + rem → MemoryCircuitTree iface obsCount memBits k')
      (mem : Fin memBits → Bool) (slot : Nat),
      (∀ i : Fin b, mem ⟨b + i.val, by omega⟩ = slot.testBit i.val) →
      ∃ env' : Fin k → Bool,
        (∀ i : Fin n, env' ⟨i.val, by omega⟩ = env i) ∧
        (slotMuxWriteTree b rem hRem hMem acc valWire cont).eval read percept env mem =
          (cont hk).eval read percept env'
            (if h : cBits b + (acc + slot % 2 ^ rem) < memBits then
              updateBit mem ⟨cBits b + (acc + slot % 2 ^ rem), h⟩ (env valWire)
            else mem)
  | 0, _, _, acc, n, k, hk, env, valWire, cont, mem, slot, _ => by
    have hk0 : k = n := by omega
    subst hk0
    refine ⟨env, fun _ => rfl, ?_⟩
    simp only [slotMuxWriteTree, Nat.pow_zero, Nat.mod_one, Nat.add_zero]
    split <;> rfl
  | rem + 1, hRem, hMem, acc, n, k, hk, env, valWire, cont, mem, slot, hAgree => by
    unfold slotMuxWriteTree
    simp only [MemoryCircuitTree.eval, snocWire_last_cl]
    have hBit : mem ⟨b + rem, by omega⟩ = slot.testBit rem := hAgree ⟨rem, by omega⟩
    rw [hBit]
    have hModSplit : slot % 2 ^ (rem + 1) =
        slot % 2 ^ rem + (if slot.testBit rem then 2 ^ rem else 0) := by
      have hDivMod : slot % 2 ^ (rem + 1) = slot % 2 ^ rem + 2 ^ rem * (slot / 2 ^ rem % 2) :=
        Nat.mod_pow_succ (x := slot) (b := 2) (k := rem)
      have hTB : slot.testBit rem = decide (slot / 2 ^ rem % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      have hM2 : slot / 2 ^ rem % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [hDivMod, hTB]
      by_cases h1 : slot / 2 ^ rem % 2 = 1
      · simp [h1]
      · have h0 : slot / 2 ^ rem % 2 = 0 := by omega
        simp [h0]
    have hk' : k = (n + 1) + rem := by omega
    cases hTB : slot.testBit rem
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hModEq : slot % 2 ^ (rem + 1) = slot % 2 ^ rem := by rw [hModSplit, hTB]; simp
      obtain ⟨env', hPre, hEval⟩ := slotMuxWriteTree_eval read percept b rem (by omega) hMem acc
        hk' (snocWire env false) valWire.castSucc (fun hk1 => cont (by omega)) mem slot hAgree
      refine ⟨env', fun i => (hPre i.castSucc).trans (snocWire_castSucc_cl env false i), ?_⟩
      rw [hEval, snocWire_castSucc_cl, hModEq]
    · simp only [↓reduceIte]
      have hModEq : acc + 2 ^ rem + slot % 2 ^ rem = acc + slot % 2 ^ (rem + 1) := by
        rw [hModSplit, hTB]; simp; omega
      obtain ⟨env', hPre, hEval⟩ := slotMuxWriteTree_eval read percept b rem (by omega) hMem
        (acc + 2 ^ rem) hk' (snocWire env true) valWire.castSucc (fun hk1 => cont (by omega))
        mem slot hAgree
      refine ⟨env', fun i => (hPre i.castSucc).trans (snocWire_castSucc_cl env true i), ?_⟩
      rw [hEval, snocWire_castSucc_cl, hModEq]

theorem slotMuxWriteTree_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (b : Nat) :
    ∀ (rem : Nat) (hRem : rem ≤ b) (hMem : 2 * b ≤ memBits) (acc : Nat)
      {n : Nat} (valWire : Fin n)
      (cont : {k : Nat} → k = n + rem → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + rem), (cont hk).maxOps ≤ bound) →
      (slotMuxWriteTree b rem hRem hMem acc valWire cont).maxOps ≤ 2 * rem + 1 + bound
  | 0, _, _, acc, _, valWire, cont, bound, hB => by
    unfold slotMuxWriteTree
    split
    · simp only [MemoryCircuitTree.maxOps]
      exact Nat.add_le_add_right (hB rfl) 1 |>.trans (by omega)
    · exact (hB rfl).trans (by omega)
  | rem + 1, hRem, hMem, acc, n, valWire, cont, bound, hB => by
    unfold slotMuxWriteTree
    simp only [MemoryCircuitTree.maxOps]
    have ih1 := slotMuxWriteTree_maxOps b rem (by omega) hMem acc valWire.castSucc
      (fun hk => cont (by omega)) bound (fun hk => hB (by omega))
    have ih2 := slotMuxWriteTree_maxOps b rem (by omega) hMem (acc + 2 ^ rem) valWire.castSucc
      (fun hk => cont (by omega)) bound (fun hk => hB (by omega))
    omega

theorem slotMuxWriteTree_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (b : Nat) :
    ∀ (rem : Nat) (hRem : rem ≤ b) (hMem : 2 * b ≤ memBits) (acc : Nat)
      {n : Nat} (valWire : Fin n)
      (cont : {k : Nat} → k = n + rem → MemoryCircuitTree iface obsCount memBits k)
      (bound : Nat),
      (∀ {k : Nat} (hk : k = n + rem), (encodeTree (cont hk)).length ≤ bound) →
      (encodeTree (slotMuxWriteTree b rem hRem hMem acc valWire cont)).length +
          (2 * memBits + 2 * (n + rem) + 12) ≤
        2 ^ rem * (4 * memBits + 4 * (n + rem) + 32 + bound)
  | 0, _, _, acc, n, valWire, cont, bound, hB => by
    unfold slotMuxWriteTree
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    split
    · rename_i hLt
      simp only [encodeTree, List.length_cons, List.length_append]
      have hA : (encodeNatBits (cBits b + acc)).length ≤ 2 * memBits + 1 :=
        (encodeNatBits_length_le_linear _).trans (by omega)
      have hW : (encodeNatBits valWire.val).length ≤ 2 * n + 1 :=
        (encodeNatBits_length_le_linear _).trans (by have := valWire.isLt; omega)
      have hC := hB rfl
      omega
    · exact (Nat.add_le_add_right (hB rfl) _).trans (by omega)
  | rem + 1, hRem, hMem, acc, n, valWire, cont, bound, hB => by
    unfold slotMuxWriteTree
    have ih1 := slotMuxWriteTree_encode_le b rem (by omega) hMem acc valWire.castSucc
      (fun hk => cont (by omega)) bound (fun hk => hB (by omega))
    have ih2 := slotMuxWriteTree_encode_le b rem (by omega) hMem (acc + 2 ^ rem) valWire.castSucc
      (fun hk => cont (by omega)) bound (fun hk => hB (by omega))
    have hA : (encodeNatBits (b + rem)).length ≤ 2 * memBits + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hN : (encodeNatBits n).length ≤ 2 * (n + (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hL1 : 2 * memBits + 2 * (n + 1 + rem) + 12 = 2 * memBits + 2 * (n + (rem + 1)) + 12 := by
      omega
    have hR1 : 2 ^ rem * (4 * memBits + 4 * (n + 1 + rem) + 32 + bound) =
        2 ^ rem * (4 * memBits + 4 * (n + (rem + 1)) + 32 + bound) := by congr 1; omega
    rw [hL1, hR1] at ih1 ih2
    have hPow2 : 2 ^ (rem + 1) * (4 * memBits + 4 * (n + (rem + 1)) + 32 + bound) =
        2 ^ rem * (4 * memBits + 4 * (n + (rem + 1)) + 32 + bound) +
          2 ^ rem * (4 * memBits + 4 * (n + (rem + 1)) + 32 + bound) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last]
    rw [hPow2]
    omega

def slotMuxReadNotHaltTree {iface : PolyInterface} {obsCount memBits : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) :
    (rem : Nat) → rem ≤ b → 2 * b ≤ memBits → Nat → {n : Nat} →
      MemoryCircuitTree iface obsCount memBits n
  | 0, _, _, acc, n =>
    if h : cBits b + acc < memBits then
      .readMem ⟨cBits b + acc, h⟩ <|
        .branch (Fin.last n) (.halt (workBitAct two true)) (.halt (workBitAct two false))
    else
      .halt (workBitAct two false)
  | rem + 1, hRem, hMem, acc, n =>
    .readMem ⟨b + rem, by omega⟩ <|
      .branch (Fin.last n)
        (slotMuxReadNotHaltTree two b rem (by omega) hMem acc)
        (slotMuxReadNotHaltTree two b rem (by omega) hMem (acc + 2 ^ rem))

theorem slotMuxReadNotHaltTree_eval {iface : PolyInterface} {obsCount memBits : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (percept : PolyPercept iface)
    (b : Nat) :
    ∀ (rem : Nat) (hRem : rem ≤ b) (hMem : 2 * b ≤ memBits) (acc : Nat)
      {n : Nat} (env : Fin n → Bool) (mem : Fin memBits → Bool) (slot : Nat),
      (∀ i : Fin b, mem ⟨b + i.val, by omega⟩ = slot.testBit i.val) →
      (slotMuxReadNotHaltTree two b rem hRem hMem acc).eval read percept env mem =
        (if h : cBits b + (acc + slot % 2 ^ rem) < memBits then
          workBitAct two (!(mem ⟨cBits b + (acc + slot % 2 ^ rem), h⟩))
        else workBitAct two false, mem)
  | 0, _, _, acc, n, env, mem, slot, _ => by
    unfold slotMuxReadNotHaltTree
    simp only [Nat.pow_zero, Nat.mod_one, Nat.add_zero]
    split
    · rename_i hLt
      simp only [MemoryCircuitTree.eval, snocWire_last_cl]
      cases mem ⟨cBits b + acc, hLt⟩ <;> rfl
    · rfl
  | rem + 1, hRem, hMem, acc, n, env, mem, slot, hAgree => by
    unfold slotMuxReadNotHaltTree
    simp only [MemoryCircuitTree.eval, snocWire_last_cl]
    have hBit : mem ⟨b + rem, by omega⟩ = slot.testBit rem := hAgree ⟨rem, by omega⟩
    rw [hBit]
    have hModSplit : slot % 2 ^ (rem + 1) =
        slot % 2 ^ rem + (if slot.testBit rem then 2 ^ rem else 0) := by
      have hDivMod : slot % 2 ^ (rem + 1) = slot % 2 ^ rem + 2 ^ rem * (slot / 2 ^ rem % 2) :=
        Nat.mod_pow_succ (x := slot) (b := 2) (k := rem)
      have hTB : slot.testBit rem = decide (slot / 2 ^ rem % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      have hM2 : slot / 2 ^ rem % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [hDivMod, hTB]
      by_cases h1 : slot / 2 ^ rem % 2 = 1
      · simp [h1]
      · have h0 : slot / 2 ^ rem % 2 = 0 := by omega
        simp [h0]
    cases hTB : slot.testBit rem
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hModEq : slot % 2 ^ (rem + 1) = slot % 2 ^ rem := by rw [hModSplit, hTB]; simp
      rw [slotMuxReadNotHaltTree_eval two read percept b rem (by omega) hMem acc
        (snocWire env false) mem slot hAgree, hModEq]
    · simp only [↓reduceIte]
      have hModEq : acc + 2 ^ rem + slot % 2 ^ rem = acc + slot % 2 ^ (rem + 1) := by
        rw [hModSplit, hTB]; simp; omega
      rw [slotMuxReadNotHaltTree_eval two read percept b rem (by omega) hMem (acc + 2 ^ rem)
        (snocWire env true) mem slot hAgree, hModEq]

theorem slotMuxReadNotHaltTree_maxOps {iface : PolyInterface} {obsCount memBits : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) :
    ∀ (rem : Nat) (hRem : rem ≤ b) (hMem : 2 * b ≤ memBits) (acc : Nat) {n : Nat},
      (slotMuxReadNotHaltTree (iface := iface) (obsCount := obsCount) (memBits := memBits)
        two b rem hRem hMem acc (n := n)).maxOps ≤ 2 * rem + 2
  | 0, _, _, acc, n => by
    unfold slotMuxReadNotHaltTree
    split <;> simp [MemoryCircuitTree.maxOps]
  | rem + 1, hRem, hMem, acc, n => by
    unfold slotMuxReadNotHaltTree
    simp only [MemoryCircuitTree.maxOps]
    have ih1 := slotMuxReadNotHaltTree_maxOps (iface := iface) (obsCount := obsCount)
      (memBits := memBits) two b rem (by omega) hMem acc (n := n + 1)
    have ih2 := slotMuxReadNotHaltTree_maxOps (iface := iface) (obsCount := obsCount)
      (memBits := memBits) two b rem (by omega) hMem (acc + 2 ^ rem) (n := n + 1)
    omega

theorem slotMuxReadNotHaltTree_encode_le {iface : PolyInterface} {obsCount memBits : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (b : Nat) :
    ∀ (rem : Nat) (hRem : rem ≤ b) (hMem : 2 * b ≤ memBits) (acc : Nat) {n : Nat},
      (encodeTree (slotMuxReadNotHaltTree (iface := iface) (obsCount := obsCount)
        (memBits := memBits) two b rem hRem hMem acc (n := n))).length +
          (2 * memBits + 2 * (n + rem) + 12) ≤
        2 ^ rem * (4 * memBits + 4 * (n + rem) + 40)
  | 0, _, _, acc, n => by
    unfold slotMuxReadNotHaltTree
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    have h0 : (encodeNatBits 0).length ≤ 1 := encodeNatBits_length_le_linear 0
    have h1 : (encodeNatBits 1).length ≤ 3 := encodeNatBits_length_le_linear 1
    split
    · rename_i hLt
      have hA : (encodeNatBits (cBits b + acc)).length ≤ 2 * memBits + 1 :=
        (encodeNatBits_length_le_linear _).trans (by omega)
      have hN : (encodeNatBits n).length ≤ 2 * n + 1 :=
        (encodeNatBits_length_le_linear _).trans (by omega)
      simp only [encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_append, Fin.val_last]
      omega
    · simp only [encodeTree, workBitAct, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
  | rem + 1, hRem, hMem, acc, n => by
    unfold slotMuxReadNotHaltTree
    have ih1 := slotMuxReadNotHaltTree_encode_le (iface := iface) (obsCount := obsCount)
      (memBits := memBits) two b rem (by omega) hMem acc (n := n + 1)
    have ih2 := slotMuxReadNotHaltTree_encode_le (iface := iface) (obsCount := obsCount)
      (memBits := memBits) two b rem (by omega) hMem (acc + 2 ^ rem) (n := n + 1)
    have hA : (encodeNatBits (b + rem)).length ≤ 2 * memBits + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hN : (encodeNatBits n).length ≤ 2 * (n + (rem + 1)) + 1 :=
      (encodeNatBits_length_le_linear _).trans (by omega)
    have hL1 : 2 * memBits + 2 * (n + 1 + rem) + 12 = 2 * memBits + 2 * (n + (rem + 1)) + 12 := by
      omega
    have hR1 : 2 ^ rem * (4 * memBits + 4 * (n + 1 + rem) + 40) =
        2 ^ rem * (4 * memBits + 4 * (n + (rem + 1)) + 40) := by congr 1; omega
    rw [hL1, hR1] at ih1 ih2
    have hPow2 : 2 ^ (rem + 1) * (4 * memBits + 4 * (n + (rem + 1)) + 40) =
        2 ^ rem * (4 * memBits + 4 * (n + (rem + 1)) + 40) +
          2 ^ rem * (4 * memBits + 4 * (n + (rem + 1)) + 40) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    simp only [encodeTree, List.length_cons, List.length_append, Fin.val_last]
    rw [hPow2]
    omega

end AcornVerif.PolyWorkMemoryClock
