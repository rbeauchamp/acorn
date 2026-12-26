module

public import AcornContractsVerif.WindowNeverFinished
public import AcornContractsVerif.PolyWorkMemoryWitnesses

@[expose] public section

namespace AcornVerif.PolyWorkMemoryScores

open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.Comparators
open AcornVerif.PolyKernel AcornVerif.PolyWork AcornVerif.PolyWorkMemory
open AcornVerif.PolyWorkMemoryThreeAxis AcornVerif.PolyWorkMemoryClock
open AcornVerif.PolyWorkMemoryWitnesses AcornVerif.WindowFreezing

theorem campaign_visit_mem_return {fixed : Features.Interface}
    (family : WorldClass fixed) (length slots : Nat)
    (assignment : Fin (slots + 1) → family.Index) (agent : Kernel.Agent fixed)
    (cycle : Nat) (slot : Fin (slots + 1)) :
    Kernel.memoryAt (campaign family length slots assignment) agent
        (campaignStart family length slots assignment)
        (campaignTime length slots cycle slot + (length + 1)) =
      Kernel.memoryAt (family.world (assignment slot))
        (agent.resume (Kernel.memoryAt (campaign family length slots assignment) agent
          (campaignStart family length slots assignment) (campaignTime length slots cycle slot)))
        (family.start (assignment slot)) (length + 1) := by
  rw [Kernel.memoryAt_add, campaign_state_slot]
  exact congrArg Prod.snd (campaign_return (family := family) (length := length) (slots := slots)
    (assignment := assignment) agent slot
    (Kernel.memoryAt (campaign family length slots assignment) agent
      (campaignStart family length slots assignment) (campaignTime length slots cycle slot)))

theorem campaignTime_succ_slot (w c k : Nat) (hk : k + 1 < w + 1) :
    campaignTime w w c ⟨k, by omega⟩ + (w + 1) = campaignTime w w c ⟨k + 1, hk⟩ := by
  unfold campaignTime
  rw [← Nat.succ_mul]
  rfl

theorem campaignTime_last_to_next (w : Nat) :
    campaignTime w w 0 ⟨w, by omega⟩ + (w + 1) = campaignTime w w 1 0 := by
  unfold campaignTime
  rw [← Nat.succ_mul]
  congr 1
  dsimp only
  rw [Fin.val_zero]
  omega

theorem splitEquiv_symm_self (N slots : Nat) (s : Fin (slots + 1)) (x : Fin N)
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) :
    (hitSlotSplitEquiv N slots s).symm (x, rest) s = x := dite_eq_left rfl

theorem splitEquiv_symm_ne (N slots : Nat) (s : Fin (slots + 1)) (x : Fin N)
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) {j : Fin (slots + 1)} (hj : j ≠ s) :
    (hitSlotSplitEquiv N slots s).symm (x, rest) j = rest ⟨j, hj⟩ := dite_eq_right hj

theorem sum_assign_split (N slots : Nat) (s : Fin (slots + 1))
    (g : (Fin (slots + 1) → Fin N) → ℚ) :
    (∑ f : Fin (slots + 1) → Fin N, g f) =
      ∑ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        ∑ x : Fin N, g ((hitSlotSplitEquiv N slots s).symm (x, rest)) := by
  rw [Fintype.sum_equiv (hitSlotSplitEquiv N slots s) g
    (fun p => g ((hitSlotSplitEquiv N slots s).symm p))
    (fun f => congrArg g ((hitSlotSplitEquiv N slots s).left_inv f).symm),
    Fintype.sum_prod_type_right]

theorem sum_rest_const (N slots : Nat) (s : Fin (slots + 1)) (c : ℚ) :
    (∑ _rest : {j : Fin (slots + 1) // j ≠ s} → Fin N, c) = c * ((N : ℚ) ^ slots) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_comm, Nat.cast_pow]

theorem rat_one_add_two : (1 : ℚ) + 2 = 3 := by
  rw [show (3 : ℚ) = (1 + 2 : Nat) by rfl, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

theorem rat_three_add_sub (w : Nat) (x : ℚ) :
    3 * x + ((w : Nat) : ℚ) * (2 * x) - x = 2 * ((w + 1 : Nat) : ℚ) * x := by
  have h3 : (3 : ℚ) * x = (2 : ℚ) * x + x := by
    rw [← rat_one_add_two, add_mul, one_mul, add_comm]
  rw [h3, add_right_comm, add_sub_cancel_right, ← mul_assoc, mul_comm ((w : Nat) : ℚ) 2,
    ← add_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm (2 : ℚ)]

theorem rat_two_add_one_lt_two_succ (w : Nat) :
    2 * ((w : Nat) : ℚ) + 1 < 2 * ((w + 1 : Nat) : ℚ) := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have h12 : (1 : ℚ) < 2 := by exact_mod_cast (by decide : (1 : Nat) < 2)
  have h := add_lt_add_left h12 (2 * ((w : Nat) : ℚ))
  rwa [add_comm (1 : ℚ), add_comm (2 : ℚ)] at h

def campaignLogParam (bits : Nat) : Nat := Nat.log2 (bits + 2) + 1

def campaignWidth (bits : Nat) : Nat := 2 ^ campaignLogParam bits - 2

def campaignSlots (bits : Nat) : Nat := 2 ^ campaignLogParam bits - 2

def campaignCutoff (bits : Nat) : Nat := campaignWidth bits + 1

def campaignHorizon (bits : Nat) : Nat :=
  2 * (campaignSlots bits + 1) * (campaignWidth bits + 1)

def campaignWindowWidth (bits : Nat) : Nat :=
  campaignSlots bits * (campaignWidth bits + 1)

def campaignCodeBudget (bits : Nat) : Nat :=
  max (windowLoopholeCodeBitsBound (campaignLogParam bits) 0)
    (looseCodeBitsBound (campaignLogParam bits) 0)

def campaignWorkBudget (bits : Nat) : Nat :=
  13 * campaignLogParam bits + 34

private theorem two_mul_add_five_le_two_pow_pred (b : Nat) (hb : 5 ≤ b) :
    2 * b + 5 ≤ 2 ^ (b - 1) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hGe : 5 ≤ k := by omega
      have hPrev := ih hGe
      have hSub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hSub, Nat.pow_succ]
      omega

theorem campaignLogParam_ge_four (bits : Nat) (hBits : 12 ≤ bits) :
    4 ≤ campaignLogParam bits := by
  unfold campaignLogParam
  have hLog : 3 ≤ Nat.log2 (bits + 2) :=
    (Nat.le_log2 (by omega)).mpr (by change 8 ≤ bits + 2; omega)
  omega

theorem two_pow_campaignLogParam_gt (bits : Nat) :
    bits + 2 < 2 ^ campaignLogParam bits := by
  unfold campaignLogParam
  exact Nat.lt_log2_self

theorem two_pow_pred_campaignLogParam_le (bits : Nat) :
    2 ^ (campaignLogParam bits - 1) ≤ bits + 2 := by
  unfold campaignLogParam
  simpa using Nat.log2_self_le (show bits + 2 ≠ 0 by omega)

theorem two_mul_campaignLogParam_add_three_le (bits : Nat) (hBits : 12 ≤ bits) :
    2 * campaignLogParam bits + 3 ≤ bits := by
  have hGe4 := campaignLogParam_ge_four bits hBits
  by_cases h4 : campaignLogParam bits = 4
  · omega
  · have hGe5 : 5 ≤ campaignLogParam bits := by omega
    have h1 := two_mul_add_five_le_two_pow_pred (campaignLogParam bits) hGe5
    have h2 := two_pow_pred_campaignLogParam_le bits
    omega

theorem bits_add_one_le_campaignSlots (bits : Nat) :
    bits + 1 ≤ campaignSlots bits := by
  unfold campaignSlots
  have hGt := two_pow_campaignLogParam_gt bits
  omega

theorem campaignWidth_ge_fourteen (bits : Nat) (hBits : 12 ≤ bits) :
    14 ≤ campaignWidth bits := by
  unfold campaignWidth
  have hGe4 := campaignLogParam_ge_four bits hBits
  have hPow : 16 ≤ 2 ^ campaignLogParam bits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hGe4
  omega

theorem campaignWidth_even (bits : Nat) (hBits : 12 ≤ bits) :
    campaignWidth bits % 2 = 0 := by
  unfold campaignWidth
  have hGe4 := campaignLogParam_ge_four bits hBits
  have hSub : campaignLogParam bits = (campaignLogParam bits - 1) + 1 := by omega
  have hPowGe : 2 ≤ 2 ^ campaignLogParam bits :=
    (by decide : 2 ≤ 16).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hGe4)
  have hEven : 2 ^ campaignLogParam bits % 2 = 0 := by
    rw [hSub, Nat.pow_succ]; omega
  omega

theorem campaignHorizon_le_two_pow (bits : Nat) (hBits : 12 ≤ bits) :
    campaignHorizon bits ≤ 2 ^ bits := by
  unfold campaignHorizon campaignSlots campaignWidth
  have hGe4 := campaignLogParam_ge_four bits hBits
  have hBnd := two_mul_campaignLogParam_add_three_le bits hBits
  have hPowPos : 2 ≤ 2 ^ campaignLogParam bits :=
    (by decide : 2 ≤ 16).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hGe4)
  have hSub : 2 ^ campaignLogParam bits - 2 + 1 ≤ 2 ^ campaignLogParam bits := by omega
  have hProd : (2 ^ campaignLogParam bits - 2 + 1) * (2 ^ campaignLogParam bits - 2 + 1) ≤
      2 ^ campaignLogParam bits * 2 ^ campaignLogParam bits :=
    Nat.mul_le_mul hSub hSub
  have hMul : 2 * (2 ^ campaignLogParam bits - 2 + 1) * (2 ^ campaignLogParam bits - 2 + 1) ≤
      2 * (2 ^ campaignLogParam bits * 2 ^ campaignLogParam bits) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hProd
  have hPowEq : 2 * (2 ^ campaignLogParam bits * 2 ^ campaignLogParam bits) =
      2 ^ (2 * campaignLogParam bits + 1) := by
    rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.two_mul]
  have hExp : 2 ^ (2 * campaignLogParam bits + 1) ≤ 2 ^ bits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  exact hMul.trans (hPowEq ▸ hExp)

private theorem nat_bernoulli_sub_two (N : Nat) :
    ∀ s : Nat, 2 * s ≤ N → (N - 2 * s) * N ^ s ≤ N * (N - 2) ^ s
  | 0, _ => by simp
  | s + 1, hLe => by
    have ih := nat_bernoulli_sub_two N s (by omega)
    have hN2 : 2 ≤ N := by omega
    have hStep : (N - 2 * (s + 1)) * N ≤ (N - 2 * s) * (N - 2) := by
      have hSub1 : N - 2 * (s + 1) = (N - 2 * s) - 2 := by omega
      rw [hSub1]
      have hA : ((N - 2 * s) - 2) * N + 2 * N = (N - 2 * s) * N := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hB : (N - 2 * s) * (N - 2) + (N - 2 * s) * 2 = (N - 2 * s) * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hN2]
      have h2Le : (N - 2 * s) * 2 ≤ 2 * N := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (Nat.sub_le N (2 * s))
      omega
    calc (N - 2 * (s + 1)) * N ^ (s + 1)
        = (N - 2 * (s + 1)) * N * N ^ s := by
            rw [Nat.pow_succ, Nat.mul_comm (N ^ s) N, ← Nat.mul_assoc]
      _ ≤ (N - 2 * s) * (N - 2) * N ^ s := Nat.mul_le_mul_right (N ^ s) hStep
      _ = (N - 2) * ((N - 2 * s) * N ^ s) := by
            rw [Nat.mul_comm (N - 2 * s) (N - 2), Nat.mul_assoc]
      _ ≤ (N - 2) * (N * (N - 2) ^ s) := Nat.mul_le_mul_left (N - 2) ih
      _ = N * (N - 2) ^ (s + 1) := by
            rw [Nat.pow_succ, Nat.mul_left_comm (N - 2) N ((N - 2) ^ s),
              Nat.mul_comm (N - 2) ((N - 2) ^ s)]

private theorem seven_mul_add_four_lt_two_pow : ∀ s : Nat, 6 ≤ s → 7 * s + 4 < 2 ^ s
  | 0, h => by omega
  | s + 1, h => by
    by_cases hs : s = 5
    · subst hs; decide
    · have ih := seven_mul_add_four_lt_two_pow s (by omega)
      rw [Nat.pow_succ]
      omega

def altCode : Nat → Bool → Nat
  | 0, _ => 0
  | k + 1, v => altCode k v + if xor v (decide (k % 2 = 1)) then 2 ^ k else 0

private theorem altCode_sum (w : Nat) :
    altCode w false + altCode w true = 2 ^ w - 1 := by
  induction w with
  | zero => rfl
  | succ k ih =>
    unfold altCode
    have hPow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hBits : (if xor false (decide (k % 2 = 1)) then 2 ^ k else 0) +
        (if xor true (decide (k % 2 = 1)) then 2 ^ k else 0) = 2 ^ k := by
      cases decide (k % 2 = 1) <;> simp
    rw [Nat.pow_succ]
    omega

theorem altCode_lt_two_pow (w : Nat) (v : Bool) : altCode w v < 2 ^ w := by
  have hS := altCode_sum w
  have hP : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  cases v <;> omega

def altCodeFin (w : Nat) (v : Bool) : Fin (2 ^ w) :=
  ⟨altCode w v, altCode_lt_two_pow w v⟩

theorem altCodeFin_ne (w : Nat) (hw : 1 ≤ w) : altCodeFin w false ≠ altCodeFin w true := by
  intro hEq
  have hVal : altCode w false = altCode w true := congrArg Fin.val hEq
  have hSum := altCode_sum w
  have hEven : 2 ^ w % 2 = 0 := by
    have hSub : w = (w - 1) + 1 := by omega
    rw [hSub, Nat.pow_succ]; omega
  have hGe : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  omega

private def parityBitMem (v : Bool) : Fin 1 → Bool := fun _ => v

private theorem parityBitMem_eq (m : Fin 1 → Bool) : m = parityBitMem (m ⟨0, by decide⟩) := by
  funext i
  have h0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
  rw [h0]
  rfl

private theorem parity_codeWorld_loop {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false) (v : Bool) :
    ∀ t : Nat,
      Kernel.loop (codeWorld fixed quiet)
          (((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
            hitIdx).toCostedPolyAgent read).toKernel.agent.resume (parityBitMem v)) (0, 0) t =
        ((t, altCode t v), parityBitMem (xor v (decide (t % 2 = 1))))
  | 0 => by cases v <;> rfl
  | t + 1 => by
    have ih := parity_codeWorld_loop two read hitIdx quiet hQuiet v t
    let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
      hitIdx).toCostedPolyAgent read).toKernel.agent
    change Kernel.interact (codeWorld fixed quiet) (A.resume (parityBitMem v))
        (Kernel.loop (codeWorld fixed quiet) (A.resume (parityBitMem v)) (0, 0) t) = _
    rw [ih]
    unfold Kernel.interact
    dsimp only [Kernel.Agent.resume, A, CostedPolyAgent.toKernel, PolyAgent.toKernel]
    have hStep := parityStoredLearnerCode_step (iface := PolyInterface.ofFixed fixed) two read
      hitIdx (parityBitMem (xor v (decide (t % 2 = 1)))) (PolyPercept.ofFixed quiet) rfl
    change ((codeWorld fixed quiet).step (t, altCode t v)
        (((parityStoredLearnerCode two hitIdx).toCostedPolyAgent read).agent.act
          (parityBitMem (xor v (decide (t % 2 = 1)))) (PolyPercept.ofFixed quiet)).1,
      (((parityStoredLearnerCode two hitIdx).toCostedPolyAgent read).agent.act
        (parityBitMem (xor v (decide (t % 2 = 1)))) (PolyPercept.ofFixed quiet)).2) = _
    rw [hStep, hQuiet]
    refine Prod.ext ?_ ?_
    · dsimp only [parityBitMem]
      change (t + 1, altCode t v +
        if (workBitAct (iface := PolyInterface.ofFixed fixed) two
          (xor v (decide (t % 2 = 1)))).val = 1 then 2 ^ t else 0) =
        (t + 1, altCode (t + 1) v)
      conv_rhs => unfold altCode
      cases xor v (decide (t % 2 = 1)) <;> simp [workBitAct]
    · funext i
      unfold parityBitMem
      have hMod : decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1) := by
        by_cases h : t % 2 = 1
        · have h2 : (t + 1) % 2 = 0 := by omega
          simp [h, h2]
        · have h2 : (t + 1) % 2 = 1 := by omega
          simp [h, h2]
      rw [hMod]
      cases v <;> cases decide (t % 2 = 1) <;> rfl

private theorem parity_visit_step {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (width : Nat) (hEven : width % 2 = 0) (target : Fin (2 ^ width)) (v : Bool) :
    let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
      hitIdx).toCostedPolyAgent read).toKernel.agent
    hitCodeOf width (Kernel.stateAt (codeWorld fixed quiet) (A.resume (parityBitMem v)) (0, 0)
        width) = altCodeFin width v ∧
    Kernel.memoryAt (hitCodeWorld quiet hit width target) (A.resume (parityBitMem v)) (0, 0)
        (width + 1) =
      parityBitMem (if target = altCodeFin width v then v else !v) := by
  dsimp only
  let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
    hitIdx).toCostedPolyAgent read).toKernel.agent
  have hRef := parity_codeWorld_loop two read hitIdx quiet hQuiet v width
  have hRefEven : xor v (decide (width % 2 = 1)) = v := by
    have hF : decide (width % 2 = 1) = false := decide_eq_false (by omega)
    rw [hF]; cases v <;> rfl
  rw [hRefEven] at hRef
  have hCode : hitCodeOf width
      (Kernel.stateAt (codeWorld fixed quiet) (A.resume (parityBitMem v)) (0, 0) width) =
      altCodeFin width v := by
    unfold Kernel.stateAt hitCodeOf altCodeFin
    rw [hRef]
    exact Fin.ext (Nat.mod_eq_of_lt (altCode_lt_two_pow width v))
  refine ⟨hCode, ?_⟩
  have hLoopW : Kernel.loop (hitCodeWorld quiet hit width target) (A.resume (parityBitMem v))
      (0, 0) width = ((width, altCode width v), parityBitMem v) := by
    rw [hit_member_loop_eq_ref_le quiet hit width target (A.resume (parityBitMem v)) width le_rfl]
    exact hRef
  change (Kernel.interact (hitCodeWorld quiet hit width target) (A.resume (parityBitMem v))
      (Kernel.loop (hitCodeWorld quiet hit width target) (A.resume (parityBitMem v))
        (0, 0) width)).2 = _
  rw [hLoopW]
  unfold Kernel.interact
  dsimp only [Kernel.Agent.resume, A, CostedPolyAgent.toKernel, PolyAgent.toKernel]
  have hStep := parityStoredLearnerCode_step (iface := PolyInterface.ofFixed fixed) two read hitIdx
    (parityBitMem v)
    (PolyPercept.ofFixed ((hitCodeWorld quiet hit width target).percept (width, altCode width v)))
    rfl
  change (((parityStoredLearnerCode two hitIdx).toCostedPolyAgent read).agent.act
    (parityBitMem v)
    (PolyPercept.ofFixed ((hitCodeWorld quiet hit width target).percept
      (width, altCode width v)))).2 = _
  rw [hStep]
  have hPer : (hitCodeWorld quiet hit width target).percept (width, altCode width v) =
      if target = altCodeFin width v then hit else quiet := by
    unfold hitCodeWorld
    dsimp only
    rw [Nat.mod_eq_of_lt (altCode_lt_two_pow width v)]
    by_cases hEq : target = altCodeFin width v
    · have hV : altCode width v = target.val := by rw [hEq]; rfl
      simp [hEq, hV]
    · have hV : altCode width v ≠ target.val := fun h => hEq (Fin.ext h.symm)
      simp [hEq, hV]
  rw [hPer]
  funext i
  unfold parityBitMem
  by_cases hEq : target = altCodeFin width v <;> simp [hEq, hHit, hQuiet]

private theorem parity_campaign_goodRest_cycle1 {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (width slots : Nat) (hPos : 1 ≤ width) (hWidthEven : width % 2 = 0)
    (hSlotsEven : slots % 2 = 0) (s : Fin (slots + 1))
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width))
    (hGood : ∀ j, rest j ≠ altCodeFin width false ∧ rest j ≠ altCodeFin width true) :
    let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
      hitIdx).toCostedPolyAgent read).toKernel.agent
    ∀ v0 : Bool,
      (∀ x : Fin (2 ^ width),
        let f := (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
            (campaignStart (hitCodeDoors quiet hit width) width slots f)
            (campaignTime width slots 0 s) = parityBitMem v0) →
      (let fT := (hitSlotSplitEquiv (2 ^ width) slots s).symm (altCodeFin width v0, rest)
       let fF := (hitSlotSplitEquiv (2 ^ width) slots s).symm (altCodeFin width (!v0), rest)
       hitSlotHit quiet hit width slots A fT 1 s = true ∧
       hitSlotHit quiet hit width slots A fF 1 s = true) := by
  intro A v0 hAtS
  have hStepSlot : ∀ (f : Fin (slots + 1) → Fin (2 ^ width)) (c : Nat) (j : Fin (slots + 1))
      (v : Bool),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots c j) = parityBitMem v →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots c j + (width + 1)) =
        parityBitMem (if f j = altCodeFin width v then v else !v) := by
    intro f c j v hM
    have hRet := campaign_visit_mem_return (hitCodeDoors quiet hit width) width slots f A c j
    rw [hM] at hRet
    exact hRet.trans (parity_visit_step two read hitIdx quiet hit hQuiet hHit width hWidthEven
      (f j) v).2
  have hFlipRun : ∀ (f : Fin (slots + 1) → Fin (2 ^ width)) (c : Nat) (j : Fin (slots + 1))
      (k : Nat) (v : Bool),
      (∀ t : Nat, t < k →
        let idx := (c * (slots + 1) + j.val + t) % (slots + 1)
        f ⟨idx, Nat.mod_lt _ (Nat.succ_pos slots)⟩ ≠ altCodeFin width false ∧
        f ⟨idx, Nat.mod_lt _ (Nat.succ_pos slots)⟩ ≠ altCodeFin width true) →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          ((c * (slots + 1) + j.val) * (width + 1)) = parityBitMem v →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          ((c * (slots + 1) + j.val + k) * (width + 1)) =
        parityBitMem (xor v (decide (k % 2 = 1))) := by
    intro f c j k
    induction k with
    | zero =>
      intro v _ hM
      simpa using hM
    | succ k ih =>
      intro v hMisses hM
      have hPrev := ih v (fun t ht => hMisses t (Nat.lt_succ_of_lt ht)) hM
      let pos := c * (slots + 1) + j.val + k
      let c' := pos / (slots + 1)
      let j' : Fin (slots + 1) := ⟨pos % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
      have hPosEq : c' * (slots + 1) + j'.val = pos := by
        dsimp only [c', j']
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hTimeEq : campaignTime width slots c' j' = pos * (width + 1) := by
        unfold campaignTime; rw [hPosEq]
      have hNextTime : campaignTime width slots c' j' + (width + 1) =
          (c * (slots + 1) + j.val + (k + 1)) * (width + 1) := by
        rw [hTimeEq, ← Nat.succ_mul]
        rfl
      have hAtK : Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots c' j') = parityBitMem (xor v (decide (k % 2 = 1))) := by
        rw [hTimeEq]; exact hPrev
      have hStep := hStepSlot f c' j' (xor v (decide (k % 2 = 1))) hAtK
      rw [hNextTime] at hStep
      have hNotEq : f j' ≠ altCodeFin width (xor v (decide (k % 2 = 1))) := by
        obtain ⟨hNF, hNT⟩ := hMisses k (Nat.lt_succ_self k)
        cases xor v (decide (k % 2 = 1))
        · exact hNF
        · exact hNT
      rw [ite_eq_right hNotEq] at hStep
      have hXor : (!(xor v (decide (k % 2 = 1)))) = xor v (decide ((k + 1) % 2 = 1)) := by
        have hMod : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
          by_cases h : k % 2 = 1
          · have h2 : (k + 1) % 2 = 0 := by omega
            simp [h, h2]
          · have h2 : (k + 1) % 2 = 1 := by omega
            simp [h, h2]
        rw [hMod]
        cases v <;> cases decide (k % 2 = 1) <;> rfl
      exact hStep.trans (congrArg parityBitMem hXor)
  have hAfterS : ∀ (x : Fin (2 ^ width)),
      let f := (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots 1 s) =
        parityBitMem (if x = altCodeFin width v0 then v0 else !v0) := by
    intro x
    let f := (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
    have hAfter1 := hStepSlot f 0 s v0 (hAtS x)
    have hFx : f s = x := splitEquiv_symm_self (2 ^ width) slots s x rest
    rw [hFx] at hAfter1
    let cNext := (s.val + 1) / (slots + 1)
    let jNext : Fin (slots + 1) := ⟨(s.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
    have hStartEq : (cNext * (slots + 1) + jNext.val) * (width + 1) =
        campaignTime width slots 0 s + (width + 1) := by
      unfold campaignTime
      have hD : cNext * (slots + 1) + jNext.val = s.val + 1 := by
        dsimp only [cNext, jNext]; rw [Nat.mul_comm, Nat.div_add_mod]
      rw [hD, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    have hEndEq : (cNext * (slots + 1) + jNext.val + slots) * (width + 1) =
        campaignTime width slots 1 s := by
      unfold campaignTime
      have hD : cNext * (slots + 1) + jNext.val = s.val + 1 := by
        dsimp only [cNext, jNext]; rw [Nat.mul_comm, Nat.div_add_mod]
      rw [hD, Nat.one_mul]
      congr 1; omega
    have hRun := hFlipRun f cNext jNext slots (if x = altCodeFin width v0 then v0 else !v0)
      (by
        intro t ht
        have hD : cNext * (slots + 1) + jNext.val = s.val + 1 := by
          dsimp only [cNext, jNext]; rw [Nat.mul_comm, Nat.div_add_mod]
        have hNeS : (⟨(cNext * (slots + 1) + jNext.val + t) % (slots + 1),
            Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) ≠ s := by
          intro hEq
          have hVal := congrArg Fin.val hEq
          dsimp only at hVal
          rw [hD] at hVal
          have hSLt := s.isLt
          by_cases hWrap : s.val + 1 + t < slots + 1
          · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
          · have hSub : s.val + 1 + t - (slots + 1) < slots + 1 := by omega
            have hModEq : (s.val + 1 + t) % (slots + 1) = s.val + 1 + t - (slots + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hSub]
            rw [hModEq] at hVal; omega
        have hEqRest : f ⟨(cNext * (slots + 1) + jNext.val + t) % (slots + 1),
            Nat.mod_lt _ (Nat.succ_pos slots)⟩ = rest ⟨_, hNeS⟩ :=
          splitEquiv_symm_ne (2 ^ width) slots s x rest hNeS
        dsimp only
        rw [hEqRest]
        exact hGood ⟨_, hNeS⟩)
      (by rw [hStartEq]; exact hAfter1)
    rw [hEndEq] at hRun
    have hMod0 : decide (slots % 2 = 1) = false := decide_eq_false (by omega)
    rw [hMod0] at hRun
    have hXorF : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
    exact hRun.trans (congrArg parityBitMem (hXorF _))
  have hHitOf : ∀ (x : Fin (2 ^ width)) (b : Bool),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots
          ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest))) A
          (campaignStart (hitCodeDoors quiet hit width) width slots
            ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)))
          (campaignTime width slots 1 s) = parityBitMem b →
      x = altCodeFin width b →
      hitSlotHit quiet hit width slots A
        ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s = true := by
    intro x b hM hX
    unfold hitSlotHit
    rw [hitSlotCode_eq_ref, hM]
    have hC := (parity_visit_step two read hitIdx quiet hit hQuiet hHit width hWidthEven x b).1
    have hFs := splitEquiv_symm_self (2 ^ width) slots s x rest
    rw [hC, hFs, hX]
    exact decide_eq_true rfl
  refine ⟨hHitOf (altCodeFin width v0) v0 ?_ rfl,
    hHitOf (altCodeFin width (!v0)) (!v0) ?_ rfl⟩
  · have h := hAfterS (altCodeFin width v0)
    simpa using h
  · have h := hAfterS (altCodeFin width (!v0))
    have hNe : altCodeFin width (!v0) ≠ altCodeFin width v0 := by
      cases v0
      · exact (altCodeFin_ne width hPos).symm
      · exact altCodeFin_ne width hPos
    simpa [hNe] using h

theorem parity_cycle0_slot_sum {fixed : Features.Interface}
    (quiet hit : Features.Percept fixed) (width slots : Nat)
    (A : Kernel.Agent fixed) (s : Fin (slots + 1)) :
    (∑ f : Fin (slots + 1) → Fin (2 ^ width),
      if hitSlotHit quiet hit width slots A f 0 s then (1 : ℚ) else 0) =
      (((2 ^ width : Nat) : ℚ) ^ slots) := by
  rw [sum_assign_split (2 ^ width) slots s]
  calc (∑ rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width),
        ∑ x : Fin (2 ^ width),
          if hitSlotHit quiet hit width slots A
              ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
          then (1 : ℚ) else 0)
      = ∑ _rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width), (1 : ℚ) := by
          refine Finset.sum_congr rfl fun rest _ => ?_
          let x0 : Fin (2 ^ width) := ⟨0, Nat.pow_pos (by decide)⟩
          let f0 := (hitSlotSplitEquiv (2 ^ width) slots s).symm (x0, rest)
          let c0 := hitSlotCode quiet hit width slots A f0 0 s
          have hCodeConst : ∀ x : Fin (2 ^ width),
              hitSlotCode quiet hit width slots A
                ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s = c0 := by
            intro x
            refine hitSlotCode_eq_of_mem_eq quiet hit width slots A _ f0 0 s ?_
            refine hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots A _ f0 s
              fun j hLt => ?_
            have hNe : j ≠ s := fun h => by subst h; omega
            dsimp only [f0]
            rw [splitEquiv_symm_ne _ _ _ _ _ hNe, splitEquiv_symm_ne _ _ _ _ _ hNe]
          have hEq : ∀ x : Fin (2 ^ width),
              (if hitSlotHit quiet hit width slots A
                  ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
                then (1 : ℚ) else 0) = if x = c0 then (1 : ℚ) else 0 := by
            intro x
            unfold hitSlotHit
            rw [hCodeConst x, splitEquiv_symm_self]
            by_cases hx : x = c0
            · subst hx; simp
            · have hNe : c0 ≠ x := fun h => hx h.symm
              simp [hx, hNe]
          simp_rw [hEq]
          simp
    _ = (((2 ^ width : Nat) : ℚ) ^ slots) := by
          rw [sum_rest_const (2 ^ width) slots s 1, one_mul]

private theorem parity_cycle1_slot_sum_ge {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (width slots : Nat) (hPos : 1 ≤ width) (hWidthEven : width % 2 = 0)
    (hSlotsEven : slots % 2 = 0) (s : Fin (slots + 1)) :
    let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
      hitIdx).toCostedPolyAgent read).toKernel.agent
    2 * (((2 ^ width - 2 : Nat) : ℚ) ^ slots) ≤
      ∑ f : Fin (slots + 1) → Fin (2 ^ width),
        if hitSlotHit quiet hit width slots A f 1 s then (1 : ℚ) else 0 := by
  classical
  dsimp only
  let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
    hitIdx).toCostedPolyAgent read).toKernel.agent
  rw [sum_assign_split (2 ^ width) slots s]
  let goodVal : Finset (Fin (2 ^ width)) :=
    Finset.univ.filter fun y => y ≠ altCodeFin width false ∧ y ≠ altCodeFin width true
  let goodSet : Finset ({j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width)) :=
    Fintype.piFinset fun _ => goodVal
  have hGoodCard : goodVal.card = 2 ^ width - 2 := by
    have hEq : goodVal = (Finset.univ.erase (altCodeFin width false)).erase
        (altCodeFin width true) := by
      ext y
      simp only [goodVal, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_comm]
    rw [hEq, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · exact Finset.mem_erase.mpr ⟨(altCodeFin_ne width hPos).symm, Finset.mem_univ _⟩
  have hGoodSetCard : goodSet.card = (2 ^ width - 2) ^ slots := by
    dsimp only [goodSet]
    rw [Fintype.card_piFinset, Finset.prod_const, hGoodCard, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Nat.add_sub_cancel]
  have hSubSum : (∑ _rest ∈ goodSet, (2 : ℚ)) ≤
      ∑ rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width),
        ∑ x : Fin (2 ^ width),
          if hitSlotHit quiet hit width slots A
              ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
          then (1 : ℚ) else 0 := by
    refine le_trans (Finset.sum_le_sum fun rest hRest => ?_)
      (Finset.sum_le_univ_sum_of_nonneg fun rest => Finset.sum_nonneg fun x _ => by
        split
        · exact zero_le_one
        · exact le_rfl)
    have hGood : ∀ j, rest j ≠ altCodeFin width false ∧ rest j ≠ altCodeFin width true := by
      intro j
      have hMem := Fintype.mem_piFinset.mp hRest j
      exact (Finset.mem_filter.mp hMem).2
    let x0 : Fin (2 ^ width) := ⟨0, Nat.pow_pos (by decide)⟩
    let f0 := (hitSlotSplitEquiv (2 ^ width) slots s).symm (x0, rest)
    let m0 := Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f0) A
      (campaignStart (hitCodeDoors quiet hit width) width slots f0) (campaignTime width slots 0 s)
    let v0 := m0 ⟨0, Nat.zero_lt_one⟩
    have hAtS : ∀ x : Fin (2 ^ width),
        let f := (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
            (campaignStart (hitCodeDoors quiet hit width) width slots f)
            (campaignTime width slots 0 s) = parityBitMem v0 := by
      intro x
      have hEq := hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots A
        ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) f0 s fun j hLt => by
          have hNe : j ≠ s := fun h => by subst h; omega
          dsimp only [f0]
          rw [splitEquiv_symm_ne _ _ _ _ _ hNe, splitEquiv_symm_ne _ _ _ _ _ hNe]
      exact hEq.trans (parityBitMem_eq m0)
    obtain ⟨hHitT, hHitF⟩ := parity_campaign_goodRest_cycle1 two read hitIdx quiet hit hQuiet hHit
      width slots hPos hWidthEven hSlotsEven s rest hGood v0 hAtS
    have hPairNe : altCodeFin width v0 ≠ altCodeFin width (!v0) := by
      cases v0
      · exact altCodeFin_ne width hPos
      · exact (altCodeFin_ne width hPos).symm
    let pairSet : Finset (Fin (2 ^ width)) := {altCodeFin width v0, altCodeFin width (!v0)}
    have hPairLe : (∑ x ∈ pairSet,
        if hitSlotHit quiet hit width slots A
            ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
        then (1 : ℚ) else 0) ≤
        ∑ x : Fin (2 ^ width),
          if hitSlotHit quiet hit width slots A
              ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
          then (1 : ℚ) else 0 :=
      Finset.sum_le_univ_sum_of_nonneg fun x => by
        split
        · exact zero_le_one
        · exact le_rfl
    refine le_trans ?_ hPairLe
    rw [Finset.sum_pair hPairNe, ite_eq_left hHitT, ite_eq_left hHitF, one_add_one_eq_two]
  refine le_trans ?_ hSubSum
  rw [Finset.sum_const, nsmul_eq_mul, hGoodSetCard, mul_comm, Nat.cast_pow]

private theorem parity_window_bound_lt (slots : Nat) (hWidthGe : 6 ≤ slots) :
    2 * ((slots + 1 : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots) +
      3 * ((slots : Nat) : ℚ) ^ 2 * (((2 ^ slots : Nat) : ℚ) ^ (slots - 1)) <
    ((slots : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots) +
      ((slots + 1 : Nat) : ℚ) * (2 * (((2 ^ slots - 2 : Nat) : ℚ) ^ slots)) := by
  have hPos : 1 ≤ slots := by omega
  have hNPos : 0 < 2 ^ slots := Nat.pow_pos (by decide)
  have h7Lt : 7 * slots + 4 < 2 ^ slots := seven_mul_add_four_lt_two_pow slots hWidthGe
  have hBern : (2 ^ slots - 2 * slots) * (2 ^ slots) ^ slots ≤
      2 ^ slots * (2 ^ slots - 2) ^ slots :=
    nat_bernoulli_sub_two (2 ^ slots) slots (by omega)
  have hNatStrict :
      2 ^ slots * (2 * (slots + 1) * (2 ^ slots) ^ slots +
        3 * slots * slots * (2 ^ slots) ^ (slots - 1)) <
      2 ^ slots * (slots * (2 ^ slots) ^ slots +
        2 * (slots + 1) * (2 ^ slots - 2) ^ slots) := by
    have hPowEq : 2 ^ slots * (2 ^ slots) ^ (slots - 1) = (2 ^ slots) ^ slots := by
      rw [← Nat.pow_succ']
      exact congrArg (fun e => (2 ^ slots) ^ e) (Nat.sub_add_cancel hPos)
    have hLhsEq :
        2 ^ slots * (2 * (slots + 1) * (2 ^ slots) ^ slots +
          3 * slots * slots * (2 ^ slots) ^ (slots - 1)) =
        (2 * (slots + 1) * 2 ^ slots + 3 * slots * slots) * (2 ^ slots) ^ slots := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ slots) (2 * (slots + 1)),
        Nat.mul_left_comm (2 ^ slots) (3 * slots * slots) ((2 ^ slots) ^ (slots - 1)),
        hPowEq, ← Nat.add_mul]
    have hRhsGe :
        (slots * 2 ^ slots + 2 * (slots + 1) * (2 ^ slots - 2 * slots)) * (2 ^ slots) ^ slots ≤
        2 ^ slots * (slots * (2 ^ slots) ^ slots +
          2 * (slots + 1) * (2 ^ slots - 2) ^ slots) := by
      rw [Nat.add_mul, Nat.mul_add (2 ^ slots)]
      refine Nat.add_le_add ?_ ?_
      · rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ slots) slots]
      · rw [Nat.mul_assoc,
          Nat.mul_left_comm (2 ^ slots) (2 * (slots + 1)) ((2 ^ slots - 2) ^ slots)]
        exact Nat.mul_le_mul_left (2 * (slots + 1)) hBern
    have hCoeff :
        2 * (slots + 1) * 2 ^ slots + 3 * slots * slots <
        slots * 2 ^ slots + 2 * (slots + 1) * (2 ^ slots - 2 * slots) := by
      have hSub : 2 * (slots + 1) * (2 ^ slots - 2 * slots) + 2 * (slots + 1) * (2 * slots) =
          2 * (slots + 1) * 2 ^ slots := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hProd : 3 * slots * slots + 2 * (slots + 1) * (2 * slots) =
          slots * (7 * slots + 4) := by
        have h1 : 3 * slots * slots = slots * (3 * slots) := by
          rw [Nat.mul_comm 3 slots, Nat.mul_assoc, Nat.mul_comm slots 3]
        have h2 : 2 * (slots + 1) * (2 * slots) = slots * (4 * slots + 4) := by
          have ha : 2 * (slots + 1) * 2 = 4 * slots + 4 := by omega
          rw [← Nat.mul_assoc, ha, Nat.mul_comm]
        rw [h1, h2, ← Nat.mul_add]
        congr 1; omega
      have hStrictW : slots * (7 * slots + 4) < slots * 2 ^ slots :=
        Nat.mul_lt_mul_of_pos_left h7Lt (by omega)
      omega
    have hPowPos : 0 < (2 ^ slots) ^ slots := Nat.pow_pos hNPos
    rw [hLhsEq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hCoeff hPowPos) hRhsGe
  have hStrictNat :
      2 * (slots + 1) * (2 ^ slots) ^ slots +
        3 * slots * slots * (2 ^ slots) ^ (slots - 1) <
      slots * (2 ^ slots) ^ slots +
        2 * (slots + 1) * (2 ^ slots - 2) ^ slots :=
    Nat.lt_of_mul_lt_mul_left hNatStrict
  have hQ : ((2 * (slots + 1) * (2 ^ slots) ^ slots +
        3 * slots * slots * (2 ^ slots) ^ (slots - 1) : Nat) : ℚ) <
      ((slots * (2 ^ slots) ^ slots +
        2 * (slots + 1) * (2 ^ slots - 2) ^ slots : Nat) : ℚ) := by
    exact_mod_cast hStrictNat
  have hL : ((2 * (slots + 1) * (2 ^ slots) ^ slots +
        3 * slots * slots * (2 ^ slots) ^ (slots - 1) : Nat) : ℚ) =
      2 * ((slots + 1 : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots) +
        3 * ((slots : Nat) : ℚ) ^ 2 * (((2 ^ slots : Nat) : ℚ) ^ (slots - 1)) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq, mul_assoc]
  have hR : ((slots * (2 ^ slots) ^ slots +
        2 * (slots + 1) * (2 ^ slots - 2) ^ slots : Nat) : ℚ) =
      ((slots : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots) +
        ((slots + 1 : Nat) : ℚ) * (2 * (((2 ^ slots - 2 : Nat) : ℚ) ^ slots)) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [mul_assoc, mul_left_comm (2 : ℚ)]
  rwa [hL, hR] at hQ

theorem parityStoredLearner_classStreamSum_from_slot1_gt_window
    {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (width slots : Nat) (hWidthGe : 6 ≤ width) (hSlotsEq : slots = width)
    (hWidthEven : width % 2 = 0) :
    let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
    let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
      hitIdx).toCostedPolyAgent read).toKernel.agent
    2 * ((slots + 1 : Nat) : ℚ) * (((2 ^ width : Nat) : ℚ) ^ slots) +
        3 * ((slots : Nat) : ℚ) ^ 2 * (((2 ^ width : Nat) : ℚ) ^ (slots - 1)) <
      classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) A (width + 1)
        (2 * (slots + 1) * (width + 1)) := by
  dsimp only
  subst hSlotsEq
  let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
  let A := ((parityStoredLearnerCode (iface := PolyInterface.ofFixed fixed) two
    hitIdx).toCostedPolyAgent read).toKernel.agent
  have hPos : 1 ≤ slots := by omega
  rw [hit_classStreamSum_all_from_slot1_eq quiet hit isHit hQuiet hHit slots slots A,
    hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit slots slots A]
  have hSplit :
      (∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ slots),
        ((if hitSlotHit quiet hit slots slots A f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit slots slots A f 1 s then (1 : ℚ) else 0))) =
      (∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ slots),
        if hitSlotHit quiet hit slots slots A f 0 s then (1 : ℚ) else 0) +
      (∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ slots),
        if hitSlotHit quiet hit slots slots A f 1 s then (1 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_add_distrib
  rw [hSplit]
  have hCyc0 : (∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ slots),
        if hitSlotHit quiet hit slots slots A f 0 s then (1 : ℚ) else 0) =
      ((slots + 1 : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots) := by
    simp_rw [parity_cycle0_slot_sum quiet hit slots slots A]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCyc1 : ((slots + 1 : Nat) : ℚ) * (2 * (((2 ^ slots - 2 : Nat) : ℚ) ^ slots)) ≤
      (∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ slots),
        if hitSlotHit quiet hit slots slots A f 1 s then (1 : ℚ) else 0) := by
    have hS := Finset.sum_le_sum (s := Finset.univ) fun (s : Fin (slots + 1)) _ =>
      parity_cycle1_slot_sum_ge two read hitIdx quiet hit hQuiet hHit slots slots hPos
        hWidthEven hWidthEven s
    simpa [Finset.sum_const, nsmul_eq_mul] using hS
  rw [hCyc0]
  have hSubEq :
      ((slots + 1 : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots) +
          ((slots + 1 : Nat) : ℚ) * (2 * (((2 ^ slots - 2 : Nat) : ℚ) ^ slots)) -
        (((2 ^ slots : Nat) : ℚ) ^ slots) =
      ((slots : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots) +
        ((slots + 1 : Nat) : ℚ) * (2 * (((2 ^ slots - 2 : Nat) : ℚ) ^ slots)) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_right_comm, add_sub_cancel_right]
  let B0 := ((slots + 1 : Nat) : ℚ) * (((2 ^ slots : Nat) : ℚ) ^ slots)
  let B1 := ((slots + 1 : Nat) : ℚ) * (2 * (((2 ^ slots - 2 : Nat) : ℚ) ^ slots))
  let S1 := ∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ slots),
    if hitSlotHit quiet hit slots slots A f 1 s then (1 : ℚ) else 0
  let Npow := (((2 ^ slots : Nat) : ℚ) ^ slots)
  change _ < B0 + S1 - Npow
  have hStep : B0 + B1 - Npow ≤ B0 + S1 - Npow :=
    sub_le_sub_right (add_le_add le_rfl hCyc1) Npow
  exact lt_of_lt_of_le (parity_window_bound_lt slots hWidthGe) (hSubEq.symm.le.trans hStep)

def firstBitCode (width : Nat) (b0 : Bool) : Fin (2 ^ width) :=
  ⟨if b0 then (if width = 0 then 0 else 1) else 0, by
    cases b0
    · exact Nat.pow_pos (by decide)
    · by_cases hw : width = 0
      · subst hw; decide
      · simp only [hw, ↓reduceIte]
        have hGe : 2 ^ 1 ≤ 2 ^ width := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega⟩

theorem firstBitCode_ne (width : Nat) (hw : 1 ≤ width) :
    firstBitCode width false ≠ firstBitCode width true := by
  intro hEq
  have hVal : (0 : Nat) = if width = 0 then 0 else 1 := congrArg Fin.val hEq
  have hNz : width ≠ 0 := by omega
  simp only [hNz, ↓reduceIte] at hVal
  omega

theorem firstBitCode_two_sum (width : Nat) (hw : 1 ≤ width) :
    (∑ x : Fin (2 ^ width),
      if decide ((if decide (x.val = 0) then firstBitCode width false
        else firstBitCode width true) = x) then (1 : ℚ) else 0) = 2 := by
  classical
  have hEq : ∀ x : Fin (2 ^ width),
      (if decide ((if decide (x.val = 0) then firstBitCode width false
        else firstBitCode width true) = x) then (1 : ℚ) else 0) =
      if x = firstBitCode width false ∨ x = firstBitCode width true then (1 : ℚ) else 0 := by
    intro x
    by_cases h0 : x.val = 0
    · have hX0 : x = firstBitCode width false := Fin.ext h0
      rw [decide_eq_true h0, ite_eq_left rfl, hX0]
      simp
    · have hXNe : x ≠ firstBitCode width false := fun h => h0 (congrArg Fin.val h)
      rw [decide_eq_false h0, ite_eq_right Bool.false_ne_true]
      by_cases h1 : x = firstBitCode width true
      · rw [h1]; simp
      · have hNe1 : firstBitCode width true ≠ x := fun h => h1 h.symm
        simp [hXNe, h1, hNe1]
  simp_rw [hEq]
  have hFilter : (Finset.univ.filter fun x : Fin (2 ^ width) =>
      x = firstBitCode width false ∨ x = firstBitCode width true) =
      {firstBitCode width false, firstBitCode width true} := by
    ext x
    simp
  rw [← Finset.sum_filter, hFilter, Finset.sum_pair (firstBitCode_ne width hw), one_add_one_eq_two]

theorem clock_nextStep_lt_pred (b step : Nat) (hStep : step < 2 ^ b - 2) :
    nextStep b step = step + 1 := by
  unfold nextStep
  simp [show step ≠ 2 ^ b - 2 by omega]

theorem clock_nextStep_at_pred (b : Nat) : nextStep b (2 ^ b - 2) = 0 := by
  unfold nextStep; simp

theorem clock_nextSlot_lt_pred (b step slot : Nat) (hStep : step < 2 ^ b - 2) :
    nextSlot b step slot = slot := by
  unfold nextSlot
  simp [show step ≠ 2 ^ b - 2 by omega]

theorem clock_nextCycle_lt_pred (b step slot : Nat) (cyc : Bool)
    (hStep : step < 2 ^ b - 2) :
    nextCycle b step slot cyc = cyc := by
  unfold nextCycle
  have hNe : decide (step = 2 ^ b - 2) = false := decide_eq_false (by omega)
  cases cyc <;> simp [hNe]

private theorem frozen_slot_loop {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (b : Nat) (hb : 2 ≤ b) (slot : Nat) (hSlot : slot < 2 ^ b - 1) (cyc hit0 : Bool)
    (target : Fin (2 ^ (2 ^ b - 2))) :
    let width := 2 ^ b - 2
    let F := ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    ∀ k : Nat, k ≤ width →
      Kernel.loop (hitCodeWorld quiet hit width target)
          (F.resume (frozenMem b 0 slot cyc hit0)) (0, 0) k =
        ((k, if cyc && decide (slot = 0) && !hit0 then (if k = 0 then 0 else 1) else 0),
          frozenMem b k slot cyc hit0) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let width := 2 ^ b - 2
  let F := ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  intro k
  induction k with
  | zero =>
    intro _
    cases (cyc && decide (slot = 0) && !hit0) <;> rfl
  | succ k ih =>
    intro hLe
    have hPrev := ih (by omega)
    change Kernel.interact (hitCodeWorld quiet hit width target)
        (F.resume (frozenMem b 0 slot cyc hit0))
        (Kernel.loop (hitCodeWorld quiet hit width target)
          (F.resume (frozenMem b 0 slot cyc hit0)) (0, 0) k) = _
    rw [hPrev]
    unfold Kernel.interact
    dsimp only [Kernel.Agent.resume, F, CostedPolyAgent.toKernel, PolyAgent.toKernel]
    have hStep := frozenStoredCode_step (iface := PolyInterface.ofFixed fixed) two read hitIdx
      b hb k slot cyc hit0 (by omega) hSlot
      (PolyPercept.ofFixed ((hitCodeWorld quiet hit width target).percept
        (k, if cyc && decide (slot = 0) && !hit0 then (if k = 0 then 0 else 1) else 0))) rfl
    change ((hitCodeWorld quiet hit width target).step
        (k, if cyc && decide (slot = 0) && !hit0 then (if k = 0 then 0 else 1) else 0)
        (((frozenStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
          (frozenMem b k slot cyc hit0)
          (PolyPercept.ofFixed ((hitCodeWorld quiet hit width target).percept
            (k, if cyc && decide (slot = 0) && !hit0 then (if k = 0 then 0 else 1) else 0)))).1,
      (((frozenStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
        (frozenMem b k slot cyc hit0)
        (PolyPercept.ofFixed ((hitCodeWorld quiet hit width target).percept
          (k, if cyc && decide (slot = 0) && !hit0 then (if k = 0 then 0 else 1) else 0)))).2) = _
    rw [hStep]
    have hNotMax : decide (k = 2 ^ b - 2) = false := decide_eq_false (by omega)
    rw [clock_nextStep_lt_pred b k (by omega), clock_nextSlot_lt_pred b k slot (by omega),
      clock_nextCycle_lt_pred b k slot cyc (by omega), hNotMax, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext ?_ rfl
    dsimp only
    cases k with
    | zero =>
      simp only [decide_true, Bool.and_true, ↓reduceIte, Nat.zero_add, Nat.pow_zero]
      cases cyc <;> cases decide (slot = 0) <;> cases hit0 <;> simp [workBitAct]
    | succ k' =>
      have hNz : decide (k' + 1 = 0) = false := decide_eq_false (by omega)
      rw [hNz, Bool.and_false, Bool.false_and]
      simp only [workBitAct, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, Nat.add_zero,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]

private theorem frozen_campaign_trace {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) (f : Fin (2 ^ b - 2 + 1) → Fin (2 ^ (2 ^ b - 2))) :
    let w := 2 ^ b - 2
    let F := ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    (∀ s : Fin (w + 1),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 0 s) =
        frozenMem b 0 s.val false (if s.val = 0 then false else decide ((f 0).val = 0))) ∧
    (∀ s : Fin (w + 1),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 s) =
        frozenMem b 0 s.val true (decide ((f 0).val = 0))) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let F := ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hSlotEnd : ∀ (c : Nat) (s : Fin (w + 1)) (cyc hit0 : Bool),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w c s) =
        frozenMem b 0 s.val cyc hit0 →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w c s + (w + 1)) =
        frozenMem b 0 (if s.val = w then 0 else s.val + 1) (cyc || decide (s.val = w))
          (if !cyc && decide (s.val = 0) then decide ((f 0).val = 0) else hit0) := by
    intro c s cyc hit0 hM
    have hRet := campaign_visit_mem_return (hitCodeDoors quiet hit w) w w f F c s
    rw [hM] at hRet
    rw [hRet]
    have hLW := frozen_slot_loop two read hitIdx quiet hit b hb s.val (by omega) cyc hit0 (f s)
      w le_rfl
    change (Kernel.interact (hitCodeWorld quiet hit w (f s))
        (F.resume (frozenMem b 0 s.val cyc hit0))
        (Kernel.loop (hitCodeWorld quiet hit w (f s))
          (F.resume (frozenMem b 0 s.val cyc hit0)) (0, 0) w)).2 = _
    rw [hLW]
    unfold Kernel.interact
    dsimp only [Kernel.Agent.resume, F, CostedPolyAgent.toKernel, PolyAgent.toKernel]
    have hStep := frozenStoredCode_step (iface := PolyInterface.ofFixed fixed) two read hitIdx
      b hb w s.val cyc hit0 (by omega) (by omega)
      (PolyPercept.ofFixed ((hitCodeWorld quiet hit w (f s)).percept
        (w, if cyc && decide (s.val = 0) && !hit0 then (if w = 0 then 0 else 1) else 0))) rfl
    change (((frozenStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
      (frozenMem b w s.val cyc hit0) _).2 = _
    rw [hStep]
    have hWMax : w = 2 ^ b - 2 := rfl
    have hNS : nextStep b w = 0 := clock_nextStep_at_pred b
    have hNSl : nextSlot b w s.val = if s.val = w then 0 else s.val + 1 := by
      unfold nextSlot; simp [hWMax]
    have hNC : nextCycle b w s.val cyc = (cyc || decide (s.val = w)) := by
      unfold nextCycle; cases cyc <;> simp [hWMax]
    rw [hNS, hNSl, hNC]
    simp only [hWMax, decide_true, Bool.and_true]
    congr 1
    cases hCyc : cyc
    · by_cases hS0 : s.val = 0
      · have hSFin : s = 0 := Fin.ext hS0
        subst hSFin
        simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
          Nat.zero_mod, true_and]
        by_cases hF0 : (f 0).val = 0
        · have hEq : 0 = (f 0).val := hF0.symm
          rw [ite_eq_left hEq, hHit, decide_eq_true hF0]
        · have hNe : 0 ≠ (f 0).val := fun h => hF0 h.symm
          rw [ite_eq_right hNe, hQuiet, decide_eq_false hF0]
      · simp [hS0]
    · simp
  have hCyc0 : ∀ k : Nat, (hk : k < w + 1) →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 0 ⟨k, hk⟩) =
        frozenMem b 0 k false (if k = 0 then false else decide ((f 0).val = 0)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hT0 : campaignTime w w 0 ⟨0, hk⟩ = 0 := by unfold campaignTime; simp
      rw [hT0]
      exact (frozenMem_initial b).symm
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hT := campaignTime_succ_slot w 0 k hk
      have hE := hSlotEnd 0 ⟨k, by omega⟩ false (if k = 0 then false else decide ((f 0).val = 0))
        hPrev
      rw [hT] at hE
      rw [hE]
      dsimp only
      have hKNeW : k ≠ w := by omega
      simp only [hKNeW, ↓reduceIte, decide_false, Bool.or_false, Bool.not_false, Bool.true_and,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
      by_cases hk0 : k = 0
      · simp only [hk0, decide_true, ↓reduceIte]
        rfl
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rfl
  have hCyc1Start :
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 0) =
        frozenMem b 0 0 true (decide ((f 0).val = 0)) := by
    have hLast := hCyc0 w (by omega)
    have hE := hSlotEnd 0 ⟨w, by omega⟩ false
      (if w = 0 then false else decide ((f 0).val = 0)) hLast
    have hT := campaignTime_last_to_next w
    rw [hT] at hE
    have hWNz : w ≠ 0 := by omega
    simpa [hWNz] using hE
  have hCyc1 : ∀ k : Nat, (hk : k < w + 1) →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 ⟨k, hk⟩) =
        frozenMem b 0 k true (decide ((f 0).val = 0)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (w + 1)) = 0 := Fin.ext rfl
      rw [h0]
      exact hCyc1Start
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hT := campaignTime_succ_slot w 1 k hk
      have hE := hSlotEnd 1 ⟨k, by omega⟩ true (decide ((f 0).val = 0)) hPrev
      rw [hT] at hE
      have hKNeW : k ≠ w := by omega
      simpa [hKNeW] using hE
  exact ⟨fun s => hCyc0 s.val s.isLt, fun s => hCyc1 s.val s.isLt⟩

theorem frozenStoredCode_freezes_after_slot0 {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    FreezesOnClass (campaignClass (hitCodeDoors quiet hit w) w w)
      ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b hb).toCostedPolyAgent
        read).toKernel.agent (w + 1) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let F := ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  intro f
  have hCut : Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
      (campaignStart (hitCodeDoors quiet hit w) w w f) (w + 1) =
      frozenMem b 0 1 false (decide ((f 0).val = 0)) := by
    have hT := (frozen_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb f).1 ⟨1, by omega⟩
    have hTimeEq : campaignTime w w 0 ⟨1, by omega⟩ = w + 1 := by
      unfold campaignTime; simp
    rw [hTimeEq] at hT
    simpa using hT
  let advance : F.Memory → F.Memory := fun m => (F.act m quiet).2
  refine ⟨advance, ?_⟩
  have hInv : ∀ (later : Nat),
      ∃ step slot cyc,
        step < 2 ^ b - 1 ∧ slot < 2 ^ b - 1 ∧ (cyc = true ∨ 0 < slot) ∧
        advanced advance (frozenMem b 0 1 false (decide ((f 0).val = 0))) later =
          frozenMem b step slot cyc (decide ((f 0).val = 0)) := by
    intro later
    induction later with
    | zero => exact ⟨0, 1, false, by omega, by omega, Or.inr (by omega), rfl⟩
    | succ later ih =>
      obtain ⟨step, slot, cyc, hSt, hSl, hC, hEq⟩ := ih
      refine ⟨nextStep b step, nextSlot b step slot, nextCycle b step slot cyc,
        nextStep_lt hb hSt, nextSlot_lt hb hSl,
        nextCycle_or_slot_pos hC, ?_⟩
      change advance (advanced advance (frozenMem b 0 1 false (decide ((f 0).val = 0))) later) = _
      rw [hEq]
      dsimp only [advance, F, CostedPolyAgent.toKernel, PolyAgent.toKernel]
      have hS := frozenStoredCode_step (iface := PolyInterface.ofFixed fixed) two read hitIdx
        b hb step slot cyc (decide ((f 0).val = 0)) hSt hSl (PolyPercept.ofFixed quiet) rfl
      have hF : (!cyc && decide (slot = 0) && decide (step = 2 ^ b - 2)) = false := by
        rcases hC with hCT | hSPos
        · simp [hCT]
        · have hZ : decide (slot = 0) = false := decide_eq_false (by omega)
          simp [hZ]
      exact (congrArg Prod.snd hS).trans (by rw [hF]; rfl)
  intro later percept
  change (F.act (advanced advance (Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
      (campaignStart (hitCodeDoors quiet hit w) w w f) (w + 1)) later) percept).2 =
    advance (advanced advance (Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) F
      (campaignStart (hitCodeDoors quiet hit w) w w f) (w + 1)) later)
  rw [hCut]
  obtain ⟨step, slot, cyc, hSt, hSl, hC, hEq⟩ := hInv later
  rw [hEq]
  have hF : (!cyc && decide (slot = 0) && decide (step = 2 ^ b - 2)) = false := by
    rcases hC with hCT | hSPos
    · simp [hCT]
    · have hZ : decide (slot = 0) = false := decide_eq_false (by omega)
      simp [hZ]
  have hP := congrArg Prod.snd (frozenStoredCode_step (iface := PolyInterface.ofFixed fixed) two
    read hitIdx b hb step slot cyc (decide ((f 0).val = 0)) hSt hSl
    (PolyPercept.ofFixed percept) rfl)
  have hQ := congrArg Prod.snd (frozenStoredCode_step (iface := PolyInterface.ofFixed fixed) two
    read hitIdx b hb step slot cyc (decide ((f 0).val = 0)) hSt hSl
    (PolyPercept.ofFixed quiet) rfl)
  dsimp only [advance, F, CostedPolyAgent.toKernel, PolyAgent.toKernel] at hP hQ ⊢
  rw [hP, hQ, hF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

theorem frozenStoredCode_classStreamSum_from_slot1 {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
    let F := ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    classStreamSum (campaignClass (hitCodeDoors quiet hit w) w w)
        (hitAllAssignments w w) (hitPay isHit) F (w + 1) (2 * (w + 1) * (w + 1)) =
      2 * ((w + 1 : Nat) : ℚ) * (((2 ^ w : Nat) : ℚ) ^ w) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
  let F := ((frozenStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hWPos : 1 ≤ w := by omega
  rw [hit_classStreamSum_all_from_slot1_eq quiet hit isHit hQuiet hHit w w F,
    hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit w w F]
  have hSlotCode : ∀ (f : Fin (w + 1) → Fin (2 ^ w)) (c : Nat) (hc : c = 0 ∨ c = 1)
      (s : Fin (w + 1)),
      hitSlotCode quiet hit w w F f c s =
        if c = 1 ∧ s = 0 then
          (if decide ((f 0).val = 0) then firstBitCode w false else firstBitCode w true)
        else firstBitCode w false := by
    intro f c hc s
    have hTr := frozen_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb f
    unfold hitSlotCode hitCodeOf
    rcases hc with rfl | rfl
    · rw [hTr.1 s]
      have hL := frozen_slot_loop two read hitIdx quiet hit b hb s.val (by omega) false
        (if s.val = 0 then false else decide ((f 0).val = 0)) (f s) w le_rfl
      have hSt : (Kernel.stateAt (hitCodeWorld quiet hit w (f s))
          (F.resume (frozenMem b 0 s.val false
            (if s.val = 0 then false else decide ((f 0).val = 0)))) (0, 0) w).2 = 0 := by
        unfold Kernel.stateAt; rw [hL]; simp
      exact Fin.ext (by dsimp only; rw [hSt]; simp [firstBitCode])
    · rw [hTr.2 s]
      have hL := frozen_slot_loop two read hitIdx quiet hit b hb s.val (by omega) true
        (decide ((f 0).val = 0)) (f s) w le_rfl
      have hSt : (Kernel.stateAt (hitCodeWorld quiet hit w (f s))
          (F.resume (frozenMem b 0 s.val true (decide ((f 0).val = 0)))) (0, 0) w).2 =
          if true && decide (s.val = 0) && !decide ((f 0).val = 0) then
            (if w = 0 then 0 else 1) else 0 := by
        unfold Kernel.stateAt; rw [hL]
      apply Fin.ext
      dsimp only
      rw [hSt]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [true_and, ↓reduceIte, Fin.val_zero, decide_true, Bool.true_and]
        cases hF0 : decide ((f 0).val = 0)
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          have hWNz : w ≠ 0 := by omega
          have hLt : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
          simp [hWNz, firstBitCode, Nat.mod_eq_of_lt hLt]
        · simp [firstBitCode]
      · have hsNz : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
        simp [hs0, hsNz, firstBitCode]
  have hS0 : (∑ f : Fin (w + 1) → Fin (2 ^ w),
      ((if hitSlotHit quiet hit w w F f 0 0 then (1 : ℚ) else 0) +
        (if hitSlotHit quiet hit w w F f 1 0 then (1 : ℚ) else 0))) =
      3 * (((2 ^ w : Nat) : ℚ) ^ w) := by
    rw [Finset.sum_add_distrib, parity_cycle0_slot_sum quiet hit w w F 0]
    have hC1 : (∑ f : Fin (w + 1) → Fin (2 ^ w),
        if hitSlotHit quiet hit w w F f 1 0 then (1 : ℚ) else 0) =
        2 * (((2 ^ w : Nat) : ℚ) ^ w) := by
      rw [sum_assign_split (2 ^ w) w 0]
      calc (∑ rest : {j : Fin (w + 1) // j ≠ 0} → Fin (2 ^ w),
            ∑ x : Fin (2 ^ w),
              if hitSlotHit quiet hit w w F
                  ((hitSlotSplitEquiv (2 ^ w) w 0).symm (x, rest)) 1 0
              then (1 : ℚ) else 0)
          = ∑ _rest : {j : Fin (w + 1) // j ≠ 0} → Fin (2 ^ w), (2 : ℚ) := by
              refine Finset.sum_congr rfl fun rest _ => ?_
              have hEq : ∀ x : Fin (2 ^ w),
                  (if hitSlotHit quiet hit w w F
                      ((hitSlotSplitEquiv (2 ^ w) w 0).symm (x, rest)) 1 0
                    then (1 : ℚ) else 0) =
                  if decide ((if decide (x.val = 0) then firstBitCode w false
                    else firstBitCode w true) = x) then (1 : ℚ) else 0 := by
                intro x
                unfold hitSlotHit
                rw [hSlotCode _ 1 (Or.inr rfl) 0, splitEquiv_symm_self]
                rfl
              simp_rw [hEq]
              exact firstBitCode_two_sum w hWPos
        _ = 2 * (((2 ^ w : Nat) : ℚ) ^ w) := sum_rest_const (2 ^ w) w 0 2
    rw [hC1]
    have h1 : (((2 ^ w : Nat) : ℚ) ^ w) + 2 * (((2 ^ w : Nat) : ℚ) ^ w) =
        (1 + 2) * (((2 ^ w : Nat) : ℚ) ^ w) := by rw [add_mul, one_mul]
    rw [h1, rat_one_add_two]
  have hSNz : ∀ s : Fin (w + 1), s ≠ 0 →
      (∑ f : Fin (w + 1) → Fin (2 ^ w),
        ((if hitSlotHit quiet hit w w F f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit w w F f 1 s then (1 : ℚ) else 0))) =
      2 * (((2 ^ w : Nat) : ℚ) ^ w) := by
    intro s hsNz
    rw [Finset.sum_add_distrib, parity_cycle0_slot_sum quiet hit w w F s]
    have hC1 : (∑ f : Fin (w + 1) → Fin (2 ^ w),
        if hitSlotHit quiet hit w w F f 1 s then (1 : ℚ) else 0) =
        (((2 ^ w : Nat) : ℚ) ^ w) := by
      rw [sum_assign_split (2 ^ w) w s]
      calc (∑ rest : {j : Fin (w + 1) // j ≠ s} → Fin (2 ^ w),
            ∑ x : Fin (2 ^ w),
              if hitSlotHit quiet hit w w F
                  ((hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0)
          = ∑ _rest : {j : Fin (w + 1) // j ≠ s} → Fin (2 ^ w), (1 : ℚ) := by
              refine Finset.sum_congr rfl fun rest _ => ?_
              have hEq : ∀ x : Fin (2 ^ w),
                  (if hitSlotHit quiet hit w w F
                      ((hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)) 1 s
                    then (1 : ℚ) else 0) =
                  if x = firstBitCode w false then (1 : ℚ) else 0 := by
                intro x
                unfold hitSlotHit
                rw [hSlotCode _ 1 (Or.inr rfl) s, splitEquiv_symm_self]
                simp only [hsNz, and_false, ↓reduceIte]
                by_cases hx : x = firstBitCode w false
                · subst hx; simp
                · have hNe : firstBitCode w false ≠ x := fun h => hx h.symm
                  simp [hx, hNe]
              simp_rw [hEq]
              simp
        _ = (((2 ^ w : Nat) : ℚ) ^ w) := by rw [sum_rest_const (2 ^ w) w s 1, one_mul]
    rw [hC1, two_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (w + 1))), hS0]
  have hRest : (∑ s ∈ Finset.univ.erase (0 : Fin (w + 1)),
      ∑ f : Fin (w + 1) → Fin (2 ^ w),
        ((if hitSlotHit quiet hit w w F f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit w w F f 1 s then (1 : ℚ) else 0))) =
      ((w : Nat) : ℚ) * (2 * (((2 ^ w : Nat) : ℚ) ^ w)) := by
    rw [Finset.sum_congr rfl fun s hs => hSNz s (Finset.mem_erase.mp hs).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hRest]
  exact rat_three_add_sub w (((2 ^ w : Nat) : ℚ) ^ w)

private theorem loose_slot_loop {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (b : Nat) (hb : 2 ≤ b) (slot : Nat) (hSlot : slot < 2 ^ b - 1) (cyc : Bool)
    (hits : Fin (2 ^ b - 1) → Bool) (target : Fin (2 ^ (2 ^ b - 2))) :
    let w := 2 ^ b - 2
    let L := ((looseStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    ∀ k : Nat, k ≤ w →
      Kernel.loop (hitCodeWorld quiet hit w target)
          (L.resume (looseMem b 0 slot cyc hits)) (0, 0) k =
        ((k, if cyc && !(hits ⟨slot, hSlot⟩) then (if k = 0 then 0 else 1) else 0),
          looseMem b k slot cyc hits) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let L := ((looseStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  intro k
  induction k with
  | zero =>
    intro _
    cases (cyc && !(hits ⟨slot, hSlot⟩)) <;> rfl
  | succ k ih =>
    intro hLe
    have hPrev := ih (by omega)
    change Kernel.interact (hitCodeWorld quiet hit w target)
        (L.resume (looseMem b 0 slot cyc hits))
        (Kernel.loop (hitCodeWorld quiet hit w target)
          (L.resume (looseMem b 0 slot cyc hits)) (0, 0) k) = _
    rw [hPrev]
    unfold Kernel.interact
    dsimp only [Kernel.Agent.resume, L, CostedPolyAgent.toKernel, PolyAgent.toKernel]
    have hStep := looseStoredCode_step (iface := PolyInterface.ofFixed fixed) two read hitIdx
      b hb k slot cyc hits (by omega) hSlot
      (PolyPercept.ofFixed ((hitCodeWorld quiet hit w target).percept
        (k, if cyc && !(hits ⟨slot, hSlot⟩) then (if k = 0 then 0 else 1) else 0))) rfl
    change ((hitCodeWorld quiet hit w target).step
        (k, if cyc && !(hits ⟨slot, hSlot⟩) then (if k = 0 then 0 else 1) else 0)
        (((looseStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
          (looseMem b k slot cyc hits)
          (PolyPercept.ofFixed ((hitCodeWorld quiet hit w target).percept
            (k, if cyc && !(hits ⟨slot, hSlot⟩) then (if k = 0 then 0 else 1) else 0)))).1,
      (((looseStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
        (looseMem b k slot cyc hits)
        (PolyPercept.ofFixed ((hitCodeWorld quiet hit w target).percept
          (k, if cyc && !(hits ⟨slot, hSlot⟩) then (if k = 0 then 0 else 1) else 0)))).2) = _
    rw [hStep]
    have hNotMax : decide (k = 2 ^ b - 2) = false := decide_eq_false (by omega)
    rw [clock_nextStep_lt_pred b k (by omega), clock_nextSlot_lt_pred b k slot (by omega),
      clock_nextCycle_lt_pred b k slot cyc (by omega), hNotMax, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext ?_ rfl
    dsimp only
    cases k with
    | zero =>
      simp only [decide_true, Bool.and_true, ↓reduceIte, Nat.zero_add, Nat.pow_zero]
      cases cyc <;> cases hits ⟨slot, hSlot⟩ <;> simp [workBitAct]
    | succ k' =>
      have hNz : decide (k' + 1 = 0) = false := decide_eq_false (by omega)
      rw [hNz, Bool.and_false]
      simp only [workBitAct, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, Nat.add_zero,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]

private theorem loose_campaign_trace {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) (f : Fin (2 ^ b - 2 + 1) → Fin (2 ^ (2 ^ b - 2))) :
    let w := 2 ^ b - 2
    let L := ((looseStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    (∀ s : Fin (w + 1),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) L
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 0 s) =
        looseMem b 0 s.val false
          (fun j => if j.val < s.val then decide ((f ⟨j.val, by omega⟩).val = 0) else false)) ∧
    (∀ s : Fin (w + 1),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) L
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 s) =
        looseMem b 0 s.val true (fun j => decide ((f ⟨j.val, by omega⟩).val = 0))) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let L := ((looseStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hSlotEnd : ∀ (c : Nat) (s : Fin (w + 1)) (cyc : Bool) (hits : Fin (2 ^ b - 1) → Bool),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) L
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w c s) =
        looseMem b 0 s.val cyc hits →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) L
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w c s + (w + 1)) =
        looseMem b 0 (if s.val = w then 0 else s.val + 1) (cyc || decide (s.val = w))
          (if !cyc then updateBit hits ⟨s.val, by omega⟩ (decide ((f s).val = 0)) else hits) := by
    intro c s cyc hits hM
    have hRet := campaign_visit_mem_return (hitCodeDoors quiet hit w) w w f L c s
    rw [hM] at hRet
    rw [hRet]
    have hLW := loose_slot_loop two read hitIdx quiet hit b hb s.val (by omega) cyc hits (f s)
      w le_rfl
    change (Kernel.interact (hitCodeWorld quiet hit w (f s))
        (L.resume (looseMem b 0 s.val cyc hits))
        (Kernel.loop (hitCodeWorld quiet hit w (f s))
          (L.resume (looseMem b 0 s.val cyc hits)) (0, 0) w)).2 = _
    rw [hLW]
    unfold Kernel.interact
    dsimp only [Kernel.Agent.resume, L, CostedPolyAgent.toKernel, PolyAgent.toKernel]
    have hStep := looseStoredCode_step (iface := PolyInterface.ofFixed fixed) two read hitIdx
      b hb w s.val cyc hits (by omega) (by omega)
      (PolyPercept.ofFixed ((hitCodeWorld quiet hit w (f s)).percept
        (w, if cyc && !(hits ⟨s.val, by omega⟩) then (if w = 0 then 0 else 1) else 0))) rfl
    change (((looseStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act
      (looseMem b w s.val cyc hits) _).2 = _
    rw [hStep]
    have hWMax : w = 2 ^ b - 2 := rfl
    have hNS : nextStep b w = 0 := clock_nextStep_at_pred b
    have hNSl : nextSlot b w s.val = if s.val = w then 0 else s.val + 1 := by
      unfold nextSlot; simp [hWMax]
    have hNC : nextCycle b w s.val cyc = (cyc || decide (s.val = w)) := by
      unfold nextCycle; cases cyc <;> simp [hWMax]
    rw [hNS, hNSl, hNC]
    simp only [hWMax, decide_true, Bool.and_true]
    congr 1
    cases hCyc : cyc
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.zero_mod,
        true_and]
      congr 1
      by_cases hFs : (f s).val = 0
      · have hEq : 0 = (f s).val := hFs.symm
        rw [ite_eq_left hEq, hHit, decide_eq_true hFs]
      · have hNe : 0 ≠ (f s).val := fun h => hFs h.symm
        rw [ite_eq_right hNe, hQuiet, decide_eq_false hFs]
    · simp
  have hCyc0 : ∀ k : Nat, (hk : k < w + 1) →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) L
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 0 ⟨k, hk⟩) =
        looseMem b 0 k false
          (fun j => if j.val < k then decide ((f ⟨j.val, by omega⟩).val = 0) else false) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hT0 : campaignTime w w 0 ⟨0, hk⟩ = 0 := by unfold campaignTime; simp
      rw [hT0]
      exact (looseMem_initial b).symm
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hT := campaignTime_succ_slot w 0 k hk
      have hE := hSlotEnd 0 ⟨k, by omega⟩ false _ hPrev
      rw [hT] at hE
      rw [hE]
      have hKNeW : k ≠ w := by omega
      simp only [hKNeW, ↓reduceIte, decide_false, Bool.or_false, Bool.not_false]
      congr 1
      funext j
      unfold updateBit
      by_cases hEq : j = ⟨k, by omega⟩
      · subst hEq; simp
      · have hNe : j.val ≠ k := fun h => hEq (Fin.ext h)
        simp only [hEq, ↓reduceIte]
        by_cases hLt : j.val < k
        · have hLt2 : j.val < k + 1 := by omega
          simp [hLt, hLt2]
        · have hNotLt2 : ¬ j.val < k + 1 := by omega
          simp [hLt, hNotLt2]
  have hCyc1Start :
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) L
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 0) =
        looseMem b 0 0 true (fun j => decide ((f ⟨j.val, by omega⟩).val = 0)) := by
    have hLast := hCyc0 w (by omega)
    have hE := hSlotEnd 0 ⟨w, by omega⟩ false _ hLast
    have hT := campaignTime_last_to_next w
    rw [hT] at hE
    rw [hE]
    simp only [↓reduceIte, decide_true, Bool.or_true, Bool.not_false]
    congr 1
    funext j
    unfold updateBit
    by_cases hEq : j = ⟨w, by omega⟩
    · subst hEq; simp
    · have hLt : j.val < w := by
        have := j.isLt; have : j.val ≠ w := fun h => hEq (Fin.ext h); omega
      simp [hEq, hLt]
  have hCyc1 : ∀ k : Nat, (hk : k < w + 1) →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) L
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 ⟨k, hk⟩) =
        looseMem b 0 k true (fun j => decide ((f ⟨j.val, by omega⟩).val = 0)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (w + 1)) = 0 := Fin.ext rfl
      rw [h0]
      exact hCyc1Start
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hT := campaignTime_succ_slot w 1 k hk
      have hE := hSlotEnd 1 ⟨k, by omega⟩ true _ hPrev
      rw [hT] at hE
      have hKNeW : k ≠ w := by omega
      simpa [hKNeW] using hE
  exact ⟨fun s => hCyc0 s.val s.isLt, fun s => hCyc1 s.val s.isLt⟩

theorem looseStoredCode_classStreamSum {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
    let L := ((looseStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    classStreamSum (campaignClass (hitCodeDoors quiet hit w) w w)
        (hitAllAssignments w w) (hitPay isHit) L 0 (2 * (w + 1) * (w + 1)) =
      3 * ((w + 1 : Nat) : ℚ) * (((2 ^ w : Nat) : ℚ) ^ w) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
  let L := ((looseStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hWPos : 1 ≤ w := by omega
  rw [hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit w w L]
  have hPerSlot : ∀ s : Fin (w + 1),
      (∑ f : Fin (w + 1) → Fin (2 ^ w),
        ((if hitSlotHit quiet hit w w L f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit w w L f 1 s then (1 : ℚ) else 0))) =
      3 * (((2 ^ w : Nat) : ℚ) ^ w) := by
    intro s
    rw [Finset.sum_add_distrib, parity_cycle0_slot_sum quiet hit w w L s]
    have hC1 : (∑ f : Fin (w + 1) → Fin (2 ^ w),
        if hitSlotHit quiet hit w w L f 1 s then (1 : ℚ) else 0) =
        2 * (((2 ^ w : Nat) : ℚ) ^ w) := by
      rw [sum_assign_split (2 ^ w) w s]
      calc (∑ rest : {j : Fin (w + 1) // j ≠ s} → Fin (2 ^ w),
            ∑ x : Fin (2 ^ w),
              if hitSlotHit quiet hit w w L
                  ((hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0)
          = ∑ _rest : {j : Fin (w + 1) // j ≠ s} → Fin (2 ^ w), (2 : ℚ) := by
              refine Finset.sum_congr rfl fun rest _ => ?_
              have hEq : ∀ x : Fin (2 ^ w),
                  (if hitSlotHit quiet hit w w L
                      ((hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)) 1 s
                    then (1 : ℚ) else 0) =
                  if decide ((if decide (x.val = 0) then firstBitCode w false
                    else firstBitCode w true) = x) then (1 : ℚ) else 0 := by
                intro x
                let f := (hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)
                have hFs : f s = x := splitEquiv_symm_self (2 ^ w) w s x rest
                have hCodeEq : hitSlotCode quiet hit w w L f 1 s =
                    if decide (x.val = 0) then firstBitCode w false else firstBitCode w true := by
                  have hM := (loose_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb f).2 s
                  have hL := loose_slot_loop two read hitIdx quiet hit b hb s.val (by omega) true
                    (fun j => decide ((f ⟨j.val, by omega⟩).val = 0)) (f s) w le_rfl
                  have hSt : (Kernel.stateAt (hitCodeWorld quiet hit w (f s))
                      (L.resume (looseMem b 0 s.val true
                        (fun j => decide ((f ⟨j.val, by omega⟩).val = 0)))) (0, 0) w).2 =
                      if true && !decide ((f s).val = 0) then
                        (if w = 0 then 0 else 1) else 0 := by
                    unfold Kernel.stateAt; rw [hL]
                  apply Fin.ext
                  unfold hitSlotCode hitCodeOf
                  dsimp only
                  rw [hM, hSt, hFs]
                  cases hx0 : decide (x.val = 0)
                  · have hLt : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
                    simp [show w ≠ 0 by omega, firstBitCode, Nat.mod_eq_of_lt hLt]
                  · simp [firstBitCode]
                change (if hitSlotHit quiet hit w w L f 1 s then (1 : ℚ) else 0) = _
                unfold hitSlotHit
                rw [hCodeEq, hFs]
              simp_rw [hEq]
              exact firstBitCode_two_sum w hWPos
        _ = 2 * (((2 ^ w : Nat) : ℚ) ^ w) := sum_rest_const (2 ^ w) w s 2
    rw [hC1]
    have h1 : (((2 ^ w : Nat) : ℚ) ^ w) + 2 * (((2 ^ w : Nat) : ℚ) ^ w) =
        (1 + 2) * (((2 ^ w : Nat) : ℚ) ^ w) := by rw [add_mul, one_mul]
    rw [h1, rat_one_add_two]
  simp_rw [hPerSlot]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_comm ((w + 1 : Nat) : ℚ) 3]

end AcornVerif.PolyWorkMemoryScores
