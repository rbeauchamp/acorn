module

public import AcornContractsVerif.PolyWorkMemoryScores

@[expose] public section

namespace AcornVerif.PolyWorkMemoryLoophole

open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.Comparators
open AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.PolyWork AcornVerif.PolyWorkMemory
open AcornVerif.PolyWorkMemoryThreeAxis AcornVerif.PolyWorkMemoryClock
open AcornVerif.PolyWorkMemoryWitnesses AcornVerif.WindowFreezing
open AcornVerif.PolyWorkMemoryScores

private def decodeBitsAux : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => 2 * decodeBitsAux k (fun i => f ⟨i.val + 1, by omega⟩) +
      if f ⟨0, by omega⟩ then 1 else 0

private theorem decodeBitsAux_lt : (k : Nat) → (f : Fin k → Bool) → decodeBitsAux k f < 2 ^ k
  | 0, _ => by simp [decodeBitsAux]
  | k + 1, f => by
    have ih := decodeBitsAux_lt k (fun i => f ⟨i.val + 1, by omega⟩)
    unfold decodeBitsAux
    rw [Nat.pow_succ]
    cases f ⟨0, by omega⟩ <;> simp <;> omega

private theorem decodeBitsAux_testBit : (k : Nat) → (f : Fin k → Bool) → (i : Fin k) →
    (decodeBitsAux k f).testBit i.val = f i
  | 0, _, i => nomatch i
  | k + 1, f, i => by
    cases h : i.val with
    | zero =>
      have hI0 : i = ⟨0, by omega⟩ := Fin.ext h
      rw [hI0]
      unfold decodeBitsAux
      rw [Nat.testBit_zero]
      cases f ⟨0, by omega⟩ <;> simp
    | succ j =>
      have hIJ : i = ⟨j + 1, by omega⟩ := Fin.ext h
      rw [hIJ]
      unfold decodeBitsAux
      rw [nat_testBit_succ]
      have hDiv : (2 * decodeBitsAux k (fun r => f ⟨r.val + 1, by omega⟩) +
          if f ⟨0, by omega⟩ then 1 else 0) / 2 =
          decodeBitsAux k (fun r => f ⟨r.val + 1, by omega⟩) := by
        cases f ⟨0, by omega⟩
        · simp
        · simp; omega
      rw [hDiv]
      exact decodeBitsAux_testBit k (fun r => f ⟨r.val + 1, by omega⟩) ⟨j, by omega⟩

private def windowStepOf (b : Nat) (m : Fin (cBits b + 2) → Bool) : Nat :=
  decodeBitsAux b fun i => m ⟨i.val, by unfold cBits; omega⟩

private def windowSlotOf (b : Nat) (m : Fin (cBits b + 2) → Bool) : Nat :=
  decodeBitsAux b fun i => m ⟨b + i.val, by unfold cBits; omega⟩

private theorem windowMem_eq_of_decode (b : Nat) (m : Fin (cBits b + 2) → Bool) :
    m = windowMem b (windowStepOf b m) (windowSlotOf b m)
      (m ⟨2 * b, by unfold cBits; omega⟩)
      (m ⟨cBits b, by omega⟩)
      (m ⟨cBits b + 1, by omega⟩) := by
  funext a
  unfold windowMem clockMemWith windowStepOf windowSlotOf
  have hLt := a.isLt
  by_cases h1 : a.val < b
  · simp only [h1, ↓reduceDIte]
    exact (decodeBitsAux_testBit b (fun i => m ⟨i.val, by unfold cBits; omega⟩) ⟨a.val, h1⟩).symm
  · by_cases h2 : a.val < 2 * b
    · simp only [h1, h2, ↓reduceDIte]
      have hSub : a.val - b < b := by omega
      have hEq := (decodeBitsAux_testBit b (fun i => m ⟨b + i.val, by unfold cBits; omega⟩)
        ⟨a.val - b, hSub⟩).symm
      have hFin : (⟨b + (a.val - b), by unfold cBits; omega⟩ : Fin (cBits b + 2)) = a :=
        Fin.ext (by dsimp only; omega)
      rw [hFin] at hEq
      exact hEq
    · by_cases h3 : a.val = 2 * b
      · simp only [h1, h2, ↓reduceDIte]
        simp only [h3, ↓reduceDIte]
        exact congrArg m (Fin.ext (by dsimp only; exact h3))
      · simp only [h1, h2, h3, ↓reduceDIte]
        by_cases h4 : a.val - cBits b = 0
        · simp only [h4, ↓reduceIte]
          exact congrArg m (Fin.ext (by dsimp only; unfold cBits at h4 ⊢; omega))
        · simp only [h4, ↓reduceIte]
          exact congrArg m (Fin.ext (by dsimp only; unfold cBits at hLt h4 ⊢; omega))

private def windowClockAdvance (b : Nat) (clk : Fin (cBits b) → Bool) : Fin (cBits b) → Bool :=
  let step := decodeBitsAux b fun i => clk ⟨i.val, by unfold cBits; omega⟩
  let slot := decodeBitsAux b fun i => clk ⟨b + i.val, by unfold cBits; omega⟩
  let cyc := clk ⟨2 * b, by unfold cBits; omega⟩
  fun a =>
    if a.val < b then (nextStep b step).testBit a.val
    else if a.val < 2 * b then (nextSlot b step slot).testBit (a.val - b)
    else nextCycle b step slot cyc

private theorem windowLoophole_slot_loop {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (b : Nat) (hb : 2 ≤ b) (slot : Nat) (hSlot : slot < 2 ^ b - 1)
    (cyc hit0 recentHit : Bool) (target : Fin (2 ^ (2 ^ b - 2))) :
    let w := 2 ^ b - 2
    let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    ∀ k : Nat, k ≤ w →
      Kernel.loop (hitCodeWorld quiet hit w target)
          (W.resume (windowMem b 0 slot cyc hit0 recentHit)) (0, 0) k =
        ((k, if (cyc && decide (slot = 0) && !hit0) ||
            (cyc && !decide (slot = 0) && recentHit) then
            (if k = 0 then 0 else 1) else 0),
          windowMem b k slot cyc hit0 (if k = 0 then recentHit else false)) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  intro k
  induction k with
  | zero =>
    intro _
    cases ((cyc && decide (slot = 0) && !hit0) || (cyc && !decide (slot = 0) && recentHit)) <;> rfl
  | succ k ih =>
    intro hLe
    have hPrev := ih (by omega)
    change Kernel.interact (hitCodeWorld quiet hit w target)
        (W.resume (windowMem b 0 slot cyc hit0 recentHit))
        (Kernel.loop (hitCodeWorld quiet hit w target)
          (W.resume (windowMem b 0 slot cyc hit0 recentHit)) (0, 0) k) = _
    rw [hPrev]
    unfold Kernel.interact
    dsimp only [Kernel.Agent.resume, W, CostedPolyAgent.toKernel, PolyAgent.toKernel]
    have hPerQ : (hitCodeWorld quiet hit w target).percept
        (k, if (cyc && decide (slot = 0) && !hit0) ||
            (cyc && !decide (slot = 0) && recentHit) then
            (if k = 0 then 0 else 1) else 0) = quiet := by
      unfold hitCodeWorld; dsimp only; simp [show k ≠ w by omega]
    have hStep := windowLoopholeStoredCode_step (iface := PolyInterface.ofFixed fixed) two read
      hitIdx b hb k slot cyc hit0 (if k = 0 then recentHit else false) (by omega) hSlot
      (PolyPercept.ofFixed quiet) rfl
    change ((hitCodeWorld quiet hit w target).step
        (k, if (cyc && decide (slot = 0) && !hit0) ||
            (cyc && !decide (slot = 0) && recentHit) then (if k = 0 then 0 else 1) else 0)
        (((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
          hb).toCostedPolyAgent read).agent.act
          (windowMem b k slot cyc hit0 (if k = 0 then recentHit else false))
          (PolyPercept.ofFixed ((hitCodeWorld quiet hit w target).percept
            (k, if (cyc && decide (slot = 0) && !hit0) ||
              (cyc && !decide (slot = 0) && recentHit) then
              (if k = 0 then 0 else 1) else 0)))).1,
      (((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
        hb).toCostedPolyAgent read).agent.act
        (windowMem b k slot cyc hit0 (if k = 0 then recentHit else false))
        (PolyPercept.ofFixed ((hitCodeWorld quiet hit w target).percept
          (k, if (cyc && decide (slot = 0) && !hit0) ||
            (cyc && !decide (slot = 0) && recentHit) then
            (if k = 0 then 0 else 1) else 0)))).2) = _
    rw [hPerQ, hStep, hQuiet]
    have hNotMax : decide (k = 2 ^ b - 2) = false := decide_eq_false (by omega)
    rw [clock_nextStep_lt_pred b k (by omega), clock_nextSlot_lt_pred b k slot (by omega),
      clock_nextCycle_lt_pred b k slot cyc (by omega), hNotMax, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
    refine Prod.ext ?_ rfl
    dsimp only
    cases k with
    | zero =>
      simp only [decide_true, Bool.and_true, ↓reduceIte, Nat.zero_add, Nat.pow_zero]
      cases cyc <;> cases decide (slot = 0) <;> cases hit0 <;> cases recentHit <;>
        simp [workBitAct]
    | succ k' =>
      simp [workBitAct]

private theorem windowLoophole_campaign_trace {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) (f : Fin (2 ^ b - 2 + 1) → Fin (2 ^ (2 ^ b - 2))) :
    let w := 2 ^ b - 2
    let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    (∀ s : Fin (w + 1),
      ∃ rec : Bool,
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
            (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 0 s) =
          windowMem b 0 s.val false (if s.val = 0 then false else decide ((f 0).val = 0)) rec) ∧
    (∀ s : Fin (w + 1),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 s) =
        windowMem b 0 s.val true (decide ((f 0).val = 0))
          (if _ : s.val = 0 then hitSlotHit quiet hit w w W f 0 ⟨w, by omega⟩
            else hitSlotHit quiet hit w w W f 1 ⟨s.val - 1, by omega⟩)) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hSlotEnd : ∀ (c : Nat) (s : Fin (w + 1)) (cyc hit0 rec : Bool),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w c s) =
        windowMem b 0 s.val cyc hit0 rec →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w c s + (w + 1)) =
        windowMem b 0 (if s.val = w then 0 else s.val + 1) (cyc || decide (s.val = w))
          (if !cyc && decide (s.val = 0) then decide ((f 0).val = 0) else hit0)
          (hitSlotHit quiet hit w w W f c s) := by
    intro c s cyc hit0 rec hM
    have hRet := campaign_visit_mem_return (hitCodeDoors quiet hit w) w w f W c s
    rw [hM] at hRet
    rw [hRet]
    have hLW := windowLoophole_slot_loop two read hitIdx quiet hit hQuiet b hb s.val (by omega)
      cyc hit0 rec (f s) w le_rfl
    have hHitPer :
        (hitCodeWorld quiet hit w (f s)).percept
            (w, if (cyc && decide (s.val = 0) && !hit0) ||
                (cyc && !decide (s.val = 0) && rec) then
                (if w = 0 then 0 else 1) else 0) =
          if hitSlotHit quiet hit w w W f c s then hit else quiet := by
      unfold hitSlotHit hitSlotCode hitCodeOf hitCodeWorld
      dsimp only
      have hSt : Kernel.stateAt (hitCodeWorld quiet hit w (f s))
          (W.resume (Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
            (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w c s))) (0, 0) w =
          (w, if (cyc && decide (s.val = 0) && !hit0) ||
              (cyc && !decide (s.val = 0) && rec) then
              (if w = 0 then 0 else 1) else 0) := by
        rw [hM]
        exact congrArg Prod.fst hLW
      rw [hSt]
      by_cases hEq : (if (cyc && decide (s.val = 0) && !hit0) ||
          (cyc && !decide (s.val = 0) && rec) then
          (if w = 0 then 0 else 1) else 0) % 2 ^ w = (f s).val
      · have hFin : (⟨(if (cyc && decide (s.val = 0) && !hit0) ||
            (cyc && !decide (s.val = 0) && rec) then
            (if w = 0 then 0 else 1) else 0) % 2 ^ w,
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ w)) = f s := Fin.ext hEq
        rw [ite_eq_left ⟨rfl, hEq⟩, decide_eq_true hFin]
        rfl
      · have hFin : (⟨(if (cyc && decide (s.val = 0) && !hit0) ||
            (cyc && !decide (s.val = 0) && rec) then
            (if w = 0 then 0 else 1) else 0) % 2 ^ w,
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ w)) ≠ f s :=
          fun h => hEq (congrArg Fin.val h)
        rw [ite_eq_right (fun h => hEq h.2), decide_eq_false hFin]
        rfl
    change (Kernel.interact (hitCodeWorld quiet hit w (f s))
        (W.resume (windowMem b 0 s.val cyc hit0 rec))
        (Kernel.loop (hitCodeWorld quiet hit w (f s))
          (W.resume (windowMem b 0 s.val cyc hit0 rec)) (0, 0) w)).2 = _
    rw [hLW]
    unfold Kernel.interact
    dsimp only [Kernel.Agent.resume, W, CostedPolyAgent.toKernel, PolyAgent.toKernel]
    change (((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).agent.act
      (windowMem b w s.val cyc hit0 (if w = 0 then rec else false))
      (PolyPercept.ofFixed ((hitCodeWorld quiet hit w (f s)).percept
        (w, if (cyc && decide (s.val = 0) && !hit0) || (cyc && !decide (s.val = 0) && rec) then
          (if w = 0 then 0 else 1) else 0)))).2 = _
    rw [hHitPer]
    have hStep := windowLoopholeStoredCode_step (iface := PolyInterface.ofFixed fixed) two read
      hitIdx b hb w s.val cyc hit0 (if w = 0 then rec else false) (by omega) (by omega)
      (PolyPercept.ofFixed (if hitSlotHit quiet hit w w W f c s then hit else quiet)) rfl
    rw [hStep]
    have hReadHit : read (PolyPercept.ofFixed
        (if hitSlotHit quiet hit w w W f c s then hit else quiet)) hitIdx =
        hitSlotHit quiet hit w w W f c s := by
      cases hitSlotHit quiet hit w w W f c s <;> simp [hHit, hQuiet]
    rw [hReadHit]
    have hWMax : w = 2 ^ b - 2 := rfl
    have hNS : nextStep b w = 0 := clock_nextStep_at_pred b
    have hNSl : nextSlot b w s.val = if s.val = w then 0 else s.val + 1 := by
      unfold nextSlot; simp [hWMax]
    have hNC : nextCycle b w s.val cyc = (cyc || decide (s.val = w)) := by
      unfold nextCycle; cases cyc <;> simp [hWMax]
    rw [hNS, hNSl, hNC]
    simp only [hWMax, decide_true, Bool.and_true]
    congr 1
    cases cyc
    · by_cases hS0 : s.val = 0
      · have hSFin : s = 0 := Fin.ext hS0
        subst hSFin
        simp only [Bool.not_false, Bool.true_and, Fin.val_zero, decide_true, ↓reduceIte]
        have hCode0 : hitSlotCode quiet hit w w W f c 0 = ⟨0, Nat.pow_pos (by decide)⟩ := by
          apply Fin.ext
          unfold hitSlotCode hitCodeOf
          rw [hM]
          have hL0 : (Kernel.stateAt (hitCodeWorld quiet hit w (f 0))
              (W.resume (windowMem b 0 0 false hit0 rec)) (0, 0) w).2 = 0 := by
            have hL := windowLoophole_slot_loop two read hitIdx quiet hit hQuiet b hb 0 (by omega)
              false hit0 rec (f 0) w le_rfl
            unfold Kernel.stateAt
            rw [hL]
            simp
          change (Kernel.stateAt (hitCodeWorld quiet hit w (f 0))
              (W.resume (windowMem b 0 0 false hit0 rec)) (0, 0) w).2 % 2 ^ w = 0
          rw [hL0, Nat.zero_mod]
        unfold hitSlotHit
        rw [hCode0]
        by_cases hF0 : (f 0).val = 0
        · have hFin : (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ w)) = f 0 := Fin.ext hF0.symm
          rw [decide_eq_true hFin, decide_eq_true hF0]
        · have hFin : (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ w)) ≠ f 0 :=
            fun h => hF0 (congrArg Fin.val h).symm
          rw [decide_eq_false hFin, decide_eq_false hF0]
      · simp [hS0]
    · simp
  have hCyc0 : ∀ k : Nat, (hk : k < w + 1) →
      ∃ rec : Bool,
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
            (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 0 ⟨k, hk⟩) =
          windowMem b 0 k false (if k = 0 then false else decide ((f 0).val = 0)) rec := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hT0 : campaignTime w w 0 ⟨0, hk⟩ = 0 := by unfold campaignTime; simp
      rw [hT0]
      exact ⟨false, (windowMem_initial b).symm⟩
    | succ k ih =>
      intro hk
      obtain ⟨rec, hPrev⟩ := ih (by omega)
      have hT := campaignTime_succ_slot w 0 k hk
      have hE := hSlotEnd 0 ⟨k, by omega⟩ false (if k = 0 then false else decide ((f 0).val = 0))
        rec hPrev
      rw [hT] at hE
      refine ⟨hitSlotHit quiet hit w w W f 0 ⟨k, by omega⟩, hE.trans ?_⟩
      dsimp only
      have hKNeW : k ≠ w := by omega
      simp only [hKNeW, ↓reduceIte, decide_false, Bool.or_false, Bool.not_false, Bool.true_and,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
      by_cases hk0 : k = 0
      · simp only [hk0, decide_true, ↓reduceIte]; rfl
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  have hCyc1Start :
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 0) =
        windowMem b 0 0 true (decide ((f 0).val = 0))
          (hitSlotHit quiet hit w w W f 0 ⟨w, by omega⟩) := by
    obtain ⟨rec, hLast⟩ := hCyc0 w (by omega)
    have hE := hSlotEnd 0 ⟨w, by omega⟩ false
      (if w = 0 then false else decide ((f 0).val = 0)) rec hLast
    have hT := campaignTime_last_to_next w
    rw [hT] at hE
    have hWNz : w ≠ 0 := by omega
    simpa [hWNz] using hE
  have hCyc1 : ∀ k : Nat, (hk : k < w + 1) →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) W
          (campaignStart (hitCodeDoors quiet hit w) w w f) (campaignTime w w 1 ⟨k, hk⟩) =
        windowMem b 0 k true (decide ((f 0).val = 0))
          (if h : k = 0 then hitSlotHit quiet hit w w W f 0 ⟨w, by omega⟩
            else hitSlotHit quiet hit w w W f 1 ⟨k - 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (w + 1)) = 0 := Fin.ext rfl
      rw [h0]
      simpa using hCyc1Start
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hT := campaignTime_succ_slot w 1 k hk
      have hE := hSlotEnd 1 ⟨k, by omega⟩ true (decide ((f 0).val = 0)) _ hPrev
      rw [hT] at hE
      have hKNeW : k ≠ w := by omega
      simpa [hKNeW] using hE
  exact ⟨fun s => hCyc0 s.val s.isLt, fun s => hCyc1 s.val s.isLt⟩

private theorem windowLoophole_driven_inv {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) (hit0 rec0 : Bool) (percepts : Nat → PolyPercept iface) :
    let PA := ((windowLoopholeStoredCode two hitIdx b hb).toCostedPolyAgent read).agent
    ∀ t : Nat,
      ∃ step slot cyc rec,
        step < 2 ^ b - 1 ∧ slot < 2 ^ b - 1 ∧ (cyc = true ∨ 0 < slot) ∧
        PolyKernel.driven (PA.resume (windowMem b 0 1 false hit0 rec0)) percepts t =
          windowMem b step slot cyc hit0 rec := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let PA := ((windowLoopholeStoredCode two hitIdx b hb).toCostedPolyAgent read).agent
  intro t
  induction t with
  | zero => exact ⟨0, 1, false, rec0, by omega, by omega, Or.inr (by omega), rfl⟩
  | succ t ih =>
    obtain ⟨step, slot, cyc, rec, hSt, hSl, hC, hEq⟩ := ih
    refine ⟨nextStep b step, nextSlot b step slot, nextCycle b step slot cyc,
      read (percepts t) hitIdx, nextStep_lt hb hSt, nextSlot_lt hb hSl,
      nextCycle_or_slot_pos hC, ?_⟩
    change (PA.act (PolyKernel.driven (PA.resume (windowMem b 0 1 false hit0 rec0)) percepts t)
      (percepts t)).2 = _
    rw [hEq]
    have hNext := windowLoopholeStoredCode_nextMem two read hitIdx b hb step slot cyc hit0 rec
      (by omega) (by omega) (percepts t)
    have hF : (!cyc && decide (slot = 0) && decide (step = 2 ^ b - 2)) = false := by
      rcases hC with hCT | hSPos
      · simp [hCT]
      · have hZ : decide (slot = 0) = false := decide_eq_false (by omega)
        simp [hZ]
    exact hNext.trans (by rw [hF]; rfl)

private theorem windowLoophole_nextMem_named {iface : PolyInterface} {obsCount : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Fin obsCount → Bool) (hitIdx : Fin obsCount)
    (b : Nat) (hb : 2 ≤ b) (m : Fin (cBits b + 2) → Bool) (p : PolyPercept iface) :
    let m' : Fin (cBits b + 2) → Bool :=
      (((windowLoopholeStoredCode two hitIdx b hb).toCostedPolyAgent read).agent.act m p).2
    (fun i : Fin (cBits b) => m' ⟨i.val, by omega⟩) =
      windowClockAdvance b (fun i : Fin (cBits b) => m ⟨i.val, by omega⟩) ∧
    m' ⟨cBits b + 1, by omega⟩ = read p hitIdx := by
  dsimp only
  have hDec := windowMem_eq_of_decode b m
  have hNext := windowLoopholeStoredCode_nextMem two read hitIdx b hb
    (windowStepOf b m) (windowSlotOf b m)
    (m ⟨2 * b, by unfold cBits; omega⟩) (m ⟨cBits b, by omega⟩) (m ⟨cBits b + 1, by omega⟩)
    (decodeBitsAux_lt b _) (decodeBitsAux_lt b _) p
  rw [← hDec] at hNext
  rw [hNext]
  constructor
  · funext a
    unfold windowMem clockMemWith windowClockAdvance windowStepOf windowSlotOf
    have hLt := a.isLt
    unfold cBits at hLt
    by_cases h1 : a.val < b
    · simp [h1]
    · by_cases h2 : a.val < 2 * b
      · simp [h1, h2]
      · have h3 : a.val = 2 * b := by omega
        simp [h3]
  · unfold windowMem clockMemWith cBits
    have h1 : ¬ 2 * b + 1 + 1 < b := by omega
    have h2 : ¬ 2 * b + 1 + 1 < 2 * b := by omega
    have h3 : ¬ 2 * b + 1 + 1 = 2 * b := by omega
    simp [h1, h2, h3]

theorem windowLoophole_declaredWindowFrozen {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    DeclaredWindowFrozenOnClass (campaignClass (hitCodeDoors quiet hit w) w w)
      ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
        hb).toCostedPolyAgent read).toKernel.agent (w + 1) 1 := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  let Named := (Fin (cBits b) → Bool) × Bool
  let law : Named → Bool → Features.Percept fixed → Named :=
    fun n _ p => (windowClockAdvance b n.1, read (PolyPercept.ofFixed p) hitIdx)
  let keeps : KeepsOnly W Bool Named law :=
    { learned := fun (m : Fin (cBits b + 2) → Bool) => m ⟨cBits b, by omega⟩
      named := fun (m : Fin (cBits b + 2) → Bool) =>
        (fun i => m ⟨i.val, by omega⟩, m ⟨cBits b + 1, by omega⟩)
      isSealed := fun (m₁ m₂ : Fin (cBits b + 2) → Bool) hEq => by
        funext a
        have hL : m₁ ⟨cBits b, by omega⟩ = m₂ ⟨cBits b, by omega⟩ := congrArg Prod.fst hEq
        have hN := congrArg Prod.snd hEq
        have hClk := congrArg Prod.fst hN
        have hRec := congrArg Prod.snd hN
        by_cases h1 : a.val < cBits b
        · exact congrFun hClk ⟨a.val, h1⟩
        · by_cases h2 : a.val = cBits b
          · have hFin : a = ⟨cBits b, by omega⟩ := Fin.ext h2
            rw [hFin]; exact hL
          · have hFin : a = ⟨cBits b + 1, by omega⟩ :=
              Fin.ext (by dsimp only; have hLt : a.val < cBits b + 2 := a.isLt; omega)
            rw [hFin]; exact hRec
      lawful := fun (m : Fin (cBits b + 2) → Bool) p => by
        obtain ⟨hClk, hRec⟩ := windowLoophole_nextMem_named (iface := PolyInterface.ofFixed fixed)
          two read hitIdx b hb m (PolyPercept.ofFixed p)
        exact Prod.ext hClk hRec }
  refine ⟨Bool, Named, law, keeps, ?_, ?_, ?_⟩
  · exact ⟨fun _ => false, fun _ => true, Bool.false_ne_true⟩
  · intro l n0 first second later hAgree
    have hClkEq : ∀ t, (auxDriven law l n0 first t).1 = (auxDriven law l n0 second t).1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg (windowClockAdvance b) ih
    cases later with
    | zero => rfl
    | succ k =>
      refine Prod.ext (hClkEq (k + 1)) ?_
      have hPk : first k = second k := hAgree k (Nat.lt_succ_self k) le_rfl
      change read (PolyPercept.ofFixed (first k)) hitIdx =
        read (PolyPercept.ofFixed (second k)) hitIdx
      rw [hPk]
  · intro f
    obtain ⟨rec0, hCut⟩ := (windowLoophole_campaign_trace two read hitIdx quiet hit hQuiet hHit
      b hb f).1 ⟨1, by omega⟩
    have hTimeEq : campaignTime w w 0 ⟨1, by omega⟩ = w + 1 := by unfold campaignTime; simp
    rw [hTimeEq] at hCut
    simp only [Nat.one_ne_zero, ↓reduceIte] at hCut
    intro percepts later
    dsimp only [campaignClass]
    rw [hCut]
    have hDrEq : Kernel.driven (W.resume (windowMem b 0 1 false (decide ((f 0).val = 0)) rec0))
        percepts later =
        PolyKernel.driven
          (((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
            hb).toCostedPolyAgent read).agent.resume
            (windowMem b 0 1 false (decide ((f 0).val = 0)) rec0))
          (fun t => PolyPercept.ofFixed (percepts t)) later := by
      induction later with
      | zero => rfl
      | succ t ih =>
        change (W.act _ (percepts t)).2 = _
        rw [ih]
        rfl
    rw [hDrEq]
    obtain ⟨step, slot, cyc, rec, _, _, _, hEq⟩ :=
      windowLoophole_driven_inv (iface := PolyInterface.ofFixed fixed) two read hitIdx b hb
        (decide ((f 0).val = 0)) rec0 (fun t => PolyPercept.ofFixed (percepts t)) later
    rw [hEq]
    change windowMem b step slot cyc (decide ((f 0).val = 0)) rec ⟨cBits b, by omega⟩ =
      windowMem b 0 1 false (decide ((f 0).val = 0)) rec0 ⟨cBits b, by omega⟩
    unfold windowMem clockMemWith cBits
    have h1 : ¬ 2 * b + 1 < b := by omega
    have h2 : ¬ 2 * b + 1 < 2 * b := by omega
    simp [h1, h2]

theorem windowLoophole_polyDeclaredWindowFrozen {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    PolyDeclaredWindowFrozenOnClass
      (PolyWorldClass.ofKernel (campaignClass (hitCodeDoors quiet hit w) w w))
      ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
        hb).toCostedPolyAgent read).agent (w + 1) 1 := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let PA := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).agent
  let part : MemoryPartition PA.Memory :=
    { Learned := Bool
      Credit := Unit
      Pending := Unit
      Auxiliary := (Fin (cBits b) → Bool) × Bool
      learned := fun (m : Fin (cBits b + 2) → Bool) => m ⟨cBits b, by omega⟩
      credit := fun _ => ()
      pending := fun _ => ()
      auxiliary := fun (m : Fin (cBits b + 2) → Bool) =>
        (fun i => m ⟨i.val, by omega⟩, m ⟨cBits b + 1, by omega⟩)
      sealed := fun (m₁ m₂ : Fin (cBits b + 2) → Bool) hL _ _ hA => by
        funext a
        have hClk := congrArg Prod.fst hA
        have hRec := congrArg Prod.snd hA
        by_cases h1 : a.val < cBits b
        · exact congrFun hClk ⟨a.val, h1⟩
        · by_cases h2 : a.val = cBits b
          · have hFin : a = ⟨cBits b, by omega⟩ := Fin.ext h2
            rw [hFin]; exact hL
          · have hFin : a = ⟨cBits b + 1, by omega⟩ :=
              Fin.ext (by dsimp only; have hLt : a.val < cBits b + 2 := a.isLt; omega)
            rw [hFin]; exact hRec }
  let law : (part.Credit × part.Pending × part.Auxiliary) → part.Learned →
      PolyPercept (PolyInterface.ofFixed fixed) → (part.Credit × part.Pending × part.Auxiliary) :=
    fun r _ p => ((), (), (windowClockAdvance b r.2.2.1, read p hitIdx))
  refine ⟨part, law, ⟨fun _ => false, fun _ => true, Bool.false_ne_true⟩, ?_, ?_, ?_⟩
  · intro (m : Fin (cBits b + 2) → Bool) p
    obtain ⟨hClk, hRec⟩ := windowLoophole_nextMem_named (iface := PolyInterface.ofFixed fixed)
      two read hitIdx b hb m p
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext hClk hRec))
  · intro l r0 first second later hAgree
    have hClkEq : ∀ t, (polyAuxDriven law l r0 first t).2.2.1 =
        (polyAuxDriven law l r0 second t).2.2.1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg (windowClockAdvance b) ih
    cases later with
    | zero => rfl
    | succ k =>
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (hClkEq (k + 1)) ?_))
      have hPk : first k = second k := hAgree k (Nat.lt_succ_self k) le_rfl
      change read (first k) hitIdx = read (second k) hitIdx
      rw [hPk]
  · intro f
    have hMemEq : PolyKernel.memoryAt
        ((PolyWorldClass.ofKernel (campaignClass (hitCodeDoors quiet hit w) w w)).world f) PA
        ((PolyWorldClass.ofKernel (campaignClass (hitCodeDoors quiet hit w) w w)).start f) (w + 1) =
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) PA.toKernel
          (campaignStart (hitCodeDoors quiet hit w) w w f) (w + 1) :=
      congrArg Prod.snd (loop_ofKernel_toKernel _ PA _ (w + 1))
    obtain ⟨rec0, hCut⟩ := (windowLoophole_campaign_trace two read hitIdx quiet hit hQuiet hHit
      b hb f).1 ⟨1, by omega⟩
    have hTimeEq : campaignTime w w 0 ⟨1, by omega⟩ = w + 1 := by unfold campaignTime; simp
    rw [hTimeEq] at hCut
    simp only [Nat.one_ne_zero, ↓reduceIte] at hCut
    intro percepts later
    change Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f) PA.toKernel
        (campaignStart (hitCodeDoors quiet hit w) w w f) (w + 1) = _ at hCut
    rw [hMemEq, hCut]
    obtain ⟨step, slot, cyc, rec, _, _, _, hEq⟩ :=
      windowLoophole_driven_inv (iface := PolyInterface.ofFixed fixed) two read hitIdx b hb
        (decide ((f 0).val = 0)) rec0 percepts later
    rw [hEq]
    change windowMem b step slot cyc (decide ((f 0).val = 0)) rec ⟨cBits b, by omega⟩ =
      windowMem b 0 1 false (decide ((f 0).val = 0)) rec0 ⟨cBits b, by omega⟩
    unfold windowMem clockMemWith cBits
    have h1 : ¬ 2 * b + 1 < b := by omega
    have h2 : ¬ 2 * b + 1 < 2 * b := by omega
    simp [h1, h2]

theorem windowLoophole_not_freezesOnClass {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    ¬ FreezesOnClass (campaignClass (hitCodeDoors quiet hit w) w w) W (w + 1) ∧
    ¬ ExperienceFree W := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hNotFroz : ¬ FreezesOnClass (campaignClass (hitCodeDoors quiet hit w) w w) W (w + 1) := by
    intro hFroz
    let f0 : Fin (w + 1) → Fin (2 ^ w) := fun _ => ⟨0, Nat.pow_pos (by decide)⟩
    obtain ⟨advance, hLaw⟩ := hFroz f0
    have hEq := (hLaw 0 quiet).trans (hLaw 0 hit).symm
    let m0 : Fin (cBits b + 2) → Bool :=
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit w) w w f0) W
        (campaignStart (hitCodeDoors quiet hit w) w w f0) (w + 1)
    let iRec : Fin (cBits b + 2) := ⟨cBits b + 1, by omega⟩
    have hBit :
        (((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
          hb).toCostedPolyAgent read).agent.act m0 (PolyPercept.ofFixed quiet)).2 iRec =
        (((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
          hb).toCostedPolyAgent read).agent.act m0 (PolyPercept.ofFixed hit)).2 iRec :=
      congrFun hEq iRec
    have hQ := (windowLoophole_nextMem_named (iface := PolyInterface.ofFixed fixed) two read
      hitIdx b hb m0 (PolyPercept.ofFixed quiet)).2
    have hH := (windowLoophole_nextMem_named (iface := PolyInterface.ofFixed fixed) two read
      hitIdx b hb m0 (PolyPercept.ofFixed hit)).2
    rw [hQ, hH, hQuiet, hHit] at hBit
    exact Bool.false_ne_true hBit
  exact ⟨hNotFroz, fun hFree => hNotFroz (hFree.freezesOnClass _ (w + 1))⟩

theorem windowLoophole_action_visible_post_cutoff {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    ∃ (f g : Fin (w + 1) → Fin (2 ^ w)) (tPost : Nat),
      w + 1 ≤ tPost ∧
      tPost < 2 * (w + 1) * (w + 1) ∧
      (∀ t, t ≤ w + 1 →
        Kernel.loop (campaign (hitCodeDoors quiet hit w) w w f) W
            (campaignStart (hitCodeDoors quiet hit w) w w f) t =
          Kernel.loop (campaign (hitCodeDoors quiet hit w) w w g) W
            (campaignStart (hitCodeDoors quiet hit w) w w g) t) ∧
      Kernel.actionAt (campaign (hitCodeDoors quiet hit w) w w f) W
          (campaignStart (hitCodeDoors quiet hit w) w w f) tPost ≠
        Kernel.actionAt (campaign (hitCodeDoors quiet hit w) w w g) W
          (campaignStart (hitCodeDoors quiet hit w) w w g) tPost := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hWGe2 : 2 ≤ w := by omega
  let f : Fin (w + 1) → Fin (2 ^ w) :=
    fun j => if j.val = 1 then firstBitCode w true else firstBitCode w false
  let g : Fin (w + 1) → Fin (2 ^ w) := fun _ => firstBitCode w false
  let tPost := campaignTime w w 1 ⟨2, by omega⟩
  refine ⟨f, g, tPost, ?_, ?_, ?_, ?_⟩
  · unfold tPost campaignTime
    have h1 : 1 * (w + 1) ≤ (1 * (w + 1) + 2) * (w + 1) :=
      Nat.mul_le_mul_right (w + 1) (by omega)
    exact (Nat.le_of_eq (Nat.one_mul (w + 1)).symm).trans h1
  · unfold tPost campaignTime
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · intro t ht
    have hF0 : f 0 = g 0 := rfl
    by_cases hLt : t ≤ w
    · have hLF := campaign_loop (family := hitCodeDoors quiet hit w) (length := w) (slots := w)
        (assignment := f) W 0 t hLt
      have hLG := campaign_loop (family := hitCodeDoors quiet hit w) (length := w) (slots := w)
        (assignment := g) W 0 t hLt
      change Kernel.loop (campaign (hitCodeDoors quiet hit w) w w f) W
          (slotStart (hitCodeDoors quiet hit w) w w f 0) t =
        Kernel.loop (campaign (hitCodeDoors quiet hit w) w w g) W
          (slotStart (hitCodeDoors quiet hit w) w w g 0) t
      rw [hLF, hLG, hF0]
      rfl
    · have hEq : t = w + 1 := by omega
      subst hEq
      have hRetF := campaign_return (family := hitCodeDoors quiet hit w) (length := w)
        (slots := w) (assignment := f) W 0 W.initial
      have hRetG := campaign_return (family := hitCodeDoors quiet hit w) (length := w)
        (slots := w) (assignment := g) W 0 W.initial
      change Kernel.loop (campaign (hitCodeDoors quiet hit w) w w f) (W.resume W.initial)
          (slotStart (hitCodeDoors quiet hit w) w w f 0) (w + 1) =
        Kernel.loop (campaign (hitCodeDoors quiet hit w) w w g) (W.resume W.initial)
          (slotStart (hitCodeDoors quiet hit w) w w g 0) (w + 1)
      rw [hRetF, hRetG]
      unfold slotStart hitCodeDoors
      dsimp only
      rw [hF0]
      rfl
  · have hHit10 : ∀ h : Fin (w + 1) → Fin (2 ^ w), h 0 = firstBitCode w false →
        hitSlotHit quiet hit w w W h 1 0 = true := by
      intro h hH0
      have hM := (windowLoophole_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb h).2 0
      simp only [Fin.val_zero, ↓reduceDIte] at hM
      have hCode : hitSlotCode quiet hit w w W h 1 0 = firstBitCode w false := by
        apply Fin.ext
        unfold hitSlotCode hitCodeOf
        rw [hM]
        have hL := windowLoophole_slot_loop two read hitIdx quiet hit hQuiet b hb 0 (by omega) true
          (decide ((h 0).val = 0)) (hitSlotHit quiet hit w w W h 0 ⟨w, by omega⟩) (h 0) w le_rfl
        have hSt : (Kernel.stateAt (hitCodeWorld quiet hit w (h 0))
            (W.resume (windowMem b 0 0 true (decide ((h 0).val = 0))
              (hitSlotHit quiet hit w w W h 0 ⟨w, by omega⟩))) (0, 0) w).2 = 0 := by
          unfold Kernel.stateAt
          rw [hL]
          simp [hH0, firstBitCode]
        dsimp only
        rw [hSt, Nat.zero_mod]
        simp [firstBitCode]
      unfold hitSlotHit
      rw [hCode, hH0]
      exact decide_eq_true rfl
    have hCode11 : ∀ h : Fin (w + 1) → Fin (2 ^ w), h 0 = firstBitCode w false →
        hitSlotCode quiet hit w w W h 1 ⟨1, by omega⟩ = firstBitCode w true := by
      intro h hH0
      have hM := (windowLoophole_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb h).2
        ⟨1, by omega⟩
      unfold hitSlotCode hitCodeOf
      rw [hM]
      have hRecT : (if h0 : (1 : Nat) = 0 then hitSlotHit quiet hit w w W h 0 ⟨w, by omega⟩
          else hitSlotHit quiet hit w w W h 1 ⟨1 - 1, by omega⟩) = true := by
        simpa using hHit10 h hH0
      have hL := windowLoophole_slot_loop two read hitIdx quiet hit hQuiet b hb 1 (by omega) true
        (decide ((h 0).val = 0))
        (if h0 : (1 : Nat) = 0 then hitSlotHit quiet hit w w W h 0 ⟨w, by omega⟩
          else hitSlotHit quiet hit w w W h 1 ⟨1 - 1, by omega⟩)
        (h ⟨1, by omega⟩) w le_rfl
      have hSt : Kernel.stateAt (hitCodeWorld quiet hit w (h ⟨1, by omega⟩)) _ (0, 0) w =
          (w, 1) :=
        (congrArg Prod.fst hL).trans (by
          rw [hRecT]
          simp [show w ≠ 0 by omega])
      rw [hSt]
      have hLt : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
      exact Fin.ext (by simp [show w ≠ 0 by omega, firstBitCode, Nat.mod_eq_of_lt hLt])
    have hHit11F : hitSlotHit quiet hit w w W f 1 ⟨1, by omega⟩ = true := by
      unfold hitSlotHit
      rw [hCode11 f rfl]
      exact decide_eq_true (by simp [f])
    have hHit11G : hitSlotHit quiet hit w w W g 1 ⟨1, by omega⟩ = false := by
      unfold hitSlotHit
      rw [hCode11 g rfl]
      exact decide_eq_false (firstBitCode_ne w (by omega)).symm
    have hActAt : ∀ h : Fin (w + 1) → Fin (2 ^ w),
        Kernel.actionAt (campaign (hitCodeDoors quiet hit w) w w h) W
            (campaignStart (hitCodeDoors quiet hit w) w w h) tPost =
          workBitAct (iface := PolyInterface.ofFixed fixed) two
            (hitSlotHit quiet hit w w W h 1 ⟨1, by omega⟩) := by
      intro h
      unfold Kernel.actionAt
      have hMem := (windowLoophole_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb h).2
        ⟨2, by omega⟩
      simp only [show (2 : Nat) ≠ 0 by omega, ↓reduceDIte] at hMem
      have hPer : Kernel.perceptAt (campaign (hitCodeDoors quiet hit w) w w h) W
          (campaignStart (hitCodeDoors quiet hit w) w w h) tPost = quiet := by
        simpa [tPost] using hit_campaign_slot_percept_lt quiet hit w w h W 1 ⟨2, by omega⟩ 0
          (by omega)
      rw [hMem, hPer]
      have hStep := windowLoopholeStoredCode_step (iface := PolyInterface.ofFixed fixed) two read
        hitIdx b hb 0 2 true (decide ((h 0).val = 0))
        (hitSlotHit quiet hit w w W h 1 ⟨1, by omega⟩)
        (by omega) (by omega) (PolyPercept.ofFixed quiet) rfl
      exact (congrArg Prod.fst hStep).trans (by simp)
    rw [hActAt f, hActAt g, hHit11F, hHit11G]
    intro hEq
    have hV := congrArg Fin.val hEq
    simp [workBitAct] at hV

theorem windowLoophole_classStreamSum_from_slot1 {fixed : Features.Interface} {obsCount : Nat}
    (two : 2 ≤ fixed.actions.word.toNat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (hitIdx : Fin obsCount) (quiet hit : Features.Percept fixed)
    (hQuiet : read (PolyPercept.ofFixed quiet) hitIdx = false)
    (hHit : read (PolyPercept.ofFixed hit) hitIdx = true)
    (b : Nat) (hb : 2 ≤ b) :
    let w := 2 ^ b - 2
    let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
    let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
      hb).toCostedPolyAgent read).toKernel.agent
    classStreamSum (campaignClass (hitCodeDoors quiet hit w) w w)
        (hitAllAssignments w w) (hitPay isHit) W (w + 1) (2 * (w + 1) * (w + 1)) =
      2 * ((w + 1 : Nat) : ℚ) * (((2 ^ w : Nat) : ℚ) ^ w) := by
  have hPowGe : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  dsimp only
  let w := 2 ^ b - 2
  let isHit : Features.Percept fixed → Bool := fun p => read (PolyPercept.ofFixed p) hitIdx
  let W := ((windowLoopholeStoredCode (iface := PolyInterface.ofFixed fixed) two hitIdx b
    hb).toCostedPolyAgent read).toKernel.agent
  have hWPos : 1 ≤ w := by omega
  rw [hit_classStreamSum_all_from_slot1_eq quiet hit isHit hQuiet hHit w w W,
    hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit w w W]
  have hS0Code : ∀ f : Fin (w + 1) → Fin (2 ^ w),
      hitSlotCode quiet hit w w W f 1 0 =
        if decide ((f 0).val = 0) then firstBitCode w false else firstBitCode w true := by
    intro f
    have hM := (windowLoophole_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb f).2 0
    simp only [Fin.val_zero, ↓reduceDIte] at hM
    unfold hitSlotCode hitCodeOf
    rw [hM]
    let rec0 := hitSlotHit quiet hit w w W f 0 ⟨w, by omega⟩
    have hL := windowLoophole_slot_loop two read hitIdx quiet hit hQuiet b hb 0 (by omega) true
      (decide ((f 0).val = 0)) rec0 (f 0) w le_rfl
    have hSt : (Kernel.stateAt (hitCodeWorld quiet hit w (f 0))
        (W.resume (windowMem b 0 0 true (decide ((f 0).val = 0)) rec0)) (0, 0) w).2 =
        if (true && decide (0 = 0) && !decide ((f 0).val = 0)) ||
            (true && !decide (0 = 0) && rec0) then (if w = 0 then 0 else 1) else 0 := by
      unfold Kernel.stateAt; rw [hL]
    apply Fin.ext
    dsimp only
    rw [hSt]
    cases hF0 : decide ((f 0).val = 0)
    · have hLt : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
      simp [show w ≠ 0 by omega, firstBitCode, Nat.mod_eq_of_lt hLt]
    · simp [firstBitCode]
  have hSNzCode : ∀ (f : Fin (w + 1) → Fin (2 ^ w)) (s : Fin (w + 1)) (hsNz : s ≠ 0),
      hitSlotCode quiet hit w w W f 1 s =
        firstBitCode w (hitSlotHit quiet hit w w W f 1 ⟨s.val - 1, by omega⟩) := by
    intro f s hsNz
    have hSNzVal : s.val ≠ 0 := fun h => hsNz (Fin.ext h)
    have hM := (windowLoophole_campaign_trace two read hitIdx quiet hit hQuiet hHit b hb f).2 s
    unfold hitSlotCode hitCodeOf
    rw [hM]
    let recS := if h0 : s.val = 0 then hitSlotHit quiet hit w w W f 0 ⟨w, by omega⟩
      else hitSlotHit quiet hit w w W f 1 ⟨s.val - 1, by omega⟩
    have hL := windowLoophole_slot_loop two read hitIdx quiet hit hQuiet b hb s.val (by omega) true
      (decide ((f 0).val = 0)) recS (f s) w le_rfl
    have hSt : (Kernel.stateAt (hitCodeWorld quiet hit w (f s))
        (W.resume (windowMem b 0 s.val true (decide ((f 0).val = 0)) recS)) (0, 0) w).2 =
        if (true && decide (s.val = 0) && !decide ((f 0).val = 0)) ||
            (true && !decide (s.val = 0) && recS) then (if w = 0 then 0 else 1) else 0 := by
      unfold Kernel.stateAt; rw [hL]
    apply Fin.ext
    dsimp only
    rw [hSt]
    have hRecEq : recS = hitSlotHit quiet hit w w W f 1 ⟨s.val - 1, by omega⟩ := by
      dsimp only [recS]; exact dite_eq_right hSNzVal
    rw [hRecEq]
    simp only [hSNzVal, decide_false, Bool.and_false, Bool.false_and, Bool.not_false,
      Bool.true_and, Bool.false_or]
    cases hitSlotHit quiet hit w w W f 1 ⟨s.val - 1, by omega⟩
    · simp [firstBitCode]
    · have hLt : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
      simp [show w ≠ 0 by omega, firstBitCode, Nat.mod_eq_of_lt hLt]
  have hHitDepPre : ∀ (f g : Fin (w + 1) → Fin (2 ^ w)) (k : Nat) (hk : k < w + 1),
      (∀ j : Fin (w + 1), j.val ≤ k → f j = g j) →
      hitSlotHit quiet hit w w W f 1 ⟨k, hk⟩ = hitSlotHit quiet hit w w W g 1 ⟨k, hk⟩ := by
    intro f g k
    induction k with
    | zero =>
      intro hk hPre
      have h0Fin : (⟨0, hk⟩ : Fin (w + 1)) = 0 := Fin.ext rfl
      have h0 : f 0 = g 0 := hPre 0 (Nat.le_refl 0)
      rw [h0Fin]
      unfold hitSlotHit
      rw [hS0Code f, hS0Code g, h0]
    | succ k ih =>
      intro hk hPre
      have hPrev := ih (by omega) fun j hj => hPre j (by omega)
      have hNe : (⟨k + 1, hk⟩ : Fin (w + 1)) ≠ 0 := fun h => by
        have hV := congrArg Fin.val h; simp only [Fin.val_zero] at hV; omega
      unfold hitSlotHit
      rw [hSNzCode f ⟨k + 1, hk⟩ hNe, hSNzCode g ⟨k + 1, hk⟩ hNe,
        hPre ⟨k + 1, hk⟩ le_rfl]
      have hEq : hitSlotHit quiet hit w w W f 1 ⟨k, by omega⟩ =
          hitSlotHit quiet hit w w W g 1 ⟨k, by omega⟩ := hPrev
      simp only [Nat.add_sub_cancel, hEq]
  have hS0 : (∑ f : Fin (w + 1) → Fin (2 ^ w),
      ((if hitSlotHit quiet hit w w W f 0 0 then (1 : ℚ) else 0) +
        (if hitSlotHit quiet hit w w W f 1 0 then (1 : ℚ) else 0))) =
      3 * (((2 ^ w : Nat) : ℚ) ^ w) := by
    rw [Finset.sum_add_distrib, parity_cycle0_slot_sum quiet hit w w W 0]
    have hC1 : (∑ f : Fin (w + 1) → Fin (2 ^ w),
        if hitSlotHit quiet hit w w W f 1 0 then (1 : ℚ) else 0) =
        2 * (((2 ^ w : Nat) : ℚ) ^ w) := by
      rw [sum_assign_split (2 ^ w) w 0]
      calc (∑ rest : {j : Fin (w + 1) // j ≠ 0} → Fin (2 ^ w),
            ∑ x : Fin (2 ^ w),
              if hitSlotHit quiet hit w w W
                  ((hitSlotSplitEquiv (2 ^ w) w 0).symm (x, rest)) 1 0
              then (1 : ℚ) else 0)
          = ∑ _rest : {j : Fin (w + 1) // j ≠ 0} → Fin (2 ^ w), (2 : ℚ) := by
              refine Finset.sum_congr rfl fun rest _ => ?_
              have hEq : ∀ x : Fin (2 ^ w),
                  (if hitSlotHit quiet hit w w W
                      ((hitSlotSplitEquiv (2 ^ w) w 0).symm (x, rest)) 1 0
                    then (1 : ℚ) else 0) =
                  if decide ((if decide (x.val = 0) then firstBitCode w false
                    else firstBitCode w true) = x) then (1 : ℚ) else 0 := by
                intro x
                unfold hitSlotHit
                rw [hS0Code, splitEquiv_symm_self]
              simp_rw [hEq]
              exact firstBitCode_two_sum w hWPos
        _ = 2 * (((2 ^ w : Nat) : ℚ) ^ w) := sum_rest_const (2 ^ w) w 0 2
    rw [hC1]
    have h1 : (((2 ^ w : Nat) : ℚ) ^ w) + 2 * (((2 ^ w : Nat) : ℚ) ^ w) =
        (1 + 2) * (((2 ^ w : Nat) : ℚ) ^ w) := by rw [add_mul, one_mul]
    rw [h1, rat_one_add_two]
  have hSNz : ∀ s : Fin (w + 1), s ≠ 0 →
      (∑ f : Fin (w + 1) → Fin (2 ^ w),
        ((if hitSlotHit quiet hit w w W f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit w w W f 1 s then (1 : ℚ) else 0))) =
      2 * (((2 ^ w : Nat) : ℚ) ^ w) := by
    intro s hsNz
    rw [Finset.sum_add_distrib, parity_cycle0_slot_sum quiet hit w w W s]
    have hC1 : (∑ f : Fin (w + 1) → Fin (2 ^ w),
        if hitSlotHit quiet hit w w W f 1 s then (1 : ℚ) else 0) =
        (((2 ^ w : Nat) : ℚ) ^ w) := by
      rw [sum_assign_split (2 ^ w) w s]
      calc (∑ rest : {j : Fin (w + 1) // j ≠ s} → Fin (2 ^ w),
            ∑ x : Fin (2 ^ w),
              if hitSlotHit quiet hit w w W
                  ((hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0)
          = ∑ _rest : {j : Fin (w + 1) // j ≠ s} → Fin (2 ^ w), (1 : ℚ) := by
              refine Finset.sum_congr rfl fun rest _ => ?_
              let x0 : Fin (2 ^ w) := ⟨0, Nat.pow_pos (by decide)⟩
              let f0 := (hitSlotSplitEquiv (2 ^ w) w s).symm (x0, rest)
              let c0 := firstBitCode w (hitSlotHit quiet hit w w W f0 1 ⟨s.val - 1, by omega⟩)
              have hEq : ∀ x : Fin (2 ^ w),
                  (if hitSlotHit quiet hit w w W
                      ((hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)) 1 s
                    then (1 : ℚ) else 0) =
                  if x = c0 then (1 : ℚ) else 0 := by
                intro x
                have hPrevEq := hHitDepPre
                  ((hitSlotSplitEquiv (2 ^ w) w s).symm (x, rest)) f0 (s.val - 1) (by omega)
                  fun j hj => by
                    have hSNzVal : s.val ≠ 0 := fun h => hsNz (Fin.ext h)
                    have hNe : j ≠ s := fun h => by subst h; omega
                    dsimp only [f0]
                    rw [splitEquiv_symm_ne _ _ _ _ _ hNe, splitEquiv_symm_ne _ _ _ _ _ hNe]
                unfold hitSlotHit
                rw [hSNzCode _ s hsNz, hPrevEq, splitEquiv_symm_self]
                by_cases hx : x = c0
                · subst hx; simp [c0]
                · have hNe : c0 ≠ x := fun h => hx h.symm
                  simp [c0, hx, hNe]
              simp_rw [hEq]
              simp
        _ = (((2 ^ w : Nat) : ℚ) ^ w) := by rw [sum_rest_const (2 ^ w) w s 1, one_mul]
    rw [hC1, two_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (w + 1))), hS0]
  have hRest : (∑ s ∈ Finset.univ.erase (0 : Fin (w + 1)),
      ∑ f : Fin (w + 1) → Fin (2 ^ w),
        ((if hitSlotHit quiet hit w w W f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit w w W f 1 s then (1 : ℚ) else 0))) =
      ((w : Nat) : ℚ) * (2 * (((2 ^ w : Nat) : ℚ) ^ w)) := by
    rw [Finset.sum_congr rfl fun s hs => hSNz s (Finset.mem_erase.mp hs).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hRest]
  exact rat_three_add_sub w (((2 ^ w : Nat) : ℚ) ^ w)

end AcornVerif.PolyWorkMemoryLoophole
