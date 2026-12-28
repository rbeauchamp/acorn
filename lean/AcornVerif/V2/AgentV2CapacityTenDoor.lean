module

public import AcornVerif.V2.AgentV2CapacityPerceivingStream
public import AcornVerif.V2.AgentV2CapacityTenDoorCore

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityTenDoor

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.V2.Agent
open AcornVerif.CurrentArithmetic
open AcornVerif.Intent.WorldInterface AcornVerif.Intent.Postcondition
open AcornVerif.Intent.BigClass AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2CapacityMemory AcornVerif.V2.AgentV2CapacityPerceivingStream
open AcornVerif.V2.AgentV2CapacityTenDoorCore

def tenDoorSeed : UInt64 := 0

theorem tenDoorSeed_noExplore2 :
    (Rng.advance 4 (csluSeedToRng tenDoorSeed)).nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps
        (Config.forWire tenDoorWireInterface).epsilon)) = false := by
  rw [cfgForWire_epsilon]
  have hAd : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
    unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
  rw [hAd]
  exact csluSeed0_noExplore2

private theorem q_two_1_sub_10 : (2 : ℚ) * (1 : Nat) - (10 : Nat) = -8 := by decide +kernel
private theorem q_two_2_sub_10 : (2 : ℚ) * (2 : Nat) - (10 : Nat) = -6 := by decide +kernel
private theorem q_neg8_add_neg8 : (-8 : ℚ) + -8 = -16 := by decide +kernel
private theorem q_neg8_add_neg6 : (-8 : ℚ) + -6 = -14 := by decide +kernel

private theorem list_filter_unique_eq {α : Type} (p : α → Bool) (a : α) :
    ∀ (xs : List α), xs.Nodup → a ∈ xs → p a = true →
      (∀ b ∈ xs, b ≠ a → p b = false) → xs.filter p = [a]
  | [], _, hIn, _, _ => nomatch hIn
  | x :: rest, hNd, hIn, hPa, hOther => by
    obtain ⟨hNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
    by_cases hEq : x = a
    · subst hEq
      have hRest : rest.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hNe : b ≠ x := fun h => hNotIn (h ▸ hb)
        rw [hOther b (List.mem_cons_of_mem x hb) hNe]; decide
      simp only [List.filter_cons, hPa, ↓reduceIte, hRest]
    · have hInRest : a ∈ rest := by
        rcases List.mem_cons.mp hIn with rfl | hr
        · exact absurd rfl hEq
        · exact hr
      simp only [List.filter_cons, hOther x List.mem_cons_self hEq,
        Bool.false_eq_true, ↓reduceIte]
      exact list_filter_unique_eq p a rest hRestNd hInRest hPa
        (fun b hb => hOther b (List.mem_cons_of_mem x hb))

def tenDoorA0Of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : Fin 10 :=
  (factory.step tenDoorWireInterface
    (factory.init tenDoorWireInterface tenDoorSeed)
    (AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero)).1

def tenDoorA0 : Fin 10 := tenDoorA0Of v2WireFactory

def tenDoorA2Of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : Fin 10 :=
  let m0 := factory.init tenDoorWireInterface tenDoorSeed
  let p0 := AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero
  let step0 := factory.step tenDoorWireInterface m0 p0
  let p1 := AgentV2CapacityMemory.tenDoorPolyPercept Binary32.one.negate
  let step1 := factory.step tenDoorWireInterface step0.2 p1
  (factory.step tenDoorWireInterface step1.2 p0).1

def tenDoorA2 : Fin 10 := tenDoorA2Of v2WireFactory

private theorem tenDoorA2Of_eq_nested {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) :
    tenDoorA2Of factory =
      (factory.step tenDoorWireInterface
        (factory.step tenDoorWireInterface
          (factory.step tenDoorWireInterface
            (factory.init tenDoorWireInterface tenDoorSeed)
            (AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero)).2
          (AgentV2CapacityMemory.tenDoorPolyPercept Binary32.one.negate)).2
        (AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero)).1 := rfl

private theorem tenDoorA2Of_false_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) :
    (let m0 := factory.init tenDoorWireInterface tenDoorSeed
     let p0 := AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero
     let step0 := factory.step tenDoorWireInterface m0 p0
     let p1 := AgentV2CapacityMemory.tenDoorPolyPercept
       (if false then Binary32.one else Binary32.one.negate)
     let step1 := factory.step tenDoorWireInterface step0.2 p1
     (factory.step tenDoorWireInterface step1.2 p0).1) =
      if false then
        (factory.step tenDoorWireInterface
          (factory.init tenDoorWireInterface tenDoorSeed)
          (AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero)).1
      else tenDoorA2Of factory := rfl

private theorem tenDoorA0Of_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) :
    tenDoorA0Of factory =
      (factory.step tenDoorWireInterface
        (factory.init tenDoorWireInterface tenDoorSeed)
        (AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero)).1 := rfl

private theorem tenDoor_select_not_worst
    (vals : Vector Binary32 tenDoorPolyInterface.maxActions.word.toNat) (a0 : Fin 10)
    (hOther : ∀ b : Fin 10, b ≠ a0 →
      (vals.get b).Finite ∧ |numerical32 (vals.get b)| ≤ 11 / 1000)
    (hA0F : (vals.get a0).Finite)
    (hA0E : |numerical32 (vals.get a0) - -(1 / 16)| ≤ 11 / 1000) :
    (selectActionRawCosted (w := tenDoorWireInterface) defaultR2A2CapOps
      (Config.forWire tenDoorWireInterface) vals.toArray
      (ActionMask.all tenDoorPolyInterface.maxActions)
      (Rng.advance 4 (csluSeedToRng tenDoorSeed))).val.1 ≠ a0 := by
  have hGet : ∀ (a : Fin 10), getB32 vals.toArray a.val = vals.get a := fun a => by
    unfold getB32
    have hSz : a.val < vals.toArray.size := by rw [Vector.size_toArray]; exact a.isLt
    rw [dite_eq_left hSz]; rfl
  have hA0' := abs_le.mp hA0E
  refine selectActionRaw_picks_not_worst_gen tenDoorWireInterface vals.toArray a0
    (Rng.advance 4 (csluSeedToRng tenDoorSeed)) (by decide) tenDoorSeed_noExplore2 ?_ ?_
  · intro a
    rw [hGet a]
    by_cases hA : a = a0
    · rw [hA]
      refine ⟨hA0F, abs_le.mpr ⟨by linarith only [hA0'.1], by linarith only [hA0'.2]⟩⟩
    · have hO := hOther a hA
      exact ⟨hO.1, hO.2.trans (by norm_num)⟩
  · intro a hNe
    rw [hGet a, hGet a0]
    have hO := abs_le.mp (hOther a hNe).2
    linarith only [hO.1, hA0'.2]

theorem tenDoorA2_ne_A0 : tenDoorA2 ≠ tenDoorA0 := by
  have hSep := v2WireFactory_tenDoor_separated tenDoorSeed false
  dsimp only at hSep
  simp only [Bool.false_eq_true, ↓reduceIte] at hSep
  change tenDoorA2Of v2WireFactory ≠ tenDoorA0Of v2WireFactory
  rw [(tenDoorA2Of_eq_nested v2WireFactory).trans hSep.2.2.2.2, tenDoorA0Of_eq v2WireFactory]
  exact tenDoor_select_not_worst _ _ hSep.1 hSep.2.1 hSep.2.2.1

inductive TenDoorState where
  | ask
  | hit
  | miss
  deriving DecidableEq

def tenDoorAskObs : WireStreamObs tenDoorWireInterface :=
  (AcornVerif.V2.AgentV2CapacityMemory.tenDoorEmptyObs,
    ActionMask.all tenDoorPolyInterface.maxActions)

def tenDoorMember (target : Fin 10) :
    Member (WireStreamObs tenDoorWireInterface) (Fin 10) where
  State := TenDoorState
  start := .ask
  observe := fun _ => tenDoorAskObs
  reward := fun
    | .ask => 0
    | .hit => 1
    | .miss => -1
  step := fun
    | .ask, a => if a == target then .hit else .miss
    | _, _ => .ask
  goal := fun
    | .hit => true
    | _ => false

def tenDoorWall : Member (WireStreamObs tenDoorWireInterface) (Fin 10) where
  State := TenDoorState
  start := .ask
  observe := fun _ => tenDoorAskObs
  reward := fun
    | .ask => 0
    | _ => -1
  step := fun
    | .ask, _ => .miss
    | _, _ => .ask
  goal := fun _ => false

theorem tenDoorMember_ask (target : Fin 10)
    (A : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) :
    ∀ n, ((tenDoorMember target).run A (2 * n)).1 = .ask
  | 0 => rfl
  | n + 1 => by
    have ih := tenDoorMember_ask target A n
    have h1 : ((tenDoorMember target).run A (2 * n + 1)).1 =
        (if (A.act ((tenDoorMember target).run A (2 * n)).2 (tenDoorAskObs, 0)).1 == target
          then .hit else .miss) := by
      change (tenDoorMember target).step ((tenDoorMember target).run A (2 * n)).1
        (A.act ((tenDoorMember target).run A (2 * n)).2
          ((tenDoorMember target).observe ((tenDoorMember target).run A (2 * n)).1,
            (tenDoorMember target).reward ((tenDoorMember target).run A (2 * n)).1)).1 = _
      rw [ih]; rfl
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := Nat.mul_succ 2 n
    rw [h2]
    change (tenDoorMember target).step ((tenDoorMember target).run A (2 * n + 1)).1 _ = .ask
    rw [h1]
    cases ((A.act ((tenDoorMember target).run A (2 * n)).2
      (tenDoorAskObs, 0)).1 == target) <;> rfl

private theorem tenDoorMember_next_wall (target : Fin 10)
    (A : Agent (WireStreamObs tenDoorWireInterface) (Fin 10))
    (c : TenDoorState × A.Memory)
    (h : (tenDoorMember target).goal c.1 = false)
    (h' : (tenDoorMember target).goal ((tenDoorMember target).next A c).1 = false) :
    (tenDoorMember target).next A c = tenDoorWall.next A c := by
  obtain ⟨s, m⟩ := c
  cases s with
  | ask =>
    have hg : (tenDoorMember target).goal
        (if (A.act m (tenDoorAskObs, 0)).1 == target then .hit else .miss) = false := h'
    change (if (A.act m (tenDoorAskObs, 0)).1 == target
        then TenDoorState.hit else TenDoorState.miss,
        (A.act m (tenDoorAskObs, 0)).2) =
      (TenDoorState.miss, (A.act m (tenDoorAskObs, 0)).2)
    cases hab : ((A.act m (tenDoorAskObs, 0)).1 == target)
    · rfl
    · rw [hab] at hg; exact Bool.noConfusion hg
  | hit => exact Bool.noConfusion h
  | miss => rfl

private theorem tenDoorMember_run_wall (target : Fin 10)
    (A : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) :
    ∀ t, (∀ u, u ≤ t →
        (tenDoorMember target).goal ((tenDoorMember target).run A u).1 = false) →
      (tenDoorMember target).run A t = tenDoorWall.run A t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := tenDoorMember_run_wall target A t (fun u hu => h u (Nat.le_succ_of_le hu))
    change (tenDoorMember target).next A ((tenDoorMember target).run A t) =
      tenDoorWall.next A (tenDoorWall.run A t)
    rw [← ih]
    exact tenDoorMember_next_wall target A _ (h t (Nat.le_succ t)) (h (t + 1) (Nat.le_refl _))

def tenDoorTrialOf {AgentState : WireInterface → Type}
    (members : Fin 10 → Member (WireStreamObs tenDoorWireInterface) (Fin 10))
    (factory : PolyWireFactory AgentState) : Trial where
  Obs := WireStreamObs tenDoorWireInterface
  Act := Fin 10
  Index := Fin 10
  member := members
  counted := List.finRange 10
  length := 2
  total := List.sum
  horizon := 2
  lapses := 0
  agent := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed

def tenDoorTrial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : Trial :=
  tenDoorTrialOf tenDoorMember factory

def tenDoorStreamTrial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : StreamTrial where
  Obs := WireStreamObs tenDoorWireInterface
  Act := Fin 10
  Index := Fin 10
  member := tenDoorMember
  counted := List.finRange 10
  length := 2
  horizon := 2
  lapses := 0
  stopStep := 1
  mode := .twoRivals
  WithinBound := StreamMemoryWithin (v2StateBits (AgentConfig.forWire tenDoorWireInterface))
  agent := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed

private def tenDoorGuess (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (n : Nat) :
    Fin 10 :=
  (B.act (tenDoorWall.run B (2 * n)).2 (tenDoorAskObs, 0)).1

private theorem tenDoor_keepsNothing_mem (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10))
    (hB : KeepsNothing B) (target : Fin 10) :
    ∀ t, ((tenDoorMember target).run B t).2 = (tenDoorWall.run B t).2
  | 0 => rfl
  | t + 1 => by
    have ih := tenDoor_keepsNothing_mem B hB target t
    change (B.act ((tenDoorMember target).run B t).2 _).2 = (B.act (tenDoorWall.run B t).2 _).2
    rw [ih]; exact hB _ _ _

private theorem td_sum_range2 (f : Nat → Rat) :
    ((List.range 2).map f).sum = f 0 + f 1 := by
  change f 0 + (f 1 + 0) = _
  rw [add_zero]

private theorem td_sum_range4 (f : Nat → Rat) :
    ((List.range 4).map f).sum = f 0 + (f 1 + (f 2 + f 3)) := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = _
  rw [add_zero]

private theorem td_any_range2 (f : Nat → Bool) :
    ((List.range 2).any f) = (f 0 || f 1) := by
  change (f 0 || (f 1 || false)) = _
  rw [Bool.or_false]

private theorem td_reward_hit_miss (target : Fin 10) (b : Bool) :
    (tenDoorMember target).reward (if b then .hit else .miss) = if b then 1 else -1 := by
  cases b <;> rfl

private theorem td_goal_hit_miss (target : Fin 10) (b : Bool) :
    (tenDoorMember target).goal (if b then .hit else .miss) = b := by
  cases b <;> rfl

private theorem tenDoor_keepsNothing_solves {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (hB : KeepsNothing B)
    (target : Fin 10) (n : Nat) :
    (tenDoorTrial factory).solves B target n = (tenDoorGuess B n == target) := by
  have hAsk := tenDoorMember_ask target B n
  have hMem := tenDoor_keepsNothing_mem B hB target (2 * n)
  have h1 : (tenDoorTrial factory).stateAt B target (2 * n + 1) =
      if tenDoorGuess B n == target then .hit else .miss := by
    change (tenDoorMember target).step ((tenDoorMember target).run B (2 * n)).1
      (B.act ((tenDoorMember target).run B (2 * n)).2
        ((tenDoorMember target).observe ((tenDoorMember target).run B (2 * n)).1,
          (tenDoorMember target).reward ((tenDoorMember target).run B (2 * n)).1)).1 = _
    rw [hAsk, hMem]; rfl
  change (((List.range 2).map (2 * n + ·)).any fun t =>
    (tenDoorMember target).goal ((tenDoorMember target).run B t).1) = _
  rw [List.any_map, td_any_range2]
  change ((tenDoorMember target).goal ((tenDoorMember target).run B (2 * n + 0)).1 ||
    (tenDoorMember target).goal ((tenDoorTrial factory).stateAt B target (2 * n + 1))) = _
  rw [Nat.add_zero, hAsk, h1]
  exact (Bool.false_or _).trans (td_goal_hit_miss target _)

private theorem tenDoor_filter_beq_le_one (g : Fin 10) :
    ((List.finRange 10).filter fun target : Fin 10 => g == target).length ≤ 1 := by
  have hFilt : ((List.finRange 10).filter fun target : Fin 10 => g == target) = [g] :=
    list_filter_unique_eq (fun target : Fin 10 => g == target) g (List.finRange 10)
      (List.nodup_finRange 10) (List.mem_finRange g) (beq_self_eq_true g)
      (fun b _ hb => beq_false_of_ne (fun h => hb h.symm))
  rw [hFilt]; exact le_rfl

theorem tenDoorTrial_keepsNothing_solvedCount_le_one {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (hB : KeepsNothing B) (n : Nat) :
    (tenDoorTrial factory).solvedCount B n ≤ 1 := by
  have hEq : (tenDoorTrial factory).solvedCount B n =
      ((List.finRange 10).filter fun target : Fin 10 => tenDoorGuess B n == target).length := by
    unfold Trial.solvedCount
    congr 1
    apply List.filter_congr
    intro target _
    exact tenDoor_keepsNothing_solves factory B hB target n
  rw [hEq]
  exact tenDoor_filter_beq_le_one (tenDoorGuess B n)

theorem tenDoorTrial_meets_bigClass10 {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) :
    bigClass10.Meets (tenDoorTrial factory) := by
  refine bigClassWithShare_meets.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro (A : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (target : Fin 10) n
    refine ⟨[target], Nat.lt_succ_self 1, ?_⟩
    change (tenDoorMember target).goal
      (afterActions (tenDoorMember target) ((tenDoorMember target).run A (2 * n)).1 [target]) = true
    rw [tenDoorMember_ask]
    change (tenDoorMember target).goal
      (if target == target then TenDoorState.hit else TenDoorState.miss) = true
    rw [beq_self_eq_true]; rfl
  · refine ⟨List.nodup_finRange 10, fun (i : Fin 10) _ (j : Fin 10) _ hne => ?_⟩
    refine ⟨[i], Nat.lt_succ_self 1, .inl ?_⟩
    change (tenDoorMember i).goal (if i == i then TenDoorState.hit else TenDoorState.miss) ≠
      (tenDoorMember j).goal (if i == j then TenDoorState.hit else TenDoorState.miss)
    have hne' : i ≠ j := hne
    simp [tenDoorMember, beq_false_of_ne hne']
  · refine single_situation_implies_situatedConcealedSmallShare ?_ ?_
    · refine ⟨tenDoorWall, fun (A : Agent (WireStreamObs tenDoorWireInterface) (Fin 10))
        (target : Fin 10) t h => ?_⟩
      have hs : (tenDoorMember target).goal ((tenDoorMember target).run A t).1 = false :=
        h t (Nat.le_refl t)
      change ((tenDoorMember target).observe ((tenDoorMember target).run A t).1,
          (tenDoorMember target).reward ((tenDoorMember target).run A t).1) =
        (tenDoorWall.observe (tenDoorWall.run A t).1, tenDoorWall.reward (tenDoorWall.run A t).1)
      rw [← tenDoorMember_run_wall target A t h]
      generalize ((tenDoorMember target).run A t).1 = s at hs
      cases s with
      | ask => rfl
      | hit => exact Bool.noConfusion hs
      | miss => rfl
    · refine ⟨by decide, by change 0 < (List.finRange 10).length; rw [List.length_finRange]; decide,
        1, by change 10 * 1 ≤ (List.finRange 10).length; rw [List.length_finRange], ?_⟩
      intro B hB n
      exact tenDoorTrial_keepsNothing_solvedCount_le_one factory B hB n
  · refine ⟨fun (g : WireStreamObs tenDoorWireInterface × Rat) => decide (0 < g.2),
      fun (A : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (target : Fin 10) t => ?_⟩
    change decide (0 < (tenDoorMember target).reward ((tenDoorMember target).run A t).1) =
      (tenDoorMember target).goal ((tenDoorMember target).run A t).1
    generalize ((tenDoorMember target).run A t).1 = s
    cases s
    · exact decide_eq_false (by decide : ¬ ((0 : Rat) < 0))
    · exact decide_eq_true (by decide : (0 : Rat) < 1)
    · exact decide_eq_false (by decide : ¬ ((0 : Rat) < -1))
  · exact fun (A : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (target : Fin 10) n =>
      tenDoorMember_ask target A n

theorem v2WireFactory_tenDoor_meets_bigClass10 :
    bigClass10.Meets (tenDoorTrial v2WireFactory) :=
  tenDoorTrial_meets_bigClass10 v2WireFactory

theorem tenDoorTrial_const_refutes_bigClass10 :
    ¬ bigClass10.Meets
      (tenDoorTrialOf (fun _ => tenDoorMember ⟨0, by decide⟩) v2WireFactory) := by
  intro hM
  obtain ⟨_, _, hSit, _, _⟩ := bigClassWithShare_meets.mp hM
  obtain ⟨_, _, k, hk, hBound⟩ := situatedConcealedSmallShare_implies_frozenShareAtMost hSit
  let z0 : Fin 10 := ⟨0, by decide⟩
  have h10 : (tenDoorTrialOf (fun _ => tenDoorMember z0) v2WireFactory).solvedCount
      (always z0) 0 ≤ k :=
    hBound (always z0) (always_keepsNothing z0) 0
  have hCnt : (tenDoorTrialOf (fun _ => tenDoorMember z0) v2WireFactory).solvedCount
      (always z0) 0 = 10 := by
    unfold Trial.solvedCount
    let wC := tenDoorTrialOf (fun _ => tenDoorMember z0) v2WireFactory
    have hAll : ∀ i ∈ List.finRange 10, wC.solves (always z0) i 0 = true := fun _ _ => rfl
    change ((List.finRange 10).filter (fun i : Fin 10 => wC.solves (always z0) i 0)).length = 10
    rw [List.filter_eq_self.mpr hAll, List.length_finRange]
  have hkLe : 10 * k ≤ 10 := by
    change 10 * k ≤ (List.finRange 10).length at hk
    rwa [List.length_finRange] at hk
  rw [hCnt] at h10
  exact Nat.not_le_of_lt (by decide : 10 < 10 * 10) (Nat.le_trans (Nat.mul_le_mul_left 10 h10) hkLe)

private theorem q_ind_step_false (a b : ℚ) : -1 + (2 * a - b) = 2 * a - (b + 1) := by
  rw [sub_add_eq_sub_sub, add_comm (-1 : ℚ), ← sub_eq_add_neg]

private theorem q_ind_step_true (a b : ℚ) : 1 + (2 * a - b) = 2 * (a + 1) - (b + 1) := by
  rw [mul_add, mul_one, sub_add_eq_sub_sub, add_sub_right_comm, add_sub_assoc,
    show (2 : ℚ) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_cancel_right], add_comm]

private theorem list_map_indicator_sum {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (xs.map fun x => if p x then (1 : Rat) else -1).sum =
        2 * ((xs.filter p).length : Rat) - (xs.length : Rat)
  | [] => by
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Nat.cast_zero,
      mul_zero, sub_zero]
  | x :: rest => by
    have ih := list_map_indicator_sum p rest
    cases hpx : p x
    · simp only [List.map_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.sum_cons,
        List.filter_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      exact q_ind_step_false _ _
    · simp only [List.map_cons, hpx, ↓reduceIte, List.sum_cons,
        List.filter_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      exact q_ind_step_true _ _

private theorem list_filter_pair_length {α : Type} [BEq α] [LawfulBEq α]
    (a b : α) (hNe : b ≠ a) :
    ∀ xs : List α, xs.Nodup → a ∈ xs → b ∈ xs →
      (xs.filter fun t => (a == t) || (b == t)).length = 2
  | [], _, ha, _ => nomatch ha
  | x :: rest, hNd, ha, hb => by
    obtain ⟨hNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
    by_cases hxa : x = a
    · subst hxa
      have hbRest : b ∈ rest := by
        rcases List.mem_cons.mp hb with rfl | hr
        · exact absurd rfl hNe
        · exact hr
      have hFilt : rest.filter (fun t => (x == t) || (b == t)) = [b] :=
        list_filter_unique_eq (fun t => (x == t) || (b == t)) b rest hRestNd hbRest
          (by rw [beq_self_eq_true, Bool.or_true]) (fun t ht htb => by
            have hxt : x ≠ t := fun h => hNotIn (h ▸ ht)
            rw [beq_false_of_ne hxt, beq_false_of_ne (fun h => htb h.symm)]; rfl)
      have hHead : ((x == x) || (b == x)) = true := by rw [beq_self_eq_true, Bool.true_or]
      simp only [List.filter_cons, hHead, ↓reduceIte, List.length_cons, hFilt]
      rfl
    · by_cases hxb : x = b
      · subst hxb
        have haRest : a ∈ rest := by
          rcases List.mem_cons.mp ha with rfl | hr
          · exact absurd rfl hxa
          · exact hr
        have hFilt : rest.filter (fun t => (a == t) || (x == t)) = [a] :=
          list_filter_unique_eq (fun t => (a == t) || (x == t)) a rest hRestNd haRest
            (by rw [beq_self_eq_true, Bool.true_or]) (fun t ht hta => by
              have hxt : x ≠ t := fun h => hNotIn (h ▸ ht)
              rw [beq_false_of_ne (fun h => hta h.symm), beq_false_of_ne hxt]; rfl)
        have hHead : ((a == x) || (x == x)) = true := by rw [beq_self_eq_true, Bool.or_true]
        simp only [List.filter_cons, hHead, ↓reduceIte, List.length_cons, hFilt]
        rfl
      · have haRest : a ∈ rest := by
          rcases List.mem_cons.mp ha with rfl | hr
          · exact absurd rfl hxa
          · exact hr
        have hbRest : b ∈ rest := by
          rcases List.mem_cons.mp hb with rfl | hr
          · exact absurd rfl hxb
          · exact hr
        have hHead : ((a == x) || (b == x)) = false := by
          rw [beq_false_of_ne (fun h => hxa h.symm), beq_false_of_ne (fun h => hxb h.symm)]; rfl
        simp only [List.filter_cons, hHead, Bool.false_eq_true, ↓reduceIte]
        exact list_filter_pair_length a b hNe rest hRestNd haRest hbRest

private theorem sum_finRange10_indicator_one (g : Fin 10) :
    ((List.finRange 10).map fun target : Fin 10 =>
      if g == target then (1 : Rat) else -1).sum = -8 := by
  rw [list_map_indicator_sum (fun target : Fin 10 => g == target)]
  have hFilt : ((List.finRange 10).filter fun target : Fin 10 => g == target) = [g] :=
    list_filter_unique_eq (fun target : Fin 10 => g == target) g (List.finRange 10)
      (List.nodup_finRange 10) (List.mem_finRange g) (beq_self_eq_true g)
      (fun b _ hb => beq_false_of_ne (fun h => hb h.symm))
  rw [hFilt, List.length_singleton, List.length_finRange]
  exact q_two_1_sub_10

private theorem filter_finRange10_count_two (a b : Fin 10) (hNe : b ≠ a) :
    ((List.finRange 10).filter fun target : Fin 10 =>
      (a == target) || (b == target)).length = 2 :=
  list_filter_pair_length a b hNe (List.finRange 10) (List.nodup_finRange 10)
    (List.mem_finRange a) (List.mem_finRange b)

private theorem sum_finRange10_indicator_two (a b : Fin 10) (hNe : b ≠ a) :
    ((List.finRange 10).map fun target : Fin 10 =>
      if (a == target) || (b == target) then (1 : Rat) else -1).sum = -6 := by
  rw [list_map_indicator_sum (fun target : Fin 10 => (a == target) || (b == target)),
    filter_finRange10_count_two a b hNe, List.length_finRange]
  exact q_two_2_sub_10

private theorem list_map_add_sum10 (xs : List (Fin 10)) (f g : Fin 10 → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact add_add_add_comm _ _ _ _

theorem tenDoorTrial_keepsNothing_classReward_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (hB : KeepsNothing B) (n : Nat) :
    (tenDoorTrial factory).classReward B n = -8 := by
  have hEarn : ∀ target : Fin 10,
      (tenDoorTrial factory).earned B target n =
        if tenDoorGuess B n == target then (1 : Rat) else -1 := fun target => by
    have hAsk := tenDoorMember_ask target B n
    have hMem := tenDoor_keepsNothing_mem B hB target (2 * n)
    have h1 : (tenDoorTrial factory).stateAt B target (2 * n + 1) =
        if tenDoorGuess B n == target then .hit else .miss := by
      change (tenDoorMember target).step ((tenDoorMember target).run B (2 * n)).1
        (B.act ((tenDoorMember target).run B (2 * n)).2
          ((tenDoorMember target).observe ((tenDoorMember target).run B (2 * n)).1,
            (tenDoorMember target).reward ((tenDoorMember target).run B (2 * n)).1)).1 = _
      rw [hAsk, hMem]; rfl
    change (((List.range 2).map (2 * n + ·)).map fun t =>
      (tenDoorMember target).reward ((tenDoorMember target).run B t).1).sum = _
    rw [List.map_map, td_sum_range2]
    change (tenDoorMember target).reward ((tenDoorMember target).run B (2 * n + 0)).1 +
      (tenDoorMember target).reward ((tenDoorTrial factory).stateAt B target (2 * n + 1)) = _
    rw [Nat.add_zero, hAsk, h1]
    exact (zero_add _).trans (td_reward_hit_miss target _)
  unfold Trial.classReward
  change ((List.finRange 10).map fun target : Fin 10 =>
    (tenDoorTrial factory).earned B target n).sum = -8
  have hMap : ((List.finRange 10).map fun target : Fin 10 =>
      (tenDoorTrial factory).earned B target n) =
      ((List.finRange 10).map fun target : Fin 10 =>
        if tenDoorGuess B n == target then (1 : Rat) else -1) :=
    list_map_eq_of_forall (fun target _ => hEarn target)
  rw [hMap]
  exact sum_finRange10_indicator_one (tenDoorGuess B n)

private theorem v2_tenDoor_act_eq (m : Acorn.V2.Agent.WireState tenDoorWireInterface) (r : Rat) :
    let p : PolyPercept tenDoorPolyInterface :=
      AgentV2CapacityMemory.tenDoorPolyPercept (ratToReward32 r)
    (wireFactoryStreamAgent v2WireFactory tenDoorWireInterface rfl tenDoorSeed).act m
      (tenDoorAskObs, r) = v2WireFactory.step tenDoorWireInterface m p := by
  intro p
  let out := v2WireFactory.step tenDoorWireInterface m p
  have hAllowed : (ActionMask.all tenDoorPolyInterface.maxActions).allowed[out.1.val]'out.1.isLt =
      true := Vector.getElem_replicate out.1.isLt
  change (if (ActionMask.all tenDoorPolyInterface.maxActions).allowed[out.1.val]'out.1.isLt = true
    then out.1 else (ActionMask.all tenDoorPolyInterface.maxActions).firstLegal, out.2) = out
  rw [hAllowed]; rfl

private theorem tenDoor_select_unique_argmax
    (vals : Vector Binary32 tenDoorPolyInterface.maxActions.word.toNat) (a0 : Fin 10)
    (hOther : ∀ b : Fin 10, b ≠ a0 →
      (vals.get b).Finite ∧ |numerical32 (vals.get b)| ≤ 11 / 1000)
    (hA0F : (vals.get a0).Finite)
    (hA0E : |numerical32 (vals.get a0) - 1 / 16| ≤ 11 / 1000) :
    (selectActionRawCosted (w := tenDoorWireInterface) defaultR2A2CapOps
      (Config.forWire tenDoorWireInterface) vals.toArray
      (ActionMask.all tenDoorPolyInterface.maxActions)
      (Rng.advance 4 (csluSeedToRng tenDoorSeed))).val.1 = a0 := by
  have hGet : ∀ (a : Fin 10), getB32 vals.toArray a.val = vals.get a := fun a => by
    unfold getB32
    have hSz : a.val < vals.toArray.size := by rw [Vector.size_toArray]; exact a.isLt
    rw [dite_eq_left hSz]; rfl
  have hA0B : |numerical32 (vals.get a0)| ≤ 16 := by
    have hE := abs_le.mp hA0E
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2]
  let b0 : Fin 10 := if a0.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hb0Ne : b0 ≠ a0 := by
    intro hEq; dsimp only [b0] at hEq; split at hEq
    · have : (1 : Nat) = a0.val := congrArg Fin.val hEq; omega
    · have : (0 : Nat) = a0.val := congrArg Fin.val hEq; omega
  have hB0 := hOther b0 hb0Ne
  have hSelf := b32_sep_of_numerical tenDoorWireInterface hB0.1 hA0F
    (hB0.2.trans (by norm_num)) hA0B
    (by
      have hO := abs_le.mp hB0.2
      have hE := abs_le.mp hA0E
      linarith only [hO.2, hE.1])
  refine selectActionRaw_picks_unique_argmax tenDoorWireInterface
    (Config.forWire tenDoorWireInterface) vals.toArray
    (ActionMask.all tenDoorPolyInterface.maxActions) a0
    (Rng.advance 4 (csluSeedToRng tenDoorSeed)) tenDoorSeed_noExplore2
    (ActionMask.all_legal (iface := tenDoorPolyInterface) a0) ?_ ?_ ?_
  · rw [hGet a0]; exact hSelf.2.2.2.1
  · rw [hGet a0]; exact hSelf.2.2.1
  · intro b _ hNe
    rw [hGet b, hGet a0]
    have hB := hOther b hNe
    have hS := b32_sep_of_numerical tenDoorWireInterface hB.1 hA0F
      (hB.2.trans (by norm_num)) hA0B (by
        have hO := abs_le.mp hB.2
        have hE := abs_le.mp hA0E
        linarith only [hO.2, hE.1])
    exact ⟨hS.1, hS.2.1, hS.2.2.2.2⟩

private theorem v2WireFactory_tenDoor_step2_choice (hit : Bool) :
    let m0 := v2WireFactory.init tenDoorWireInterface tenDoorSeed
    let p0 := AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero
    let step0 := v2WireFactory.step tenDoorWireInterface m0 p0
    let p1 := AgentV2CapacityMemory.tenDoorPolyPercept
      (if hit then Binary32.one else Binary32.one.negate)
    let step1 := v2WireFactory.step tenDoorWireInterface step0.2 p1
    (v2WireFactory.step tenDoorWireInterface step1.2 p0).1 =
      if hit then step0.1 else tenDoorA2 := by
  cases hit
  · exact tenDoorA2Of_false_eq v2WireFactory
  · dsimp only
    have hSep := v2WireFactory_tenDoor_separated tenDoorSeed true
    dsimp only at hSep
    simp only [↓reduceIte] at hSep ⊢
    rw [hSep.2.2.2.2]
    exact tenDoor_select_unique_argmax _ _ hSep.1 hSep.2.1 hSep.2.2.1

private theorem tenDoor_trace_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a0 a2 : Fin 10)
    (hAct : ∀ (m : AgentState tenDoorWireInterface) (r : Rat),
      (wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed).act m
        (tenDoorAskObs, r) =
      factory.step tenDoorWireInterface m
        (AgentV2CapacityMemory.tenDoorPolyPercept (ratToReward32 r)))
    (hA0Eq : tenDoorA0Of factory = a0)
    (hStep2 : ∀ hit : Bool,
      let m0 := factory.init tenDoorWireInterface tenDoorSeed
      let p0 := AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero
      let step0 := factory.step tenDoorWireInterface m0 p0
      let p1 := AgentV2CapacityMemory.tenDoorPolyPercept
        (if hit then Binary32.one else Binary32.one.negate)
      let step1 := factory.step tenDoorWireInterface step0.2 p1
      (factory.step tenDoorWireInterface step1.2 p0).1 =
        if hit then step0.1 else a2)
    (target : Fin 10) :
    let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
    let M := tenDoorMember target
    (M.run A 0).1 = .ask ∧
      (M.run A 1).1 = (if a0 == target then .hit else .miss) ∧
      (M.run A 2).1 = .ask ∧
      (M.run A 3).1 = (if (a0 == target) || (a2 == target) then .hit else .miss) := by
  intro A M
  let m0 := factory.init tenDoorWireInterface tenDoorSeed
  let p0 := AgentV2CapacityMemory.tenDoorPolyPercept Binary32.zero
  let step0 := factory.step tenDoorWireInterface m0 p0
  have hStep0Fst : step0.1 = a0 := hA0Eq
  let hit : Bool := (a0 == target)
  let p1 := AgentV2CapacityMemory.tenDoorPolyPercept
    (if hit then Binary32.one else Binary32.one.negate)
  let step1 := factory.step tenDoorWireInterface step0.2 p1
  have hRun0 : M.run A 0 = (.ask, m0) := rfl
  have hAct0 : A.act m0 (tenDoorAskObs, 0) = step0 := by
    have h := hAct m0 0
    rw [ratToReward32_zero] at h; exact h
  have hRun1 : M.run A 1 = (if hit then .hit else .miss, step0.2) := by
    change (M.step (M.run A 0).1 (A.act (M.run A 0).2 (M.observe (M.run A 0).1,
        M.reward (M.run A 0).1)).1,
      (A.act (M.run A 0).2 (M.observe (M.run A 0).1, M.reward (M.run A 0).1)).2) = _
    rw [hRun0]; dsimp only [M, tenDoorMember]; rw [hAct0, hStep0Fst]; rfl
  have hRew1 : M.reward (M.run A 1).1 = if hit then 1 else -1 := by
    rw [hRun1]; cases hit <;> rfl
  have hP1Eq : AgentV2CapacityMemory.tenDoorPolyPercept (ratToReward32 (M.reward (M.run A 1).1)) =
      p1 := by
    rw [hRew1]; dsimp only [p1]; cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ratToReward32_negOne]
    · simp only [↓reduceIte]; rw [ratToReward32_one]
  have hAct1 : A.act step0.2 (tenDoorAskObs, M.reward (M.run A 1).1) = step1 := by
    have h := hAct step0.2 (M.reward (M.run A 1).1)
    rw [hP1Eq] at h; exact h
  have hRun2 : M.run A 2 = (.ask, step1.2) := by
    change (M.step (M.run A 1).1 (A.act (M.run A 1).2 (M.observe (M.run A 1).1,
        M.reward (M.run A 1).1)).1,
      (A.act (M.run A 1).2 (M.observe (M.run A 1).1, M.reward (M.run A 1).1)).2) = _
    have hM1 : (M.run A 1).2 = step0.2 := congrArg Prod.snd hRun1
    rw [hM1]
    change (M.step (M.run A 1).1 (A.act step0.2 (tenDoorAskObs, M.reward (M.run A 1).1)).1,
      (A.act step0.2 (tenDoorAskObs, M.reward (M.run A 1).1)).2) = _
    rw [hAct1]
    have hS2 : M.step (M.run A 1).1 step1.1 = .ask := by
      rw [hRun1]; cases hit <;> rfl
    exact Prod.ext hS2 rfl
  have hAct2 : A.act step1.2 (tenDoorAskObs, 0) =
      factory.step tenDoorWireInterface step1.2 p0 := by
    have h := hAct step1.2 0
    rw [ratToReward32_zero] at h; exact h
  have hA2Choice : (factory.step tenDoorWireInterface step1.2 p0).1 =
      if hit then a0 else a2 := by
    have h : (factory.step tenDoorWireInterface step1.2 p0).1 =
        if hit then step0.1 else a2 := hStep2 hit
    rw [hStep0Fst] at h
    exact h
  have hRun3Fst : (M.run A 3).1 =
      if (a0 == target) || (a2 == target) then .hit else .miss := by
    change M.step (M.run A 2).1 (A.act (M.run A 2).2 (M.observe (M.run A 2).1,
      M.reward (M.run A 2).1)).1 = _
    rw [hRun2]; dsimp only [M, tenDoorMember]; rw [hAct2, hA2Choice]
    cases hHit : hit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (a0 == target) = false from hHit, Bool.false_or]
    · simp only [↓reduceIte]
      rw [show (a0 == target) = true from hHit, Bool.true_or]
  refine ⟨rfl, congrArg Prod.fst hRun1, congrArg Prod.fst hRun2, hRun3Fst⟩

private theorem v2WireFactory_tenDoor_trace (target : Fin 10) :
    let A := wireFactoryStreamAgent v2WireFactory tenDoorWireInterface rfl tenDoorSeed
    let M := tenDoorMember target
    (M.run A 0).1 = .ask ∧
      (M.run A 1).1 = (if tenDoorA0 == target then .hit else .miss) ∧
      (M.run A 2).1 = .ask ∧
      (M.run A 3).1 = (if (tenDoorA0 == target) || (tenDoorA2 == target) then .hit else .miss) :=
  tenDoor_trace_of v2WireFactory tenDoorA0 tenDoorA2
    v2_tenDoor_act_eq rfl v2WireFactory_tenDoor_step2_choice target

private theorem tenDoor_solves0_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a0 : Fin 10) (target : Fin 10)
    (h0 : ((tenDoorMember target).run
      (wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed) 0).1 = .ask)
    (h1 : ((tenDoorMember target).run
      (wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed) 1).1 =
      (if a0 == target then .hit else .miss)) :
    (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 0 =
      (a0 == target) := by
  let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
  change (((List.range 2).map (2 * 0 + ·)).any fun t =>
    (tenDoorMember target).goal ((tenDoorMember target).run A t).1) = _
  rw [List.any_map, td_any_range2]
  change ((tenDoorMember target).goal ((tenDoorMember target).run A 0).1 ||
    (tenDoorMember target).goal ((tenDoorMember target).run A 1).1) = _
  rw [h0, h1]
  exact (Bool.false_or _).trans (td_goal_hit_miss target _)

theorem v2WireFactory_tenDoor_solves0 (target : Fin 10) :
    (tenDoorTrial v2WireFactory).solves (tenDoorTrial v2WireFactory).agent target 0 =
      (tenDoorA0 == target) :=
  tenDoor_solves0_of v2WireFactory tenDoorA0 target
    (v2WireFactory_tenDoor_trace target).1 (v2WireFactory_tenDoor_trace target).2.1

private theorem tenDoor_solves1_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a0 a2 : Fin 10) (target : Fin 10)
    (h2 : ((tenDoorMember target).run
      (wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed) 2).1 = .ask)
    (h3 : ((tenDoorMember target).run
      (wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed) 3).1 =
      (if (a0 == target) || (a2 == target) then .hit else .miss)) :
    (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 1 =
      ((a0 == target) || (a2 == target)) := by
  let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
  change (((List.range 2).map (2 * 1 + ·)).any fun t =>
    (tenDoorMember target).goal ((tenDoorMember target).run A t).1) = _
  rw [List.any_map, td_any_range2]
  change ((tenDoorMember target).goal ((tenDoorMember target).run A 2).1 ||
    (tenDoorMember target).goal ((tenDoorMember target).run A 3).1) = _
  rw [h2, h3]
  exact (Bool.false_or _).trans (td_goal_hit_miss target _)

theorem v2WireFactory_tenDoor_solves1 (target : Fin 10) :
    (tenDoorTrial v2WireFactory).solves (tenDoorTrial v2WireFactory).agent target 1 =
      ((tenDoorA0 == target) || (tenDoorA2 == target)) :=
  tenDoor_solves1_of v2WireFactory tenDoorA0 tenDoorA2 target
    (v2WireFactory_tenDoor_trace target).2.2.1 (v2WireFactory_tenDoor_trace target).2.2.2

private theorem tenDoor_solvedCount1_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a0 a2 : Fin 10) (hNe : a2 ≠ a0)
    (hSol1 : ∀ target : Fin 10,
      (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 1 =
        ((a0 == target) || (a2 == target))) :
    (tenDoorTrial factory).solvedCount (tenDoorTrial factory).agent 1 = 2 := by
  unfold Trial.solvedCount
  change ((List.finRange 10).filter fun target : Fin 10 =>
    (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 1).length = 2
  have hFilt : ((List.finRange 10).filter fun target : Fin 10 =>
      (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 1) =
      ((List.finRange 10).filter fun target : Fin 10 =>
        (a0 == target) || (a2 == target)) :=
    List.filter_congr (fun target _ => hSol1 target)
  rw [hFilt]
  exact filter_finRange10_count_two a0 a2 hNe

theorem v2WireFactory_tenDoor_solvedCount1 :
    (tenDoorTrial v2WireFactory).solvedCount (tenDoorTrial v2WireFactory).agent 1 = 2 :=
  tenDoor_solvedCount1_of v2WireFactory tenDoorA0 tenDoorA2 tenDoorA2_ne_A0
    v2WireFactory_tenDoor_solves1

private theorem tenDoor_classReward1_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a0 a2 : Fin 10) (hNe : a2 ≠ a0)
    (hTr : ∀ target : Fin 10,
      let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
      let M := tenDoorMember target
      (M.run A 2).1 = .ask ∧
      (M.run A 3).1 = (if (a0 == target) || (a2 == target) then .hit else .miss)) :
    (tenDoorTrial factory).classReward (tenDoorTrial factory).agent 1 = -6 := by
  have hEarn : ∀ target : Fin 10,
      (tenDoorTrial factory).earned (tenDoorTrial factory).agent target 1 =
        if (a0 == target) || (a2 == target) then (1 : Rat) else -1 :=
    fun target => by
      have hT := hTr target
      let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
      change (((List.range 2).map (2 * 1 + ·)).map fun t =>
        (tenDoorMember target).reward ((tenDoorMember target).run A t).1).sum = _
      rw [List.map_map, td_sum_range2]
      change (tenDoorMember target).reward ((tenDoorMember target).run A 2).1 +
        (tenDoorMember target).reward ((tenDoorMember target).run A 3).1 = _
      rw [hT.1, hT.2]
      exact (zero_add _).trans (td_reward_hit_miss target _)
  unfold Trial.classReward
  change ((List.finRange 10).map fun target : Fin 10 =>
    (tenDoorTrial factory).earned (tenDoorTrial factory).agent target 1).sum = -6
  have hMap : ((List.finRange 10).map fun target : Fin 10 =>
      (tenDoorTrial factory).earned (tenDoorTrial factory).agent target 1) =
      ((List.finRange 10).map fun target : Fin 10 =>
        if (a0 == target) || (a2 == target) then (1 : Rat) else -1) :=
    list_map_eq_of_forall (fun target _ => hEarn target)
  rw [hMap]
  exact sum_finRange10_indicator_two a0 a2 hNe

theorem v2WireFactory_tenDoor_classReward1 :
    (tenDoorTrial v2WireFactory).classReward (tenDoorTrial v2WireFactory).agent 1 = -6 :=
  tenDoor_classReward1_of v2WireFactory tenDoorA0 tenDoorA2 tenDoorA2_ne_A0
    (fun target => ⟨(v2WireFactory_tenDoor_trace target).2.2.1,
      (v2WireFactory_tenDoor_trace target).2.2.2⟩)

theorem v2WireFactory_tenDoor_beats_keepsNothing_at1
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (hB : KeepsNothing B) :
    (tenDoorTrial v2WireFactory).classReward B 1 <
      (tenDoorTrial v2WireFactory).classReward (tenDoorTrial v2WireFactory).agent 1 := by
  rw [tenDoorTrial_keepsNothing_classReward_eq v2WireFactory B hB 1,
    v2WireFactory_tenDoor_classReward1]
  decide

theorem v2WireFactory_tenDoor_retains_a0 :
    (tenDoorTrial v2WireFactory).solves (tenDoorTrial v2WireFactory).agent tenDoorA0 0 = true ∧
      (tenDoorTrial v2WireFactory).solves
        (tenDoorTrial v2WireFactory).agent tenDoorA0 1 = true := by
  rw [v2WireFactory_tenDoor_solves0, v2WireFactory_tenDoor_solves1, beq_self_eq_true]
  exact ⟨rfl, rfl⟩

theorem tenDoorStreamTrial_freezes1_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10))
    (hF : FreezesOnTrial (tenDoorStreamTrial factory) B 1) :
    (tenDoorStreamTrial factory).totalStreamReward B = -16 := by
  let a0 := (B.act B.initial (tenDoorAskObs, 0)).1
  let m1 := (B.act B.initial (tenDoorAskObs, 0)).2
  have hSt1 : ∀ target : Fin 10,
      (tenDoorStreamTrial factory).stateAt B target 1 =
        if a0 == target then .hit else .miss := fun _ => rfl
  have hSt2 : ∀ target : Fin 10, (tenDoorStreamTrial factory).stateAt B target 2 = .ask :=
    fun target => tenDoorMember_ask target B 1
  obtain ⟨adv0, hLaw0⟩ := hF ⟨0, by decide⟩ (List.mem_finRange _)
  have hM2 : ∀ target : Fin 10, (tenDoorStreamTrial factory).memoryAt B target 2 = adv0 m1 := by
    intro target
    change (B.act ((tenDoorMember target).run B 1).2 _).2 = adv0 m1
    have hMem1 : ((tenDoorMember target).run B 1).2 = m1 := rfl
    rw [hMem1]
    exact hLaw0 0 _
  let a1 := (B.act (adv0 m1) (tenDoorAskObs, 0)).1
  have hSt3 : ∀ target : Fin 10,
      (tenDoorStreamTrial factory).stateAt B target 3 =
        if a1 == target then .hit else .miss := fun target => by
    change (tenDoorMember target).step ((tenDoorMember target).run B 2).1
      (B.act ((tenDoorMember target).run B 2).2
        ((tenDoorMember target).observe ((tenDoorMember target).run B 2).1,
          (tenDoorMember target).reward ((tenDoorMember target).run B 2).1)).1 = _
    have h2s : ((tenDoorMember target).run B 2).1 = .ask := hSt2 target
    have h2m : ((tenDoorMember target).run B 2).2 = adv0 m1 := hM2 target
    rw [h2s, h2m]; rfl
  have hEarn : ∀ target : Fin 10,
      (tenDoorStreamTrial factory).streamEarned B target =
        (if a0 == target then (1 : Rat) else -1) + (if a1 == target then (1 : Rat) else -1) :=
    fun target => by
      change ((List.range 4).map fun t =>
        (tenDoorMember target).reward ((tenDoorStreamTrial factory).stateAt B target t)).sum = _
      rw [td_sum_range4]
      have h0 : (tenDoorStreamTrial factory).stateAt B target 0 = .ask := rfl
      rw [h0, hSt1 target, hSt2 target, hSt3 target]
      exact (zero_add _).trans (congrArg₂ (· + ·) (td_reward_hit_miss target _)
        ((zero_add _).trans (td_reward_hit_miss target _)))
  unfold StreamTrial.totalStreamReward
  change ((List.finRange 10).map fun target : Fin 10 =>
    (tenDoorStreamTrial factory).streamEarned B target).sum = -16
  have hMap : ((List.finRange 10).map fun target : Fin 10 =>
      (tenDoorStreamTrial factory).streamEarned B target) =
      ((List.finRange 10).map fun target : Fin 10 =>
        (if a0 == target then (1 : Rat) else -1) + (if a1 == target then (1 : Rat) else -1)) :=
    list_map_eq_of_forall (fun target _ => hEarn target)
  rw [hMap, list_map_add_sum10, sum_finRange10_indicator_one a0, sum_finRange10_indicator_one a1]
  exact q_neg8_add_neg8

private theorem tenDoor_streamTotal_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a0 a2 : Fin 10) (hNe : a2 ≠ a0)
    (hTr : ∀ target : Fin 10,
      let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
      let M := tenDoorMember target
      (M.run A 0).1 = .ask ∧
        (M.run A 1).1 = (if a0 == target then .hit else .miss) ∧
        (M.run A 2).1 = .ask ∧
        (M.run A 3).1 = (if (a0 == target) || (a2 == target) then .hit else .miss)) :
    (tenDoorStreamTrial factory).totalStreamReward
      (tenDoorStreamTrial factory).agent = -14 := by
  have hEarn : ∀ target : Fin 10,
      (tenDoorStreamTrial factory).streamEarned
        (tenDoorStreamTrial factory).agent target =
        (if a0 == target then (1 : Rat) else -1) +
        (if (a0 == target) || (a2 == target) then (1 : Rat) else -1) :=
    fun target => by
      have hT := hTr target
      let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
      change ((List.range 4).map fun t =>
        (tenDoorMember target).reward ((tenDoorMember target).run A t).1).sum = _
      rw [td_sum_range4, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
      exact (zero_add _).trans (congrArg₂ (· + ·) (td_reward_hit_miss target _)
        ((zero_add _).trans (td_reward_hit_miss target _)))
  unfold StreamTrial.totalStreamReward
  change ((List.finRange 10).map fun target : Fin 10 =>
    (tenDoorStreamTrial factory).streamEarned
      (tenDoorStreamTrial factory).agent target).sum = -14
  have hMap : ((List.finRange 10).map fun target : Fin 10 =>
      (tenDoorStreamTrial factory).streamEarned
        (tenDoorStreamTrial factory).agent target) =
      ((List.finRange 10).map fun target : Fin 10 =>
        (if a0 == target then (1 : Rat) else -1) +
        (if (a0 == target) || (a2 == target) then (1 : Rat) else -1)) :=
    list_map_eq_of_forall (fun target _ => hEarn target)
  rw [hMap, list_map_add_sum10, sum_finRange10_indicator_one a0,
    sum_finRange10_indicator_two a0 a2 hNe]
  exact q_neg8_add_neg6

theorem v2WireFactory_tenDoor_streamTotal :
    (tenDoorStreamTrial v2WireFactory).totalStreamReward
      (tenDoorStreamTrial v2WireFactory).agent = -14 :=
  tenDoor_streamTotal_of v2WireFactory tenDoorA0 tenDoorA2 tenDoorA2_ne_A0
    v2WireFactory_tenDoor_trace

private theorem nat_lt2_le_cases {n n' : Nat} (hle : n ≤ n') (hlt : n' < 2) :
    n = n' ∨ (n = 0 ∧ n' = 1) := by
  match n, n', hle, hlt with
  | 0, 0, _, _ | 1, 1, _, _ => exact Or.inl rfl
  | 0, 1, _, _ => exact Or.inr ⟨rfl, rfl⟩
  | _ + 2, _, hle, hlt =>
    exact absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.not_lt_of_ge (Nat.le_add_left 2 _))

private theorem tenDoor_meets_streamPostcondition_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a0 a2 : Fin 10)
    (hWithin : (tenDoorStreamTrial factory).WithinBound (tenDoorStreamTrial factory).agent)
    (hTot : (tenDoorStreamTrial factory).totalStreamReward
      (tenDoorStreamTrial factory).agent = -14)
    (hSol0 : ∀ target : Fin 10,
      (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 0 = (a0 == target))
    (hSol1 : ∀ target : Fin 10,
      (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 1 =
        ((a0 == target) || (a2 == target))) :
    streamPostcondition.Meets (tenDoorStreamTrial factory) := by
  have hAgentHit1 : (tenDoorMember a0).reward
      ((tenDoorStreamTrial factory).stateAt (tenDoorStreamTrial factory).agent a0 1) = 1 := by
    have hs0 := hSol0 a0
    rw [beq_self_eq_true] at hs0
    unfold Trial.solves Trial.attemptTimes Trial.stateAt at hs0
    simp only [tenDoorTrial, tenDoorTrialOf, List.range_succ, List.range_zero, List.map_append,
      List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or, Nat.add_zero] at hs0
    change (tenDoorMember a0).goal ((tenDoorMember a0).run
          (tenDoorStreamTrial factory).agent 0).1 ||
        (tenDoorMember a0).goal ((tenDoorMember a0).run
          (tenDoorStreamTrial factory).agent 1).1 = true at hs0
    change (tenDoorMember a0).reward ((tenDoorMember a0).run
        (tenDoorStreamTrial factory).agent 1).1 = 1
    cases hSt : ((tenDoorMember a0).run (tenDoorStreamTrial factory).agent 1).1 with
    | hit => rfl
    | ask => rw [hSt] at hs0; exact Bool.noConfusion hs0
    | miss => rw [hSt] at hs0; exact Bool.noConfusion hs0
  have hRetain : ∀ (target : Fin 10) (n n' : Nat), n ≤ n' → n' < 2 →
      (tenDoorStreamTrial factory).solves (tenDoorStreamTrial factory).agent target n = true →
      (tenDoorStreamTrial factory).solves (tenDoorStreamTrial factory).agent target n' = true := by
    intro target n n' hLe hLt hSol
    rcases nat_lt2_le_cases hLe hLt with rfl | ⟨rfl, rfl⟩
    · exact hSol
    · have hSol0' : (tenDoorTrial factory).solves
          (tenDoorTrial factory).agent target 0 = true := hSol
      rw [hSol0 target] at hSol0'
      change (tenDoorTrial factory).solves (tenDoorTrial factory).agent target 1 = true
      rw [hSol1 target, hSol0']; rfl
  refine streamPostcondition_meets.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_finRange 10
  · exact ⟨show 0 < 1 by decide, show 1 < 2 * 2 by decide⟩
  · change 0 + 1 < 2; decide
  · intro (target : Fin 10) _ t _ s _
    refine ⟨by cases s <;> (dsimp only [tenDoorStreamTrial, tenDoorMember]; decide), fun _ => ?_⟩
    have hReachHit : ReachableIn (tenDoorMember target) 1 .hit := by
      have hStep : (tenDoorMember target).step (tenDoorMember target).start target = .hit := by
        simp [tenDoorMember]
      exact hStep ▸ .succ target .zero
    have hGeNeg1 : -(1 : Rat) ≤ (tenDoorMember target).reward s := by
      cases s <;> (dsimp only [tenDoorMember]; decide)
    refine ⟨⟨1, show 1 < 2 * 2 by decide, .hit, hReachHit, rfl, hGeNeg1⟩,
      ⟨a0, List.mem_finRange a0, 1, show 1 < 2 * 2 by decide, ?_⟩⟩
    change -((tenDoorMember a0).reward
        ((tenDoorStreamTrial factory).stateAt (tenDoorStreamTrial factory).agent a0 1)) ≤
      (tenDoorMember target).reward s
    rw [hAgentHit1]
    exact hGeNeg1
  · refine ⟨a0, List.mem_finRange a0, 0, show 0 + 0 + 1 < 2 by decide, ?_⟩
    change (tenDoorTrial factory).solves (tenDoorTrial factory).agent a0 0 = true
    rw [hSol0 a0, beq_self_eq_true]
  · exact hWithin
  · exact streamMemoryWithin_closed _
  · intro B hB
    rw [tenDoorStreamTrial_freezes1_total factory B
      (keepsNothing_freezesOnTrial (tenDoorStreamTrial factory) hB 1), hTot]
    decide
  · intro hMode; cases hMode
  · intro B _ hF
    rw [tenDoorStreamTrial_freezes1_total factory B hF, hTot]
    decide
  · intro (target : Fin 10)
    exact ⟨[], Nat.zero_le 0, fun n n' hLe hLt _ hSol _ => hRetain target n n' hLe hLt hSol⟩
  · intro (target : Fin 10) n n' hLe hLt _ hSol
    have hlt2 : n' < 2 := by change n' + 0 + 1 < 2 at hLt; omega
    exact ⟨n', le_rfl, by omega, hRetain target n n' hLe hlt2 hSol⟩

theorem v2WireFactory_tenDoor_meets_streamPostcondition :
    streamPostcondition.Meets (tenDoorStreamTrial v2WireFactory) :=
  tenDoor_meets_streamPostcondition_of v2WireFactory tenDoorA0 tenDoorA2
    (v2WireFactory_streamAgent_memoryWithin tenDoorWireInterface rfl tenDoorSeed)
    v2WireFactory_tenDoor_streamTotal
    v2WireFactory_tenDoor_solves0
    v2WireFactory_tenDoor_solves1

theorem tenDoorStreamTrial_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ streamPostcondition.Meets
      (tenDoorStreamTrial (constWireFactory AgentState init wireEnv)) := by
  intro hM
  have hBeats := (streamPostcondition_meets.mp hM).2.2.2.2.2.2.2.1
  have hK := constWireFactory_streamAgent_keepsNothing init wireEnv tenDoorWireInterface rfl
    tenDoorSeed
  exact Rat.lt_irrefl (hBeats _ hK)

private theorem tenDoor_sameProblem_0_1_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (target : Fin 10)
    (h0 : ((tenDoorMember target).run
      (wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed) 0).1 = .ask)
    (h2 : ((tenDoorMember target).run
      (wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed) 2).1 = .ask) :
    (tenDoorStreamTrial factory).SameProblem target 0 1 := by
  let A := wireFactoryStreamAgent factory tenDoorWireInterface rfl tenDoorSeed
  change ((tenDoorMember target).run A 2).1 = ((tenDoorMember target).run A 0).1
  rw [h0, h2]

theorem v2WireFactory_tenDoor_nonVacuous_retains :
    (tenDoorStreamTrial v2WireFactory).SameProblem tenDoorA0 0 1 ∧
      (tenDoorStreamTrial v2WireFactory).solves
        (tenDoorStreamTrial v2WireFactory).agent tenDoorA0 0 = true ∧
      (tenDoorStreamTrial v2WireFactory).solves
        (tenDoorStreamTrial v2WireFactory).agent tenDoorA0 1 = true :=
  ⟨tenDoor_sameProblem_0_1_of v2WireFactory tenDoorA0
    (v2WireFactory_tenDoor_trace tenDoorA0).1 (v2WireFactory_tenDoor_trace tenDoorA0).2.2.1,
    v2WireFactory_tenDoor_retains_a0.1, v2WireFactory_tenDoor_retains_a0.2⟩

end AcornVerif.V2.AgentV2CapacityTenDoor
