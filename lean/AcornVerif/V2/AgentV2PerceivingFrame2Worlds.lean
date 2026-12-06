module

public import AcornVerif.V2.AgentV2PerceivingFrame2Select

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Worlds

open LeanIntent
open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2 AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

def perceivingEmptyObs : StructuredObs 1 0 where
  tokens := []
  tokensBounded := Nat.zero_le 1
  scalars := Vector.replicate 0 ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate 0 false

def perceivingCueObs (word : SensorWord) : StructuredObs 1 0 where
  tokens := [word]
  tokensBounded := le_rfl
  scalars := Vector.replicate 0 ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate 0 false

def perceivingProbePercept (obs : StructuredObs 1 0)
    (mask : ActionMask perceivingProbeInterface.maxActions) (reward : Binary32) :
    PolyPercept perceivingProbeInterface where
  obs := obs
  available := mask
  reward := reward
  signals := Vector.replicate 0 Binary32.zero

def perceivingProbeStart : ℕ × Fin 2 := (0, ⟨0, by decide⟩)

def perceivingProbeWorld (idx : Fin 2 × Bool) : PolyWorld perceivingProbeInterface where
  State := ℕ × Fin 2
  step s a := if s.1 = 0 then (1, a) else (s.1 + 1, s.2)
  percept s :=
    if s.1 = 0 then
      perceivingProbePercept perceivingEmptyObs
        (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
    else if s.1 = 1 then
      perceivingProbePercept perceivingEmptyObs
        (singletonMask2 (otherFin2 s.2))
        (if s.2 = idx.1 then b32_30 else b32_neg30)
    else if s.1 = 2 then
      perceivingProbePercept (if idx.2 then perceivingCueObs perceivingCueToken
          else perceivingEmptyObs)
        (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
    else if s.1 = 3 then
      perceivingProbePercept (if idx.2 then perceivingCueObs perceivingCueToken
          else perceivingEmptyObs)
        (ActionMask.all perceivingProbeInterface.maxActions) b32_neg16
    else
      perceivingProbePercept (if idx.2 then perceivingCueObs perceivingCueToken
          else perceivingEmptyObs)
        (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero

def perceivingProbeClass : PolyWorldClass perceivingProbeInterface where
  Index := Fin 2 × Bool
  world := perceivingProbeWorld
  start _ := perceivingProbeStart

theorem perceivingProbeWorld_inj {i j : Fin 2 × Bool}
    (hw : perceivingProbeWorld i = perceivingProbeWorld j) : i = j := by
  injection hw with _ _ hPer
  have hP := congrArg (fun f => (f (1, ⟨0, by decide⟩)).reward) hPer
  have hO := congrArg (fun f => (f (2, ⟨0, by decide⟩)).obs.tokens) hPer
  rcases i with ⟨t1, c1⟩
  rcases j with ⟨t2, c2⟩
  have ht : t1 = t2 := by
    by_contra hNe
    have h01 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ :=
      fun ⟨v, hv⟩ => by
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h01 t1 with rfl | rfl <;> rcases h01 t2 with rfl | rfl
    · exact hNe rfl
    · change b32_30 = b32_neg30 at hP; exact absurd hP (by decide)
    · change b32_neg30 = b32_30 at hP; exact absurd hP (by decide)
    · exact hNe rfl
  have hc : c1 = c2 := by
    cases c1 <;> cases c2
    · rfl
    · change [] = [perceivingCueToken] at hO; exact absurd hO (by decide)
    · change [perceivingCueToken] = [] at hO; exact absurd hO (by decide)
    · rfl
  subst ht; subst hc; rfl

def perceivingGoalAction (idx : Fin 2 × Bool) : Fin 2 :=
  if idx.2 then otherFin2 idx.1 else idx.1

def perceivingProbeTask : PolyTask perceivingProbeInterface where
  family := perceivingProbeClass
  horizon := 4
  Goal idx tr := (tr 4).2.val = (perceivingGoalAction idx).val
  withinHorizon _ tr₁ tr₂ hEq holds := by rw [← hEq 4 le_rfl]; exact holds
  sameWorld first second hw _ _ holds := by
    have hEq := perceivingProbeWorld_inj hw; subst hEq; exact holds

def perceivingProbeRegret (idx : Fin 2 × Bool) (_horizon : ℕ)
    (tr : ℕ → (perceivingProbeWorld idx).State × PolyAction perceivingProbeInterface) : ℚ :=
  if (tr 4).2.val = (perceivingGoalAction idx).val then 0 else 1

def perceivingProbeExpectedRegretSpec {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (boundVal : ℚ) :
    PolyExpectedRegretSpec Seed perceivingProbeInterface perceivingProbeClass where
  dist := dist
  regret := perceivingProbeRegret
  regretNonneg _ _ _ := by unfold perceivingProbeRegret; split <;> norm_num
  minHorizon := 4
  withinHorizon _ _ hMin _ _ hEq := by unfold perceivingProbeRegret; rw [hEq 4 hMin]
  bound _ := boundVal
  sameWorld first second hw _ _ _ := by have hEq := perceivingProbeWorld_inj hw; subst hEq; rfl

theorem relabelStructuredObs_perceivingEmpty
    (σ : PolyObsRelabel perceivingProbeInterface) :
    relabelStructuredObs σ perceivingEmptyObs = perceivingEmptyObs := by
  cases h : relabelStructuredObs σ perceivingEmptyObs with
  | mk toks _ scs sm =>
    have hT : toks = [] := by
      have h1 := congrArg StructuredObs.tokens h
      simpa [relabelStructuredObs, perceivingEmptyObs, relabelTokens, permuteList] using h1.symm
    have hS : scs = perceivingEmptyObs.scalars := by
      apply Vector.ext; intro i hi; exact absurd hi (Nat.not_lt_zero i)
    have hM : sm = perceivingEmptyObs.scalarMask := by
      apply Vector.ext; intro i hi; exact absurd hi (Nat.not_lt_zero i)
    subst hT; subst hS; subst hM; rfl

theorem relabelStructuredObs_perceivingCue
    (σ : PolyObsRelabel perceivingProbeInterface) (word : SensorWord) :
    relabelStructuredObs σ (perceivingCueObs word) =
      perceivingCueObs (relabelSensorWord σ word) := by
  cases h : relabelStructuredObs σ (perceivingCueObs word) with
  | mk toks _ scs sm =>
    have hT : toks = [relabelSensorWord σ word] := by
      have h1 := congrArg StructuredObs.tokens h
      have hP : relabelTokens σ [word] = [relabelSensorWord σ word] := by
        unfold relabelTokens
        simpa only [List.map_cons, List.map_nil, List.length_singleton] using
          permuteList_singleton (σ.tokenPerm 1) (relabelSensorWord σ word)
      exact h1.symm.trans hP
    have hS : scs = (perceivingCueObs (relabelSensorWord σ word)).scalars := by
      apply Vector.ext; intro i hi; exact absurd hi (Nat.not_lt_zero i)
    have hM : sm = (perceivingCueObs (relabelSensorWord σ word)).scalarMask := by
      apply Vector.ext; intro i hi; exact absurd hi (Nat.not_lt_zero i)
    subst hT; subst hS; subst hM; rfl

theorem relabelPolyPercept_perceiving
    (σ : PolyObsRelabel perceivingProbeInterface) (obs : StructuredObs 1 0)
    (mask : ActionMask perceivingProbeInterface.maxActions) (reward : Binary32) :
    relabelPolyPercept σ (perceivingProbePercept obs mask reward) =
      perceivingProbePercept (relabelStructuredObs σ obs) mask reward := by
  cases h : relabelPolyPercept σ (perceivingProbePercept obs mask reward) with
  | mk o av rw sigs =>
    have hO : o = relabelStructuredObs σ obs :=
      (congrArg PolyPercept.obs h).symm
    have hA : av = mask := (congrArg PolyPercept.available h).symm
    have hR : rw = reward := (congrArg PolyPercept.reward h).symm
    have hS : sigs = Vector.replicate 0 Binary32.zero := by
      apply Vector.ext; intro i hi; exact absurd hi (Nat.not_lt_zero i)
    subst hO; subst hA; subst hR; subst hS; rfl

theorem permutePolyPercept_perceiving
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (obs : StructuredObs 1 0)
    (mask : ActionMask perceivingProbeInterface.maxActions) (reward : Binary32) :
    permutePolyPercept π (perceivingProbePercept obs mask reward) =
      perceivingProbePercept obs (permuteActionMask π mask) reward := rfl

theorem permuteActionMask_all_eq {maxActions : Word.Count}
    (π : ActionPerm maxActions.word.toNat) :
    permuteActionMask π (ActionMask.all maxActions) = ActionMask.all maxActions := by
  cases h : permuteActionMask π (ActionMask.all maxActions) with
  | mk allowed _ =>
    have hEq : allowed = (ActionMask.all maxActions).allowed := by
      apply Vector.ext; intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      simp only [permuteActionMask, ActionMask.all, Vector.getElem_ofFn, Fin.getElem_fin,
        Vector.getElem_replicate] at hGet ⊢
      exact hGet.symm
    subst hEq; rfl

theorem perceivingProbeWorld_state_fst (idx : Fin 2 × Bool)
    (agent : PolyAgent perceivingProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt (perceivingProbeWorld idx) agent perceivingProbeStart t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := perceivingProbeWorld_state_fst idx agent t
    set s := PolyKernel.stateAt (perceivingProbeWorld idx) agent perceivingProbeStart t
    change ((perceivingProbeWorld idx).step s _).1 = t + 1
    dsimp only [perceivingProbeWorld]
    rw [ih]
    by_cases h0 : t = 0
    · subst h0; rfl
    · simp [h0]

theorem perceivingProbe_freezes12_same_action4 (hasCue : Bool)
    (rival : PolyAgent perceivingProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass perceivingProbeClass rival 1 2) :
    PolyKernel.actionAt (perceivingProbeWorld (⟨0, by decide⟩, hasCue)) rival
        perceivingProbeStart 4 =
      PolyKernel.actionAt (perceivingProbeWorld (⟨1, by decide⟩, hasCue)) rival
        perceivingProbeStart 4 := by
  have hMem1 :
      PolyKernel.memoryAt (perceivingProbeWorld (⟨0, by decide⟩, hasCue)) rival
          perceivingProbeStart 1 =
        PolyKernel.memoryAt (perceivingProbeWorld (⟨1, by decide⟩, hasCue)) rival
          perceivingProbeStart 1 := rfl
  have hPerGe2 : ∀ (t1 : Fin 2) (t : ℕ), 2 ≤ t →
      PolyKernel.perceptAt (perceivingProbeWorld (t1, hasCue)) rival perceivingProbeStart t =
        perceivingProbePercept
          (if hasCue then perceivingCueObs perceivingCueToken else perceivingEmptyObs)
          (ActionMask.all perceivingProbeInterface.maxActions)
          (if t = 3 then b32_neg16 else Binary32.zero) := by
    intro t1 t ht
    unfold PolyKernel.perceptAt
    have hFst := perceivingProbeWorld_state_fst (t1, hasCue) rival t
    set s := PolyKernel.stateAt (perceivingProbeWorld (t1, hasCue)) rival perceivingProbeStart t
    change (perceivingProbeWorld (t1, hasCue)).percept s = _
    dsimp only [perceivingProbeWorld]
    rw [hFst]
    have h0 : t ≠ 0 := by omega
    have h1 : t ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]
    by_cases h2 : t = 2
    · subst h2; rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t = 3 <;> simp [h3]
  refine (frozen (⟨0, by decide⟩, hasCue)).actionAt_eq_of_recent_eq (later := 3) hMem1
    fun k hle hwin => ?_
  have hkGe1 : 1 ≤ k := by omega
  exact (hPerGe2 ⟨0, by decide⟩ (1 + k) (by omega)).trans
    (hPerGe2 ⟨1, by decide⟩ (1 + k) (by omega)).symm

private theorem polyMemoryAt_eq_driven {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) :
    ∀ t : ℕ, PolyKernel.memoryAt world agent start t =
      PolyKernel.driven agent (fun k => PolyKernel.perceptAt world agent start k) t
  | 0 => rfl
  | t + 1 => by
    change (agent.act (PolyKernel.memoryAt world agent start t)
        (PolyKernel.perceptAt world agent start t)).2 =
      (agent.act (PolyKernel.driven agent (fun k => PolyKernel.perceptAt world agent start k) t)
        (PolyKernel.perceptAt world agent start t)).2
    rw [polyMemoryAt_eq_driven world agent start t]

private theorem polyActionAt_eq_response {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) (t : ℕ) :
    PolyKernel.actionAt world agent start t =
      PolyKernel.response agent (fun k => PolyKernel.perceptAt world agent start k) t := by
  unfold PolyKernel.actionAt PolyKernel.response
  rw [polyMemoryAt_eq_driven world agent start t]

private theorem perceivingProbeWorld_signal_eq (t1 : Fin 2) (s : ℕ × Fin 2) :
    ((perceivingProbeWorld (t1, false)).percept s).reward =
      ((perceivingProbeWorld (t1, true)).percept s).reward ∧
    ((perceivingProbeWorld (t1, false)).percept s).available =
      ((perceivingProbeWorld (t1, true)).percept s).available ∧
    ((perceivingProbeWorld (t1, false)).percept s).signals =
      ((perceivingProbeWorld (t1, true)).percept s).signals := by
  rcases s with ⟨n, a⟩
  rcases n with _ | _ | _ | _ | n <;> exact ⟨rfl, rfl, rfl⟩

theorem perceivingProbe_rewardOnly_same_action4 (t1 : Fin 2)
    (rival : PolyAgent perceivingProbeInterface)
    (hRO : PolyRunsAsRewardOnly perceivingProbeClass rival) :
    PolyKernel.actionAt (perceivingProbeWorld (t1, false)) rival perceivingProbeStart 4 =
      PolyKernel.actionAt (perceivingProbeWorld (t1, true)) rival perceivingProbeStart 4 := by
  obtain ⟨shadow, hDriv, hShadow⟩ := hRO
  let w0 := perceivingProbeWorld (t1, false)
  let w1 := perceivingProbeWorld (t1, true)
  have hSt : ∀ t : ℕ, ∀ k ≤ t,
      PolyKernel.stateAt w0 shadow perceivingProbeStart k =
        PolyKernel.stateAt w1 shadow perceivingProbeStart k := by
    intro t
    induction t with
    | zero =>
      intro k hk; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; rfl
    | succ t ih =>
      intro k hk
      by_cases hLe : k ≤ t
      · exact ih k hLe
      · have hkEq : k = t + 1 := by omega
        subst hkEq
        have hActEq : PolyKernel.actionAt w0 shadow perceivingProbeStart t =
            PolyKernel.actionAt w1 shadow perceivingProbeStart t := by
          rw [polyActionAt_eq_response w0 shadow perceivingProbeStart t,
            polyActionAt_eq_response w1 shadow perceivingProbeStart t]
          refine hDriv _ _ t fun j hj => ?_
          unfold PolyKernel.perceptAt
          rw [ih j hj]
          exact perceivingProbeWorld_signal_eq t1 _
        change w0.step (PolyKernel.stateAt w0 shadow perceivingProbeStart t)
            (PolyKernel.actionAt w0 shadow perceivingProbeStart t) =
          w1.step (PolyKernel.stateAt w1 shadow perceivingProbeStart t)
            (PolyKernel.actionAt w1 shadow perceivingProbeStart t)
        rw [ih t le_rfl, hActEq]; rfl
  have hAct4 : PolyKernel.actionAt w0 shadow perceivingProbeStart 4 =
      PolyKernel.actionAt w1 shadow perceivingProbeStart 4 := by
    rw [polyActionAt_eq_response w0 shadow perceivingProbeStart 4,
      polyActionAt_eq_response w1 shadow perceivingProbeStart 4]
    refine hDriv _ _ 4 fun j hj => ?_
    unfold PolyKernel.perceptAt
    rw [hSt 4 j hj]
    exact perceivingProbeWorld_signal_eq t1 _
  have hS0 : PolyKernel.actionAt w0 rival perceivingProbeStart 4 =
      PolyKernel.actionAt w0 shadow perceivingProbeStart 4 := (hShadow (t1, false) 4).2
  have hS1 : PolyKernel.actionAt w1 rival perceivingProbeStart 4 =
      PolyKernel.actionAt w1 shadow perceivingProbeStart 4 := (hShadow (t1, true) 4).2
  exact hS0.trans (hAct4.trans hS1.symm)

theorem perceivingProbe_freezes12_not_both (hasCue : Bool)
    (rival : PolyAgent perceivingProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass perceivingProbeClass rival 1 2) :
    ¬ (perceivingProbeTask.Goal (⟨0, by decide⟩, hasCue)
          (polyTraceOf (perceivingProbeWorld (⟨0, by decide⟩, hasCue)) rival
            perceivingProbeStart) ∧
       perceivingProbeTask.Goal (⟨1, by decide⟩, hasCue)
          (polyTraceOf (perceivingProbeWorld (⟨1, by decide⟩, hasCue)) rival
            perceivingProbeStart)) := by
  rintro ⟨h0, h1⟩
  have hEq := perceivingProbe_freezes12_same_action4 hasCue rival frozen
  change (PolyKernel.actionAt (perceivingProbeWorld (⟨0, by decide⟩, hasCue)) rival
    perceivingProbeStart 4).val = (perceivingGoalAction (⟨0, by decide⟩, hasCue)).val at h0
  change (PolyKernel.actionAt (perceivingProbeWorld (⟨1, by decide⟩, hasCue)) rival
    perceivingProbeStart 4).val = (perceivingGoalAction (⟨1, by decide⟩, hasCue)).val at h1
  rw [hEq] at h0
  cases hasCue <;> simp [perceivingGoalAction, otherFin2] at h0 h1 <;> omega

theorem perceivingProbe_rewardOnly_not_both (t1 : Fin 2)
    (rival : PolyAgent perceivingProbeInterface)
    (hRO : PolyRunsAsRewardOnly perceivingProbeClass rival) :
    ¬ (perceivingProbeTask.Goal (t1, false)
          (polyTraceOf (perceivingProbeWorld (t1, false)) rival perceivingProbeStart) ∧
       perceivingProbeTask.Goal (t1, true)
          (polyTraceOf (perceivingProbeWorld (t1, true)) rival perceivingProbeStart)) := by
  rintro ⟨h0, h1⟩
  have hEq := perceivingProbe_rewardOnly_same_action4 t1 rival hRO
  change (PolyKernel.actionAt (perceivingProbeWorld (t1, false)) rival
    perceivingProbeStart 4).val = (perceivingGoalAction (t1, false)).val at h0
  change (PolyKernel.actionAt (perceivingProbeWorld (t1, true)) rival
    perceivingProbeStart 4).val = (perceivingGoalAction (t1, true)).val at h1
  rw [hEq] at h0
  have hNe : t1.val ≠ (otherFin2 t1).val := fun h => otherFin2_ne t1 (Fin.ext h.symm)
  simp only [perceivingGoalAction, Bool.false_eq_true, ↓reduceIte] at h0 h1
  exact hNe (h0.symm.trans h1)

theorem perceivingProbe_freezes12_fails (rival : PolyAgent perceivingProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass perceivingProbeClass rival 1 2) :
    PolyDeterministicFails perceivingProbeTask rival := by
  by_contra hAll
  apply perceivingProbe_freezes12_not_both false rival frozen
  exact ⟨Classical.byContradiction fun h => hAll ⟨(⟨0, by decide⟩, false), h⟩,
    Classical.byContradiction fun h => hAll ⟨(⟨1, by decide⟩, false), h⟩⟩

theorem perceivingProbe_rewardOnly_fails (rival : PolyAgent perceivingProbeInterface)
    (hRO : PolyRunsAsRewardOnly perceivingProbeClass rival) :
    PolyDeterministicFails perceivingProbeTask rival := by
  by_contra hAll
  apply perceivingProbe_rewardOnly_not_both ⟨0, by decide⟩ rival hRO
  exact ⟨Classical.byContradiction fun h => hAll ⟨(⟨0, by decide⟩, false), h⟩,
    Classical.byContradiction fun h => hAll ⟨(⟨0, by decide⟩, true), h⟩⟩

def perceivingProbeOpenLoopComparator (stream : Rng.Xoshiro256) :
    PolyAgent perceivingProbeInterface where
  Memory := Rng.Xoshiro256
  initial := stream
  act mem percept :=
    let draw := mem.nextBelow perceivingProbeInterface.maxActions
    let chosen : PolyAction perceivingProbeInterface := ⟨draw.1.val.toNat, draw.1.property⟩
    (if percept.available.allowed[chosen] = true then chosen else percept.available.firstLegal,
      draw.2)
  legal _ percept := by
    dsimp only; split
    · assumption
    · exact percept.available.firstLegal_allowed

theorem perceivingProbeOpenLoopComparator_experienceFree (stream : Rng.Xoshiro256) :
    PolyExperienceFree (perceivingProbeOpenLoopComparator stream) :=
  ⟨fun s => (s.nextBelow perceivingProbeInterface.maxActions).2, fun _ _ => rfl⟩

def perceivingProbePublicSolvers (maxBytes maxEncode maxDecode maxMem : Nat)
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem) :
    PolyPublicSolverClass perceivingProbeInterface
      (fun agent => PolyCodecWithin agent maxBytes maxEncode maxDecode maxMem) where
  Params := Rng.Xoshiro256
  Admissible := fun _ => True
  nonempty := ⟨Rng.Xoshiro256.seed 0, trivial⟩
  solver := perceivingProbeOpenLoopComparator
  within _ _ := ⟨Unit, xoshiroLocalExactCodec, hB, hE, hD, hM, xoshiroLocalBounds.bytesLeHeap⟩

def perceivingProbeEmptyConstituents : PolyUncomposedConstituents perceivingProbeInterface :=
  ⟨Empty, fun e => nomatch e⟩

def perceivingProbeTrivialWiring (maxBytes maxEncode maxDecode maxMem : Nat)
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem) :
    PolySoundNaiveWiring perceivingProbeInterface
      (fun agent => PolyCodecWithin agent maxBytes maxEncode maxDecode maxMem)
      perceivingProbeEmptyConstituents where
  Params := Unit
  Admissible := fun _ => True
  nonempty := ⟨(), trivial⟩
  members _ := []
  wire _ _ := perceivingProbeOpenLoopComparator (Rng.Xoshiro256.seed 0)
  within _ _ := ⟨Unit, xoshiroLocalExactCodec, hB, hE, hD, hM, xoshiroLocalBounds.bytesLeHeap⟩

theorem perceivingProbe_activeRival_dichotomy
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    (rival : PolyAgent perceivingProbeInterface)
    (hAct : IsPolyActiveRival .monolithicTrackB perceivingProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      1 2 true
      (perceivingProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      perceivingProbeEmptyConstituents
      (perceivingProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rival) :
    PolyFreezesWithWindowOnClass perceivingProbeClass rival 1 2 ∨
      PolyRunsAsRewardOnly perceivingProbeClass rival := by
  rcases hAct with hFree | hReact | ⟨_, hRO⟩ | hExt | ⟨p, _, rfl⟩ |
      ⟨hSc, _⟩ | ⟨hSc, _⟩ | ⟨hSc, _⟩
  · exact Or.inl (hFree.freezesWithWindowOnClass perceivingProbeClass 1 2)
  · exact Or.inl (hReact.freezesWithWindowOnClass perceivingProbeClass 1 2)
  · exact Or.inr hRO
  · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithWindowOnClass perceivingProbeClass
    exact Or.inl (hFroz.mono_window hw)
  · exact Or.inl ((perceivingProbeOpenLoopComparator_experienceFree p).freezesWithWindowOnClass
      perceivingProbeClass 1 2)
  · exact Frame2Scope.noConfusion hSc
  · exact Frame2Scope.noConfusion hSc
  · exact Frame2Scope.noConfusion hSc

private theorem indicator_pair_sum_ge {P Q : Prop} {dP : Decidable (¬ P)} {dQ : Decidable (¬ Q)}
    {w : ℚ} (hNB : ¬ (P ∧ Q)) (hw : 0 ≤ w) :
    w ≤ (@ite ℚ (¬ P) dP w 0) + (@ite ℚ (¬ Q) dQ w 0) := by
  cases dP with
  | isTrue hnp =>
    cases dQ with
    | isTrue hnq => exact le_add_of_nonneg_right hw
    | isFalse hnnq => change w ≤ w + 0; rw [add_zero]
  | isFalse hnnp =>
    cases dQ with
    | isTrue hnq => change w ≤ 0 + w; rw [zero_add]
    | isFalse hnnq => exact False.elim (hNB ⟨Classical.byContradiction hnnp,
        Classical.byContradiction hnnq⟩)

private theorem regret_pair_sum_ge {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (hNB : ¬ (P ∧ Q)) :
    (1 : ℚ) ≤ (@ite ℚ P dP 0 1) + (@ite ℚ Q dQ 0 1) := by
  cases dP with
  | isTrue hp =>
    cases dQ with
    | isTrue hq => exact False.elim (hNB ⟨hp, hq⟩)
    | isFalse hnq => change (1 : ℚ) ≤ 0 + 1; rw [zero_add]
  | isFalse hnp =>
    cases dQ with
    | isTrue hq => change (1 : ℚ) ≤ 1 + 0; rw [add_zero]
    | isFalse hnq => change (1 : ℚ) ≤ 1 + 1; norm_num

private theorem regret_weighted_pair_sum_ge {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {w : ℚ} (hNB : ¬ (P ∧ Q)) (hw : 0 ≤ w) :
    w ≤ w * (@ite ℚ P dP 0 1) + w * (@ite ℚ Q dQ 0 1) := by
  rw [← mul_add]
  have h1 := mul_le_mul_of_nonneg_left (@regret_pair_sum_ge P Q dP dQ hNB) hw
  rwa [mul_one] at h1

private theorem q_four_ab {w a b c d : ℚ} (h1 : w ≤ a + b) (h2 : w ≤ c + d) :
    2 * w ≤ a + b + c + d := by
  have h := add_le_add h1 h2
  have hL : w + w = 2 * w := by ring
  have hR : (a + b) + (c + d) = a + b + c + d := by ring
  exact hL ▸ hR ▸ h

private theorem q_four_ac {w a b c d : ℚ} (h1 : w ≤ a + c) (h2 : w ≤ b + d) :
    2 * w ≤ a + b + c + d := by
  have h := add_le_add h1 h2
  have hL : w + w = 2 * w := by ring
  have hR : (a + c) + (b + d) = a + b + c + d := by ring
  exact hL ▸ hR ▸ h

private theorem q_four_one_ab {a b c d : ℚ} (h1 : 1 ≤ a + b) (h2 : 1 ≤ c + d) :
    2 ≤ a + b + c + d := by
  have h := add_le_add h1 h2
  have hL : (1 : ℚ) + 1 = 2 := by norm_num
  have hR : (a + b) + (c + d) = a + b + c + d := by ring
  exact hL ▸ hR ▸ h

private theorem q_four_one_ac {a b c d : ℚ} (h1 : 1 ≤ a + c) (h2 : 1 ≤ b + d) :
    2 ≤ a + b + c + d := by
  have h := add_le_add h1 h2
  have hL : (1 : ℚ) + 1 = 2 := by norm_num
  have hR : (a + c) + (b + d) = a + b + c + d := by ring
  exact hL ▸ hR ▸ h

theorem perceivingProbe_unionRivalMixture_highProb_fails
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    {failBound : ℚ} (hPos : 0 < failBound) (hHalf : failBound < 1 / 2)
    {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (RivalSeed : Type) (rivalDist : AcornVerif.Frame2.SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed perceivingProbeInterface)
    (hMix : IsPolyUnionRivalMixture .monolithicTrackB perceivingProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      1 2 true
      (perceivingProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      perceivingProbeEmptyConstituents
      (perceivingProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rivalDist rival) :
    ¬ PolyMeetsHighProb
      ((PolyHighProbSpec.ofPolyTask perceivingProbeTask dist failBound hPos (by linarith)).withDist
        rivalDist)
      rival := by
  intro hMet
  let i00 : Fin 2 × Bool := (⟨0, by decide⟩, false)
  let i10 : Fin 2 × Bool := (⟨1, by decide⟩, false)
  let i01 : Fin 2 × Bool := (⟨0, by decide⟩, true)
  let i11 : Fin 2 × Bool := (⟨1, by decide⟩, true)
  let bad : (Fin 2 × Bool) → RivalSeed → Prop := fun idx s =>
    ¬ perceivingProbeTask.Goal idx
      (polyTraceOf (perceivingProbeWorld idx) (rival.agent s) perceivingProbeStart)
  have h00 : rivalDist.failProb (bad i00) ≤ failBound := hMet i00
  have h10 : rivalDist.failProb (bad i10) ≤ failBound := hMet i10
  have h01 : rivalDist.failProb (bad i01) ≤ failBound := hMet i01
  have h11 : rivalDist.failProb (bad i11) ≤ failBound := hMet i11
  have hSum : (2 : ℚ) ≤ rivalDist.failProb (bad i00) + rivalDist.failProb (bad i10) +
      rivalDist.failProb (bad i01) + rivalDist.failProb (bad i11) := by
    have hTwo : (2 : ℚ) = ∑ s ∈ rivalDist.support, 2 * rivalDist.weight s := by
      rw [← Finset.mul_sum, rivalDist.sum_one, mul_one]
    rw [hTwo]
    unfold AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hw := rivalDist.nonneg s hs
    rcases perceivingProbe_activeRival_dichotomy hB hE hD hM (rival.agent s) (hMix s hs) with
      hFroz | hRO
    · exact q_four_ab
        (indicator_pair_sum_ge (perceivingProbe_freezes12_not_both false (rival.agent s) hFroz) hw)
        (indicator_pair_sum_ge (perceivingProbe_freezes12_not_both true (rival.agent s) hFroz) hw)
    · exact q_four_ac
        (indicator_pair_sum_ge
          (perceivingProbe_rewardOnly_not_both ⟨0, by decide⟩ (rival.agent s) hRO) hw)
        (indicator_pair_sum_ge
          (perceivingProbe_rewardOnly_not_both ⟨1, by decide⟩ (rival.agent s) hRO) hw)
  have hUb := add_le_add (add_le_add (add_le_add h00 h10) h01) h11
  have hLt := add_lt_add (add_lt_add (add_lt_add hHalf hHalf) hHalf) hHalf
  norm_num at hLt
  exact not_lt_of_ge (le_trans hSum hUb) hLt

theorem perceivingProbe_unionRivalMixture_regret_fails
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    {boundVal : ℚ} (hHalf : boundVal < 1 / 2)
    {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (RivalSeed : Type) (rivalDist : AcornVerif.Frame2.SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed perceivingProbeInterface)
    (hMix : IsPolyUnionRivalMixture .monolithicTrackB perceivingProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      1 2 true
      (perceivingProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      perceivingProbeEmptyConstituents
      (perceivingProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rivalDist rival) :
    ¬ PolyMeetsExpectedRegret
      (((perceivingProbeExpectedRegretSpec dist boundVal).upTo 4).withDist rivalDist)
      rival := by
  intro hMet
  let i00 : Fin 2 × Bool := (⟨0, by decide⟩, false)
  let i10 : Fin 2 × Bool := (⟨1, by decide⟩, false)
  let i01 : Fin 2 × Bool := (⟨0, by decide⟩, true)
  let i11 : Fin 2 × Bool := (⟨1, by decide⟩, true)
  let rOf : (Fin 2 × Bool) → RivalSeed → ℚ := fun idx s =>
    perceivingProbeRegret idx 4
      (polyTraceOf (perceivingProbeWorld idx) (rival.agent s) perceivingProbeStart)
  have h00 : rivalDist.expect (rOf i00) ≤ boundVal := by
    simpa [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
      perceivingProbeExpectedRegretSpec, perceivingProbeClass, rOf] using hMet i00 4 le_rfl
  have h10 : rivalDist.expect (rOf i10) ≤ boundVal := by
    simpa [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
      perceivingProbeExpectedRegretSpec, perceivingProbeClass, rOf] using hMet i10 4 le_rfl
  have h01 : rivalDist.expect (rOf i01) ≤ boundVal := by
    simpa [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
      perceivingProbeExpectedRegretSpec, perceivingProbeClass, rOf] using hMet i01 4 le_rfl
  have h11 : rivalDist.expect (rOf i11) ≤ boundVal := by
    simpa [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
      perceivingProbeExpectedRegretSpec, perceivingProbeClass, rOf] using hMet i11 4 le_rfl
  have hSum : (2 : ℚ) ≤ rivalDist.expect (rOf i00) + rivalDist.expect (rOf i10) +
      rivalDist.expect (rOf i01) + rivalDist.expect (rOf i11) := by
    have hTwo : (2 : ℚ) = ∑ s ∈ rivalDist.support, 2 * rivalDist.weight s := by
      rw [← Finset.mul_sum, rivalDist.sum_one, mul_one]
    rw [hTwo]
    unfold AcornVerif.Frame2.SeedDist.expect
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hw := rivalDist.nonneg s hs
    have hStep : (2 : ℚ) ≤ rOf i00 s + rOf i10 s + rOf i01 s + rOf i11 s := by
      dsimp only [rOf, perceivingProbeRegret]
      rcases perceivingProbe_activeRival_dichotomy hB hE hD hM (rival.agent s) (hMix s hs) with
        hFroz | hRO
      · exact q_four_one_ab
          (regret_pair_sum_ge (perceivingProbe_freezes12_not_both false (rival.agent s) hFroz))
          (regret_pair_sum_ge (perceivingProbe_freezes12_not_both true (rival.agent s) hFroz))
      · exact q_four_one_ac
          (regret_pair_sum_ge
            (perceivingProbe_rewardOnly_not_both ⟨0, by decide⟩ (rival.agent s) hRO))
          (regret_pair_sum_ge
            (perceivingProbe_rewardOnly_not_both ⟨1, by decide⟩ (rival.agent s) hRO))
    have hM := mul_le_mul_of_nonneg_left hStep hw
    have hL : rivalDist.weight s * 2 = 2 * rivalDist.weight s := by ring
    have hR : rivalDist.weight s * (rOf i00 s + rOf i10 s + rOf i01 s + rOf i11 s) =
        rivalDist.weight s * rOf i00 s + rivalDist.weight s * rOf i10 s +
        rivalDist.weight s * rOf i01 s + rivalDist.weight s * rOf i11 s := by ring
    exact hL ▸ hR ▸ hM
  have hUb := add_le_add (add_le_add (add_le_add h00 h10) h01) h11
  have hLt := add_lt_add (add_lt_add (add_lt_add hHalf hHalf) hHalf) hHalf
  norm_num at hLt
  exact not_lt_of_ge (le_trans hSum hUb) hLt

def perceivingProbeIntentPublicSolvers :
    AcornVerif.Intent.Frame2.PublicSolvers (ofPolyInterface perceivingProbeInterface) where
  Params := Rng.Xoshiro256
  Admissible := fun _ => True
  solver stream := ofPolyAgent (perceivingProbeOpenLoopComparator stream)

def perceivingProbeIntentConstituents :
    AcornVerif.Intent.Frame2.Constituents (ofPolyInterface perceivingProbeInterface) :=
  ofPolyConstituents perceivingProbeEmptyConstituents

def perceivingProbeIntentNaiveWiring :
    AcornVerif.Intent.Frame2.NaiveWiring (ofPolyInterface perceivingProbeInterface)
      perceivingProbeIntentConstituents where
  Params := Unit
  Admissible := fun _ => True
  members _ := []
  wire _ _ := ofPolyAgent (perceivingProbeOpenLoopComparator (Rng.Xoshiro256.seed 0))

abbrev perceivingWireEval
    (regime : AcornVerif.Intent.Frame2.Regime (ofPolyInterface perceivingProbeInterface)
      (ofPolyWorldClass perceivingProbeClass) perceivingProbeIntentConstituents) :
    AcornVerif.Intent.Frame2.Evaluation where
  iface := ofPolyInterface perceivingProbeInterface
  scope := .monolithicTrackB
  family := ofPolyWorldClass perceivingProbeClass
  requirePerceiving := true
  constituents := perceivingProbeIntentConstituents
  harnessStep i A s m :=
    AcornVerif.Intent.Frame2.closedLoopStep
      ((ofPolyWorldClass perceivingProbeClass).world i) A s m
  regime := regime

def perceivingWireFactoryDetView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  perceivingWireEval (.deterministic
    { Seed := Unit, horizon := 4, cutoff := 1, freezeWindow := 2
      Goal := perceivingProbeTask.Goal
      envelope := env, publicSolvers := perceivingProbeIntentPublicSolvers
      naiveWiring := perceivingProbeIntentNaiveWiring
      candidate :=
        { agent := fun _ =>
            ofPolyAgent (wireFactoryPolyAgent factory perceivingProbeWireInterface seed)
          stepWork := fun _ _ _ =>
            (factory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat } })

def perceivingWireFactoryHighProbView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) (failBound : Rat)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  perceivingWireEval (.highProb
    { Seed := UInt64, dist := dist, horizon := 4, cutoff := 1, freezeWindow := 2
      failBound := failBound, Goal := perceivingProbeTask.Goal, envelope := env
      publicSolvers := perceivingProbeIntentPublicSolvers
      naiveWiring := perceivingProbeIntentNaiveWiring
      candidate :=
        { agent := fun s =>
            ofPolyAgent (wireFactoryPolyAgent factory perceivingProbeWireInterface s)
          stepWork := fun _ _ _ =>
            (factory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat } })

def perceivingWireFactoryExpectedRegretView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) (boundVal : Rat)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  perceivingWireEval (.expectedRegret
    { Seed := UInt64, dist := dist, minHorizon := 4, maxHorizon := 4, cutoff := 1, freezeWindow := 2
      regret := perceivingProbeRegret, bound := fun _ => boundVal, envelope := env
      publicSolvers := perceivingProbeIntentPublicSolvers
      naiveWiring := perceivingProbeIntentNaiveWiring
      candidate :=
        { agent := fun s =>
            ofPolyAgent (wireFactoryPolyAgent factory perceivingProbeWireInterface s)
          stepWork := fun _ _ _ =>
            (factory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat } })

private theorem perceivingProbe_wireTrace_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (s : UInt64) (idx : Fin 2 × Bool) :
    traceOf (ofPolyWorld (perceivingProbeWorld idx))
      (ofPolyAgent (wireFactoryPolyAgent factory perceivingProbeWireInterface s))
      perceivingProbeStart =
      polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart :=
  traceOf_ofPolyAgent_eq_polyTraceOf (perceivingProbeWorld idx)
    (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart

theorem perceivingWireFactoryDetView_refutes_freezes12 {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState)
    (hFroz : PolyFreezesWithWindowOnClass perceivingProbeClass
      (wireFactoryPolyAgent factory perceivingProbeWireInterface seed) 1 2) :
    ¬ frame2Deliverable.record.Meets
      (perceivingWireFactoryDetView AgentState env seed factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1
  have hGoal : ∀ idx : Fin 2 × Bool, perceivingProbeTask.Goal idx
      (polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent factory perceivingProbeWireInterface seed)
        perceivingProbeStart) := fun idx => by
    rw [← perceivingProbe_wireTrace_eq]; exact hCand () idx
  exact perceivingProbe_freezes12_not_both false _ hFroz
    ⟨hGoal (⟨0, by decide⟩, false), hGoal (⟨1, by decide⟩, false)⟩

theorem perceivingWireFactoryDetView_refutes_rewardOnly {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState)
    (hRO : PolyRunsAsRewardOnly perceivingProbeClass
      (wireFactoryPolyAgent factory perceivingProbeWireInterface seed)) :
    ¬ frame2Deliverable.record.Meets
      (perceivingWireFactoryDetView AgentState env seed factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1
  have hGoal : ∀ idx : Fin 2 × Bool, perceivingProbeTask.Goal idx
      (polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent factory perceivingProbeWireInterface seed)
        perceivingProbeStart) := fun idx => by
    rw [← perceivingProbe_wireTrace_eq]; exact hCand () idx
  exact perceivingProbe_rewardOnly_not_both ⟨0, by decide⟩ _ hRO
    ⟨hGoal (⟨0, by decide⟩, false), hGoal (⟨0, by decide⟩, true)⟩

theorem perceivingWireFactoryDetView_refutes_const {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (perceivingWireFactoryDetView AgentState env seed
        (constWireFactory AgentState init wireEnv)) :=
  perceivingWireFactoryDetView_refutes_freezes12 env seed _
    ((constWireFactory_experienceFree AgentState init wireEnv
      perceivingProbeWireInterface seed).freezesWithWindowOnClass perceivingProbeClass 1 2)

theorem perceivingWireFactoryHighProbView_refutes_rewardOnly {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {failBound : Rat} (hHalf : failBound < 1 / 2)
    (factory : PolyWireFactory AgentState)
    (hRO : ∀ s ∈ dist.support, PolyRunsAsRewardOnly perceivingProbeClass
      (wireFactoryPolyAgent factory perceivingProbeWireInterface s)) :
    ¬ frame2Deliverable.record.Meets
      (perceivingWireFactoryHighProbView AgentState env dist failBound factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1; let pDist := toFrame2SeedDist dist
  have hFp : ∀ idx : Fin 2 × Bool, pDist.failProb (fun s => ¬ perceivingProbeTask.Goal idx
      (polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent factory perceivingProbeWireInterface s)
        perceivingProbeStart)) ≤ failBound := by
    intro idx; rw [toFrame2SeedDist_failProb]
    have hEq : (fun s => ¬ perceivingProbeTask.Goal idx (polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart)) =
      (fun s => ¬ perceivingProbeTask.Goal idx (traceOf (ofPolyWorld (perceivingProbeWorld idx))
        (ofPolyAgent (wireFactoryPolyAgent factory perceivingProbeWireInterface s))
        perceivingProbeStart)) := funext fun s => by rw [perceivingProbe_wireTrace_eq]
    rw [hEq]; exact hCand idx
  have hSum : (1 : ℚ) ≤
      pDist.failProb (fun s => ¬ perceivingProbeTask.Goal (⟨0, by decide⟩, false)
        (polyTraceOf (perceivingProbeWorld (⟨0, by decide⟩, false))
          (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart)) +
      pDist.failProb (fun s => ¬ perceivingProbeTask.Goal (⟨0, by decide⟩, true)
        (polyTraceOf (perceivingProbeWorld (⟨0, by decide⟩, true))
          (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart)) := by
    rw [← pDist.sum_one]; unfold AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNB := perceivingProbe_rewardOnly_not_both ⟨0, by decide⟩ _
      (hRO s ((mem_toFrame2SeedDist_iff dist s).mp hs))
    have hw := pDist.nonneg s hs
    exact indicator_pair_sum_ge hNB hw
  have hUb := add_le_add (hFp (⟨0, by decide⟩, false)) (hFp (⟨0, by decide⟩, true))
  have hLt := add_lt_add hHalf hHalf; norm_num at hLt
  exact not_lt_of_ge (le_trans hSum hUb) hLt

theorem perceivingWireFactoryHighProbView_refutes_const {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {failBound : Rat} (hHalf : failBound < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (perceivingWireFactoryHighProbView AgentState env dist failBound
        (constWireFactory AgentState init wireEnv)) :=
  perceivingWireFactoryHighProbView_refutes_rewardOnly env dist hHalf _ (fun s _ =>
    polySignalOnly_runsAsRewardOnly fun _ _ _ _ hA _ => by
      simp only [wireFactoryPolyAgent, constWireFactory, ite_self, hA]; rfl)

theorem perceivingWireFactoryExpectedRegretView_refutes_rewardOnly
    {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (factory : PolyWireFactory AgentState)
    (hRO : ∀ s ∈ dist.support, PolyRunsAsRewardOnly perceivingProbeClass
      (wireFactoryPolyAgent factory perceivingProbeWireInterface s)) :
    ¬ frame2Deliverable.record.Meets
      (perceivingWireFactoryExpectedRegretView AgentState env dist boundVal factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1; let pDist := toFrame2SeedDist dist
  have hExp : ∀ idx : Fin 2 × Bool, pDist.expect (fun s => perceivingProbeRegret idx 4
      (polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent factory perceivingProbeWireInterface s)
        perceivingProbeStart)) ≤ boundVal := by
    intro idx; rw [toFrame2SeedDist_expect]
    have hEq : (fun s => perceivingProbeRegret idx 4 (polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart)) =
      (fun s => perceivingProbeRegret idx 4 (traceOf (ofPolyWorld (perceivingProbeWorld idx))
        (ofPolyAgent (wireFactoryPolyAgent factory perceivingProbeWireInterface s))
        perceivingProbeStart)) := funext fun s => by rw [perceivingProbe_wireTrace_eq]
    rw [hEq]
    have hC := hCand idx 4 le_rfl
    dsimp only [perceivingWireFactoryExpectedRegretView, perceivingWireEval,
      ofPolyWorldClass] at hC
    exact hC
  have hSum : (1 : ℚ) ≤
      pDist.expect (fun s => perceivingProbeRegret (⟨0, by decide⟩, false) 4
        (polyTraceOf (perceivingProbeWorld (⟨0, by decide⟩, false))
          (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart)) +
      pDist.expect (fun s => perceivingProbeRegret (⟨0, by decide⟩, true) 4
        (polyTraceOf (perceivingProbeWorld (⟨0, by decide⟩, true))
          (wireFactoryPolyAgent factory perceivingProbeWireInterface s) perceivingProbeStart)) := by
    rw [← pDist.sum_one]
    unfold AcornVerif.Frame2.SeedDist.expect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNB := perceivingProbe_rewardOnly_not_both ⟨0, by decide⟩ _
      (hRO s ((mem_toFrame2SeedDist_iff dist s).mp hs))
    have hw := pDist.nonneg s hs
    unfold perceivingProbeRegret; dsimp only
    exact regret_weighted_pair_sum_ge hNB hw
  have hUb := add_le_add (hExp (⟨0, by decide⟩, false)) (hExp (⟨0, by decide⟩, true))
  have hLt := add_lt_add hHalf hHalf; norm_num at hLt
  exact not_lt_of_ge (le_trans hSum hUb) hLt

theorem perceivingWireFactoryExpectedRegretView_refutes_const
    {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (perceivingWireFactoryExpectedRegretView AgentState env dist boundVal
        (constWireFactory AgentState init wireEnv)) :=
  perceivingWireFactoryExpectedRegretView_refutes_rewardOnly env dist hHalf _ (fun s _ =>
    polySignalOnly_runsAsRewardOnly fun _ _ _ _ hA _ => by
      simp only [wireFactoryPolyAgent, constWireFactory, ite_self, hA]; rfl)

theorem perceivingWireFactoryExpectedRegretView_nonConstant
    {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope)
    (v : ImplementationVia frame2Deliverable
      (perceivingWireFactoryExpectedRegretView AgentState env dist boundVal)) :
    perceivingWireFactoryExpectedRegretView AgentState env dist boundVal
        (constWireFactory AgentState init wireEnv) ≠
      perceivingWireFactoryExpectedRegretView AgentState env dist boundVal v.subject :=
  v.nonConstant_of_refuted
    (perceivingWireFactoryExpectedRegretView_refutes_const env dist hHalf init wireEnv)

end AcornVerif.V2.AgentV2PerceivingFrame2Worlds
