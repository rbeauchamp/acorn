module

public import AcornVerif.V2.AgentV2Frame2Bridge

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds

open LeanIntent
open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2 AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

def regimeShiftEmptyObs : StructuredObs 0 0 where
  tokens := []
  tokensBounded := Nat.zero_le 0
  scalars := Vector.replicate 0 ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate 0 false

def regimeShiftPercept (mask : ActionMask binaryProbeInterface.maxActions) (reward : Binary32) :
    PolyPercept binaryProbeInterface where
  obs := regimeShiftEmptyObs
  available := mask
  reward := reward
  signals := Vector.replicate 0 Binary32.zero

def regimeShiftStart : ℕ × Fin 2 × Fin 2 := (0, ⟨0, by decide⟩, ⟨0, by decide⟩)

def regimeShiftProbeWorld (idx : Fin 2 × Fin 2) : PolyWorld binaryProbeInterface where
  State := ℕ × Fin 2 × Fin 2
  step s a :=
    if s.1 = 0 then (1, a, s.2.2)
    else if s.1 = 2 then (3, s.2.1, a)
    else (s.1 + 1, s.2.1, s.2.2)
  percept s :=
    if s.1 = 0 then
      regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    else if s.1 = 1 then
      regimeShiftPercept (singletonMask2 (otherFin2 s.2.1))
        (if s.2.1 = idx.1 then Binary32.one else Binary32.one.negate)
    else if s.1 = 2 then
      regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    else if s.1 = 3 then
      regimeShiftPercept (singletonMask2 s.2.2)
        (if s.2.2 = idx.2 then Binary32.one else Binary32.one.negate)
    else if s.1 = 4 then
      regimeShiftPercept (singletonMask2 s.2.2)
        (if s.2.2 = idx.2 then Binary32.one else Binary32.one.negate)
    else if s.1 = 5 ∨ s.1 = 6 then
      regimeShiftPercept (singletonMask2 s.2.2) Binary32.zero
    else
      regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero

def regimeShiftProbeClass : PolyWorldClass binaryProbeInterface where
  Index := Fin 2 × Fin 2
  world := regimeShiftProbeWorld
  start _ := regimeShiftStart

theorem regimeShiftProbeWorld_inj {i j : Fin 2 × Fin 2}
    (hw : regimeShiftProbeWorld i = regimeShiftProbeWorld j) : i = j := by
  injection hw with _ _ hPer
  have hP1 := congrArg (fun f => (f (1, ⟨0, by decide⟩, ⟨0, by decide⟩)).reward) hPer
  have hP3 := congrArg (fun f => (f (3, ⟨0, by decide⟩, ⟨0, by decide⟩)).reward) hPer
  have h01 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ :=
    fun ⟨v, hv⟩ => by
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases i with ⟨t1, u1⟩
  rcases j with ⟨t2, u2⟩
  have ht : t1 = t2 := by
    by_contra hNe
    rcases h01 t1 with rfl | rfl <;> rcases h01 t2 with rfl | rfl
    · exact hNe rfl
    · change Binary32.one = Binary32.one.negate at hP1; exact absurd hP1 (by decide)
    · change Binary32.one.negate = Binary32.one at hP1; exact absurd hP1 (by decide)
    · exact hNe rfl
  have hu : u1 = u2 := by
    by_contra hNe
    rcases h01 u1 with rfl | rfl <;> rcases h01 u2 with rfl | rfl
    · exact hNe rfl
    · change Binary32.one = Binary32.one.negate at hP3; exact absurd hP3 (by decide)
    · change Binary32.one.negate = Binary32.one at hP3; exact absurd hP3 (by decide)
    · exact hNe rfl
  subst ht; subst hu; rfl

def regimeShiftProbeTask : PolyTask binaryProbeInterface where
  family := regimeShiftProbeClass
  horizon := 7
  Goal idx tr := (tr 2).2.val = idx.1.val ∧ (tr 7).2.val = idx.2.val
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 2 (by decide), ← hEq 7 le_rfl]; exact holds
  sameWorld first second hw _ _ holds := by
    have hEq := regimeShiftProbeWorld_inj hw; subst hEq; exact holds

def regimeShiftProbeRegret (idx : Fin 2 × Fin 2) (_horizon : ℕ)
    (tr : ℕ → (regimeShiftProbeWorld idx).State × PolyAction binaryProbeInterface) : ℚ :=
  if (tr 2).2.val = idx.1.val ∧ (tr 7).2.val = idx.2.val then 0 else 1

def regimeShiftProbeExpectedRegretSpec {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (boundVal : ℚ) :
    PolyExpectedRegretSpec Seed binaryProbeInterface regimeShiftProbeClass where
  dist := dist
  regret := regimeShiftProbeRegret
  regretNonneg _ _ _ := by unfold regimeShiftProbeRegret; split <;> norm_num
  minHorizon := 7
  withinHorizon _ _ hMin _ _ hEq := by
    unfold regimeShiftProbeRegret
    rw [hEq 2 (by omega), hEq 7 hMin]
  bound _ := boundVal
  sameWorld first second hw _ _ _ := by have hEq := regimeShiftProbeWorld_inj hw; subst hEq; rfl

theorem relabelPolyPercept_regimeShift
    (σ : PolyObsRelabel binaryProbeInterface)
    (mask : ActionMask binaryProbeInterface.maxActions) (reward : Binary32) :
    relabelPolyPercept σ (regimeShiftPercept mask reward) = regimeShiftPercept mask reward :=
  relabelPolyPercept_binaryProbe σ (regimeShiftPercept mask reward)

theorem regimeShiftProbeWorld_state_fst (idx : Fin 2 × Fin 2)
    (agent : PolyAgent binaryProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt (regimeShiftProbeWorld idx) agent regimeShiftStart t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := regimeShiftProbeWorld_state_fst idx agent t
    set s := PolyKernel.stateAt (regimeShiftProbeWorld idx) agent regimeShiftStart t
    change ((regimeShiftProbeWorld idx).step s _).1 = t + 1
    dsimp only [regimeShiftProbeWorld]
    rw [ih]
    by_cases h0 : t = 0
    · subst h0; rfl
    · by_cases h2 : t = 2
      · subst h2; rfl
      · simp [h0, h2]

theorem regimeShiftProbe_freezes32_same_action7 (t1 : Fin 2)
    (rival : PolyAgent binaryProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass regimeShiftProbeClass rival 3 2) :
    PolyKernel.actionAt (regimeShiftProbeWorld (t1, ⟨0, by decide⟩)) rival regimeShiftStart 7 =
      PolyKernel.actionAt (regimeShiftProbeWorld (t1, ⟨1, by decide⟩)) rival
        regimeShiftStart 7 := by
  let w0 := regimeShiftProbeWorld (t1, ⟨0, by decide⟩)
  let w1 := regimeShiftProbeWorld (t1, ⟨1, by decide⟩)
  have hPerLt3 : ∀ (s : ℕ × Fin 2 × Fin 2), s.1 < 3 → w0.percept s = w1.percept s := by
    intro s hs
    dsimp only [w0, w1, regimeShiftProbeWorld]
    have h3 : s.1 ≠ 3 := by omega
    have h4 : s.1 ≠ 4 := by omega
    simp only [h3, h4, ↓reduceIte]
  have hLoopLe3 : ∀ t : ℕ, t ≤ 3 →
      PolyKernel.loop w0 rival regimeShiftStart t =
        PolyKernel.loop w1 rival regimeShiftStart t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hPrev := ih (by omega)
      have hFst : (PolyKernel.stateAt w0 rival regimeShiftStart t).1 = t :=
        regimeShiftProbeWorld_state_fst (t1, ⟨0, by decide⟩) rival t
      have hP : w0.percept (PolyKernel.loop w0 rival regimeShiftStart t).1 =
          w1.percept (PolyKernel.loop w0 rival regimeShiftStart t).1 :=
        hPerLt3 _ (by change (PolyKernel.stateAt w0 rival regimeShiftStart t).1 < 3
                      rw [hFst]; omega)
      change PolyKernel.interact w0 rival (PolyKernel.loop w0 rival regimeShiftStart t) =
        PolyKernel.interact w1 rival (PolyKernel.loop w1 rival regimeShiftStart t)
      unfold PolyKernel.interact
      rw [← hPrev, hP]
      rfl
  have hMem3 : PolyKernel.memoryAt w0 rival regimeShiftStart 3 =
      PolyKernel.memoryAt w1 rival regimeShiftStart 3 :=
    congrArg Prod.snd (hLoopLe3 3 le_rfl)
  have hSndConst : ∀ (t2 : Fin 2) (t : ℕ), 3 ≤ t →
      (PolyKernel.stateAt (regimeShiftProbeWorld (t1, t2)) rival regimeShiftStart t).2.2 =
        (PolyKernel.stateAt (regimeShiftProbeWorld (t1, t2)) rival regimeShiftStart 3).2.2 := by
    intro t2 t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => rfl
    | succ k ih =>
      have hFst := regimeShiftProbeWorld_state_fst (t1, t2) rival (3 + k)
      set s := PolyKernel.stateAt (regimeShiftProbeWorld (t1, t2)) rival regimeShiftStart (3 + k)
      change ((regimeShiftProbeWorld (t1, t2)).step s _).2.2 = _
      dsimp only [regimeShiftProbeWorld]
      rw [hFst]
      have h0 : 3 + k ≠ 0 := by omega
      have h2 : 3 + k ≠ 2 := by omega
      simp only [h0, h2, ↓reduceIte]
      exact ih (by omega)
  have hSnd3Eq :
      (PolyKernel.stateAt w0 rival regimeShiftStart 3).2.2 =
        (PolyKernel.stateAt w1 rival regimeShiftStart 3).2.2 :=
    congrArg (fun p => p.1.2.2) (hLoopLe3 3 le_rfl)
  have hPerGe5 : ∀ (t : ℕ), 5 ≤ t →
      PolyKernel.perceptAt w0 rival regimeShiftStart t =
        PolyKernel.perceptAt w1 rival regimeShiftStart t := by
    intro t ht
    unfold PolyKernel.perceptAt
    have hF0 := regimeShiftProbeWorld_state_fst (t1, ⟨0, by decide⟩) rival t
    have hF1 := regimeShiftProbeWorld_state_fst (t1, ⟨1, by decide⟩) rival t
    have hS0 := hSndConst ⟨0, by decide⟩ t (by omega)
    have hS1 := hSndConst ⟨1, by decide⟩ t (by omega)
    dsimp only [w0, w1, regimeShiftProbeWorld] at hF0 hF1 hS0 hS1 hSnd3Eq ⊢
    rw [hF0, hF1]
    have h0 : t ≠ 0 := by omega
    have h1 : t ≠ 1 := by omega
    have h2 : t ≠ 2 := by omega
    have h3 : t ≠ 3 := by omega
    have h4 : t ≠ 4 := by omega
    simp only [h0, h1, h2, h3, h4, ↓reduceIte]
    by_cases h56 : t = 5 ∨ t = 6
    · simp only [h56, ↓reduceIte]
      rw [hS0, hS1, hSnd3Eq]
    · simp only [h56, ↓reduceIte]
  refine (frozen (t1, ⟨0, by decide⟩)).actionAt_eq_of_recent_eq (later := 4) hMem3
    fun k hle hwin => ?_
  exact hPerGe5 (3 + k) (by omega)

theorem regimeShiftProbe_freezes32_not_both (t1 : Fin 2)
    (rival : PolyAgent binaryProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass regimeShiftProbeClass rival 3 2) :
    ¬ (regimeShiftProbeTask.Goal (t1, ⟨0, by decide⟩)
          (polyTraceOf (regimeShiftProbeWorld (t1, ⟨0, by decide⟩)) rival regimeShiftStart) ∧
       regimeShiftProbeTask.Goal (t1, ⟨1, by decide⟩)
         (polyTraceOf (regimeShiftProbeWorld (t1, ⟨1, by decide⟩))
           rival regimeShiftStart)) := by
  rintro ⟨h0, h1⟩
  have hEq := regimeShiftProbe_freezes32_same_action7 t1 rival frozen
  have hA0 : (PolyKernel.actionAt (regimeShiftProbeWorld (t1, ⟨0, by decide⟩)) rival
      regimeShiftStart 7).val = 0 := h0.2
  have hA1 : (PolyKernel.actionAt (regimeShiftProbeWorld (t1, ⟨1, by decide⟩)) rival
      regimeShiftStart 7).val = 1 := h1.2
  rw [hEq] at hA0; omega

theorem regimeShiftProbe_freezes32_fails (rival : PolyAgent binaryProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass regimeShiftProbeClass rival 3 2) :
    PolyDeterministicFails regimeShiftProbeTask rival := by
  by_contra hAll
  apply regimeShiftProbe_freezes32_not_both ⟨0, by decide⟩ rival frozen
  exact ⟨Classical.byContradiction fun h =>
      hAll ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), h⟩,
    Classical.byContradiction fun h =>
      hAll ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), h⟩⟩

theorem regimeShiftProbe_activeRival_not_both
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    (rival : PolyAgent binaryProbeInterface)
    (hAct : IsPolyActiveRival .monolithicTrackB regimeShiftProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      3 2 false
      (binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      binaryProbeEmptyConstituents
      (binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rival) :
    ¬ (regimeShiftProbeTask.Goal (⟨0, by decide⟩, ⟨0, by decide⟩)
          (polyTraceOf (regimeShiftProbeWorld (⟨0, by decide⟩, ⟨0, by decide⟩)) rival
            regimeShiftStart) ∧
       regimeShiftProbeTask.Goal (⟨0, by decide⟩, ⟨1, by decide⟩)
          (polyTraceOf (regimeShiftProbeWorld (⟨0, by decide⟩, ⟨1, by decide⟩)) rival
            regimeShiftStart)) := by
  rcases hAct with hFree | hReact | ⟨hPerc, _⟩ | hExt | ⟨p, _, rfl⟩ |
      ⟨hSc, _⟩ | ⟨hSc, _⟩ | ⟨hSc, _⟩
  · exact regimeShiftProbe_freezes32_not_both ⟨0, by decide⟩ rival
      (hFree.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
  · exact regimeShiftProbe_freezes32_not_both ⟨0, by decide⟩ rival
      (hReact.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
  · exact Bool.noConfusion hPerc
  · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithWindowOnClass regimeShiftProbeClass
    exact regimeShiftProbe_freezes32_not_both ⟨0, by decide⟩ rival (hFroz.mono_window hw)
  · exact regimeShiftProbe_freezes32_not_both ⟨0, by decide⟩ _
      ((binaryProbeOpenLoopComparator_experienceFree p).freezesWithWindowOnClass
        regimeShiftProbeClass 3 2)
  · exact Frame2Scope.noConfusion hSc
  · exact Frame2Scope.noConfusion hSc
  · exact Frame2Scope.noConfusion hSc

theorem regimeShiftProbe_unionRivalMixture_highProb_fails
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    {failBound : ℚ} (hPos : 0 < failBound) (hHalf : failBound < 1 / 2)
    {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (RivalSeed : Type) (rivalDist : AcornVerif.Frame2.SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed binaryProbeInterface)
    (hMix : IsPolyUnionRivalMixture .monolithicTrackB regimeShiftProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      3 2 false
      (binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      binaryProbeEmptyConstituents
      (binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rivalDist rival) :
    ¬ PolyMeetsHighProb
      ((PolyHighProbSpec.ofPolyTask regimeShiftProbeTask dist failBound hPos (by linarith)).withDist
        rivalDist)
      rival := by
  intro hMet
  let i0 : Fin 2 × Fin 2 := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let i1 : Fin 2 × Fin 2 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let bad0 : RivalSeed → Prop := fun s =>
    ¬ regimeShiftProbeTask.Goal i0
      (polyTraceOf (regimeShiftProbeWorld i0) (rival.agent s) regimeShiftStart)
  let bad1 : RivalSeed → Prop := fun s =>
    ¬ regimeShiftProbeTask.Goal i1
      (polyTraceOf (regimeShiftProbeWorld i1) (rival.agent s) regimeShiftStart)
  have h0 : rivalDist.failProb bad0 ≤ failBound := hMet i0
  have h1 : rivalDist.failProb bad1 ≤ failBound := hMet i1
  have hSum : (1 : ℚ) ≤ rivalDist.failProb bad0 + rivalDist.failProb bad1 := by
    rw [← rivalDist.sum_one]
    unfold AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNB := regimeShiftProbe_activeRival_not_both hB hE hD hM (rival.agent s) (hMix s hs)
    have hw := rivalDist.nonneg s hs
    split_ifs with hb0 hb1 hb1
    · exact False.elim (hNB ⟨hb0, hb1⟩)
    · rw [zero_add]
    · rw [add_zero]
    · exact le_add_of_nonneg_right hw
  have hLt : failBound + failBound < 1 := by
    have h := add_lt_add hHalf hHalf
    rwa [add_halves] at h
  exact not_lt.mpr (hSum.trans (add_le_add h0 h1)) hLt

theorem regimeShiftProbe_unionRivalMixture_regret_fails
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    {boundVal : ℚ} (hHalf : boundVal < 1 / 2)
    {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (RivalSeed : Type) (rivalDist : AcornVerif.Frame2.SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed binaryProbeInterface)
    (hMix : IsPolyUnionRivalMixture .monolithicTrackB regimeShiftProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      3 2 false
      (binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      binaryProbeEmptyConstituents
      (binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rivalDist rival) :
    ¬ PolyMeetsExpectedRegret
      (((regimeShiftProbeExpectedRegretSpec dist boundVal).upTo 7).withDist rivalDist)
      rival := by
  intro hMet
  let i0 : Fin 2 × Fin 2 := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let i1 : Fin 2 × Fin 2 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let rOf : (Fin 2 × Fin 2) → RivalSeed → ℚ := fun idx s =>
    regimeShiftProbeRegret idx 7
      (polyTraceOf (regimeShiftProbeWorld idx) (rival.agent s) regimeShiftStart)
  have h0 : rivalDist.expect (rOf i0) ≤ boundVal := by
    simpa [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
      regimeShiftProbeExpectedRegretSpec, regimeShiftProbeClass, rOf] using hMet i0 7 le_rfl
  have h1 : rivalDist.expect (rOf i1) ≤ boundVal := by
    simpa [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
      regimeShiftProbeExpectedRegretSpec, regimeShiftProbeClass, rOf] using hMet i1 7 le_rfl
  have hSum : (1 : ℚ) ≤ rivalDist.expect (rOf i0) + rivalDist.expect (rOf i1) := by
    rw [← rivalDist.sum_one]
    unfold AcornVerif.Frame2.SeedDist.expect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNB := regimeShiftProbe_activeRival_not_both hB hE hD hM (rival.agent s) (hMix s hs)
    have hw := rivalDist.nonneg s hs
    dsimp only [rOf, regimeShiftProbeRegret]
    split_ifs with g0 g1 g1
    · exact False.elim (hNB ⟨g0, g1⟩)
    · rw [mul_zero, zero_add, mul_one]
    · rw [mul_one, mul_zero, add_zero]
    · rw [mul_one]; exact le_add_of_nonneg_right hw
  have hLt : boundVal + boundVal < 1 := by
    have h := add_lt_add hHalf hHalf
    rwa [add_halves] at h
  exact not_lt.mpr (hSum.trans (add_le_add h0 h1)) hLt

abbrev regimeShiftWireEval
    (regime : AcornVerif.Intent.Frame2.Regime (ofPolyInterface binaryProbeInterface)
      (ofPolyWorldClass regimeShiftProbeClass) binaryProbeIntentConstituents) :
    AcornVerif.Intent.Frame2.Evaluation where
  iface := ofPolyInterface binaryProbeInterface
  scope := .monolithicTrackB
  family := ofPolyWorldClass regimeShiftProbeClass
  requirePerceiving := false
  constituents := binaryProbeIntentConstituents
  harnessStep i A s m :=
    AcornVerif.Intent.Frame2.closedLoopStep
      ((ofPolyWorldClass regimeShiftProbeClass).world i) A s m
  regime := regime

def regimeShiftWireFactoryDetView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  regimeShiftWireEval (.deterministic
    { Seed := Unit, horizon := 7, cutoff := 3, freezeWindow := 2
      Goal := regimeShiftProbeTask.Goal
      envelope := env, publicSolvers := binaryProbeIntentPublicSolvers
      naiveWiring := binaryProbeIntentNaiveWiring
      candidate :=
        { agent := fun _ =>
            ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface seed)
          stepWork := fun _ _ _ =>
            (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat } })

def regimeShiftWireFactoryHighProbView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) (failBound : Rat)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  regimeShiftWireEval (.highProb
    { Seed := UInt64, dist := dist, horizon := 7, cutoff := 3, freezeWindow := 2
      failBound := failBound, Goal := regimeShiftProbeTask.Goal, envelope := env
      publicSolvers := binaryProbeIntentPublicSolvers
      naiveWiring := binaryProbeIntentNaiveWiring
      candidate :=
        { agent := fun s =>
            ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s)
          stepWork := fun _ _ _ =>
            (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat } })

def regimeShiftWireFactoryExpectedRegretView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) (boundVal : Rat)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  regimeShiftWireEval (.expectedRegret
    { Seed := UInt64, dist := dist, minHorizon := 7, maxHorizon := 7, cutoff := 3, freezeWindow := 2
      regret := regimeShiftProbeRegret, bound := fun _ => boundVal, envelope := env
      publicSolvers := binaryProbeIntentPublicSolvers
      naiveWiring := binaryProbeIntentNaiveWiring
      candidate :=
        { agent := fun s =>
            ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s)
          stepWork := fun _ _ _ =>
            (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat } })

private theorem regimeShiftProbe_wireTrace_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (s : UInt64) (idx : Fin 2 × Fin 2) :
    traceOf (ofPolyWorld (regimeShiftProbeWorld idx))
      (ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s))
      regimeShiftStart =
      polyTraceOf (regimeShiftProbeWorld idx)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) regimeShiftStart :=
  traceOf_ofPolyAgent_eq_polyTraceOf (regimeShiftProbeWorld idx)
    (wireFactoryPolyAgent factory binaryProbeWireInterface s) regimeShiftStart

theorem regimeShiftWireFactoryDetView_refutes_freezes32 {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState)
    (hFroz : PolyFreezesWithWindowOnClass regimeShiftProbeClass
      (wireFactoryPolyAgent factory binaryProbeWireInterface seed) 3 2) :
    ¬ frame2Deliverable.record.Meets
      (regimeShiftWireFactoryDetView AgentState env seed factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1
  have hGoal : ∀ idx : Fin 2 × Fin 2, regimeShiftProbeTask.Goal idx
      (polyTraceOf (regimeShiftProbeWorld idx)
        (wireFactoryPolyAgent factory binaryProbeWireInterface seed)
        regimeShiftStart) := fun idx => by
    rw [← regimeShiftProbe_wireTrace_eq]; exact hCand () idx
  exact regimeShiftProbe_freezes32_not_both ⟨0, by decide⟩ _ hFroz
    ⟨hGoal (⟨0, by decide⟩, ⟨0, by decide⟩),
     hGoal (⟨0, by decide⟩, ⟨1, by decide⟩)⟩

theorem regimeShiftWireFactoryDetView_refutes_const {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (regimeShiftWireFactoryDetView AgentState env seed
        (constWireFactory AgentState init wireEnv)) :=
  regimeShiftWireFactoryDetView_refutes_freezes32 env seed _
    ((constWireFactory_experienceFree AgentState init wireEnv
      binaryProbeWireInterface seed).freezesWithWindowOnClass regimeShiftProbeClass 3 2)

theorem regimeShiftWireFactoryExpectedRegretView_refutes_freezes32
    {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (factory : PolyWireFactory AgentState)
    (hFroz : ∀ s ∈ dist.support, PolyFreezesWithWindowOnClass regimeShiftProbeClass
      (wireFactoryPolyAgent factory binaryProbeWireInterface s) 3 2) :
    ¬ frame2Deliverable.record.Meets
      (regimeShiftWireFactoryExpectedRegretView AgentState env dist boundVal factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1; let pDist := toFrame2SeedDist dist
  have hExp : ∀ idx : Fin 2 × Fin 2, pDist.expect (fun s => regimeShiftProbeRegret idx 7
      (polyTraceOf (regimeShiftProbeWorld idx)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s)
        regimeShiftStart)) ≤ boundVal := by
    intro idx; rw [toFrame2SeedDist_expect]
    have hEq : (fun s => regimeShiftProbeRegret idx 7 (polyTraceOf (regimeShiftProbeWorld idx)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) regimeShiftStart)) =
      (fun s => regimeShiftProbeRegret idx 7 (traceOf (ofPolyWorld (regimeShiftProbeWorld idx))
        (ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s))
        regimeShiftStart)) := funext fun s => by rw [regimeShiftProbe_wireTrace_eq]
    rw [hEq]; exact hCand idx 7 le_rfl
  have hSum : (1 : ℚ) ≤
      pDist.expect (fun s => regimeShiftProbeRegret (⟨0, by decide⟩, ⟨0, by decide⟩) 7
        (polyTraceOf (regimeShiftProbeWorld (⟨0, by decide⟩, ⟨0, by decide⟩))
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) regimeShiftStart)) +
      pDist.expect (fun s => regimeShiftProbeRegret (⟨0, by decide⟩, ⟨1, by decide⟩) 7
        (polyTraceOf (regimeShiftProbeWorld (⟨0, by decide⟩, ⟨1, by decide⟩))
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) regimeShiftStart)) := by
    rw [← pDist.sum_one]
    unfold AcornVerif.Frame2.SeedDist.expect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNB := regimeShiftProbe_freezes32_not_both ⟨0, by decide⟩ _
      (hFroz s ((mem_toFrame2SeedDist_iff dist s).mp hs))
    have hw := pDist.nonneg s hs
    unfold regimeShiftProbeRegret; dsimp only
    split_ifs with hg0 hg1 hg1
    · exact False.elim (hNB ⟨hg0, hg1⟩)
    · rw [mul_zero, zero_add, mul_one]
    · rw [mul_one, mul_zero, add_zero]
    · rw [mul_one]; exact le_add_of_nonneg_right hw
  have h00 := hExp (⟨0, by decide⟩, ⟨0, by decide⟩)
  have h01 := hExp (⟨0, by decide⟩, ⟨1, by decide⟩)
  have hLt : boundVal + boundVal < 1 := by
    have h := add_lt_add hHalf hHalf
    rwa [add_halves] at h
  exact not_lt.mpr (hSum.trans (add_le_add h00 h01)) hLt

theorem regimeShiftWireFactoryExpectedRegretView_refutes_const
    {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (regimeShiftWireFactoryExpectedRegretView AgentState env dist boundVal
        (constWireFactory AgentState init wireEnv)) :=
  regimeShiftWireFactoryExpectedRegretView_refutes_freezes32 env dist hHalf _ (fun s _ =>
    (constWireFactory_experienceFree AgentState init wireEnv
      binaryProbeWireInterface s).freezesWithWindowOnClass regimeShiftProbeClass 3 2)

theorem regimeShiftWireFactoryExpectedRegretView_nonConstant
    {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope)
    (v : ImplementationVia frame2Deliverable
      (regimeShiftWireFactoryExpectedRegretView AgentState env dist boundVal)) :
    regimeShiftWireFactoryExpectedRegretView AgentState env dist boundVal
        (constWireFactory AgentState init wireEnv) ≠
      regimeShiftWireFactoryExpectedRegretView AgentState env dist boundVal v.subject :=
  v.nonConstant_of_refuted
    (regimeShiftWireFactoryExpectedRegretView_refutes_const env dist hHalf init wireEnv)

end AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
