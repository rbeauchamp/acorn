module

public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.Frame2Linkage
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace AcornVerif.Intent.Frame2Implementation

open LeanIntent
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.RealSwiftTd
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2Frame2
open AcornVerif.Intent.Decisions
open AcornVerif.Intent.Frame2
open AcornVerif.Intent.Frame2.Linkage

def binaryProbeTask : PolyTask binaryProbeInterface where
  family := binaryProbeClass
  horizon := 2
  Goal target tr := (tr 2).2.val = target.val
  withinHorizon _ tr₁ tr₂ hEq holds := by rw [← hEq 2 le_rfl]; exact holds
  sameWorld first second hw _ _ holds := by
    have hEq := binaryProbeWorld_inj hw; subst hEq; exact holds

def binaryProbeRegret (target : Fin 2) (_horizon : ℕ)
    (tr : ℕ → (binaryProbeWorld target).State × PolyAction binaryProbeInterface) : ℚ :=
  if (tr 2).2.val = target.val then 0 else 1

def binaryProbeExpectedRegretSpec {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (boundVal : ℚ) :
    PolyExpectedRegretSpec Seed binaryProbeInterface binaryProbeClass where
  dist := dist
  regret := binaryProbeRegret
  regretNonneg _ _ _ := by unfold binaryProbeRegret; split <;> norm_num
  minHorizon := 2
  withinHorizon _ _ hMin _ _ hEq := by unfold binaryProbeRegret; rw [hEq 2 hMin]
  bound _ := boundVal
  sameWorld first second hw _ _ _ := by have hEq := binaryProbeWorld_inj hw; subst hEq; rfl

private def swap64 (a b x : UInt64) : UInt64 := if x = a then b else if x = b then a else x
private theorem swap64_inv (a b x : UInt64) : swap64 a b (swap64 a b x) = x := by
  dsimp only [swap64]
  by_cases hxa : x = a
  · rw [hxa]; by_cases hba : b = a <;> simp [hba]
  · by_cases hxb : x = b
    · rw [hxb]; simp
    · simp [hxa, hxb]
theorem fixedWidth_obsHash_relabel_collision (iface : PolyInterface)
    {M : Nat} (hM : M < 2 ^ 64) (enc : SensorWord → Fin M) :
    ∃ (t₁ t₂ : SensorWord) (σ : PolyObsRelabel iface),
      t₁ ≠ t₂ ∧ enc t₁ = enc t₂ ∧
      relabelSensorWord σ ⟨0, 0⟩ = t₁ ∧ relabelSensorWord σ ⟨0, 1⟩ = t₂ := by
  have hNotInj : ¬ Function.Injective (fun v : Fin (M + 1) => enc ⟨0, v.val.toUInt64⟩) := by
    intro hInj; have hCard := Fintype.card_le_of_injective _ hInj
    simp only [Fintype.card_fin] at hCard; omega
  rw [Function.Injective] at hNotInj; push Not at hNotInj
  obtain ⟨v₁, v₂, hEqEnc, hNeFin⟩ := hNotInj
  let w₁ : UInt64 := v₁.val.toUInt64; let w₂ : UInt64 := v₂.val.toUInt64
  have hw1 : w₁.toNat = v₁.val := Nat.mod_eq_of_lt (by omega)
  have hw2 : w₂.toNat = v₂.val := Nat.mod_eq_of_lt (by omega)
  have hwNe : w₁ ≠ w₂ := fun hEq => hNeFin (Fin.ext (by rw [← hw1, ← hw2, hEq]))
  let u := swap64 0 w₁ 1
  have hTau1_0 : swap64 0 w₁ 0 = w₁ := by simp [swap64]
  have hw1NeU : w₁ ≠ u := fun hEq => by
    have hBack := congrArg (swap64 0 w₁) hEq
    have hTw1 : swap64 0 w₁ w₁ = 0 := by dsimp only [swap64]; by_cases h : w₁ = 0 <;> simp [h]
    rw [swap64_inv, hTw1] at hBack; exact absurd hBack (by decide)
  have hTau2_w1 : swap64 u w₂ w₁ = w₁ := by dsimp only [swap64]; simp [hw1NeU, hwNe]
  have hTau2_u : swap64 u w₂ u = w₂ := by simp [swap64]
  let σ : PolyObsRelabel iface :=
    { PolyObsRelabel.id iface with
      valuePerm := fun c =>
        if c = 0 then
          { toFun := fun x => swap64 u w₂ (swap64 0 w₁ x)
            invFun := fun x => swap64 0 w₁ (swap64 u w₂ x)
            left_inv := fun x => by rw [swap64_inv, swap64_inv]
            right_inv := fun x => by rw [swap64_inv, swap64_inv] }
        else { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl } }
  refine ⟨⟨0, w₁⟩, ⟨0, w₂⟩, σ, fun h => hwNe (congrArg SensorWord.value h), hEqEnc, ?_, ?_⟩
  · change (⟨(PolyObsRelabel.id iface).channelPerm.toFun 0, swap64 u w₂ (swap64 0 w₁ 0)⟩ :
      SensorWord) = ⟨0, w₁⟩; rw [hTau1_0, hTau2_w1]; rfl
  · change (⟨(PolyObsRelabel.id iface).channelPerm.toFun 0, swap64 u w₂ (swap64 0 w₁ 1)⟩ :
      SensorWord) = ⟨0, w₂⟩; rw [show swap64 0 w₁ 1 = u from rfl, hTau2_u]; rfl

theorem binaryProbe_freezes0_same_action2 (rival : PolyAgent binaryProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass binaryProbeClass rival 1 0) :
    PolyKernel.actionAt (binaryProbeWorld ⟨0, by decide⟩) rival (0, false) 2 =
      PolyKernel.actionAt (binaryProbeWorld ⟨1, by decide⟩) rival (0, false) 2 := by
  have hMem1 :
      PolyKernel.memoryAt (binaryProbeWorld ⟨0, by decide⟩) rival (0, false) 1 =
        PolyKernel.memoryAt (binaryProbeWorld ⟨1, by decide⟩) rival (0, false) 1 := rfl
  have hPer2 : ∀ target : Fin 2,
      PolyKernel.perceptAt (binaryProbeWorld target) rival (0, false) 2 =
        binaryProbePercept Binary32.zero := by
    intro target
    unfold PolyKernel.perceptAt
    have hFst := binaryProbeWorld_raw_state_fst target rival 2
    change (if (PolyKernel.stateAt (binaryProbeWorld target) rival (0, false) 2).1 = 1 then
      binaryProbePercept (if (PolyKernel.stateAt (binaryProbeWorld target) rival (0, false) 2).2
        then Binary32.one else Binary32.one.negate)
      else binaryProbePercept Binary32.zero) = binaryProbePercept Binary32.zero
    rw [hFst]; rfl
  refine (frozen ⟨0, by decide⟩).actionAt_eq_of_recent_eq (later := 1) hMem1 fun k hle hwin => ?_
  have hk : k = 1 := by omega
  subst hk
  exact (hPer2 ⟨0, by decide⟩).trans (hPer2 ⟨1, by decide⟩).symm

theorem binaryProbe_freezes0_not_both (rival : PolyAgent binaryProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass binaryProbeClass rival 1 0) :
    ¬ (binaryProbeTask.Goal ⟨0, by decide⟩
          (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩) rival (0, false)) ∧
       binaryProbeTask.Goal ⟨1, by decide⟩
          (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩) rival (0, false))) := by
  rintro ⟨h0, h1⟩
  have hEq := binaryProbe_freezes0_same_action2 rival frozen
  change (PolyKernel.actionAt (binaryProbeWorld ⟨0, by decide⟩) rival (0, false) 2).val = 0 at h0
  change (PolyKernel.actionAt (binaryProbeWorld ⟨1, by decide⟩) rival (0, false) 2).val = 1 at h1
  rw [hEq] at h0; omega

theorem binaryProbe_freezes0_fails (rival : PolyAgent binaryProbeInterface)
    (frozen : PolyFreezesWithWindowOnClass binaryProbeClass rival 1 0) :
    PolyDeterministicFails binaryProbeTask rival := by
  by_contra hAll
  apply binaryProbe_freezes0_not_both rival frozen
  exact ⟨Classical.byContradiction fun h => hAll ⟨⟨0, by decide⟩, h⟩,
    Classical.byContradiction fun h => hAll ⟨⟨1, by decide⟩, h⟩⟩

def binaryProbeOpenLoopComparator (stream : Rng.Xoshiro256) : PolyAgent binaryProbeInterface where
  Memory := Rng.Xoshiro256
  initial := stream
  act mem percept :=
    let draw := mem.nextBelow binaryProbeInterface.maxActions
    let chosen : PolyAction binaryProbeInterface := ⟨draw.1.val.toNat, draw.1.property⟩
    (if percept.available.allowed[chosen] = true then chosen else percept.available.firstLegal,
      draw.2)
  legal _ percept := by
    dsimp only; split
    · assumption
    · exact percept.available.firstLegal_allowed

theorem binaryProbeOpenLoopComparator_experienceFree (stream : Rng.Xoshiro256) :
    PolyExperienceFree (binaryProbeOpenLoopComparator stream) :=
  ⟨fun s => (s.nextBelow binaryProbeInterface.maxActions).2, fun _ _ => rfl⟩

def chargeWorkSite {site α : Type} (s : site) : ℕ → α → CostedWith site α
  | 0, a => CostedWith.pure a
  | 1, a => CostedWith.op s a
  | n + 2, a => CostedWith.charge s (chargeWorkSite s (n + 1) a)
theorem chargeWorkSite_val {site α : Type} (s : site) :
    ∀ (n : ℕ) (a : α), (chargeWorkSite s n a).val = a
  | 0, a => CostedWith.pure_val a
  | 1, a => CostedWith.op_val s a
  | n + 2, a => (CostedWith.charge_val s _).trans (chargeWorkSite_val s (n + 1) a)
theorem chargeWorkSite_within {site α : Type} (s : site) : ∀ (n : ℕ) (a : α) (κ : site → ℕ),
    (chargeWorkSite s n a).Within κ (n * κ s)
  | 0, a, κ => by simp only [chargeWorkSite, Nat.zero_mul]; exact CostedWith.pure_within a κ
  | 1, a, κ => by simp only [chargeWorkSite, Nat.one_mul]; exact CostedWith.op_within s a κ
  | n + 2, a, κ => by
    simp only [chargeWorkSite]
    refine (CostedWith.charge_within (site := s) (chargeWorkSite_within s (n + 1) a κ)).mono ?_
    show κ s + (n + 1) * κ s ≤ (n + 2) * κ s
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul]; omega
def exactCodecOfBoundedSite {site α : Type} (s : site) {format : Format α}
    (be : format.BoundedExact) : ExactCodec α site where
  format := format
  exact := be.exact
  budget := ⟨be.bounds.maxBytes, be.bounds.maxEncodeSteps, be.bounds.maxDecodeSteps,
    be.bounds.maxHeapBytes⟩
  encodedBounded := be.encodedBounded
  encodeCosted v := chargeWorkSite s be.bounds.maxEncodeSteps (format.encode v)
  decodeCosted bytes := chargeWorkSite s be.bounds.maxDecodeSteps (format.decode bytes)
  encodeMatches v := chargeWorkSite_val s _ _
  decodeMatches bytes := chargeWorkSite_val s _ _
  encodeWork κ := be.bounds.maxEncodeSteps * κ s
  decodeWork κ := be.bounds.maxDecodeSteps * κ s
  encodeWithin κ v := chargeWorkSite_within s _ _ κ
  decodeWithin κ bytes := chargeWorkSite_within s _ _ κ
  encodeUnitBound := by simp
  decodeUnitBound := by simp
def xoshiroFormatLocal : Format Rng.Xoshiro256 :=
  ((u64Codec.format.pair u64Codec.format).pair (u64Codec.format.pair u64Codec.format)).map
    (fun nested => ⟨nested.1.1, nested.1.2, nested.2.1, nested.2.2⟩)
    (fun stream => ((stream.s0, stream.s1), (stream.s2, stream.s3)))
def xoshiroFormatLocal_boundedExact : xoshiroFormatLocal.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact
      (Format.pair_boundedExact (Format.ofCodecBounded u64Codec_boundedCanonical)
        (Format.ofCodecBounded u64Codec_boundedCanonical))
      (Format.pair_boundedExact (Format.ofCodecBounded u64Codec_boundedCanonical)
        (Format.ofCodecBounded u64Codec_boundedCanonical)))
    (fun stream => by cases stream; rfl)
    (fun nested => by rcases nested with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl)
def xoshiroLocalBounds : CodecResourceBounds := xoshiroFormatLocal_boundedExact.bounds
def xoshiroLocalExactCodec : ExactCodec Rng.Xoshiro256 Unit :=
  exactCodecOfBoundedSite () xoshiroFormatLocal_boundedExact
def binaryProbePublicSolvers (maxBytes maxEncode maxDecode maxMem : Nat)
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem) :
    PolyPublicSolverClass binaryProbeInterface
      (fun agent => PolyCodecWithin agent maxBytes maxEncode maxDecode maxMem) where
  Params := Rng.Xoshiro256
  Admissible := fun _ => True
  nonempty := ⟨Rng.Xoshiro256.seed 0, trivial⟩
  solver := binaryProbeOpenLoopComparator
  within _ _ := ⟨Unit, xoshiroLocalExactCodec, hB, hE, hD, hM, xoshiroLocalBounds.bytesLeHeap⟩
def binaryProbeEmptyConstituents : PolyUncomposedConstituents binaryProbeInterface :=
  ⟨Empty, fun e => nomatch e⟩
def binaryProbeTrivialWiring (maxBytes maxEncode maxDecode maxMem : Nat)
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem) :
    PolySoundNaiveWiring binaryProbeInterface
      (fun agent => PolyCodecWithin agent maxBytes maxEncode maxDecode maxMem)
      binaryProbeEmptyConstituents where
  Params := Unit
  Admissible := fun _ => True
  nonempty := ⟨(), trivial⟩
  members _ := []
  wire _ _ := binaryProbeOpenLoopComparator (Rng.Xoshiro256.seed 0)
  within _ _ := ⟨Unit, xoshiroLocalExactCodec, hB, hE, hD, hM, xoshiroLocalBounds.bytesLeHeap⟩

theorem binaryProbe_activeRival_not_both
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    (rival : PolyAgent binaryProbeInterface)
    (hAct : IsPolyActiveRival .monolithicTrackB binaryProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      1 0 false
      (binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      binaryProbeEmptyConstituents
      (binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rival) :
    ¬ (binaryProbeTask.Goal ⟨0, by decide⟩
          (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩) rival (0, false)) ∧
       binaryProbeTask.Goal ⟨1, by decide⟩
          (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩) rival (0, false))) := by
  rcases hAct with hFree | hReact | ⟨hPerc, _⟩ | hFroz | ⟨p, _, rfl⟩ |
      ⟨hSc, _⟩ | ⟨hSc, _⟩ | ⟨hSc, _⟩
  · exact binaryProbe_freezes0_not_both rival
      (hFree.freezesWithWindowOnClass binaryProbeClass 1 0)
  · exact binaryProbe_freezes0_not_both rival
      (hReact.freezesWithWindowOnClass binaryProbeClass 1 0)
  · exact Bool.noConfusion hPerc
  · obtain ⟨r, _, t, ht, w, hw, post, postLegal, rfl⟩ := hFroz
    have hw0 : w = 0 := Nat.eq_zero_of_le_zero hw; subst hw0
    exact binaryProbe_freezes0_not_both _
      ((polyFreezeWindowAt_freezesWithWindowOnClass binaryProbeClass t 0 r post postLegal).mono_time
        ht)
  · exact binaryProbe_freezes0_not_both _
      ((binaryProbeOpenLoopComparator_experienceFree p).freezesWithWindowOnClass
        binaryProbeClass 1 0)
  · exact Frame2Scope.noConfusion hSc
  · exact Frame2Scope.noConfusion hSc
  · exact Frame2Scope.noConfusion hSc

theorem binaryProbe_unionRivalMixture_highProb_fails
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    {failBound : ℚ} (hPos : 0 < failBound) (hHalf : failBound < 1 / 2)
    {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (RivalSeed : Type) (rivalDist : AcornVerif.Frame2.SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed binaryProbeInterface)
    (hMix : IsPolyUnionRivalMixture .monolithicTrackB binaryProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      1 0 false
      (binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      binaryProbeEmptyConstituents
      (binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rivalDist rival) :
    ¬ PolyMeetsHighProb
      ((PolyHighProbSpec.ofPolyTask binaryProbeTask dist failBound hPos (by linarith)).withDist
        rivalDist)
      rival := by
  intro hMet
  let bad0 : RivalSeed → Prop := fun s =>
    ¬ binaryProbeTask.Goal ⟨0, by decide⟩
      (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩) (rival.agent s) (0, false))
  let bad1 : RivalSeed → Prop := fun s =>
    ¬ binaryProbeTask.Goal ⟨1, by decide⟩
      (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩) (rival.agent s) (0, false))
  have h0 : rivalDist.failProb bad0 ≤ failBound := hMet ⟨0, by decide⟩
  have h1 : rivalDist.failProb bad1 ≤ failBound := hMet ⟨1, by decide⟩
  have hSum : (1 : ℚ) ≤ rivalDist.failProb bad0 + rivalDist.failProb bad1 := by
    rw [← rivalDist.sum_one]
    unfold AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNotBoth := binaryProbe_activeRival_not_both hB hE hD hM (rival.agent s) (hMix s hs)
    have hw := rivalDist.nonneg s hs
    split_ifs with hb0 hb1 hb1
    · exact False.elim (hNotBoth ⟨hb0, hb1⟩)
    · linarith
    · linarith
    · linarith
  linarith

theorem binaryProbe_unionRivalMixture_regret_fails
    {maxBytes maxEncode maxDecode maxMem : Nat}
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    {boundVal : ℚ} (hHalf : boundVal < 1 / 2)
    {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (RivalSeed : Type) (rivalDist : AcornVerif.Frame2.SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed binaryProbeInterface)
    (hMix : IsPolyUnionRivalMixture .monolithicTrackB binaryProbeClass
      (fun a => PolyCodecWithin a maxBytes maxEncode maxDecode maxMem)
      1 0 false
      (binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      binaryProbeEmptyConstituents
      (binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM)
      rivalDist rival) :
    ¬ PolyMeetsExpectedRegret
      (((binaryProbeExpectedRegretSpec dist boundVal).withDist rivalDist).upTo 2)
      rival := by
  intro hMet
  have h0 := hMet ⟨0, by decide⟩ 2 le_rfl
  have h1 := hMet ⟨1, by decide⟩ 2 le_rfl
  simp only [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
    binaryProbeExpectedRegretSpec, le_refl, and_self, ↓reduceIte] at h0 h1
  have hSum : (1 : ℚ) ≤
      rivalDist.expect (fun s => binaryProbeRegret ⟨0, by decide⟩ 2
        (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩) (rival.agent s) (0, false))) +
      rivalDist.expect (fun s => binaryProbeRegret ⟨1, by decide⟩ 2
        (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩) (rival.agent s) (0, false))) := by
    rw [← rivalDist.sum_one]
    unfold AcornVerif.Frame2.SeedDist.expect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNotBoth := binaryProbe_activeRival_not_both hB hE hD hM (rival.agent s) (hMix s hs)
    have hw := rivalDist.nonneg s hs
    unfold binaryProbeRegret
    by_cases hg0 :
        (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩) (rival.agent s) (0, false) 2).2.val = 0
    · by_cases hg1 :
          (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩) (rival.agent s) (0, false) 2).2.val = 1
      · exact False.elim (hNotBoth ⟨hg0, hg1⟩)
      · simp only [hg0, hg1, ↓reduceIte, mul_zero, mul_one, zero_add, le_rfl]
    · by_cases hg1 :
          (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩) (rival.agent s) (0, false) 2).2.val = 1
      · simp only [hg0, hg1, ↓reduceIte, mul_one, mul_zero, add_zero, le_rfl]
      · simp only [hg0, hg1, ↓reduceIte, mul_one]; linarith
  have h0' : rivalDist.expect (fun s => binaryProbeRegret ⟨0, by decide⟩ 2
      (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩) (rival.agent s) (0, false))) ≤ boundVal := h0
  have h1' : rivalDist.expect (fun s => binaryProbeRegret ⟨1, by decide⟩ 2
      (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩) (rival.agent s) (0, false))) ≤ boundVal := h1
  linarith

def binaryProbeDetSpec (maxBytes maxEncode maxDecode maxMem maxWork : Nat)
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem) :
    TrackBRungSpec Unit binaryProbeInterface where
  scope := .monolithicTrackB
  task := binaryProbeTask
  maxBytes := maxBytes
  maxEncodeWork := maxEncode
  maxDecodeWork := maxDecode
  maxMemoryBytes := maxMem
  maxWorkPerStep := maxWork
  cutoff := 1
  freezeWindow := 0
  cutoffPos := by decide
  beforeHorizon := show 1 < 2 by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM

def binaryProbeHighProbSpec {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (failBound : ℚ) (hPos : 0 < failBound) (hHalf : failBound < 1 / 2)
    (maxBytes maxEncode maxDecode maxMem maxWork : Nat)
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem) :
    TrackBHighProbSpec Seed binaryProbeInterface where
  scope := .monolithicTrackB
  family := binaryProbeClass
  spec := PolyHighProbSpec.ofPolyTask binaryProbeTask dist failBound hPos (by linarith)
  maxBytes := maxBytes
  maxEncodeWork := maxEncode
  maxDecodeWork := maxDecode
  maxMemoryBytes := maxMem
  maxWorkPerStep := maxWork
  cutoff := 1
  freezeWindow := 0
  cutoffPos := by decide
  beforeHorizon := show 1 < 2 by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM

def binaryProbeRegretSpec {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed) (boundVal : ℚ)
    (maxBytes maxEncode maxDecode maxMem maxWork : Nat)
    (hB : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM : xoshiroLocalBounds.maxHeapBytes ≤ maxMem) :
    TrackBExpectedRegretSpec Seed binaryProbeInterface where
  scope := .monolithicTrackB
  family := binaryProbeClass
  spec := binaryProbeExpectedRegretSpec dist boundVal
  maxHorizon := 2
  maxBytes := maxBytes
  maxEncodeWork := maxEncode
  maxDecodeWork := maxDecode
  maxMemoryBytes := maxMem
  maxWorkPerStep := maxWork
  cutoff := 1
  freezeWindow := 0
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers maxBytes maxEncode maxDecode maxMem hB hE hD hM
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring maxBytes maxEncode maxDecode maxMem hB hE hD hM

def wireFactoryTrackBCandidate {AgentState : WireInterface → Type} {Seed : Type}
    (factory : PolyWireFactory AgentState) (toSeed : Seed → UInt64)
    {stateFmt : Format (AgentState binaryProbeWireInterface)} (stateBe : stateFmt.BoundedExact)
    (costSite : Type) (codecSite : costSite)
    (stepCosted : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
      CostedWith costSite
        (PolyAction binaryProbeInterface × AgentState binaryProbeWireInterface))
    (stepMatchesAll : ∀ s m p, (stepCosted m p).val =
      (wireFactoryPolyAgent factory binaryProbeWireInterface (toSeed s)).act m p)
    (stepWork : CostsOf costSite → Nat)
    (stepWithin : ∀ κ m p, (stepCosted m p).Within κ (stepWork κ)) :
    TrackBCandidate Seed binaryProbeInterface where
  seeded := ⟨fun s => wireFactoryPolyAgent factory binaryProbeWireInterface (toSeed s)⟩
  costSite := costSite
  codec _ := exactCodecOfBoundedSite codecSite stateBe
  actCosted _ m p := stepCosted m p
  actMatches s m p := stepMatchesAll s m p
  stepWork _ κ := stepWork κ
  stepWithin _ κ m p := stepWithin κ m p

theorem blendedSeam_trackBRungStatement
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory) (seed : UInt64)
    (hNoExp : seedExploresAt2 seam.seedToRng seed = false)
    {stateFmt : Format (AgentState binaryProbeWireInterface)} (stateBe : stateFmt.BoundedExact)
    {costSite : Type} (codecSite : costSite)
    (stepCosted : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
      CostedWith costSite
        (PolyAction binaryProbeInterface × AgentState binaryProbeWireInterface))
    (stepMatches : ∀ m p, (stepCosted m p).val = factory.step binaryProbeWireInterface m p)
    (stepWork : CostsOf costSite → Nat)
    (stepWithin : ∀ κ m p, (stepCosted m p).Within κ (stepWork κ))
    {maxBytes maxEncode maxDecode maxMem maxWork : Nat}
    (hB0 : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE0 : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD0 : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM0 : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    (hBC : stateBe.bounds.maxBytes ≤ maxBytes) (hEC : stateBe.bounds.maxEncodeSteps ≤ maxEncode)
    (hDC : stateBe.bounds.maxDecodeSteps ≤ maxDecode) (hMC : stateBe.bounds.maxHeapBytes ≤ maxMem)
    (hWC : stepWork (fun _ => 1) ≤ maxWork) :
    TrackBRungStatement
      (binaryProbeDetSpec maxBytes maxEncode maxDecode maxMem maxWork hB0 hE0 hD0 hM0)
      (wireFactoryTrackBCandidate factory (fun _ : Unit => seed) stateBe costSite codecSite
        stepCosted
        (fun _ m p => (stepMatches m p).trans
          (wireFactoryPolyAgent_act_eq factory binaryProbeWireInterface seed
            seam.step_legal m p).symm)
        stepWork stepWithin) := by
  have hJoint : ∀ idx : Fin 2,
      PolyJointRelabelTraceInvariant (binaryProbeWorld idx) (0, false)
        (binaryProbeTask.Goal idx)
        (fun _ : Unit => wireFactoryPolyAgent factory binaryProbeWireInterface seed) :=
    fun idx π σ _ => seam.joint_solves_of_not_explores seed hNoExp idx π σ
  have hMeets : PolyDeterministicMeets binaryProbeTask
      ⟨fun _ : Unit => wireFactoryPolyAgent factory binaryProbeWireInterface seed⟩ := by
    intro _ idx
    have hId := seam.joint_solves_of_not_explores seed hNoExp idx
      (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface)
    have hA2 := (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (binaryProbeWorld idx))
      (wireFactoryPolyAgent factory binaryProbeWireInterface seed) (0, false) 2).trans
      (actionAt_relabelPolyWorld_id (binaryProbeWorld idx)
        (wireFactoryPolyAgent factory binaryProbeWireInterface seed) (0, false) 2)
    change (PolyKernel.actionAt (binaryProbeWorld idx)
      (wireFactoryPolyAgent factory binaryProbeWireInterface seed) (0, false) 2).val = idx.val
    dsimp only at hId
    rw [show (ActionPerm.id binaryProbeInterface.maxActions.word.toNat).invFun _ = _ from rfl,
      hA2] at hId; exact hId
  exact
    { frame2 :=
        { cutoffPos := show 0 < 1 by decide
          beforeHorizon := show 1 < 2 by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨costSite, exactCodecOfBoundedSite codecSite stateBe, hBC, hEC, hDC, hMC,
              stateBe.bounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            binaryProbe_freezes0_fails rival (free.freezesWithWindowOnClass binaryProbeClass 1 0)
          beatsReactive := fun rival react =>
            binaryProbe_freezes0_fails rival (react.freezesWithWindowOnClass binaryProbeClass 1 0)
          beatsRewardOnly := fun h => Bool.noConfusion h
          beatsStopsLearning := fun rival _ t ht w hw post postLegal => by
            have hw0 : w = 0 := Nat.eq_zero_of_le_zero hw; subst hw0
            exact binaryProbe_freezes0_fails _
              ((polyFreezeWindowAt_freezesWithWindowOnClass binaryProbeClass t 0 rival
                post postLegal).mono_time ht)
          beatsPublicSolver := fun stream _ =>
            binaryProbe_freezes0_fails (binaryProbeOpenLoopComparator stream)
              ((binaryProbeOpenLoopComparator_experienceFree stream).freezesWithWindowOnClass
                binaryProbeClass 1 0)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨hBC, hEC, hDC, hMC, stateBe.bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => hWC }

theorem blendedSeam_trackBHighProbStatement
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory) (dist : AcornVerif.Frame2.SeedDist UInt64)
    {failBound : ℚ} (hPos : 0 < failBound) (hHalf : failBound < 1 / 2)
    (hExpLe : dist.failProb (fun s => seedExploresAt2 seam.seedToRng s = true) ≤ failBound)
    {stateFmt : Format (AgentState binaryProbeWireInterface)} (stateBe : stateFmt.BoundedExact)
    {costSite : Type} (codecSite : costSite)
    (stepCosted : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
      CostedWith costSite
        (PolyAction binaryProbeInterface × AgentState binaryProbeWireInterface))
    (stepMatches : ∀ m p, (stepCosted m p).val = factory.step binaryProbeWireInterface m p)
    (stepWork : CostsOf costSite → Nat)
    (stepWithin : ∀ κ m p, (stepCosted m p).Within κ (stepWork κ))
    {maxBytes maxEncode maxDecode maxMem maxWork : Nat}
    (hB0 : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE0 : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD0 : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM0 : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    (hBC : stateBe.bounds.maxBytes ≤ maxBytes) (hEC : stateBe.bounds.maxEncodeSteps ≤ maxEncode)
    (hDC : stateBe.bounds.maxDecodeSteps ≤ maxDecode) (hMC : stateBe.bounds.maxHeapBytes ≤ maxMem)
    (hWC : stepWork (fun _ => 1) ≤ maxWork) :
    TrackBHighProbStatement
      (binaryProbeHighProbSpec dist failBound hPos hHalf maxBytes maxEncode maxDecode maxMem maxWork
        hB0 hE0 hD0 hM0)
      (wireFactoryTrackBCandidate factory id stateBe costSite codecSite stepCosted
        (fun s m p => (stepMatches m p).trans
          (wireFactoryPolyAgent_act_eq factory binaryProbeWireInterface s seam.step_legal m p).symm)
        stepWork stepWithin) := by
  have hJoint :
      PolyJointRelabelHighProbInvariant
        (PolyHighProbSpec.ofPolyTask binaryProbeTask dist failBound hPos (by linarith))
        ⟨fun s => wireFactoryPolyAgent factory binaryProbeWireInterface s⟩ := by
    intro π σ idx
    refine le_trans (dist.failProb_mono fun s _ hNot => ?_) hExpLe
    cases hE : seedExploresAt2 seam.seedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (seam.joint_solves_of_not_explores s hE idx π σ))
  have hMeets :
      PolyMeetsHighProb
        (PolyHighProbSpec.ofPolyTask binaryProbeTask dist failBound hPos (by linarith))
        ⟨fun s => wireFactoryPolyAgent factory binaryProbeWireInterface s⟩ := by
    intro idx
    have hId := hJoint (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface) idx
    have hEq : (fun s => ¬ binaryProbeTask.Goal idx
        (polyTraceOf (binaryProbeWorld idx)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) =
      (fun s => ¬ binaryProbeTask.Goal idx (fun t =>
        (PolyKernel.stateAt
          (permutePolyWorld (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
            (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (binaryProbeWorld idx)))
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) t,
         (ActionPerm.id binaryProbeInterface.maxActions.word.toNat).invFun
          (PolyKernel.actionAt
            (permutePolyWorld (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
              (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (binaryProbeWorld idx)))
            (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) t)))) := by
      funext s; apply propext; apply not_congr
      have hA2 :=
        (actionAt_permutePolyWorld_id
          (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (binaryProbeWorld idx))
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2).trans
        (actionAt_relabelPolyWorld_id (binaryProbeWorld idx)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2)
      change (PolyKernel.actionAt (binaryProbeWorld idx)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2).val = idx.val ↔
        ((ActionPerm.id binaryProbeInterface.maxActions.word.toNat).invFun
          (PolyKernel.actionAt
            (permutePolyWorld (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
              (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (binaryProbeWorld idx)))
            (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2)).val = idx.val
      rw [hA2]; rfl
    change dist.failProb (fun s => ¬ binaryProbeTask.Goal idx
      (polyTraceOf (binaryProbeWorld idx)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) ≤ failBound
    rw [hEq]; exact hId
  exact
    { frame2 :=
        { cutoffPos := show 0 < 1 by decide
          beforeHorizon := show 1 < 2 by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨costSite, exactCodecOfBoundedSite codecSite stateBe, hBC, hEC, hDC, hMC,
              stateBe.bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            binaryProbe_unionRivalMixture_highProb_fails hB0 hE0 hD0 hM0 hPos hHalf dist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨hBC, hEC, hDC, hMC, stateBe.bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => hWC }

theorem blendedSeam_trackBExpectedRegretStatement
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory) (dist : AcornVerif.Frame2.SeedDist UInt64)
    {boundVal : ℚ} (hHalf : boundVal < 1 / 2)
    (hExpLe : dist.expect (fun s => if seedExploresAt2 seam.seedToRng s then 1 else 0) ≤ boundVal)
    {stateFmt : Format (AgentState binaryProbeWireInterface)} (stateBe : stateFmt.BoundedExact)
    {costSite : Type} (codecSite : costSite)
    (stepCosted : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
      CostedWith costSite
        (PolyAction binaryProbeInterface × AgentState binaryProbeWireInterface))
    (stepMatches : ∀ m p, (stepCosted m p).val = factory.step binaryProbeWireInterface m p)
    (stepWork : CostsOf costSite → Nat)
    (stepWithin : ∀ κ m p, (stepCosted m p).Within κ (stepWork κ))
    {maxBytes maxEncode maxDecode maxMem maxWork : Nat}
    (hB0 : xoshiroLocalBounds.maxBytes ≤ maxBytes)
    (hE0 : xoshiroLocalBounds.maxEncodeSteps ≤ maxEncode)
    (hD0 : xoshiroLocalBounds.maxDecodeSteps ≤ maxDecode)
    (hM0 : xoshiroLocalBounds.maxHeapBytes ≤ maxMem)
    (hBC : stateBe.bounds.maxBytes ≤ maxBytes) (hEC : stateBe.bounds.maxEncodeSteps ≤ maxEncode)
    (hDC : stateBe.bounds.maxDecodeSteps ≤ maxDecode) (hMC : stateBe.bounds.maxHeapBytes ≤ maxMem)
    (hWC : stepWork (fun _ => 1) ≤ maxWork) :
    TrackBExpectedRegretStatement
      (binaryProbeRegretSpec dist boundVal maxBytes maxEncode maxDecode maxMem maxWork
        hB0 hE0 hD0 hM0)
      (wireFactoryTrackBCandidate factory id stateBe costSite codecSite stepCosted
        (fun s m p => (stepMatches m p).trans
          (wireFactoryPolyAgent_act_eq factory binaryProbeWireInterface s seam.step_legal m p).symm)
        stepWork stepWithin) := by
  have hJoint :
      PolyJointRelabelExpectedRegretInvariant
        (binaryProbeExpectedRegretSpec dist boundVal)
        ⟨fun s => wireFactoryPolyAgent factory binaryProbeWireInterface s⟩ := by
    intro π σ idx _ _
    refine le_trans (dist.expect_mono fun s _ => ?_) hExpLe
    unfold binaryProbeExpectedRegretSpec binaryProbeRegret; dsimp only
    cases hE : seedExploresAt2 seam.seedToRng s with
    | true => split <;> norm_num
    | false =>
      have hSol := seam.joint_solves_of_not_explores s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld idx)))
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2)).val = idx.val
          then (0 : ℚ) else 1) = 0; simp only [hSol, ↓reduceIte])
  exact
    { frame2 :=
        { cutoffPos := show 0 < 1 by decide
          beforeHorizon := show 1 < 2 by decide
          horizonActive := le_rfl
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨costSite, exactCodecOfBoundedSite codecSite stateBe, hBC, hEC, hDC, hMC,
              stateBe.bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            binaryProbe_unionRivalMixture_regret_fails hB0 hE0 hD0 hM0 hHalf dist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨hBC, hEC, hDC, hMC, stateBe.bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => hWC }

theorem wireSession_handshake_initializes_agent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64) :
    Acorn.Wire.Session.step (factory.opsFor w) .awaitingHandshake
      (.handshake ⟨currentProtocolVersion, w, seed⟩) =
      .ok (.handshakeAck ⟨currentProtocolVersion, factory.agentId, factory.buildId,
          factory.envelope w⟩,
        .active (factory.init w seed) 0) := by
  simp [Acorn.Wire.Session.step, PolyWireFactory.opsFor]

theorem wireSession_step_realizes_closedLoopStep {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (W : PolyWorld w.iface) (s : W.State) (agent : AgentState w)
    (t : Nat) (ht : t < 2 ^ 64) :
    let out := factory.step w agent (W.percept s)
    Acorn.Wire.Session.step (factory.opsFor w) (.active agent t)
      (.stepPercept ⟨t.toUInt64, W.percept s⟩) =
      .ok (.stepAction ⟨t.toUInt64, out.1⟩, .active out.2 (t + 1)) ∧
    (W.step s out.1, out.2) =
      AcornVerif.Intent.Frame2.closedLoopStep (ofPolyWorld W)
        (ofPolyAgent (wireFactoryPolyAgent factory w seed)) s agent := by
  have htNat : t.toUInt64.toNat = t := Nat.mod_eq_of_lt ht
  have hAct := wireFactoryPolyAgent_act_eq factory w seed hLegal agent (W.percept s)
  have hLeg := hLegal agent (W.percept s)
  constructor
  · unfold Acorn.Wire.Session.step PolyWireFactory.opsFor
    simp only [htNat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change (if (W.percept s).available.allowed[(factory.step w agent (W.percept s)).1] = true then
      Except.ok (AgentMessage.stepAction ⟨t.toUInt64, (factory.step w agent (W.percept s)).1⟩,
        SessionPhase.active (factory.step w agent (W.percept s)).2 (t + 1))
      else Except.error WireError.illegalAction) = _
    split
    · rfl
    · exact absurd hLeg ‹_›
  · unfold AcornVerif.Intent.Frame2.closedLoopStep ofPolyWorld ofPolyAgent
    dsimp only
    rw [toPolyPercept_ofPolyPercept, hAct]
    rfl

def wireSessionLoop {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (W : PolyWorld w.iface) (s₀ : W.State) :
    Nat → Except WireError (W.State × SessionPhase (AgentState w))
  | 0 => .ok (s₀, .active (factory.init w seed) 0)
  | t + 1 => do
    let (s, phase) ← wireSessionLoop factory w seed W s₀ t
    let (reply, nextPhase) ← Acorn.Wire.Session.step (factory.opsFor w) phase
      (.stepPercept ⟨t.toUInt64, W.percept s⟩)
    match reply with
    | .stepAction act => .ok (W.step s act.action, nextPhase)
    | _ => .error .malformedFrame

theorem wireSession_iterated_matches_frame2_run {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (W : PolyWorld w.iface) (s₀ : W.State) :
    ∀ t : Nat, t ≤ 2 ^ 64 →
      wireSessionLoop factory w seed W s₀ t =
        let r := AcornVerif.Intent.Frame2.run (ofPolyWorld W)
          (ofPolyAgent (wireFactoryPolyAgent factory w seed)) s₀ t
        .ok (r.1, .active r.2 t)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := wireSession_iterated_matches_frame2_run factory w seed hLegal W s₀ t (by omega)
    unfold wireSessionLoop
    rw [ih]
    simp only [Bind.bind, Except.bind]
    have hStep := wireSession_step_realizes_closedLoopStep factory w seed hLegal W
      (AcornVerif.Intent.Frame2.run (ofPolyWorld W)
        (ofPolyAgent (wireFactoryPolyAgent factory w seed)) s₀ t).1
      (AcornVerif.Intent.Frame2.run (ofPolyWorld W)
        (ofPolyAgent (wireFactoryPolyAgent factory w seed)) s₀ t).2
      t (by omega)
    rw [hStep.1]
    dsimp only
    exact congrArg
      (fun p : W.State × AgentState w => Except.ok (p.1, SessionPhase.active p.2 (t + 1))) hStep.2

theorem wireHarness_refutes_storeOverwrite (eval : AcornVerif.Intent.Frame2.Evaluation)
    (hOverwrite : ∃ (i : eval.family.Index) (A : AcornVerif.Intent.Frame2.Agent eval.iface)
      (s : (eval.family.world i).State) (m : A.Memory),
      eval.harnessStep i A s m ≠
        AcornVerif.Intent.Frame2.closedLoopStep (eval.family.world i) A s m) :
    ¬ frame2Deliverable.record.Meets eval := by
  intro hMeets
  have hClosed := (frame2_meets.mp hMeets).1
  obtain ⟨i, A, s, m, hNe⟩ := hOverwrite
  exact hNe (hClosed i A s m)

def binaryProbeIntentPublicSolvers :
    AcornVerif.Intent.Frame2.PublicSolvers (ofPolyInterface binaryProbeInterface) where
  Params := Rng.Xoshiro256
  Admissible := fun _ => True
  solver stream := ofPolyAgent (binaryProbeOpenLoopComparator stream)

def binaryProbeIntentConstituents :
    AcornVerif.Intent.Frame2.Constituents (ofPolyInterface binaryProbeInterface) :=
  ofPolyConstituents binaryProbeEmptyConstituents

def binaryProbeIntentNaiveWiring :
    AcornVerif.Intent.Frame2.NaiveWiring (ofPolyInterface binaryProbeInterface)
      binaryProbeIntentConstituents where
  Params := Unit
  Admissible := fun _ => True
  members _ := []
  wire _ _ := ofPolyAgent (binaryProbeOpenLoopComparator (Rng.Xoshiro256.seed 0))

abbrev wireEval
    (regime : AcornVerif.Intent.Frame2.Regime (ofPolyInterface binaryProbeInterface)
      (ofPolyWorldClass binaryProbeClass) binaryProbeIntentConstituents) :
    AcornVerif.Intent.Frame2.Evaluation where
  iface := ofPolyInterface binaryProbeInterface
  scope := .monolithicTrackB
  family := ofPolyWorldClass binaryProbeClass
  requirePerceiving := false
  constituents := binaryProbeIntentConstituents
  harnessStep i A s m :=
    AcornVerif.Intent.Frame2.closedLoopStep ((ofPolyWorldClass binaryProbeClass).world i) A s m
  regime := regime

def wireFactoryDetView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  wireEval (.deterministic
    { Seed := Unit, horizon := 2, cutoff := 1, freezeWindow := 0, Goal := binaryProbeTask.Goal
      envelope := env, publicSolvers := binaryProbeIntentPublicSolvers
      naiveWiring := binaryProbeIntentNaiveWiring
      candidate :=
        { agent := fun _ => ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface seed)
          stepWork := fun _ _ _ =>
            (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat } })

def wireFactoryHighProbView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) (failBound : Rat)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  wireEval (.highProb
    { Seed := UInt64, dist := dist, horizon := 2, cutoff := 1, freezeWindow := 0
      failBound := failBound, Goal := binaryProbeTask.Goal, envelope := env
      publicSolvers := binaryProbeIntentPublicSolvers, naiveWiring := binaryProbeIntentNaiveWiring
      candidate :=
        { agent := fun s => ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s)
          stepWork := fun _ _ _ =>
            (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat } })

def wireFactoryExpectedRegretView (AgentState : WireInterface → Type)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) (boundVal : Rat)
    (factory : PolyWireFactory AgentState) : AcornVerif.Intent.Frame2.Evaluation :=
  wireEval (.expectedRegret
    { Seed := UInt64, dist := dist, minHorizon := 2, maxHorizon := 2, cutoff := 1, freezeWindow := 0
      regret := binaryProbeRegret, bound := fun _ => boundVal, envelope := env
      publicSolvers := binaryProbeIntentPublicSolvers, naiveWiring := binaryProbeIntentNaiveWiring
      candidate :=
        { agent := fun s => ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s)
          stepWork := fun _ _ _ =>
            (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat } })

theorem wireFactoryDetView_meets_of_seam
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory)
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (hNoExp : seedExploresAt2 seam.seedToRng seed = false)
    {stateFmt : Format (AgentState binaryProbeWireInterface)} (stateBe : stateFmt.BoundedExact)
    {costSite : Type} (codecSite : costSite)
    (stepCosted : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
      CostedWith costSite
        (PolyAction binaryProbeInterface × AgentState binaryProbeWireInterface))
    (stepMatches : ∀ m p, (stepCosted m p).val = factory.step binaryProbeWireInterface m p)
    (stepWork : CostsOf costSite → Nat)
    (stepWithin : ∀ κ m p, (stepCosted m p).Within κ (stepWork κ))
    (hB0 : xoshiroLocalBounds.maxBytes ≤ env.maxBytes)
    (hE0 : xoshiroLocalBounds.maxEncodeSteps ≤ env.maxEncodeWork)
    (hD0 : xoshiroLocalBounds.maxDecodeSteps ≤ env.maxDecodeWork)
    (hM0 : xoshiroLocalBounds.maxHeapBytes ≤ env.maxMemoryBytes)
    (hBC : stateBe.bounds.maxBytes ≤ env.maxBytes)
    (hEC : stateBe.bounds.maxEncodeSteps ≤ env.maxEncodeWork)
    (hDC : stateBe.bounds.maxDecodeSteps ≤ env.maxDecodeWork)
    (hMC : stateBe.bounds.maxHeapBytes ≤ env.maxMemoryBytes)
    (hWorkWithinEnv : stepWork (fun _ => 1) ≤
      (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat)
    (hEnvWork : (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat ≤
      env.maxWorkPerStep) :
    frame2Deliverable.record.Meets (wireFactoryDetView AgentState env seed factory) := by
  have hTr := blendedSeam_trackBRungStatement seam seed hNoExp stateBe codecSite
    stepCosted stepMatches stepWork stepWithin
    hB0 hE0 hD0 hM0 hBC hEC hDC hMC (le_trans hWorkWithinEnv hEnvWork)
  have hBase := frame2_meets.mp (trackBRung_meets_frame2 hTr)
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_,
    hBase.2.2.2.2.1, hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2⟩
  intro s; exact ⟨(hBase.2.2.2.1 s).1, fun _ _ => hEnvWork⟩

theorem wireFactoryHighProbView_meets_of_seam
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory) (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64)
    {failBound : Rat} (hPos : 0 < failBound) (hHalf : failBound < 1 / 2)
    (hExpLe : dist.failProb (fun s => seedExploresAt2 seam.seedToRng s = true) ≤ failBound)
    {stateFmt : Format (AgentState binaryProbeWireInterface)} (stateBe : stateFmt.BoundedExact)
    {costSite : Type} (codecSite : costSite)
    (stepCosted : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
      CostedWith costSite
        (PolyAction binaryProbeInterface × AgentState binaryProbeWireInterface))
    (stepMatches : ∀ m p, (stepCosted m p).val = factory.step binaryProbeWireInterface m p)
    (stepWork : CostsOf costSite → Nat)
    (stepWithin : ∀ κ m p, (stepCosted m p).Within κ (stepWork κ))
    (hB0 : xoshiroLocalBounds.maxBytes ≤ env.maxBytes)
    (hE0 : xoshiroLocalBounds.maxEncodeSteps ≤ env.maxEncodeWork)
    (hD0 : xoshiroLocalBounds.maxDecodeSteps ≤ env.maxDecodeWork)
    (hM0 : xoshiroLocalBounds.maxHeapBytes ≤ env.maxMemoryBytes)
    (hBC : stateBe.bounds.maxBytes ≤ env.maxBytes)
    (hEC : stateBe.bounds.maxEncodeSteps ≤ env.maxEncodeWork)
    (hDC : stateBe.bounds.maxDecodeSteps ≤ env.maxDecodeWork)
    (hMC : stateBe.bounds.maxHeapBytes ≤ env.maxMemoryBytes)
    (hWorkWithinEnv : stepWork (fun _ => 1) ≤
      (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat)
    (hEnvWork : (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat ≤
      env.maxWorkPerStep) :
    frame2Deliverable.record.Meets
      (wireFactoryHighProbView AgentState env dist failBound factory) := by
  have hExpF2 : (toFrame2SeedDist dist).failProb
      (fun s => seedExploresAt2 seam.seedToRng s = true) ≤ failBound := by
    rw [toFrame2SeedDist_failProb]; exact hExpLe
  have hTr := blendedSeam_trackBHighProbStatement seam (toFrame2SeedDist dist) hPos hHalf hExpF2
    stateBe codecSite stepCosted stepMatches stepWork stepWithin
    hB0 hE0 hD0 hM0 hBC hEC hDC hMC (le_trans hWorkWithinEnv hEnvWork)
  have hBase := frame2_meets.mp (trackBHighProb_meets_frame2 hTr)
  have hDistFp : ∀ Bad : UInt64 → Prop,
      dist.failProb Bad = (ofFrame2SeedDist (toFrame2SeedDist dist)).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, toFrame2SeedDist_failProb]
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun _ _ => hEnvWork⟩
  · intro i; rw [hDistFp]; exact hBase.2.2.2.2.1 i
  · intro π σ i; rw [hDistFp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i

theorem wireFactoryExpectedRegretView_meets_of_seam
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory) (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64)
    {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (hExpLe : dist.expect (fun s => if seedExploresAt2 seam.seedToRng s then 1 else 0) ≤ boundVal)
    {stateFmt : Format (AgentState binaryProbeWireInterface)} (stateBe : stateFmt.BoundedExact)
    {costSite : Type} (codecSite : costSite)
    (stepCosted : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
      CostedWith costSite
        (PolyAction binaryProbeInterface × AgentState binaryProbeWireInterface))
    (stepMatches : ∀ m p, (stepCosted m p).val = factory.step binaryProbeWireInterface m p)
    (stepWork : CostsOf costSite → Nat)
    (stepWithin : ∀ κ m p, (stepCosted m p).Within κ (stepWork κ))
    (hB0 : xoshiroLocalBounds.maxBytes ≤ env.maxBytes)
    (hE0 : xoshiroLocalBounds.maxEncodeSteps ≤ env.maxEncodeWork)
    (hD0 : xoshiroLocalBounds.maxDecodeSteps ≤ env.maxDecodeWork)
    (hM0 : xoshiroLocalBounds.maxHeapBytes ≤ env.maxMemoryBytes)
    (hBC : stateBe.bounds.maxBytes ≤ env.maxBytes)
    (hEC : stateBe.bounds.maxEncodeSteps ≤ env.maxEncodeWork)
    (hDC : stateBe.bounds.maxDecodeSteps ≤ env.maxDecodeWork)
    (hMC : stateBe.bounds.maxHeapBytes ≤ env.maxMemoryBytes)
    (hWorkWithinEnv : stepWork (fun _ => 1) ≤
      (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat)
    (hEnvWork : (factory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat ≤
      env.maxWorkPerStep) :
    frame2Deliverable.record.Meets
      (wireFactoryExpectedRegretView AgentState env dist boundVal factory) := by
  have hExpF2 : (toFrame2SeedDist dist).expect
      (fun s => if seedExploresAt2 seam.seedToRng s then 1 else 0) ≤ boundVal := by
    rw [toFrame2SeedDist_expect]; exact hExpLe
  have hTr := blendedSeam_trackBExpectedRegretStatement seam (toFrame2SeedDist dist) hHalf hExpF2
    stateBe codecSite stepCosted stepMatches stepWork stepWithin
    hB0 hE0 hD0 hM0 hBC hEC hDC hMC (le_trans hWorkWithinEnv hEnvWork)
  have hBase := frame2_meets.mp (trackBExpectedRegret_meets_frame2 hTr)
  have hDistExp : ∀ f : UInt64 → Rat,
      dist.expect f = (ofFrame2SeedDist (toFrame2SeedDist dist)).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, toFrame2SeedDist_expect]
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun _ _ => hEnvWork⟩
  · intro i h hMin; rw [hDistExp]; exact hBase.2.2.2.2.1 i h hMin
  · intro π σ i h hMin; rw [hDistExp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i h hMin

def constWireFactory (AgentState : WireInterface → Type)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (env : WireInterface → Acorn.Wire.ResourceEnvelope) : PolyWireFactory AgentState :=
  ⟨⟨[99, 111, 110, 115, 116], by decide⟩, ⟨[99, 111, 110, 115, 116], by decide⟩, env,
    fun _ => true, init, fun _ m p => (p.available.firstLegal, m)⟩
theorem constWireFactory_experienceFree (AgentState : WireInterface → Type)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (env : WireInterface → Acorn.Wire.ResourceEnvelope) (w : WireInterface) (seed : UInt64) :
    PolyExperienceFree (wireFactoryPolyAgent (constWireFactory AgentState init env) w seed) :=
  ⟨id, fun _ _ => rfl⟩
theorem constWireFactory_reactive (AgentState : WireInterface → Type)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (env : WireInterface → Acorn.Wire.ResourceEnvelope) (w : WireInterface) (seed : UInt64) :
    PolyReactive (wireFactoryPolyAgent (constWireFactory AgentState init env) w seed) :=
  ⟨fun p => p.available.firstLegal, fun _ p => by simp [wireFactoryPolyAgent, constWireFactory]⟩
private theorem binaryProbe_wireTrace_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (s : UInt64) (i : Fin 2) :
    traceOf (ofPolyWorld (binaryProbeWorld i))
      (ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s)) (0, false) =
      polyTraceOf (binaryProbeWorld i)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) :=
  traceOf_ofPolyAgent_eq_polyTraceOf (binaryProbeWorld i)
    (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false)
private theorem wireFactoryDetView_refutes_freezes0 {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState)
    (hFroz : PolyFreezesWithWindowOnClass binaryProbeClass
      (wireFactoryPolyAgent factory binaryProbeWireInterface seed) 1 0) :
    ¬ frame2Deliverable.record.Meets (wireFactoryDetView AgentState env seed factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1
  have hGoal : ∀ i : Fin 2, binaryProbeTask.Goal i (polyTraceOf (binaryProbeWorld i)
      (wireFactoryPolyAgent factory binaryProbeWireInterface seed) (0, false)) := fun i => by
    rw [← binaryProbe_wireTrace_eq]; exact hCand () i
  exact binaryProbe_freezes0_not_both _ hFroz ⟨hGoal ⟨0, by decide⟩, hGoal ⟨1, by decide⟩⟩
theorem wireFactoryDetView_refutes_experienceFree {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState)
    (hFree : PolyExperienceFree (wireFactoryPolyAgent factory binaryProbeWireInterface seed)) :
    ¬ frame2Deliverable.record.Meets (wireFactoryDetView AgentState env seed factory) :=
  wireFactoryDetView_refutes_freezes0 env seed factory
    (hFree.freezesWithWindowOnClass binaryProbeClass 1 0)
theorem wireFactoryDetView_refutes_reactive {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (factory : PolyWireFactory AgentState)
    (hReact : PolyReactive (wireFactoryPolyAgent factory binaryProbeWireInterface seed)) :
    ¬ frame2Deliverable.record.Meets (wireFactoryDetView AgentState env seed factory) :=
  wireFactoryDetView_refutes_freezes0 env seed factory
    (hReact.freezesWithWindowOnClass binaryProbeClass 1 0)
theorem wireFactoryDetView_refutes_const {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (wireFactoryDetView AgentState env seed (constWireFactory AgentState init wireEnv)) :=
  wireFactoryDetView_refutes_experienceFree env seed _
    (constWireFactory_experienceFree AgentState init wireEnv binaryProbeWireInterface seed)
theorem wireFactoryDetView_no_const_impl {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ ∃ v : ImplementationVia frame2Deliverable (wireFactoryDetView AgentState env seed),
      v.subject = constWireFactory AgentState init wireEnv :=
  ImplementationVia.refutes (wireFactoryDetView_refutes_const env seed init wireEnv)
theorem wireFactoryDetView_nonConstant {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope) (seed : UInt64)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope)
    (v : ImplementationVia frame2Deliverable (wireFactoryDetView AgentState env seed)) :
    wireFactoryDetView AgentState env seed (constWireFactory AgentState init wireEnv) ≠
      wireFactoryDetView AgentState env seed v.subject :=
  v.nonConstant_of_refuted (wireFactoryDetView_refutes_const env seed init wireEnv)
theorem wireFactoryHighProbView_refutes_experienceFree {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {failBound : Rat} (hHalf : failBound < 1 / 2)
    (factory : PolyWireFactory AgentState)
    (hFree : ∀ s ∈ dist.support,
      PolyExperienceFree (wireFactoryPolyAgent factory binaryProbeWireInterface s)) :
    ¬ frame2Deliverable.record.Meets
      (wireFactoryHighProbView AgentState env dist failBound factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1; let pDist := toFrame2SeedDist dist
  have hFp : ∀ i : Fin 2, pDist.failProb (fun s => ¬ binaryProbeTask.Goal i
      (polyTraceOf (binaryProbeWorld i)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) ≤ failBound := by
    intro i; rw [toFrame2SeedDist_failProb]
    have hEq : (fun s => ¬ binaryProbeTask.Goal i (polyTraceOf (binaryProbeWorld i)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) =
      (fun s => ¬ binaryProbeTask.Goal i (traceOf (ofPolyWorld (binaryProbeWorld i))
        (ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s)) (0, false))) :=
      funext fun s => by rw [binaryProbe_wireTrace_eq]
    rw [hEq]; exact hCand i
  have hSum : (1 : ℚ) ≤
      pDist.failProb (fun s => ¬ binaryProbeTask.Goal ⟨0, by decide⟩
        (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) +
      pDist.failProb (fun s => ¬ binaryProbeTask.Goal ⟨1, by decide⟩
        (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) := by
    rw [← pDist.sum_one]; unfold AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNotBoth := binaryProbe_freezes0_not_both _
      ((hFree s ((mem_toFrame2SeedDist_iff dist s).mp hs)).freezesWithWindowOnClass
        binaryProbeClass 1 0)
    have hw := pDist.nonneg s hs
    split_ifs with hb0 hb1 hb1
    · exact False.elim (hNotBoth ⟨hb0, hb1⟩)
    · linarith
    · linarith
    · linarith
  linarith [hFp ⟨0, by decide⟩, hFp ⟨1, by decide⟩]
theorem wireFactoryHighProbView_refutes_const {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {failBound : Rat} (hHalf : failBound < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (wireFactoryHighProbView AgentState env dist failBound
        (constWireFactory AgentState init wireEnv)) :=
  wireFactoryHighProbView_refutes_experienceFree env dist hHalf _
    (fun s _ => constWireFactory_experienceFree AgentState init wireEnv binaryProbeWireInterface s)
theorem wireFactoryHighProbView_no_const_impl {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {failBound : Rat} (hHalf : failBound < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ ∃ v : ImplementationVia frame2Deliverable
        (wireFactoryHighProbView AgentState env dist failBound),
      v.subject = constWireFactory AgentState init wireEnv :=
  ImplementationVia.refutes (wireFactoryHighProbView_refutes_const env dist hHalf init wireEnv)
theorem wireFactoryHighProbView_nonConstant {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {failBound : Rat} (hHalf : failBound < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope)
    (v : ImplementationVia frame2Deliverable
      (wireFactoryHighProbView AgentState env dist failBound)) :
    wireFactoryHighProbView AgentState env dist failBound
        (constWireFactory AgentState init wireEnv) ≠
      wireFactoryHighProbView AgentState env dist failBound v.subject :=
  v.nonConstant_of_refuted (wireFactoryHighProbView_refutes_const env dist hHalf init wireEnv)
theorem wireFactoryExpectedRegretView_refutes_experienceFree {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (factory : PolyWireFactory AgentState)
    (hFree : ∀ s ∈ dist.support,
      PolyExperienceFree (wireFactoryPolyAgent factory binaryProbeWireInterface s)) :
    ¬ frame2Deliverable.record.Meets
      (wireFactoryExpectedRegretView AgentState env dist boundVal factory) := by
  intro hMeets; have hCand := (frame2_meets.mp hMeets).2.2.2.2.1; let pDist := toFrame2SeedDist dist
  have hExp : ∀ i : Fin 2, pDist.expect (fun s => binaryProbeRegret i 2
      (polyTraceOf (binaryProbeWorld i)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) ≤ boundVal := by
    intro i; rw [toFrame2SeedDist_expect]
    have hEq : (fun s => binaryProbeRegret i 2 (polyTraceOf (binaryProbeWorld i)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) =
      (fun s => binaryProbeRegret i 2 (traceOf (ofPolyWorld (binaryProbeWorld i))
        (ofPolyAgent (wireFactoryPolyAgent factory binaryProbeWireInterface s)) (0, false))) :=
      funext fun s => by rw [binaryProbe_wireTrace_eq]
    rw [hEq]; exact hCand i 2 le_rfl
  have hSum : (1 : ℚ) ≤
      pDist.expect (fun s => binaryProbeRegret ⟨0, by decide⟩ 2
        (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) +
      pDist.expect (fun s => binaryProbeRegret ⟨1, by decide⟩ 2
        (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false))) := by
    rw [← pDist.sum_one]; unfold AcornVerif.Frame2.SeedDist.expect; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hNotBoth := binaryProbe_freezes0_not_both _
      ((hFree s ((mem_toFrame2SeedDist_iff dist s).mp hs)).freezesWithWindowOnClass
        binaryProbeClass 1 0)
    have hw := pDist.nonneg s hs; unfold binaryProbeRegret
    by_cases hg0 : (polyTraceOf (binaryProbeWorld ⟨0, by decide⟩)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2).2.val = 0
    · by_cases hg1 : (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2).2.val = 1
      · exact False.elim (hNotBoth ⟨hg0, hg1⟩)
      · simp only [hg0, hg1, ↓reduceIte, mul_zero, mul_one, zero_add, le_rfl]
    · by_cases hg1 : (polyTraceOf (binaryProbeWorld ⟨1, by decide⟩)
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2).2.val = 1
      · simp only [hg0, hg1, ↓reduceIte, mul_one, mul_zero, add_zero, le_rfl]
      · simp only [hg0, hg1, ↓reduceIte, mul_one]; linarith
  linarith [hExp ⟨0, by decide⟩, hExp ⟨1, by decide⟩]
theorem wireFactoryExpectedRegretView_refutes_const {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ frame2Deliverable.record.Meets
      (wireFactoryExpectedRegretView AgentState env dist boundVal
        (constWireFactory AgentState init wireEnv)) :=
  wireFactoryExpectedRegretView_refutes_experienceFree env dist hHalf _
    (fun s _ => constWireFactory_experienceFree AgentState init wireEnv binaryProbeWireInterface s)
theorem wireFactoryExpectedRegretView_no_const_impl {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ ∃ v : ImplementationVia frame2Deliverable
        (wireFactoryExpectedRegretView AgentState env dist boundVal),
      v.subject = constWireFactory AgentState init wireEnv :=
  ImplementationVia.refutes
    (wireFactoryExpectedRegretView_refutes_const env dist hHalf init wireEnv)
theorem wireFactoryExpectedRegretView_nonConstant {AgentState : WireInterface → Type}
    (env : AcornVerif.Intent.Frame2.ResourceEnvelope)
    (dist : AcornVerif.Intent.Frame2.SeedDist UInt64) {boundVal : Rat} (hHalf : boundVal < 1 / 2)
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope)
    (v : ImplementationVia frame2Deliverable
      (wireFactoryExpectedRegretView AgentState env dist boundVal)) :
    wireFactoryExpectedRegretView AgentState env dist boundVal
        (constWireFactory AgentState init wireEnv) ≠
      wireFactoryExpectedRegretView AgentState env dist boundVal v.subject :=
  v.nonConstant_of_refuted
    (wireFactoryExpectedRegretView_refutes_const env dist hHalf init wireEnv)

def defaultProbeSeedList : List UInt64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def defaultProbeSeedSupport : Finset UInt64 := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}
def defaultProbeSeedDist : AcornVerif.Frame2.SeedDist UInt64 where
  support := defaultProbeSeedSupport
  weight _ := 1 / 10
  nonneg _ _ := by norm_num
  sum_one := by
    have hCard : defaultProbeSeedSupport.card = 10 := by decide
    simp [Finset.sum_const, hCard]
def v2ControlRngSalt : UInt64 := 0x9e3779b97f4a7c15
def v2SeedToRng (seed : UInt64) : Rng.Xoshiro256 := Rng.Xoshiro256.seed (seed ^^^ v2ControlRngSalt)

private theorem probeSeedList_sum_eq (p : UInt64 → Bool) :
    ∀ xs : List UInt64,
      (xs.map fun s => if p s = true then (1 : ℚ) / 10 else 0).sum = (xs.countP p : ℚ) * (1 / 10)
  | [] => by simp
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, probeSeedList_sum_eq p rest]
    cases p a <;> simp; ring

private theorem probeSeedList_count_le_failProb (seedToRng : UInt64 → Rng.Xoshiro256)
    (hCnt : (defaultProbeSeedList.countP (fun s => seedExploresAt2 seedToRng s)) ≤ 2) :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2 seedToRng s = true) ≤ 1 / 4 := by
  have hSupp : defaultProbeSeedSupport = defaultProbeSeedList.toFinset := by decide
  have hNodup : defaultProbeSeedList.Nodup := by decide
  rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
  have hCongr : (∑ a ∈ defaultProbeSeedDist.support,
      @ite ℚ (seedExploresAt2 seedToRng a = true) (Classical.propDecidable _)
        (defaultProbeSeedDist.weight a) 0) =
      ∑ a ∈ defaultProbeSeedSupport,
        if seedExploresAt2 seedToRng a = true then (1 : ℚ) / 10 else 0 :=
    Finset.sum_congr rfl fun s _ => by dsimp only [defaultProbeSeedDist]; split_ifs <;> rfl
  refine le_trans (le_of_eq hCongr) ?_
  rw [hSupp, List.sum_toFinset _ hNodup, probeSeedList_sum_eq]
  have hCntQ : ((defaultProbeSeedList.countP (fun s => seedExploresAt2 seedToRng s) : Nat) : ℚ) ≤
      2 := by exact_mod_cast hCnt
  linarith

private theorem probeSeedList_count_le_expect (seedToRng : UInt64 → Rng.Xoshiro256)
    (hCnt : (defaultProbeSeedList.countP (fun s => seedExploresAt2 seedToRng s)) ≤ 2) :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 seedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 := by
  have hEq : defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 seedToRng s then (1 : ℚ) else 0) =
      defaultProbeSeedDist.failProb (fun s => seedExploresAt2 seedToRng s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
    by_cases h : seedExploresAt2 seedToRng s = true <;> simp [h]
  rw [hEq]; exact probeSeedList_count_le_failProb seedToRng hCnt

theorem defaultSeed0_noExplore : seedExploresAt2 Rng.Xoshiro256.seed 0 = false := by decide
theorem v2Seed0_noExplore : seedExploresAt2 v2SeedToRng 0 = false := by decide
theorem defaultProbeSeedDist_direct_failProb_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2 Rng.Xoshiro256.seed s = true) ≤ 1 / 4 :=
  probeSeedList_count_le_failProb Rng.Xoshiro256.seed (by decide)
theorem defaultProbeSeedDist_direct_expect_le :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 Rng.Xoshiro256.seed s then (1 : ℚ) else 0) ≤ 1 / 4 :=
  probeSeedList_count_le_expect Rng.Xoshiro256.seed (by decide)
theorem defaultProbeSeedDist_v2_failProb_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2 v2SeedToRng s = true) ≤ 1 / 4 :=
  probeSeedList_count_le_failProb v2SeedToRng (by decide)
theorem defaultProbeSeedDist_v2_expect_le :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 v2SeedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 :=
  probeSeedList_count_le_expect v2SeedToRng (by decide)

abbrev RealSwiftSarsaWireState (w : WireInterface) : Type :=
  RealSwiftSarsaState defaultSarsaConfig 1 w.iface.maxActions × Rng.Xoshiro256

def realSwiftSarsaWireStepCosted (w : WireInterface)
    (state : RealSwiftSarsaWireState w) (percept : PolyPercept w.iface) :
    CostedWith RealTdSite (PolyAction w.iface × RealSwiftSarsaWireState w) := do
  let selPair ← state.1.selectActionCosted #v[Binary32.one] percept.available state.2
  let stepPair ← state.1.stepCosted
    ⟨#v[Binary32.one], percept.available, selPair.1.action, percept.reward,
     defaultSarsaConfig.td.gamma.value, selPair.1.targetProb.value, selPair.1.behaviorProb.value⟩
  CostedWith.pure (selPair.1.action, (stepPair.1, selPair.2))

def realSwiftSarsaWireStepWork (w : WireInterface) (κ : CostsOf RealTdSite) : Nat :=
  selectActionWork κ 1 w.iface.maxActions.word.toNat +
    realSwiftSarsaStepWork κ 1 w.iface.maxActions.word.toNat

theorem realSwiftSarsaWireStepCosted_within (w : WireInterface) (κ : CostsOf RealTdSite)
    (state : RealSwiftSarsaWireState w) (percept : PolyPercept w.iface) :
    (realSwiftSarsaWireStepCosted w state percept).Within κ (realSwiftSarsaWireStepWork w κ) := by
  unfold realSwiftSarsaWireStepCosted realSwiftSarsaWireStepWork
  refine CostedWith.bind_within_all
    (realSwiftSarsa_selectActionCosted_within κ state.1 #v[Binary32.one] percept.available state.2)
    fun _ => (CostedWith.bind_within_all (realSwiftSarsa_stepCosted_within κ state.1 _)
      fun _ => CostedWith.pure_within _ κ).mono (by omega)

def realSwiftSarsaWireStateFormat (w : WireInterface) : Format (RealSwiftSarsaWireState w) :=
  (realSwiftSarsaFormat defaultSarsaConfig 1 w.iface.maxActions).pair xoshiroFormatLocal

def realSwiftSarsaWireStateFormat_boundedExact (w : WireInterface) :
    (realSwiftSarsaWireStateFormat w).BoundedExact :=
  Format.pair_boundedExact
    (realSwiftSarsaFormat_boundedExact defaultSarsaConfig 1 w.iface.maxActions)
    xoshiroFormatLocal_boundedExact

def realSwiftSarsaWireFactory : PolyWireFactory RealSwiftSarsaWireState where
  agentId := ⟨[115, 119, 105, 102, 116, 45, 115, 97, 114, 115, 97], by decide⟩
  buildId := ⟨[118, 50, 45, 102, 114, 97, 109, 101, 50], by decide⟩
  envelope w :=
    ⟨(realSwiftSarsaWireStateFormat_boundedExact w).bounds.maxBytes.toUInt64,
     (realSwiftSarsaWireStepWork w (fun _ => 1)).toUInt64⟩
  admitInterface _ := true
  init w seed :=
    (RealSwiftSarsaState.initial defaultSarsaConfig 1 w.iface.maxActions, Rng.Xoshiro256.seed seed)
  step w state percept := (realSwiftSarsaWireStepCosted w state percept).val

def realSwiftSarsaWireFactory_sarsaSeam : RealSwiftSarsaV2Seam realSwiftSarsaWireFactory where
  latentDim := 0
  latentDimBound := by decide
  latentBound := 0
  latentBoundNonneg := le_rfl
  latentBoundLeOne := by norm_num
  cauchyBudget := by norm_num
  seedToRng := Rng.Xoshiro256.seed
  sarsaProj st := st.1
  rngProj st := st.2
  featProj _ _ := #v[Binary32.one]
  init_sarsa _ := rfl
  init_rng _ := rfl
  step_legal m p := by
    simp only [realSwiftSarsaWireFactory, realSwiftSarsaWireStepCosted, CostedWith.bind_val,
      CostedWith.pure_val]
    exact realSwiftSarsa_selectAction_polyLegal m.1 #v[Binary32.one] p.available m.2
  feat_biasBounded _ _ := ⟨(fun j => nomatch j), rfl⟩
  step_select _ _ := by
    simp only [realSwiftSarsaWireFactory, realSwiftSarsaWireStepCosted,
      RealSwiftSarsaState.selectAction, CostedWith.bind_val, CostedWith.pure_val]
    exact ⟨rfl, rfl⟩
  step_sarsa m _ :=
    ⟨defaultSarsaConfig.td.gamma.value, m.1.epsilon, id, by
      simp only [realSwiftSarsaWireFactory, realSwiftSarsaWireStepCosted,
        RealSwiftSarsaState.selectAction, RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
        CostedWith.bind_val, CostedWith.pure_val, CostedWith.op_val]
      rfl⟩

def realSwiftSarsaWireFactory_seam : BlendedMaskedControlSeam realSwiftSarsaWireFactory :=
  realSwiftSarsaWireFactory_sarsaSeam.toBlended

def defaultProbeIntentSeedDist : AcornVerif.Intent.Frame2.SeedDist UInt64 where
  support := defaultProbeSeedList
  nodup := by decide
  weight _ := 1 / 10
  nonneg _ _ := by norm_num
  sumOne := by
    simp only [defaultProbeSeedList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num

theorem toFrame2SeedDist_defaultProbeIntentSeedDist :
    toFrame2SeedDist defaultProbeIntentSeedDist = defaultProbeSeedDist := by
  have hSupp : defaultProbeSeedList.toFinset = defaultProbeSeedSupport := by decide
  cases h1 : toFrame2SeedDist defaultProbeIntentSeedDist
  cases h2 : defaultProbeSeedDist
  simp only [toFrame2SeedDist, defaultProbeIntentSeedDist, defaultProbeSeedDist] at h1 h2
  injection h1 with hs1 hw1
  injection h2 with hs2 hw2
  subst hs1 hs2 hw1 hw2
  congr 1

def realSwiftSarsaProbeEnvelope : AcornVerif.Intent.Frame2.ResourceEnvelope where
  maxBytes := max xoshiroLocalBounds.maxBytes
    (realSwiftSarsaWireStateFormat_boundedExact binaryProbeWireInterface).bounds.maxBytes
  maxEncodeWork := max xoshiroLocalBounds.maxEncodeSteps
    (realSwiftSarsaWireStateFormat_boundedExact binaryProbeWireInterface).bounds.maxEncodeSteps
  maxDecodeWork := max xoshiroLocalBounds.maxDecodeSteps
    (realSwiftSarsaWireStateFormat_boundedExact binaryProbeWireInterface).bounds.maxDecodeSteps
  maxMemoryBytes := max xoshiroLocalBounds.maxHeapBytes
    (realSwiftSarsaWireStateFormat_boundedExact binaryProbeWireInterface).bounds.maxHeapBytes
  maxWorkPerStep := realSwiftSarsaWireStepWork binaryProbeWireInterface (fun _ => 1)

private theorem realSwiftSarsa_envWork_eq :
    (realSwiftSarsaWireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat =
      realSwiftSarsaWireStepWork binaryProbeWireInterface (fun _ => 1) :=
  Nat.mod_eq_of_lt (by decide)

theorem realSwiftSarsaWireFactory_meets_det_view :
    frame2Deliverable.record.Meets
      (wireFactoryDetView RealSwiftSarsaWireState realSwiftSarsaProbeEnvelope 0
        realSwiftSarsaWireFactory) :=
  wireFactoryDetView_meets_of_seam realSwiftSarsaWireFactory_seam realSwiftSarsaProbeEnvelope 0
    defaultSeed0_noExplore (realSwiftSarsaWireStateFormat_boundedExact binaryProbeWireInterface)
    RealTdSite.visit (realSwiftSarsaWireStepCosted binaryProbeWireInterface) (fun _ _ => rfl)
    (realSwiftSarsaWireStepWork binaryProbeWireInterface)
    (realSwiftSarsaWireStepCosted_within binaryProbeWireInterface)
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    (le_of_eq realSwiftSarsa_envWork_eq.symm) (le_of_eq realSwiftSarsa_envWork_eq)

theorem realSwiftSarsaWireFactory_meets_highProb_view :
    frame2Deliverable.record.Meets
      (wireFactoryHighProbView RealSwiftSarsaWireState realSwiftSarsaProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) realSwiftSarsaWireFactory) :=
  wireFactoryHighProbView_meets_of_seam realSwiftSarsaWireFactory_seam realSwiftSarsaProbeEnvelope
    defaultProbeIntentSeedDist (by norm_num) (by norm_num)
    (by rw [← toFrame2SeedDist_failProb, toFrame2SeedDist_defaultProbeIntentSeedDist]
        exact defaultProbeSeedDist_direct_failProb_le)
    (realSwiftSarsaWireStateFormat_boundedExact binaryProbeWireInterface)
    RealTdSite.visit (realSwiftSarsaWireStepCosted binaryProbeWireInterface) (fun _ _ => rfl)
    (realSwiftSarsaWireStepWork binaryProbeWireInterface)
    (realSwiftSarsaWireStepCosted_within binaryProbeWireInterface)
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    (le_of_eq realSwiftSarsa_envWork_eq.symm) (le_of_eq realSwiftSarsa_envWork_eq)

theorem realSwiftSarsaWireFactory_meets_expectedRegret_view :
    frame2Deliverable.record.Meets
      (wireFactoryExpectedRegretView RealSwiftSarsaWireState realSwiftSarsaProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) realSwiftSarsaWireFactory) :=
  wireFactoryExpectedRegretView_meets_of_seam realSwiftSarsaWireFactory_seam
    realSwiftSarsaProbeEnvelope defaultProbeIntentSeedDist (by norm_num)
    (by rw [← toFrame2SeedDist_expect, toFrame2SeedDist_defaultProbeIntentSeedDist]
        exact defaultProbeSeedDist_direct_expect_le)
    (realSwiftSarsaWireStateFormat_boundedExact binaryProbeWireInterface)
    RealTdSite.visit (realSwiftSarsaWireStepCosted binaryProbeWireInterface) (fun _ _ => rfl)
    (realSwiftSarsaWireStepWork binaryProbeWireInterface)
    (realSwiftSarsaWireStepCosted_within binaryProbeWireInterface)
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    (le_of_eq realSwiftSarsa_envWork_eq.symm) (le_of_eq realSwiftSarsa_envWork_eq)

end AcornVerif.Intent.Frame2Implementation
