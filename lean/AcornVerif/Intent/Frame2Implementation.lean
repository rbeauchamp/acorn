module

public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.Frame2Linkage

@[expose] public section

namespace AcornVerif.Intent.Frame2Implementation

open LeanIntent
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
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

private abbrev f0 : Fin 2 := ⟨0, by decide⟩
private abbrev f1 : Fin 2 := ⟨1, by decide⟩
private theorem q_half_lt_one : (1 / 2 : ℚ) < 1 := by norm_num
private theorem q_zero_le_tenth : (0 : ℚ) ≤ 1 / 10 :=
  div_nonneg zero_le_one (by decide)
private theorem q_ten_mul_tenth : (10 : ℚ) * (1 / 10) = 1 :=
  mul_one_div_cancel (by decide : (10 : ℚ) ≠ 0)
private theorem q_two_mul_tenth_le_quarter : (2 : ℚ) * (1 / 10) ≤ 1 / 4 := by
  rw [mul_one_div, div_le_div_iff₀ (by decide : (0 : ℚ) < 10) (by decide : (0 : ℚ) < 4)]
  change ((2 : ℕ) : ℚ) * (4 : ℕ) ≤ (1 : ℕ) * (10 : ℕ)
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (by decide)

private theorem add_halves_lt_one {x : ℚ} (h : x < 1 / 2) : x + x < 1 := by
  have h1 := add_lt_add h h
  rw [add_halves] at h1
  exact h1

private theorem ite_zero_one_le_one (P : Prop) [Decidable P] :
    (if P then (0 : ℚ) else 1) ≤ 1 := by
  by_cases h : P
  · rw [ite_eq_left h]; exact zero_le_one
  · rw [ite_eq_right h]

def binaryProbeExpectedRegretSpec {Seed : Type} (dist : AcornVerif.Frame2.SeedDist Seed)
    (boundVal : ℚ) :
    PolyExpectedRegretSpec Seed binaryProbeInterface binaryProbeClass where
  dist := dist
  regret := binaryProbeRegret
  regretNonneg i _ tr := by
    unfold binaryProbeRegret
    by_cases h : (tr 2).2.val = i.val
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact zero_le_one
  minHorizon := 2
  withinHorizon _ _ hMin _ _ hEq := by unfold binaryProbeRegret; rw [hEq 2 hMin]
  bound _ := boundVal
  sameWorld first second hw _ _ _ := by have hEq := binaryProbeWorld_inj hw; subst hEq; rfl

private def swap64 (a b x : UInt64) : UInt64 := if x = a then b else if x = b then a else x
private theorem swap64_inv (a b x : UInt64) : swap64 a b (swap64 a b x) = x := by
  dsimp only [swap64]
  by_cases hxa : x = a
  · rw [ite_eq_left hxa]
    by_cases hba : b = a
    · rw [ite_eq_left hba, hba, hxa]
    · rw [ite_eq_right hba, ite_eq_left rfl, hxa]
  · by_cases hxb : x = b
    · rw [ite_eq_right hxa, ite_eq_left hxb, ite_eq_left rfl, hxb]
    · rw [ite_eq_right hxa, ite_eq_right hxb, ite_eq_right hxa, ite_eq_right hxb]
theorem fixedWidth_obsHash_relabel_collision (iface : PolyInterface)
    {M : Nat} (hM : M < 2 ^ 64) (enc : SensorWord → Fin M) :
    ∃ (t₁ t₂ : SensorWord) (σ : PolyObsRelabel iface),
      t₁ ≠ t₂ ∧ enc t₁ = enc t₂ ∧
      relabelSensorWord σ ⟨0, 0⟩ = t₁ ∧ relabelSensorWord σ ⟨0, 1⟩ = t₂ := by
  have hNotInj : ¬ Function.Injective (fun v : Fin (M + 1) => enc ⟨0, v.val.toUInt64⟩) := by
    intro hInj; have hCard := Fintype.card_le_of_injective _ hInj
    simp only [Fintype.card_fin] at hCard; exact Nat.not_succ_le_self M hCard
  rw [Function.Injective] at hNotInj
  obtain ⟨v₁, h1⟩ := Classical.not_forall.mp hNotInj
  obtain ⟨v₂, h2⟩ := Classical.not_forall.mp h1
  obtain ⟨hEqEnc, hNeFin⟩ := Classical.not_imp.mp h2
  let w₁ : UInt64 := v₁.val.toUInt64; let w₂ : UInt64 := v₂.val.toUInt64
  have hw1 : w₁.toNat = v₁.val :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ v₁.isLt) hM)
  have hw2 : w₂.toNat = v₂.val :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ v₂.isLt) hM)
  have hwNe : w₁ ≠ w₂ := fun hEq => hNeFin (Fin.ext (by rw [← hw1, ← hw2, hEq]))
  let u := swap64 0 w₁ 1
  have hTau1_0 : swap64 0 w₁ 0 = w₁ := by dsimp only [swap64]; rw [ite_eq_left rfl]
  have hw1NeU : w₁ ≠ u := fun hEq => by
    have hBack := congrArg (swap64 0 w₁) hEq
    have hTw1 : swap64 0 w₁ w₁ = 0 := by
      dsimp only [swap64]
      by_cases h : w₁ = 0
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h, ite_eq_left rfl]
    rw [swap64_inv, hTw1] at hBack; exact absurd hBack (by decide)
  have hTau2_w1 : swap64 u w₂ w₁ = w₁ := by
    dsimp only [swap64]; rw [ite_eq_right hw1NeU, ite_eq_right hwNe]
  have hTau2_u : swap64 u w₂ u = w₂ := by dsimp only [swap64]; rw [ite_eq_left rfl]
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
  have hk : k = 1 := Nat.le_antisymm hle hwin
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
  rw [hEq] at h0; exact Nat.zero_ne_one (h0.symm.trans h1)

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
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_comm (κ s), Nat.add_assoc]
def exactCodecOfBoundedSite {site α : Type} (s : site) {format : Format α}
    (be : format.BoundedExact) : ExactCodec α site where
  format := format
  exact := be.exact
  budget := ⟨be.bounds.maxBytes, be.bounds.maxEncodeSteps, be.bounds.maxDecodeSteps,
    be.bounds.maxHeapBytes⟩
  encodedBounded := be.encodedBounded
  encodeCosted v := chargeWorkSite s be.bounds.maxEncodeSteps (format.encode v)
  decodeCosted bytes := chargeWorkSite s be.bounds.maxDecodeSteps (format.decode bytes)
  encodeMatches v := chargeWorkSite_val s be.bounds.maxEncodeSteps (format.encode v)
  decodeMatches bytes := chargeWorkSite_val s be.bounds.maxDecodeSteps (format.decode bytes)
  encodeWork κ := be.bounds.maxEncodeSteps * κ s
  decodeWork κ := be.bounds.maxDecodeSteps * κ s
  encodeWithin κ v := chargeWorkSite_within s be.bounds.maxEncodeSteps (format.encode v) κ
  decodeWithin κ bytes := chargeWorkSite_within s be.bounds.maxDecodeSteps (format.decode bytes) κ
  encodeUnitBound := Nat.le_of_eq (Nat.mul_one _)
  decodeUnitBound := Nat.le_of_eq (Nat.mul_one _)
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

private theorem failProb_sum_ge_one_of_not_both {S : Type}
    (dist : AcornVerif.Frame2.SeedDist S) (P₀ P₁ : S → Prop)
    (hNotBoth : ∀ s ∈ dist.support, ¬ (P₀ s ∧ P₁ s)) :
    (1 : ℚ) ≤ dist.failProb (fun s => ¬ P₀ s) + dist.failProb (fun s => ¬ P₁ s) := by
  rw [← dist.sum_one]
  unfold AcornVerif.Frame2.SeedDist.failProb
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  have hw := dist.nonneg s hs
  by_cases hb0 : ¬ P₀ s
  · rw [ite_eq_left hb0]
    by_cases hb1 : ¬ P₁ s
    · rw [ite_eq_left hb1]; exact le_add_of_nonneg_right hw
    · rw [ite_eq_right hb1, add_zero]
  · rw [ite_eq_right hb0, zero_add]
    have hb1 : ¬ P₁ s := fun h1 => hNotBoth s hs ⟨Classical.not_not.mp hb0, h1⟩
    rw [ite_eq_left hb1]

private theorem expect_regret_sum_ge_one_of_not_both {S : Type}
    (dist : AcornVerif.Frame2.SeedDist S)
    (agent : S → PolyAgent binaryProbeInterface)
    (hNotBoth : ∀ s ∈ dist.support,
      ¬ (binaryProbeTask.Goal f0 (polyTraceOf (binaryProbeWorld f0) (agent s) (0, false)) ∧
         binaryProbeTask.Goal f1 (polyTraceOf (binaryProbeWorld f1) (agent s) (0, false)))) :
    (1 : ℚ) ≤
      dist.expect (fun s => binaryProbeRegret f0 2
        (polyTraceOf (binaryProbeWorld f0) (agent s) (0, false))) +
      dist.expect (fun s => binaryProbeRegret f1 2
        (polyTraceOf (binaryProbeWorld f1) (agent s) (0, false))) := by
  rw [← dist.sum_one]
  unfold AcornVerif.Frame2.SeedDist.expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  have hw := dist.nonneg s hs
  unfold binaryProbeRegret
  dsimp only
  by_cases hg0 : (polyTraceOf (binaryProbeWorld f0) (agent s) (0, false) 2).2.val = f0.val
  · rw [ite_eq_left hg0, mul_zero, zero_add]
    have hg1 : ¬ (polyTraceOf (binaryProbeWorld f1) (agent s) (0, false) 2).2.val = f1.val :=
      fun h1 => hNotBoth s hs ⟨hg0, h1⟩
    rw [ite_eq_right hg1, mul_one]
  · rw [ite_eq_right hg0, mul_one]
    by_cases hg1 : (polyTraceOf (binaryProbeWorld f1) (agent s) (0, false) 2).2.val = f1.val
    · rw [ite_eq_left hg1, mul_zero, add_zero]
    · rw [ite_eq_right hg1, mul_one]; exact le_add_of_nonneg_right hw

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
  have h0 : rivalDist.failProb (fun s => ¬ binaryProbeTask.Goal f0
      (polyTraceOf (binaryProbeWorld f0) (rival.agent s) (0, false))) ≤ failBound := hMet f0
  have h1 : rivalDist.failProb (fun s => ¬ binaryProbeTask.Goal f1
      (polyTraceOf (binaryProbeWorld f1) (rival.agent s) (0, false))) ≤ failBound := hMet f1
  have hSum := failProb_sum_ge_one_of_not_both rivalDist
    (fun s => binaryProbeTask.Goal f0
      (polyTraceOf (binaryProbeWorld f0) (rival.agent s) (0, false)))
    (fun s => binaryProbeTask.Goal f1
      (polyTraceOf (binaryProbeWorld f1) (rival.agent s) (0, false)))
    (fun s hs => binaryProbe_activeRival_not_both hB hE hD hM (rival.agent s) (hMix s hs))
  exact not_lt_of_ge (hSum.trans (add_le_add h0 h1)) (add_halves_lt_one hHalf)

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
  have h0 := hMet f0 2 le_rfl
  have h1 := hMet f1 2 le_rfl
  simp only [PolyExpectedRegretSpec.upTo, PolyExpectedRegretSpec.withDist,
    binaryProbeExpectedRegretSpec, le_refl, and_self, ↓reduceIte] at h0 h1
  have h0' : rivalDist.expect (fun s => binaryProbeRegret f0 2
      (polyTraceOf (binaryProbeWorld f0) (rival.agent s) (0, false))) ≤ boundVal := h0
  have h1' : rivalDist.expect (fun s => binaryProbeRegret f1 2
      (polyTraceOf (binaryProbeWorld f1) (rival.agent s) (0, false))) ≤ boundVal := h1
  have hSum := expect_regret_sum_ge_one_of_not_both rivalDist rival.agent
    (fun s hs => binaryProbe_activeRival_not_both hB hE hD hM (rival.agent s) (hMix s hs))
  exact not_lt_of_ge (hSum.trans (add_le_add h0' h1')) (add_halves_lt_one hHalf)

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
        (PolyHighProbSpec.ofPolyTask binaryProbeTask dist failBound hPos
          (hHalf.trans q_half_lt_one))
        ⟨fun s => wireFactoryPolyAgent factory binaryProbeWireInterface s⟩ := by
    intro π σ idx
    refine le_trans (dist.failProb_mono fun s _ hNot => ?_) hExpLe
    cases hE : seedExploresAt2 seam.seedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (seam.joint_solves_of_not_explores s hE idx π σ))
  have hMeets :
      PolyMeetsHighProb
        (PolyHighProbSpec.ofPolyTask binaryProbeTask dist failBound hPos
          (hHalf.trans q_half_lt_one))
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
    | true => exact ite_zero_one_le_one _
    | false =>
      have hSol := seam.joint_solves_of_not_explores s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld idx)))
          (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false) 2)).val = idx.val
          then (0 : ℚ) else 1) = 0
        rw [ite_eq_left hSol])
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
  simp only [Acorn.Wire.Session.step, PolyWireFactory.opsFor, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]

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
    have ih := wireSession_iterated_matches_frame2_run factory w seed hLegal W s₀ t
      (Nat.le_of_succ_le ht)
    unfold wireSessionLoop
    rw [ih]
    simp only [Bind.bind, Except.bind]
    have hStep := wireSession_step_realizes_closedLoopStep factory w seed hLegal W
      (AcornVerif.Intent.Frame2.run (ofPolyWorld W)
        (ofPolyAgent (wireFactoryPolyAgent factory w seed)) s₀ t).1
      (AcornVerif.Intent.Frame2.run (ofPolyWorld W)
        (ofPolyAgent (wireFactoryPolyAgent factory w seed)) s₀ t).2
      t (Nat.lt_of_succ_le ht)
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

private theorem frame2_det_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {h cut fw : Nat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := h, cutoff := cut, freezeWindow := fw, Goal := goal,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := h, cutoff := cut, freezeWindow := fw, Goal := goal,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := frame2_meets.mp hM
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_,
    hBase.2.2.2.2.1, hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2⟩
  intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩

private theorem frame2_highProb_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hFp : ∀ Bad, d₂.failProb Bad = d₁.failProb Bad)
    {h cut fw : Nat} {fb : Rat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₁, horizon := h, cutoff := cut, freezeWindow := fw,
            failBound := fb, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₂, horizon := h, cutoff := cut, freezeWindow := fw,
            failBound := fb, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := frame2_meets.mp hM
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i; rw [hFp]; exact hBase.2.2.2.2.1 i
  · intro π σ i; rw [hFp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i

private theorem frame2_expectedRegret_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hExp : ∀ f, d₂.expect f = d₁.expect f)
    {minH maxH cut fw : Nat}
    {reg : (i : F.Index) → Nat → (Nat → (F.world i).State × I.Act) → Rat}
    {bnd : Nat → Rat} {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₁, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₂, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := frame2_meets.mp hM
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i h hMin; rw [hExp]; exact hBase.2.2.2.2.1 i h hMin
  · intro π σ i h hMin; rw [hExp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i h hMin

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
  exact frame2_det_transfer (fun _ _ _ => hEnvWork) (trackBRung_meets_frame2 hTr)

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
  have hDistFp : ∀ Bad : UInt64 → Prop,
      dist.failProb Bad = (ofFrame2SeedDist (toFrame2SeedDist dist)).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, toFrame2SeedDist_failProb]
  exact frame2_highProb_transfer hDistFp (fun _ _ _ => hEnvWork) (trackBHighProb_meets_frame2 hTr)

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
  have hDistExp : ∀ f : UInt64 → Rat,
      dist.expect f = (ofFrame2SeedDist (toFrame2SeedDist dist)).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, toFrame2SeedDist_expect]
  exact frame2_expectedRegret_transfer hDistExp (fun _ _ _ => hEnvWork)
    (trackBExpectedRegret_meets_frame2 hTr)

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
  ⟨fun p => p.available.firstLegal, fun _ p => by
    simp only [wireFactoryPolyAgent, constWireFactory, ActionMask.firstLegal_allowed, ↓reduceIte]⟩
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
      funext fun s => congrArg (fun tr => ¬ binaryProbeTask.Goal i tr)
        (binaryProbe_wireTrace_eq factory s i).symm
    rw [hEq]; exact hCand i
  have hSum := failProb_sum_ge_one_of_not_both pDist
    (fun s => binaryProbeTask.Goal f0
      (polyTraceOf (binaryProbeWorld f0)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false)))
    (fun s => binaryProbeTask.Goal f1
      (polyTraceOf (binaryProbeWorld f1)
        (wireFactoryPolyAgent factory binaryProbeWireInterface s) (0, false)))
    (fun s hs => binaryProbe_freezes0_not_both _
      ((hFree s ((mem_toFrame2SeedDist_iff dist s).mp hs)).freezesWithWindowOnClass
        binaryProbeClass 1 0))
  exact not_lt_of_ge (hSum.trans (add_le_add (hFp f0) (hFp f1))) (add_halves_lt_one hHalf)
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
      funext fun s => congrArg (binaryProbeRegret i 2)
        (binaryProbe_wireTrace_eq factory s i).symm
    rw [hEq]; exact hCand i 2 le_rfl
  have hSum := expect_regret_sum_ge_one_of_not_both pDist
    (fun s => wireFactoryPolyAgent factory binaryProbeWireInterface s)
    (fun s hs => binaryProbe_freezes0_not_both _
      ((hFree s ((mem_toFrame2SeedDist_iff dist s).mp hs)).freezesWithWindowOnClass
        binaryProbeClass 1 0))
  exact not_lt_of_ge (hSum.trans (add_le_add (hExp f0) (hExp f1))) (add_halves_lt_one hHalf)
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
  nonneg _ _ := by exact q_zero_le_tenth
  sum_one := by
    have hCard : defaultProbeSeedSupport.card = 10 := by decide
    rw [Finset.sum_const, hCard, nsmul_eq_mul]; exact q_ten_mul_tenth
def v2SeedToRng (seed : UInt64) : Rng.Xoshiro256 := Rng.advance 1024 (Rng.Xoshiro256.seed seed)

theorem v2SeedToRng_0 : v2SeedToRng 0 =
    ⟨0x4d98b61dc3b443eb, 0x3dba64704ce7da98, 0xb4676ff0ecf20d08, 0x184ebc0dda65e791⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 0 =
      ⟨0x6e789e6aa1b965f4, 0x06c45d188009454f, 0xf88bb8a8724c81ec, 0x1b39896a51a8749b⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0x6e789e6aa1b965f4, 0x06c45d188009454f, 0xf88bb8a8724c81ec, 0x1b39896a51a8749b⟩ =
      ⟨0xd001ddc059e00f12, 0x1d8ae15d28c62c9b, 0x56f9cf053f8fc677, 0x629bcd7d3f03e3f7⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0xd001ddc059e00f12, 0x1d8ae15d28c62c9b, 0x56f9cf053f8fc677, 0x629bcd7d3f03e3f7⟩ =
      ⟨0xc2aedc66f984dd23, 0xcd3c092116451308, 0x5fdabd01ff0e8207, 0x935aefae670973be⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0xc2aedc66f984dd23, 0xcd3c092116451308, 0x5fdabd01ff0e8207, 0x935aefae670973be⟩ =
      ⟨0xdbcab1eac211ebca, 0x1ac25f0290a9b336, 0xe5e80f17ac91b87d, 0x0924ffdbf6f3cee3⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0xdbcab1eac211ebca, 0x1ac25f0290a9b336, 0xe5e80f17ac91b87d, 0x0924ffdbf6f3cee3⟩ =
      ⟨0x419be3461d85c99b, 0xdbd056a11d544809, 0x184c42b53e35400b, 0x960942f56a83264b⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x419be3461d85c99b, 0xdbd056a11d544809, 0x184c42b53e35400b, 0x960942f56a83264b⟩ =
      ⟨0xb12635a5fa92ee63, 0xb5e7580a2d1d1335, 0x6fc44cd42503265e, 0x8385b500937923a4⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0xb12635a5fa92ee63, 0xb5e7580a2d1d1335, 0x6fc44cd42503265e, 0x8385b500937923a4⟩ =
      ⟨0xe14f6b8f48dae481, 0x9706947064f3c0a2, 0x7b970b6cfe2d1041, 0x851997638150f381⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0xe14f6b8f48dae481, 0x9706947064f3c0a2, 0x7b970b6cfe2d1041, 0x851997638150f381⟩ =
      ⟨0x1c04659230219f1b, 0x2a34ab5ca1cb4d71, 0xc708df7c8c982c31, 0x5ab76b2b7ba9c944⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x1c04659230219f1b, 0x2a34ab5ca1cb4d71, 0xc708df7c8c982c31, 0x5ab76b2b7ba9c944⟩ =
      ⟨0xd82aca7ad460a841, 0xba49e70f07a2fa9a, 0x7f0d2ddc552d66ab, 0x999765c69fba1df9⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0xd82aca7ad460a841, 0xba49e70f07a2fa9a, 0x7f0d2ddc552d66ab, 0x999765c69fba1df9⟩ =
      ⟨0xa346669df1c9e408, 0xcf0976d2ab1f20ca, 0xb05a3b195d5d35b7, 0x546d996ed526d502⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0xa346669df1c9e408, 0xcf0976d2ab1f20ca, 0xb05a3b195d5d35b7, 0x546d996ed526d502⟩ =
      ⟨0x6c80f18b1121c987, 0x94152e4a311e75e3, 0x4827ffea44d3b043, 0x704a56cd8c5ca870⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x6c80f18b1121c987, 0x94152e4a311e75e3, 0x4827ffea44d3b043, 0x704a56cd8c5ca870⟩ =
      ⟨0xec7445fc3ed2fe38, 0xc575adab7ae7f8e1, 0x27beb498054da1b5, 0x3a2835e1ae6402f7⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0xec7445fc3ed2fe38, 0xc575adab7ae7f8e1, 0x27beb498054da1b5, 0x3a2835e1ae6402f7⟩ =
      ⟨0xd4674f814654965b, 0x176757d2669f0e37, 0x6e0a628f50252af3, 0xe0cb708dce570c14⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0xd4674f814654965b, 0x176757d2669f0e37, 0x6e0a628f50252af3, 0xe0cb708dce570c14⟩ =
      ⟨0xf62b2df28278a1e6, 0xfbc321341106595f, 0xd2db669a679e77ef, 0x74a7c8e4c6e35725⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0xf62b2df28278a1e6, 0xfbc321341106595f, 0xd2db669a679e77ef, 0x74a7c8e4c6e35725⟩ =
      ⟨0x2dcf537f7d7a31df, 0x3b8b9750491ea85b, 0x80fd661b76788418, 0x5267d12610065687⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0x2dcf537f7d7a31df, 0x3b8b9750491ea85b, 0x80fd661b76788418, 0x5267d12610065687⟩ =
      ⟨0x49a193c95e82292b, 0x40b348c683e3dab4, 0x8d351bbdc4e89769, 0xe86450d2861ea8ed⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0x49a193c95e82292b, 0x40b348c683e3dab4, 0x8d351bbdc4e89769, 0xe86450d2861ea8ed⟩ =
      ⟨0x4d98b61dc3b443eb, 0x3dba64704ce7da98, 0xb4676ff0ecf20d08, 0x184ebc0dda65e791⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_1 : v2SeedToRng 1 =
    ⟨0xac146e50fff2bd97, 0x18003d900106df45, 0xefcf9153d8720f1c, 0x733f2a4cac7c905d⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 1 =
      ⟨0xbeeb8da1658eec67, 0xf893a2eefb32555e, 0x71c18690ee42c90b, 0x71bb54d8d101b5b9⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0xbeeb8da1658eec67, 0xf893a2eefb32555e, 0x71c18690ee42c90b, 0x71bb54d8d101b5b9⟩ =
      ⟨0x8eb1bf3b7a9c25f8, 0x6d3ef7a8964e6f34, 0x20e419a66cf2a309, 0xd99ac8c86bd7d74c⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0x8eb1bf3b7a9c25f8, 0x6d3ef7a8964e6f34, 0x20e419a66cf2a309, 0xd99ac8c86bd7d74c⟩ =
      ⟨0x919ef233a65a6bb2, 0x3fdc5e3fd1643f4d, 0xe1c589e57e41817d, 0x104ee293c0d34234⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0x919ef233a65a6bb2, 0x3fdc5e3fd1643f4d, 0xe1c589e57e41817d, 0x104ee293c0d34234⟩ =
      ⟨0x24834fdc2812ef9c, 0xb5b35b477069725c, 0xc2dfeaba95624fe3, 0xde6bbac119c3e9a6⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0x24834fdc2812ef9c, 0xb5b35b477069725c, 0xc2dfeaba95624fe3, 0xde6bbac119c3e9a6⟩ =
      ⟨0xe59362c74d7120c0, 0x86a4a10e88e3167a, 0x3302824caceddf1e, 0x1fb637a82ba85ba5⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0xe59362c74d7120c0, 0x86a4a10e88e3167a, 0x3302824caceddf1e, 0x1fb637a82ba85ba5⟩ =
      ⟨0x13a1a9be038ea791, 0xcdb2e141fd8bee93, 0x0b90e5bb852ac427, 0xeec345e791e743a6⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x13a1a9be038ea791, 0xcdb2e141fd8bee93, 0x0b90e5bb852ac427, 0xeec345e791e743a6⟩ =
      ⟨0x25c18b8e6a1d6a2d, 0x9b20df2c8a22d867, 0x007bfd623f78ceb5, 0x6c693f0a5021ca6f⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x25c18b8e6a1d6a2d, 0x9b20df2c8a22d867, 0x007bfd623f78ceb5, 0x6c693f0a5021ca6f⟩ =
      ⟨0x2fa01a2d07e8a88e, 0x9bd2fc354208d695, 0xb40251029bb24bf6, 0xae4a3e7fc96ec7af⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x2fa01a2d07e8a88e, 0x9bd2fc354208d695, 0xb40251029bb24bf6, 0xae4a3e7fc96ec7af⟩ =
      ⟨0xe6e633260bce5d7e, 0xee87d48867e97d31, 0xb5eea9fdd0f3e963, 0x6a7a3d2d0bf3f365⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0xe6e633260bce5d7e, 0xee87d48867e97d31, 0xb5eea9fdd0f3e963, 0x6a7a3d2d0bf3f365⟩ =
      ⟨0xd4173e8971c78848, 0xc3a3f7b96f96cdba, 0x3f3246b5906f3e6f, 0x78e3ae685d3c8de5⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0xd4173e8971c78848, 0xc3a3f7b96f96cdba, 0x3f3246b5906f3e6f, 0x78e3ae685d3c8de5⟩ =
      ⟨0x1603be1273dac129, 0x82206999fb586e6d, 0x6369029f2194b4e2, 0x082507e432d4f8e0⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x1603be1273dac129, 0x82206999fb586e6d, 0x6369029f2194b4e2, 0x082507e432d4f8e0⟩ =
      ⟨0xf3e20fda4f20c72e, 0x562d7c0d87722d1c, 0x97e99fa3be12f80e, 0x154d47c51e65d61c⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0xf3e20fda4f20c72e, 0x562d7c0d87722d1c, 0x97e99fa3be12f80e, 0x154d47c51e65d61c⟩ =
      ⟨0xd12eaaac38511ee8, 0xa20000206be5fcee, 0x1ef15fcb284f5835, 0xf911fda8f2e45d74⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0xd12eaaac38511ee8, 0xa20000206be5fcee, 0x1ef15fcb284f5835, 0xf911fda8f2e45d74⟩ =
      ⟨0xdc363dee850c6de8, 0x45640057267cb16e, 0x742a6323158d3ee4, 0x3c394d5241f067dc⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0xdc363dee850c6de8, 0x45640057267cb16e, 0x742a6323158d3ee4, 0x3c394d5241f067dc⟩ =
      ⟨0x7d8a1c411978acfd, 0x90713cd6eaaad00b, 0x77e47c829624b2f5, 0x88e0a904da9270ea⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0x7d8a1c411978acfd, 0x90713cd6eaaad00b, 0x77e47c829624b2f5, 0x88e0a904da9270ea⟩ =
      ⟨0x0bdabecb65c62f69, 0x21be701838774378, 0x0c596588b87ea3b5, 0x1179509a289b68c7⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0x0bdabecb65c62f69, 0x21be701838774378, 0x0c596588b87ea3b5, 0x1179509a289b68c7⟩ =
      ⟨0xac146e50fff2bd97, 0x18003d900106df45, 0xefcf9153d8720f1c, 0x733f2a4cac7c905d⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_2 : v2SeedToRng 2 =
    ⟨0x70f5015af2093320, 0x98c5b6b4d070bc02, 0x3e7330879ddb9a30, 0xc510ccbe2d0871b5⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 2 =
      ⟨0xbfc846100bfc1e42, 0x987bbcbfdd7e532f, 0xc3f2827affe7f664, 0x4fc446b53f17fb29⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0xbfc846100bfc1e42, 0x987bbcbfdd7e532f, 0xc3f2827affe7f664, 0x4fc446b53f17fb29⟩ =
      ⟨0x2dfc87556dad8e82, 0x4a48057dcbd5539e, 0x11ae066ea189787f, 0x6d2749764802b66a⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0x2dfc87556dad8e82, 0x4a48057dcbd5539e, 0x11ae066ea189787f, 0x6d2749764802b66a⟩ =
      ⟨0xf48961bdee27c413, 0xc77f5b68dfd234ed, 0xe440824addf35395, 0xee68f28de1f376e4⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0xf48961bdee27c413, 0xc77f5b68dfd234ed, 0xe440824addf35395, 0xee68f28de1f376e4⟩ =
      ⟨0x6d56c3fcae7350a9, 0xb0abcb924b48d543, 0xb4d8dafc52d433c0, 0x8ff2fb672df1d599⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0x6d56c3fcae7350a9, 0xb0abcb924b48d543, 0xb4d8dafc52d433c0, 0x8ff2fb672df1d599⟩ =
      ⟨0x0fd8b795820b573d, 0xc2d5471913622b06, 0xe8b1265b05788abb, 0x5315830011f4cbeb⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x0fd8b795820b573d, 0xc2d5471913622b06, 0xe8b1265b05788abb, 0x5315830011f4cbeb⟩ =
      ⟨0xf511fb8fc7fde116, 0x63b68f21b28077ab, 0xdf233c8525597485, 0x1f2df3b817f33a5a⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0xf511fb8fc7fde116, 0x63b68f21b28077ab, 0xdf233c8525597485, 0x1f2df3b817f33a5a⟩ =
      ⟨0xec203eeee01f0d6c, 0xde1dbbc39d7a2e5d, 0x761e1a7f5fdf188a, 0xe37003508321ecb3⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0xec203eeee01f0d6c, 0xde1dbbc39d7a2e5d, 0x761e1a7f5fdf188a, 0xe37003508321ecb3⟩ =
      ⟨0x4cc695d4f3c13790, 0x7eb760785b81b242, 0x2ed59e8e6a350bfb, 0x77d9b450766db982⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x4cc695d4f3c13790, 0x7eb760785b81b242, 0x2ed59e8e6a350bfb, 0x77d9b450766db982⟩ =
      ⟨0xe8c615c68c34875e, 0xbbced512d9d36e4e, 0xdaadd99b857352fe, 0x96318dcea131890f⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0xe8c615c68c34875e, 0xbbced512d9d36e4e, 0xdaadd99b857352fe, 0x96318dcea131890f⟩ =
      ⟨0xf143c3d72047bf83, 0x5fc00efed7c971fe, 0x68c30ecb9c0f0291, 0x6de6008e66ca185d⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0xf143c3d72047bf83, 0x5fc00efed7c971fe, 0x68c30ecb9c0f0291, 0x6de6008e66ca185d⟩ =
      ⟨0x227cdf15c87bcd98, 0x4318e99eb5872aa2, 0x81bdaa11dcecc791, 0x7a12c74bb8dbb8ce⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x227cdf15c87bcd98, 0x4318e99eb5872aa2, 0x81bdaa11dcecc791, 0x7a12c74bb8dbb8ce⟩ =
      ⟨0x280385f77d274211, 0x4151f32c4e94e450, 0x6b9314ff6a13e67c, 0x3524096da99830f4⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0x280385f77d274211, 0x4151f32c4e94e450, 0x6b9314ff6a13e67c, 0x3524096da99830f4⟩ =
      ⟨0x2b6a6615c3bdaeeb, 0xa155977763f21603, 0x8a45da8267f4536f, 0x10ab8ca328ebe80c⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0x2b6a6615c3bdaeeb, 0xa155977763f21603, 0x8a45da8267f4536f, 0x10ab8ca328ebe80c⟩ =
      ⟨0xb35350fd9a0c45ea, 0x4000326587ff5080, 0x6b4a138a196882b6, 0xa1c709d8adb2721b⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0xb35350fd9a0c45ea, 0x4000326587ff5080, 0x6b4a138a196882b6, 0xa1c709d8adb2721b⟩ =
      ⟨0x0221f699c9b13d1c, 0xb5fabb1118dd7571, 0x1aba6d86d19a75c1, 0xcb94b434a8e16f58⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0x0221f699c9b13d1c, 0xb5fabb1118dd7571, 0x1aba6d86d19a75c1, 0xcb94b434a8e16f58⟩ =
      ⟨0x70e7477390f39792, 0x20dd8772aa939634, 0xbf4dcb5ad59ea85f, 0xabc312c020f74209⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0x70e7477390f39792, 0x20dd8772aa939634, 0xbf4dcb5ad59ea85f, 0xabc312c020f74209⟩ =
      ⟨0x70f5015af2093320, 0x98c5b6b4d070bc02, 0x3e7330879ddb9a30, 0xc510ccbe2d0871b5⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_3 : v2SeedToRng 3 =
    ⟨0x38eef725f4b534e4, 0x954acd05700ca173, 0x6ef5eb742a88bc1d, 0x67f68abb8cd51518⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 3 =
      ⟨0xb3466f8a7b81a989, 0x9cebe8a6d050dd01, 0x12a764fb66abc9cf, 0x37688dadcab79996⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0xb3466f8a7b81a989, 0x9cebe8a6d050dd01, 0x12a764fb66abc9cf, 0x37688dadcab79996⟩ =
      ⟨0xd9a54888d3ef2271, 0xd9fadfe9828abe03, 0xf6d12293b3655b11, 0xc31a1a0e519e4da4⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0xd9a54888d3ef2271, 0xd9fadfe9828abe03, 0xf6d12293b3655b11, 0xc31a1a0e519e4da4⟩ =
      ⟨0x78d5671b627414c0, 0x03d56b73c3d05a93, 0x8ea10603ef659aa9, 0xa4b5145b047defc2⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0x78d5671b627414c0, 0x03d56b73c3d05a93, 0x8ea10603ef659aa9, 0xa4b5145b047defc2⟩ =
      ⟨0x5c1623fd8d42ff22, 0x64f87dd155400309, 0x5ac2ea740f7d40e4, 0x691e599b8791c474⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0x5c1623fd8d42ff22, 0x64f87dd155400309, 0x5ac2ea740f7d40e4, 0x691e599b8791c474⟩ =
      ⟨0x6ed946ea76f1862a, 0xac00c7acd3e25a3d, 0x3205fa546401d4da, 0x7a814e37176b1b9c⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x6ed946ea76f1862a, 0xac00c7acd3e25a3d, 0x3205fa546401d4da, 0x7a814e37176b1b9c⟩ =
      ⟨0x2c0e5e928f9a51bd, 0x92746389e93bc249, 0x0038df882c3f42f1, 0x9af21bdffb14e261⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x2c0e5e928f9a51bd, 0x92746389e93bc249, 0x0038df882c3f42f1, 0x9af21bdffb14e261⟩ =
      ⟨0x3d51bcc8f4ad6b75, 0xd93a163f526828f8, 0x7d454e0d1efc48f0, 0x7e83b3e86a9f026f⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x3d51bcc8f4ad6b75, 0xd93a163f526828f8, 0x7d454e0d1efc48f0, 0x7e83b3e86a9f026f⟩ =
      ⟨0xbc02a280084a92ad, 0x95396597b20bd0fc, 0x9231724db79e1320, 0x0f01071e6d9917a0⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0xbc02a280084a92ad, 0x95396597b20bd0fc, 0x9231724db79e1320, 0x0f01071e6d9917a0⟩ =
      ⟨0x28043f48f7ad0d24, 0x22a704eee82111d9, 0x1766503a0d6f5f83, 0x49f87f9a3c68a7c1⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0x28043f48f7ad0d24, 0x22a704eee82111d9, 0x1766503a0d6f5f83, 0x49f87f9a3c68a7c1⟩ =
      ⟨0x3adea6880ddf7d1a, 0xf997e3bf3eab4cbc, 0xd049eb2d1956a9e3, 0xb3ccf49da568d50f⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0x3adea6880ddf7d1a, 0xf997e3bf3eab4cbc, 0xd049eb2d1956a9e3, 0xb3ccf49da568d50f⟩ =
      ⟨0x7c947ecf3bfa74ff, 0x7151b94bffe03a55, 0x55c6b2cc912b5793, 0xfb4e6255997a24d0⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x7c947ecf3bfa74ff, 0x7151b94bffe03a55, 0x55c6b2cc912b5793, 0xfb4e6255997a24d0⟩ =
      ⟨0x516528b76fbadbb2, 0xfe9de7eddbe6ad24, 0xb060591275dcc5e4, 0x2f06b4eacbf8e288⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0x516528b76fbadbb2, 0xfe9de7eddbe6ad24, 0xb060591275dcc5e4, 0x2f06b4eacbf8e288⟩ =
      ⟨0xf39c3ea92ff39988, 0x957f2a1787049ca9, 0xac1df3540ddcfc7c, 0x9982993a0c5671ff⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0xf39c3ea92ff39988, 0x957f2a1787049ca9, 0xac1df3540ddcfc7c, 0x9982993a0c5671ff⟩ =
      ⟨0x902ab4aafe700c03, 0x0c4a758559ae40af, 0xcd781666e71466e4, 0xf8809784cad8a02d⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0x902ab4aafe700c03, 0x0c4a758559ae40af, 0xcd781666e71466e4, 0xf8809784cad8a02d⟩ =
      ⟨0x5c53a103e55c35ae, 0x7facacf238bd898d, 0xb44c09dc829f20a4, 0x1c6bdbb31eb5c7ce⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0x5c53a103e55c35ae, 0x7facacf238bd898d, 0xb44c09dc829f20a4, 0x1c6bdbb31eb5c7ce⟩ =
      ⟨0x65a928b2df9e2f63, 0xc31f173acd19f1b2, 0x09e2112aab56e1b3, 0xc99393b8d727df10⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0x65a928b2df9e2f63, 0xc31f173acd19f1b2, 0x09e2112aab56e1b3, 0xc99393b8d727df10⟩ =
      ⟨0x38eef725f4b534e4, 0x954acd05700ca173, 0x6ef5eb742a88bc1d, 0x67f68abb8cd51518⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_4 : v2SeedToRng 4 =
    ⟨0xf8984331552e1696, 0x2c187923b83ff94b, 0x6c845316ccf70c31, 0x3d348f0954d22bf8⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 4 =
      ⟨0xe474c66a4b98b030, 0xdbef19fc8e7b845f, 0x7de4eb0c26f3f89e, 0x65033a18a378cab9⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0xe474c66a4b98b030, 0xdbef19fc8e7b845f, 0x7de4eb0c26f3f89e, 0x65033a18a378cab9⟩ =
      ⟨0xf8a2cefc53bb3bba, 0xd690ad159e8ab845, 0xe589e7f7e21356cc, 0xc5a9b528a1950d69⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0xf8a2cefc53bb3bba, 0xd690ad159e8ab845, 0xe589e7f7e21356cc, 0xc5a9b528a1950d69⟩ =
      ⟨0x6fb668591db47b34, 0x0a1691ea9d50f854, 0xe7533c79ce0a4279, 0xa7b35be57ff4b807⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0x6fb668591db47b34, 0x0a1691ea9d50f854, 0xe7533c79ce0a4279, 0xa7b35be57ff4b807⟩ =
      ⟨0xb6366cca08e983f6, 0x6b69a2ed91e18b6b, 0xbb974babcf14a66e, 0x1f5659c7d19a4b36⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0xb6366cca08e983f6, 0x6b69a2ed91e18b6b, 0xbb974babcf14a66e, 0x1f5659c7d19a4b36⟩ =
      ⟨0x36d32df4589b6a6a, 0x9e8638827646a7e8, 0x528e808929b4cca6, 0x9cc956d42902d959⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x36d32df4589b6a6a, 0x9e8638827646a7e8, 0x528e808929b4cca6, 0x9cc956d42902d959⟩ =
      ⟨0x09911db3069e7733, 0xd3e59ccc13c2e208, 0xde3925cd1efcfbb0, 0x5a97b2a6f7887534⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x09911db3069e7733, 0xd3e59ccc13c2e208, 0xde3925cd1efcfbb0, 0x5a97b2a6f7887534⟩ =
      ⟨0x0cc3cf847a4a2e65, 0x8504774b6f15e1f5, 0xa5780ceb55f07b0c, 0x5b8e60d720d9e381⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x0cc3cf847a4a2e65, 0x8504774b6f15e1f5, 0xa5780ceb55f07b0c, 0x5b8e60d720d9e381⟩ =
      ⟨0x2a0850bbd4ecb206, 0x8b9b6327a0c6b952, 0xf2b90a7f7a8c8c73, 0xf22ac07dec479f35⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x2a0850bbd4ecb206, 0x8b9b6327a0c6b952, 0xf2b90a7f7a8c8c73, 0xf22ac07dec479f35⟩ =
      ⟨0x472760d8fcea3dfc, 0x07845a470cd49ec7, 0xb7960444aa3ec6c4, 0x2515cc706922f916⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0x472760d8fcea3dfc, 0x07845a470cd49ec7, 0xb7960444aa3ec6c4, 0x2515cc706922f916⟩ =
      ⟨0x5621a9a1833d537e, 0x08583e20cf6818a9, 0x54acab6def38565c, 0x920ec35b635e40f2⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0x5621a9a1833d537e, 0x08583e20cf6818a9, 0x54acab6def38565c, 0x920ec35b635e40f2⟩ =
      ⟨0x834f42af772fa233, 0x392259b74c9349a2, 0x361d288c24a53ddc, 0x6dc6aa66230d91d5⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x834f42af772fa233, 0x392259b74c9349a2, 0x361d288c24a53ddc, 0x6dc6aa66230d91d5⟩ =
      ⟨0xcb3e8f60bafe7f72, 0x6bcb2eec276a003b, 0xaeea66e9241297ff, 0x3a7bd4c1cb0586ec⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0xcb3e8f60bafe7f72, 0x6bcb2eec276a003b, 0xaeea66e9241297ff, 0x3a7bd4c1cb0586ec⟩ =
      ⟨0xf1c59448561632f0, 0x510dcadd7ffa00af, 0x12f22c4816911b53, 0xcc69f1b5482be330⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0xf1c59448561632f0, 0x510dcadd7ffa00af, 0x12f22c4816911b53, 0xcc69f1b5482be330⟩ =
      ⟨0x502d5a1b0f852cdb, 0xc5dd6ec176baae3a, 0x25ec4c4e0867f3d7, 0x4cdc18c20585f717⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0x502d5a1b0f852cdb, 0xc5dd6ec176baae3a, 0x25ec4c4e0867f3d7, 0x4cdc18c20585f717⟩ =
      ⟨0xe966e1ab230c345d, 0x448041559e8f1803, 0x10c4f6cebbfe56e0, 0x48d021a150bead4e⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0xe966e1ab230c345d, 0x448041559e8f1803, 0x10c4f6cebbfe56e0, 0x48d021a150bead4e⟩ =
      ⟨0x240820b8c58f1ec6, 0x7f97825626444d9f, 0xe9be8ea955e25586, 0xeee6bac1051c695c⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0x240820b8c58f1ec6, 0x7f97825626444d9f, 0xe9be8ea955e25586, 0xeee6bac1051c695c⟩ =
      ⟨0xf8984331552e1696, 0x2c187923b83ff94b, 0x6c845316ccf70c31, 0x3d348f0954d22bf8⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_5 : v2SeedToRng 5 =
    ⟨0xa430cdd2d92198eb, 0x8b23925557ae2b5e, 0x44da2e93f1148258, 0x4876026dc34f3acb⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 5 =
      ⟨0xc097314d939736f8, 0x3b92d3f0106bc147, 0x196e4ec2da05b945, 0x301e278faa015dc5⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0xc097314d939736f8, 0x3b92d3f0106bc147, 0x196e4ec2da05b945, 0x301e278faa015dc5⟩ =
      ⟨0x80590be180853d25, 0x33d17daf09282809, 0xb5fe9e773cf267c1, 0xb4c13a7851fa9098⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0x80590be180853d25, 0x33d17daf09282809, 0xb5fe9e773cf267c1, 0xb4c13a7851fa9098⟩ =
      ⟨0x151e4f5e9bf8ccda, 0xc2c2681d190c0410, 0x84f174e862f7c980, 0x2cc626cf30787a55⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0x151e4f5e9bf8ccda, 0xc2c2681d190c0410, 0x84f174e862f7c980, 0x2cc626cf30787a55⟩ =
      ⟨0x81c404f5d5dfda72, 0x965e131160bc2d04, 0xa65ac3992c1b4f0e, 0xa534c59b544e4bb5⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0x81c404f5d5dfda72, 0x965e131160bc2d04, 0xa65ac3992c1b4f0e, 0xa534c59b544e4bb5⟩ =
      ⟨0x70fc2776a96da047, 0x741ac4855bfce316, 0xdbf316259685645c, 0x62041216b2dd4de8⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x70fc2776a96da047, 0x741ac4855bfce316, 0xdbf316259685645c, 0x62041216b2dd4de8⟩ =
      ⟨0x56943b74639e8fd4, 0x39ada29825de42aa, 0x177e124f9c2c1448, 0xaa4b7153ee599965⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x56943b74639e8fd4, 0x39ada29825de42aa, 0x177e124f9c2c1448, 0xaa4b7153ee599965⟩ =
      ⟨0x16b65cf15ef6dfcd, 0x123d2cc6508307f5, 0x0cfd74d1995fd9e6, 0xdf745d4bb0e26fb8⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x16b65cf15ef6dfcd, 0x123d2cc6508307f5, 0x0cfd74d1995fd9e6, 0xdf745d4bb0e26fb8⟩ =
      ⟨0x3c20c998df157713, 0xbaa876a30d289a29, 0x8a5226a1fb2456fc, 0x1569016b49721872⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x3c20c998df157713, 0xbaa876a30d289a29, 0x8a5226a1fb2456fc, 0x1569016b49721872⟩ =
      ⟨0x621a80000497af9a, 0xbad430f79da1b087, 0xace34e4756567480, 0xbc8842b85388d017⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0x621a80000497af9a, 0xbad430f79da1b087, 0xace34e4756567480, 0xbc8842b85388d017⟩ =
      ⟨0x5a1b0877ce2eeb98, 0xf8ff959633248e47, 0x35aaa91879705e85, 0xafc21033efc62770⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0x5a1b0877ce2eeb98, 0xf8ff959633248e47, 0x35aaa91879705e85, 0xafc21033efc62770⟩ =
      ⟨0xea6724ae35284e73, 0x670cd061693f540e, 0x9c87ba1597b0a864, 0x326bece09d324964⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0xea6724ae35284e73, 0x670cd061693f540e, 0x9c87ba1597b0a864, 0x326bece09d324964⟩ =
      ⟨0x577453d3bdb89634, 0x1537c24cdc8f8dc1, 0x310c8cb07dda6ea5, 0x6c2ca2dbedea13c5⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0x577453d3bdb89634, 0x1537c24cdc8f8dc1, 0x310c8cb07dda6ea5, 0x6c2ca2dbedea13c5⟩ =
      ⟨0x042832b26cab08cb, 0x2cd4a619243fab0a, 0xd610a051da32123a, 0x110d47ec323a74ac⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0x042832b26cab08cb, 0x2cd4a619243fab0a, 0xd610a051da32123a, 0x110d47ec323a74ac⟩ =
      ⟨0xa63e5837d1edc1aa, 0xa5bb61036c65db95, 0x9d59c6586b9ad44f, 0x06bd5e2c71e8da90⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0xa63e5837d1edc1aa, 0xa5bb61036c65db95, 0x9d59c6586b9ad44f, 0x06bd5e2c71e8da90⟩ =
      ⟨0x96885d10e8982620, 0x528737c073317363, 0x56456944740425ab, 0x5d39ec3a64e32559⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0x96885d10e8982620, 0x528737c073317363, 0x56456944740425ab, 0x5d39ec3a64e32559⟩ =
      ⟨0xc32a9b876e089610, 0x1f1cdc8c05fc1dd4, 0x0b6e58e54c0a90ef, 0xa094e8331a484626⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0xc32a9b876e089610, 0x1f1cdc8c05fc1dd4, 0x0b6e58e54c0a90ef, 0xa094e8331a484626⟩ =
      ⟨0xa430cdd2d92198eb, 0x8b23925557ae2b5e, 0x44da2e93f1148258, 0x4876026dc34f3acb⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_6 : v2SeedToRng 6 =
    ⟨0x773bdb23b43153ed, 0xed1fa0b25d31d95e, 0x7243ee7a471f7050, 0x67715c2ae84dff14⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 6 =
      ⟨0x72419db23951df99, 0x0e6c7d0372aa2f46, 0x1b049812edd0da90, 0x8cfd70cad8550f27⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0x72419db23951df99, 0x0e6c7d0372aa2f46, 0x1b049812edd0da90, 0x8cfd70cad8550f27⟩ =
      ⟨0xd1c912ba8e4ef876, 0x21e74b2305900fd4, 0xd647e503aeefb0fe, 0x2d9c2f2efc583653⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0xd1c912ba8e4ef876, 0x21e74b2305900fd4, 0xd647e503aeefb0fe, 0x2d9c2f2efc583653⟩ =
      ⟨0xc7a4835d2c07abaf, 0x195b885c0bf97648, 0x725c656da0b49923, 0x3b2f58c1d9d0468e⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0xc7a4835d2c07abaf, 0x195b885c0bf97648, 0x725c656da0b49923, 0x3b2f58c1d9d0468e⟩ =
      ⟨0xd1634d581abcfce9, 0xf3664aba0571a907, 0xa09635816299aa03, 0x87222f63161e50a9⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0xd1634d581abcfce9, 0xf3664aba0571a907, 0xa09635816299aa03, 0x87222f63161e50a9⟩ =
      ⟨0x5ee039e16df1bab7, 0x730ad33636a3db59, 0x0305aba8a9ad28bc, 0xe1789a78e3cfa3fb⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x5ee039e16df1bab7, 0x730ad33636a3db59, 0x0305aba8a9ad28bc, 0xe1789a78e3cfa3fb⟩ =
      ⟨0x0d1757e1d994e183, 0x0ec13fa42d41d9cc, 0x071ff23bb7fb3cbe, 0x27d44e569d5a4d6b⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x0d1757e1d994e183, 0x0ec13fa42d41d9cc, 0x071ff23bb7fb3cbe, 0x27d44e569d5a4d6b⟩ =
      ⟨0x981dc075ba8a0652, 0xdd5a95bc4e2de6f2, 0x8a27cb1248b544b4, 0xe085c4c4d461a217⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x981dc075ba8a0652, 0xdd5a95bc4e2de6f2, 0x8a27cb1248b544b4, 0xe085c4c4d461a217⟩ =
      ⟨0x2319d9747c1caa8a, 0xed13aa5928e0553b, 0xce3c87b8c2eca477, 0x5f169b827cb8e3d1⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x2319d9747c1caa8a, 0xed13aa5928e0553b, 0xce3c87b8c2eca477, 0x5f169b827cb8e3d1⟩ =
      ⟨0xa9598037db466a14, 0x380fb4e051512bbd, 0x79cafdd1529eba1e, 0xceab18996cd15e15⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0xa9598037db466a14, 0x380fb4e051512bbd, 0x79cafdd1529eba1e, 0xceab18996cd15e15⟩ =
      ⟨0x40933403c2bb0112, 0xf104b3cd870c1720, 0x986c8268a34b17d8, 0x6ef9500eee7c8b4a⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0x40933403c2bb0112, 0xf104b3cd870c1720, 0x986c8268a34b17d8, 0x6ef9500eee7c8b4a⟩ =
      ⟨0x89e3f75e0f541a5a, 0x8899b19a2f1bb9e6, 0x05bc7994adea095d, 0xf76941b2deeb0a1e⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x89e3f75e0f541a5a, 0x8899b19a2f1bb9e6, 0x05bc7994adea095d, 0xf76941b2deeb0a1e⟩ =
      ⟨0xef96a8e69cd3c560, 0x2bcbb2c5ed289f5e, 0xceeb5a8f7060fb6b, 0x247cdcc48981ced9⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0xef96a8e69cd3c560, 0x2bcbb2c5ed289f5e, 0xceeb5a8f7060fb6b, 0x247cdcc48981ced9⟩ =
      ⟨0x169a3fc84bb64b43, 0x506dbffddbffc447, 0x92c94785ce0f5a33, 0xa307669a179747ee⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0x169a3fc84bb64b43, 0x506dbffddbffc447, 0x92c94785ce0f5a33, 0xa307669a179747ee⟩ =
      ⟨0x3e8add763efde39d, 0x5332c87afaa30f7f, 0x999e79665a2cfd0a, 0x22a5c99cf88f0391⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0x3e8add763efde39d, 0x5332c87afaa30f7f, 0x999e79665a2cfd0a, 0x22a5c99cf88f0391⟩ =
      ⟨0xc090614c0c76c599, 0x8825d8f5342d18d6, 0xdac3940bb7d1719b, 0xa055433408c90a4c⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0xc090614c0c76c599, 0x8825d8f5342d18d6, 0xdac3940bb7d1719b, 0xa055433408c90a4c⟩ =
      ⟨0xce1b96c44bc80139, 0xd9426eb09b1b50df, 0x26a1417483b8d4ce, 0x5a77fc0db9c5a7e6⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0xce1b96c44bc80139, 0xd9426eb09b1b50df, 0x26a1417483b8d4ce, 0x5a77fc0db9c5a7e6⟩ =
      ⟨0x773bdb23b43153ed, 0xed1fa0b25d31d95e, 0x7243ee7a471f7050, 0x67715c2ae84dff14⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_7 : v2SeedToRng 7 =
    ⟨0x25dd5066bba99747, 0x02e8b98c9a1f4382, 0x1a8871bf02361a3b, 0x8f3292b7a9d81f8b⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 7 =
      ⟨0x044c3cd7f43c661c, 0xe6984080bab12a02, 0x953aeb70673e29cb, 0x73d33b666a1e21da⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0x044c3cd7f43c661c, 0xe6984080bab12a02, 0x953aeb70673e29cb, 0x73d33b666a1e21da⟩ =
      ⟨0x28991575dacaa46f, 0xecb180ab88372695, 0x8048fe2014f681fe, 0x01c91370de88db6c⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0x28991575dacaa46f, 0xecb180ab88372695, 0x8048fe2014f681fe, 0x01c91370de88db6c⟩ =
      ⟨0xdae80eee8b407988, 0x70bc954a4e9d199f, 0x963e83024cf2a982, 0x0c188c5dead2f55f⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0xdae80eee8b407988, 0x70bc954a4e9d199f, 0x963e83024cf2a982, 0x0c188c5dead2f55f⟩ =
      ⟨0x29b52eff8a2e89a2, 0xa7a250b670d0d261, 0x907d7ebe4e6dec67, 0x51883e7b05842753⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0x29b52eff8a2e89a2, 0xa7a250b670d0d261, 0x907d7ebe4e6dec67, 0x51883e7b05842753⟩ =
      ⟨0x77650eb437c6845a, 0xb4c625e5b3c6b042, 0xde554cb8f91e89c1, 0xce3c2cbb49f58d0f⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x77650eb437c6845a, 0xb4c625e5b3c6b042, 0xde554cb8f91e89c1, 0xce3c2cbb49f58d0f⟩ =
      ⟨0x2dcf70a928680138, 0x1e85d0e4959eb4f3, 0x55652ac88b974a70, 0xdd372649c1fcb6dd⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x2dcf70a928680138, 0x1e85d0e4959eb4f3, 0x55652ac88b974a70, 0xdd372649c1fcb6dd⟩ =
      ⟨0x2b3690c68c92cd9c, 0xe2227edbc91ba54d, 0xe923c47b36f6a0e1, 0x32a22e0a5aef91be⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x2b3690c68c92cd9c, 0xe2227edbc91ba54d, 0xe923c47b36f6a0e1, 0x32a22e0a5aef91be⟩ =
      ⟨0x278d18cc371f2e46, 0x71d3ed5bac9ab546, 0x1a7b4bf09298a74c, 0xb4b61704b036d5a3⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x278d18cc371f2e46, 0x71d3ed5bac9ab546, 0x1a7b4bf09298a74c, 0xb4b61704b036d5a3⟩ =
      ⟨0x3fb91d9a906a460c, 0x2e18d5245c596591, 0x741186b020b68ecf, 0x61d300a9a963a9e7⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0x3fb91d9a906a460c, 0x2e18d5245c596591, 0x741186b020b68ecf, 0x61d300a9a963a9e7⟩ =
      ⟨0x27d173757da18eef, 0x3f18ebbb2023ea7f, 0x947753d984d2aaeb, 0x35d3a6db8e78dfb4⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0x27d173757da18eef, 0x3f18ebbb2023ea7f, 0x947753d984d2aaeb, 0x35d3a6db8e78dfb4⟩ =
      ⟨0xb639f7492140911e, 0xf26e6314bdd25a43, 0xd28265d09100087d, 0xc35b5947141e2e34⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0xb639f7492140911e, 0xf26e6314bdd25a43, 0xd28265d09100087d, 0xc35b5947141e2e34⟩ =
      ⟨0xf94e08b511810801, 0x87deb70445f90ad6, 0xe7435ac671a5ba77, 0x581685f71e89bd03⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0xf94e08b511810801, 0x87deb70445f90ad6, 0xe7435ac671a5ba77, 0x581685f71e89bd03⟩ =
      ⟨0xe91d3f131e311fb6, 0xd886ea6f418037ef, 0x8e8d75e94c6a78db, 0x0eb936c0d3e2aa4a⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0xe91d3f131e311fb6, 0xd886ea6f418037ef, 0x8e8d75e94c6a78db, 0x0eb936c0d3e2aa4a⟩ =
      ⟨0xb97047e5fc066b8a, 0x19e941c33d49aa8f, 0xd1644a34df8c6151, 0xed8652f2974dc3b2⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0xb97047e5fc066b8a, 0x19e941c33d49aa8f, 0xd1644a34df8c6151, 0xed8652f2974dc3b2⟩ =
      ⟨0xb09a6d0f9b71dde2, 0x71ed82ac6fa798f9, 0x24afba0c1d91d441, 0xf47b6159fc1b22c3⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0xb09a6d0f9b71dde2, 0x71ed82ac6fa798f9, 0x24afba0c1d91d441, 0xf47b6159fc1b22c3⟩ =
      ⟨0x30e5ebe374d2b58f, 0x98768e5e9784f7e4, 0xcca594cb56426772, 0xcbb2abd719328adf⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0x30e5ebe374d2b58f, 0x98768e5e9784f7e4, 0xcca594cb56426772, 0xcbb2abd719328adf⟩ =
      ⟨0x25dd5066bba99747, 0x02e8b98c9a1f4382, 0x1a8871bf02361a3b, 0x8f3292b7a9d81f8b⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_8 : v2SeedToRng 8 =
    ⟨0x4623012fddc4e677, 0xb825bab9aa5cf15e, 0xe5cb6ef7eb52f185, 0xf1d31550e638a410⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 8 =
      ⟨0x9ca8a164477d7801, 0xb0643a4e15e67e01, 0x893eb7db0dddbdb4, 0x10565dfd638744ca⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0x9ca8a164477d7801, 0xb0643a4e15e67e01, 0x893eb7db0dddbdb4, 0x10565dfd638744ca⟩ =
      ⟨0x51d69625a90b1837, 0x736f87633641aa59, 0x926c4ef9f32b8b81, 0x54bfb214e03d01a9⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0x51d69625a90b1837, 0x736f87633641aa59, 0x926c4ef9f32b8b81, 0x54bfb214e03d01a9⟩ =
      ⟨0xb9b8195068d4a47a, 0x7e25e3eba092110d, 0x62849dc665f8e055, 0x8a9dab978fa92aac⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0xb9b8195068d4a47a, 0x7e25e3eba092110d, 0x62849dc665f8e055, 0x8a9dab978fa92aac⟩ =
      ⟨0x3e911442da16a539, 0xe39e74f95fa73c8f, 0x1fcd6ca63bb7da87, 0x78c6ba8dd5a78257⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0x3e911442da16a539, 0xe39e74f95fa73c8f, 0x1fcd6ca63bb7da87, 0x78c6ba8dd5a78257⟩ =
      ⟨0x92044c7ee003895d, 0x09d1e3737c107651, 0xcbd3f86aedc610d8, 0xe4cd769129e2e3e3⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x92044c7ee003895d, 0x09d1e3737c107651, 0xcbd3f86aedc610d8, 0xe4cd769129e2e3e3⟩ =
      ⟨0x9a89a83d4ef1b7ae, 0x1b5b46a471214f65, 0xc0814ca3e2c10984, 0x76ff5862295e8ad0⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x9a89a83d4ef1b7ae, 0x1b5b46a471214f65, 0xc0814ca3e2c10984, 0x76ff5862295e8ad0⟩ =
      ⟨0x5b9ab0d73d9f8f65, 0xc94f80536d9b6828, 0x9b5b3c4c1d2e8fdc, 0x494a13c1473200f8⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x5b9ab0d73d9f8f65, 0xc94f80536d9b6828, 0x9b5b3c4c1d2e8fdc, 0x494a13c1473200f8⟩ =
      ⟨0x8d4630ab2969458b, 0x45a7c0e867a1e767, 0x9569c18c61103bd0, 0xcd19c0e4402c3f6b⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x8d4630ab2969458b, 0x45a7c0e867a1e767, 0x9569c18c61103bd0, 0xcd19c0e4402c3f6b⟩ =
      ⟨0xce8f5c672b30f6e4, 0xf0aaf58de864ea24, 0x51d2bffe7d59041d, 0x5cf3986dca482182⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0xce8f5c672b30f6e4, 0xf0aaf58de864ea24, 0x51d2bffe7d59041d, 0x5cf3986dca482182⟩ =
      ⟨0xbf67dae18bea4e19, 0x68d9b30cea953b41, 0x2394f7c34462e5e5, 0x87a73184a98ae89e⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0xbf67dae18bea4e19, 0x68d9b30cea953b41, 0x2394f7c34462e5e5, 0x87a73184a98ae89e⟩ =
      ⟨0x360bd3ec812819b1, 0xad28e3cc97e37f4d, 0xa7fdf5dd68c941e7, 0x15d2ddfaa58dad99⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x360bd3ec812819b1, 0xad28e3cc97e37f4d, 0xa7fdf5dd68c941e7, 0x15d2ddfaa58dad99⟩ =
      ⟨0x251e79c15b94ab7d, 0xea45162c9ebec1e7, 0x9c23a3e4df7438cf, 0x1a1aa16f3f32eba8⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0x251e79c15b94ab7d, 0xea45162c9ebec1e7, 0x9c23a3e4df7438cf, 0x1a1aa16f3f32eba8⟩ =
      ⟨0x25a9d496aede16a5, 0x0cbc8c2a97658b6a, 0x1873856dec87bc42, 0xcf6aeae1ccb552c8⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0x25a9d496aede16a5, 0x0cbc8c2a97658b6a, 0x1873856dec87bc42, 0xcf6aeae1ccb552c8⟩ =
      ⟨0x989a719532fbaf7e, 0x7160820232dd71ee, 0x1fd94ed3894262fe, 0x05fb7485bdcd5459⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0x989a719532fbaf7e, 0x7160820232dd71ee, 0x1fd94ed3894262fe, 0x05fb7485bdcd5459⟩ =
      ⟨0x79e4df5250312d05, 0x240bab8482d36987, 0xf672685137dabb57, 0xa1cad204e1e921c8⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0x79e4df5250312d05, 0x240bab8482d36987, 0xf672685137dabb57, 0xa1cad204e1e921c8⟩ =
      ⟨0xbbe8a8727c3a85d0, 0x0df904e22df4db2c, 0xc6fd579b5e245f80, 0x4931d3784cf85cba⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0xbbe8a8727c3a85d0, 0x0df904e22df4db2c, 0xc6fd579b5e245f80, 0x4931d3784cf85cba⟩ =
      ⟨0x4623012fddc4e677, 0xb825bab9aa5cf15e, 0xe5cb6ef7eb52f185, 0xf1d31550e638a410⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16
theorem v2SeedToRng_9 : v2SeedToRng 9 =
    ⟨0x1a731e7b12ce9147, 0xc64e825be3b39be8, 0x47189893ae8394a5, 0xd23624089349038f⟩ := by
  unfold v2SeedToRng
  have h0 : Rng.Xoshiro256.seed 9 =
      ⟨0xc02d8a5e87afea62, 0x43ec2be544b589b6, 0xc8e98cd697316060, 0x4336b3782f5887a1⟩ := by decide
  have h1 : Rng.advance 64
      ⟨0xc02d8a5e87afea62, 0x43ec2be544b589b6, 0xc8e98cd697316060, 0x4336b3782f5887a1⟩ =
      ⟨0xe30daf00b11f7ef3, 0xe1712dfae3ef8731, 0xb18d589f1891e356, 0x996701195e442184⟩ := by decide
  have h2 : Rng.advance 64
      ⟨0xe30daf00b11f7ef3, 0xe1712dfae3ef8731, 0xb18d589f1891e356, 0x996701195e442184⟩ =
      ⟨0xf11334f553a4c611, 0x2996b28a8abb0f87, 0x9e3901a21d5db9f4, 0x799e62aed2332a1c⟩ := by decide
  have h3 : Rng.advance 64
      ⟨0xf11334f553a4c611, 0x2996b28a8abb0f87, 0x9e3901a21d5db9f4, 0x799e62aed2332a1c⟩ =
      ⟨0x8abd18170e36f284, 0x0697ca7febfdc8df, 0x8ca23814399f9a70, 0xc3f636a2ac42f895⟩ := by decide
  have h4 : Rng.advance 64
      ⟨0x8abd18170e36f284, 0x0697ca7febfdc8df, 0x8ca23814399f9a70, 0xc3f636a2ac42f895⟩ =
      ⟨0x0ada2bbedfd195b7, 0x733d73c771119411, 0xc187d5199d50b4b6, 0x12a53b6a92bfec20⟩ := by decide
  have h5 : Rng.advance 64
      ⟨0x0ada2bbedfd195b7, 0x733d73c771119411, 0xc187d5199d50b4b6, 0x12a53b6a92bfec20⟩ =
      ⟨0x3ed313b8aa225157, 0x982cd152b1dea861, 0xd68e1d61b453ce0b, 0x9385509b1e213915⟩ := by decide
  have h6 : Rng.advance 64
      ⟨0x3ed313b8aa225157, 0x982cd152b1dea861, 0xd68e1d61b453ce0b, 0x9385509b1e213915⟩ =
      ⟨0x36d845996d9131b9, 0x7f9e2ec2cc4ced4a, 0xe21280aed5f97d16, 0xe21a2922e10ae288⟩ := by decide
  have h7 : Rng.advance 64
      ⟨0x36d845996d9131b9, 0x7f9e2ec2cc4ced4a, 0xe21280aed5f97d16, 0xe21a2922e10ae288⟩ =
      ⟨0x9639f4c087589b74, 0x70a37e79470f42dd, 0x5e141363f4b0ddfa, 0x71fc75002fc0c2e9⟩ := by decide
  have h8 : Rng.advance 64
      ⟨0x9639f4c087589b74, 0x70a37e79470f42dd, 0x5e141363f4b0ddfa, 0x71fc75002fc0c2e9⟩ =
      ⟨0xa49c561c39129a96, 0xfbd2d42b367d9a64, 0x2acb9d5a239f3977, 0x5969a1ed01e4680b⟩ := by decide
  have h9 : Rng.advance 64
      ⟨0xa49c561c39129a96, 0xfbd2d42b367d9a64, 0x2acb9d5a239f3977, 0x5969a1ed01e4680b⟩ =
      ⟨0xe5ab635f6e2a9645, 0x6cb73ad8b5083e52, 0x96d11d59f5cf826f, 0xe0c220be175e3d2a⟩ := by decide
  have h10 : Rng.advance 64
      ⟨0xe5ab635f6e2a9645, 0x6cb73ad8b5083e52, 0x96d11d59f5cf826f, 0xe0c220be175e3d2a⟩ =
      ⟨0x52503e1bc35c4c2a, 0x2de54dc0f6222ec8, 0x75684503254784c4, 0x1efb50b2fbd751d0⟩ := by decide
  have h11 : Rng.advance 64
      ⟨0x52503e1bc35c4c2a, 0x2de54dc0f6222ec8, 0x75684503254784c4, 0x1efb50b2fbd751d0⟩ =
      ⟨0x01361dcbd429e976, 0x8b37cfacc3ec80e5, 0x08a00a3f4799acc9, 0xd7812aa9bf5fd496⟩ := by decide
  have h12 : Rng.advance 64
      ⟨0x01361dcbd429e976, 0x8b37cfacc3ec80e5, 0x08a00a3f4799acc9, 0xd7812aa9bf5fd496⟩ =
      ⟨0x8031a612fea37cf1, 0x96c5af2f78229d3c, 0xe31cf272cf558392, 0x7a743adf3738b78f⟩ := by decide
  have h13 : Rng.advance 64
      ⟨0x8031a612fea37cf1, 0x96c5af2f78229d3c, 0xe31cf272cf558392, 0x7a743adf3738b78f⟩ =
      ⟨0x91e63674cf3bd84a, 0x4a08d77e2dd1aeb7, 0xd72eea77e0cd8ea0, 0x90aed88885934c0a⟩ := by decide
  have h14 : Rng.advance 64
      ⟨0x91e63674cf3bd84a, 0x4a08d77e2dd1aeb7, 0xd72eea77e0cd8ea0, 0x90aed88885934c0a⟩ =
      ⟨0xb09221d2c8448020, 0xa86c86e919e5762c, 0x0c7dc1cc5e267470, 0xd0a70d101ecf1cf0⟩ := by decide
  have h15 : Rng.advance 64
      ⟨0xb09221d2c8448020, 0xa86c86e919e5762c, 0x0c7dc1cc5e267470, 0xd0a70d101ecf1cf0⟩ =
      ⟨0xa1a3a726cd2949ea, 0x431e8f17f8440390, 0x6ad9f7e897788b4a, 0x2525e6972eec95dc⟩ := by decide
  have h16 : Rng.advance 64
      ⟨0xa1a3a726cd2949ea, 0x431e8f17f8440390, 0x6ad9f7e897788b4a, 0x2525e6972eec95dc⟩ =
      ⟨0x1a731e7b12ce9147, 0xc64e825be3b39be8, 0x47189893ae8394a5, 0xd23624089349038f⟩ := by decide
  rw [h0]
  rw [show (1024 : Nat) = 64 + 960 from rfl, Rng.advance_add, h1]
  rw [show (960 : Nat) = 64 + 896 from rfl, Rng.advance_add, h2]
  rw [show (896 : Nat) = 64 + 832 from rfl, Rng.advance_add, h3]
  rw [show (832 : Nat) = 64 + 768 from rfl, Rng.advance_add, h4]
  rw [show (768 : Nat) = 64 + 704 from rfl, Rng.advance_add, h5]
  rw [show (704 : Nat) = 64 + 640 from rfl, Rng.advance_add, h6]
  rw [show (640 : Nat) = 64 + 576 from rfl, Rng.advance_add, h7]
  rw [show (576 : Nat) = 64 + 512 from rfl, Rng.advance_add, h8]
  rw [show (512 : Nat) = 64 + 448 from rfl, Rng.advance_add, h9]
  rw [show (448 : Nat) = 64 + 384 from rfl, Rng.advance_add, h10]
  rw [show (384 : Nat) = 64 + 320 from rfl, Rng.advance_add, h11]
  rw [show (320 : Nat) = 64 + 256 from rfl, Rng.advance_add, h12]
  rw [show (256 : Nat) = 64 + 192 from rfl, Rng.advance_add, h13]
  rw [show (192 : Nat) = 64 + 128 from rfl, Rng.advance_add, h14]
  rw [show (128 : Nat) = 64 + 64 from rfl, Rng.advance_add, h15]
  exact h16

private theorem probeSeedList_sum_eq (p : UInt64 → Bool) :
    ∀ xs : List UInt64,
      (xs.map fun s => if p s = true then (1 : ℚ) / 10 else 0).sum = (xs.countP p : ℚ) * (1 / 10)
  | [] => by simp only [List.map_nil, List.sum_nil, List.countP_nil, Nat.cast_zero, zero_mul]
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, probeSeedList_sum_eq p rest]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.add_zero]
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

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
    Finset.sum_congr rfl fun s _ => by
      dsimp only [defaultProbeSeedDist]
      by_cases h : seedExploresAt2 seedToRng s = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  refine le_trans (le_of_eq hCongr) ?_
  rw [hSupp, List.sum_toFinset _ hNodup, probeSeedList_sum_eq]
  have hCntQ : ((defaultProbeSeedList.countP (fun s => seedExploresAt2 seedToRng s) : Nat) : ℚ) ≤
      2 := Nat.cast_le.mpr hCnt
  exact (mul_le_mul_of_nonneg_right hCntQ q_zero_le_tenth).trans q_two_mul_tenth_le_quarter

private theorem probeSeedList_count_le_expect (seedToRng : UInt64 → Rng.Xoshiro256)
    (hCnt : (defaultProbeSeedList.countP (fun s => seedExploresAt2 seedToRng s)) ≤ 2) :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 seedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 := by
  have hEq : defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 seedToRng s then (1 : ℚ) else 0) =
      defaultProbeSeedDist.failProb (fun s => seedExploresAt2 seedToRng s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
    dsimp only
    by_cases h : seedExploresAt2 seedToRng s = true
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hEq]; exact probeSeedList_count_le_failProb seedToRng hCnt

theorem v2Seed0_noExplore : seedExploresAt2 v2SeedToRng 0 = false := by
  unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_0]; decide

private theorem defaultProbeSeedList_v2_count_le :
    defaultProbeSeedList.countP (fun s => seedExploresAt2 v2SeedToRng s) ≤ 2 := by
  have h1 : seedExploresAt2 v2SeedToRng 1 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_1]; decide
  have h2 : seedExploresAt2 v2SeedToRng 2 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_2]; decide
  have h3 : seedExploresAt2 v2SeedToRng 3 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_3]; decide
  have h4 : seedExploresAt2 v2SeedToRng 4 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_4]; decide
  have h5 : seedExploresAt2 v2SeedToRng 5 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_5]; decide
  have h6 : seedExploresAt2 v2SeedToRng 6 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_6]; decide
  have h7 : seedExploresAt2 v2SeedToRng 7 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_7]; decide
  have h8 : seedExploresAt2 v2SeedToRng 8 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_8]; decide
  have h9 : seedExploresAt2 v2SeedToRng 9 = false := by
    unfold seedExploresAt2 seedExploresAt; rw [v2SeedToRng_9]; decide
  simp only [defaultProbeSeedList, List.countP_cons, List.countP_nil,
    v2Seed0_noExplore, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  decide
theorem defaultProbeSeedDist_v2_failProb_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2 v2SeedToRng s = true) ≤ 1 / 4 :=
  probeSeedList_count_le_failProb v2SeedToRng defaultProbeSeedList_v2_count_le
theorem defaultProbeSeedDist_v2_expect_le :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2 v2SeedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 :=
  probeSeedList_count_le_expect v2SeedToRng defaultProbeSeedList_v2_count_le

def defaultProbeIntentSeedDist : AcornVerif.Intent.Frame2.SeedDist UInt64 where
  support := defaultProbeSeedList
  nodup := by decide
  weight _ := 1 / 10
  nonneg _ _ := by exact q_zero_le_tenth
  sumOne := by
    change (List.replicate 10 ((1 : ℚ) / 10)).sum = 1
    rw [List.sum_replicate, nsmul_eq_mul]
    exact q_ten_mul_tenth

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

end AcornVerif.Intent.Frame2Implementation
