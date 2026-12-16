module

public import AcornVerif.V2.CsluPerceivingRepPart1
public import AcornVerif.V2.CsluBridgePart1a2
public import AcornVerif.V2.CsluZeroObsPart1a1
public import AcornVerif.V2.CsluZeroObsInit

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

theorem perc_singleton_allowed (a x : Fin 2) :
    ((singletonMask2 a : ActionMask perceivingProbeInterface.maxActions).allowed[x] = true) ↔
      x = a := by
  rw [singletonMask2_allowed]; simp

theorem fin2_idx_split (a0 : Fin 2) (i : Nat) (hi : i < 128) :
    (∃ k, k < 64 ∧ i = a0.val * 64 + k) ∨ (∃ k, k < 64 ∧ i = (otherFin2 a0).val * 64 + k) := by
  rcases a0 with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · by_cases h64 : i < 64
    · exact Or.inl ⟨i, h64, by simp⟩
    · exact Or.inr ⟨i - 64, by omega, by simp [otherFin2]; omega⟩
  · by_cases h64 : i < 64
    · exact Or.inr ⟨i, h64, by simp [otherFin2]⟩
    · exact Or.inl ⟨i - 64, by omega, by simp; omega⟩

theorem fin2_block_disjoint (a0 : Fin 2) (k : Nat) (hk : k < 64) :
    a0.val * 64 + k < (otherFin2 a0).val * 64 ∨
      (otherFin2 a0).val * 64 + 64 ≤ a0.val * 64 + k := by
  rcases a0 with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · left
    change 0 * 64 + k < (otherFin2 ⟨0, by decide⟩).val * 64
    have hO : (otherFin2 ⟨0, by decide⟩).val = 1 := rfl
    rw [hO]; omega
  · right
    change (otherFin2 ⟨1, by decide⟩).val * 64 + 64 ≤ 1 * 64 + k
    have hO : (otherFin2 ⟨1, by decide⟩).val = 0 := rfl
    rw [hO]; omega

def rSign (rPos : Bool) : ℚ := if rPos then 1 else -1

def cSign (cPos : Bool) : ℚ := if cPos then 1 else -1

theorem rSign_sq (rPos : Bool) : rSign rPos * rSign rPos = 1 := by
  cases rPos <;> norm_num [rSign]

theorem cSign_sq (cPos : Bool) : cSign cPos * cSign cPos = 1 := by
  cases cPos <;> norm_num [cSign]

theorem rSign_abs (rPos : Bool) : |rSign rPos| = 1 := by
  cases rPos <;> norm_num [rSign]

theorem cSign_abs (cPos : Bool) : |cSign cPos| = 1 := by
  cases cPos <;> norm_num [cSign]

theorem g0Val_eq_pair (i : Nat) : g0Val i = g0Val (2 * (i / 2)) := by
  unfold g0Val Acorn.Cslu.initBgForUnit
  have hDiv : (2 * (i / 2)) / 2 = i / 2 := by omega
  rw [hDiv]

theorem g0Val_all_bounds (i : Nat) (hi : i < 16) :
    7 / 1000 ≤ g0Val i ∧ g0Val i ≤ initGateUpper (2 * (i / 2)) ∧ g0Val i ≤ 1 / 2 := by
  rw [g0Val_eq_pair i]
  exact g0Val_bounds (2 * (i / 2)) (by omega) (by omega)

theorem unitAct32_gate_init_fin (i : Nat) (_hi : i < 16) :
    (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)).Finite :=
  (unitAct32_props (Acorn.Cslu.initBgForUnit i)).1

theorem widen_fin_val (x : Binary32) (hx : x.Finite) :
    (Conversion.widen x).Finite ∧ numerical64 (Conversion.widen x) = numerical32 x :=
  ⟨Conversion.widen_finite x hx, numerical_widen_exact x hx⟩

theorem narrow_err_le (y : Binary64) (hy : y.Finite) (k : Int) (err : ℚ)
    (hkLo : -126 ≤ k) (hkHi : k ≤ 11) (hErr : (2 : ℚ) ^ (k - 24) ≤ err)
    (hyB : |numerical64 y| ≤ (2 : ℚ) ^ k) :
    (Conversion.narrow y).Finite ∧ |numerical32 (Conversion.narrow y) - numerical64 y| ≤ err := by
  have hY2k : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ k := by
    have hR := cast_abs_le_real hyB
    simpa [Rat.cast_zpow] using hR
  have h2kLe : (2 : ℝ) ^ k ≤ 2048 := by
    have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (11 : Int) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkHi
    exact h1.trans (by norm_num)
  have hNar := narrow_finite_and_error y hy h2kLe hY2k
  have hUlp := ulp32_le_of_abs_le_zpow hkLo hY2k
  have hHalf : (2 : ℝ) ^ (k - 23) / 2 = (2 : ℝ) ^ (k - 24) := by
    rw [show k - 23 = (k - 24) + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  refine ⟨hNar.1, ?_⟩
  have hRaw : |numerical32 (Conversion.narrow y) - numerical64 y| ≤ (2 : ℚ) ^ (k - 24) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat]
    linarith [hNar.2, hUlp, hHalf]
  exact hRaw.trans hErr

theorem add64_zero_left {x y : Binary64} (hx : IsZero64 x) (hy : IsZero64 y) :
    IsZero64 (x.add y) := by
  have hAF := (binary64_add_finite_error x y hx.1 hy.1
    (by rw [hx.2, hy.2, add_zero, abs_zero]; norm_num)).1
  have hAR := binary64_add_roundNearestEven x y hx.1 hy.1 hAF
  rw [hx.2, hy.2, Rat.cast_zero, add_zero, roundNearestEven_zero] at hAR
  exact ⟨hAF, Rat.cast_eq_zero.mp hAR⟩

def percSlotKind (u k : Nat) : Nat :=
  let ch := Acorn.Cslu.slotChannel 64 8 u k
  if 32 ≤ ch ∧ ch < 36 then 1 else if 48 ≤ ch ∧ ch < 52 then 2 else 0

theorem percSlotKind_eq_1_iff (u k : Nat) :
    percSlotKind u k = 1 ↔
      32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧ Acorn.Cslu.slotChannel 64 8 u k < 36 := by
  unfold percSlotKind; dsimp only
  split <;> [simp_all; (split <;> simp_all)]

theorem percSlotKind_eq_2_iff (u k : Nat) :
    percSlotKind u k = 2 ↔
      48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧ Acorn.Cslu.slotChannel 64 8 u k < 52 := by
  unfold percSlotKind; dsimp only
  split
  · constructor
    · intro h; omega
    · intro h; omega
  · split <;> simp_all

theorem percSlotKind_eq_0_iff (u k : Nat) :
    percSlotKind u k = 0 ↔
      ¬(32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧ Acorn.Cslu.slotChannel 64 8 u k < 36) ∧
      ¬(48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧ Acorn.Cslu.slotChannel 64 8 u k < 52) := by
  unfold percSlotKind; dsimp only
  split
  · constructor
    · intro h; omega
    · intro h; exact absurd ‹_› h.1
  · split
    · constructor
      · intro h; omega
      · intro h; exact absurd ‹_› h.2
    · simp_all

theorem percSlotKind_active_count (u : Nat) (hu : u < 16) :
    ((Finset.range 16).filter fun k => percSlotKind u k ≠ 0).card = 2 := by
  revert u hu; decide

theorem percSlotKind_odd_cue_count (u : Nat) (hu : u < 16) (hOdd : u % 2 = 1) :
    ((Finset.range 16).filter fun k => percSlotKind u k = 1).card = 1 ∧
    ((Finset.range 16).filter fun k => percSlotKind u k = 2).card = 1 := by
  revert u hu hOdd; decide

theorem percSlotKind_even_counts (u : Nat) (hu : u < 16) (hEv : u % 2 = 0) :
    ((Finset.range 16).filter fun k => percSlotKind u k = 1).card =
      (if u = 0 ∨ u = 8 then 2 else if u = 4 ∨ u = 12 then 0 else 1) ∧
    ((Finset.range 16).filter fun k => percSlotKind u k = 2).card =
      (if u = 0 ∨ u = 8 then 0 else if u = 4 ∨ u = 12 then 2 else 1) := by
  revert u hu hEv; decide

theorem perc_slotIndexAt_eq (u k : Nat) (hu : u < 16) (hk : k < 16) :
    Acorn.Cslu.slotIndexAt (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) u k =
      Acorn.Cslu.slotChannel 64 8 u k := by
  have hSI : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).slotIndices =
      Acorn.Cslu.buildSlotIndices 64 16 16 8 := rfl
  have hO : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim = 64 := rfl
  have hA : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).adaptSlots = 8 := rfl
  unfold Acorn.Cslu.slotIndexAt; rw [hSI, hO, hA]
  have hAll : ∀ u', u' < 16 → ∀ k', k' < 16 →
      (match (Acorn.Cslu.buildSlotIndices 64 16 16 8)[u']? with
        | some row =>
          match row[k']? with
          | some c => c
          | none => Acorn.Cslu.slotChannel 64 8 u' k'
        | none => Acorn.Cslu.slotChannel 64 8 u' k') = Acorn.Cslu.slotChannel 64 8 u' k' := by
    decide
  exact hAll u hu k hk

def percInit (seed : UInt64) : Acorn.Cslu.CsluState perceivingProbeWireInterface :=
  Acorn.Cslu.csluWireFactory.init perceivingProbeWireInterface seed

def percW0 (seed : UInt64) (a0 : Fin 2) (i : Nat) : ℚ :=
  numerical32 (getB32 (percInit seed).memHead.wMem (a0.val * 16 + i))

def percWNl0 (seed : UInt64) (a0 : Fin 2) (u : Nat) : ℚ :=
  numerical32 (getB32 (percInit seed).head.wNl (a0.val * 64 + u))

def percGW0 (seed : UInt64) (pu i : Nat) : ℚ :=
  numerical32 (getB32 (percInit seed).cross.gateWMem (pu * 16 + i))

def percTanhC : ℚ := numerical32 (Portable.tanh cPos32)

set_option maxRecDepth 16384 in
private theorem percTanhC_lo_aux :
    (⟨0x3f243958⟩ : Binary32).less (Portable.tanh cPos32) = true := by decide

set_option maxRecDepth 16384 in
private theorem percTanhC_hi_aux :
    (Portable.tanh cPos32).less ⟨0x3f247ae2⟩ = true := by decide

theorem percTanhC_bounds :
    (Portable.tanh cPos32).Finite ∧
    641 / 1000 ≤ percTanhC ∧ percTanhC ≤ 643 / 1000 := by
  have hF : (Portable.tanh cPos32).Finite := tanh_finite cPos32 cPos32_fin
  have hLoF : (⟨0x3f243958⟩ : Binary32).Finite := by decide
  have hHiF : (⟨0x3f247ae2⟩ : Binary32).Finite := by decide
  have hLo := percTanhC_lo_aux
  have hHi := percTanhC_hi_aux
  rw [numerical32_less _ _ hLoF hF, decide_eq_true_eq] at hLo
  rw [numerical32_less _ _ hF hHiF, decide_eq_true_eq] at hHi
  have hLoV : (641 / 1000 : ℚ) ≤ numerical32 ⟨0x3f243958⟩ := by
    change (641 / 1000 : ℚ) ≤ (1 : ℚ) * 10762584 * (2 : ℚ) ^ (-24 : Int); norm_num
  have hHiV : numerical32 ⟨0x3f247ae2⟩ ≤ (643 / 1000 : ℚ) := by
    change (1 : ℚ) * 10779362 * (2 : ℚ) ^ (-24 : Int) ≤ (643 / 1000 : ℚ); norm_num
  exact ⟨hF, by unfold percTanhC; linarith only [hLo, hLoV],
    by unfold percTanhC; linarith only [hHi, hHiV]⟩

def percOddC (seed : UInt64) (a0 : Fin 2) (i : Nat) : ℚ :=
  percWNl0 seed a0 38 * percTanhC * percGW0 seed 6 i +
    percWNl0 seed a0 51 * percTanhC * percGW0 seed 19 i

def percOddM (seed : UInt64) (a0 : Fin 2) (i : Nat) : ℚ :=
  percWNl0 seed a0 41 * percTanhC * percGW0 seed 9 i +
    percWNl0 seed a0 54 * percTanhC * percGW0 seed 22 i

private theorem defaultWnlScale_bound :
    Acorn.Cslu.defaultWnlScale.Finite ∧
    0 ≤ numerical32 Acorn.Cslu.defaultWnlScale ∧
    numerical32 Acorn.Cslu.defaultWnlScale ≤ 619 / 10000 := by
  have hV : numerical32 Acorn.Cslu.defaultWnlScale = 16608596 / 268435456 := by
    change (1 : ℚ) * 16608596 * (2 : ℚ) ^ (-28 : Int) = 16608596 / 268435456; norm_num
  refine ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩

private theorem defaultGwScale_bound :
    Acorn.Cslu.defaultGwScale.Finite ∧
    0 ≤ numerical32 Acorn.Cslu.defaultGwScale ∧
    numerical32 Acorn.Cslu.defaultGwScale ≤ 3536 / 10000 := by
  have hV : numerical32 Acorn.Cslu.defaultGwScale = 11863283 / 33554432 := by
    change (1 : ℚ) * 11863283 * (2 : ℚ) ^ (-25 : Int) = 11863283 / 33554432; norm_num
  refine ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩

private theorem initBalancedCol_wnl_act2_props (mat : Array Binary32) (col : Nat)
    (hSz : mat.size = 128) (hCol : col < 64) (rng : Rng.Xoshiro256) :
    let out := (Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps mat 64 col 2
      Acorn.Cslu.defaultWnlScale rng).1
    out.size = 128 ∧
    (∀ idx, idx ≠ col → idx ≠ 64 + col → getB32 out idx = getB32 mat idx) ∧
    (getB32 out col).Finite ∧ (getB32 out (64 + col)).Finite ∧
    |numerical32 (getB32 out col)| ≤ 620 / 10000 ∧
    |numerical32 (getB32 out (64 + col))| ≤ 620 / 10000 ∧
    |numerical32 (getB32 out col) + numerical32 (getB32 out (64 + col))| ≤ 1 / 100000 := by
  have hSc := defaultWnlScale_bound
  unfold Acorn.Cslu.initBalancedCol foldNat; simp only [foldNatRec]
  set u0 := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWnlScale rng
  set u1 := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWnlScale u0.2
  have hU0 := unifWeight_default_bound Acorn.Cslu.defaultWnlScale hSc.1 hSc.2.1
    (hSc.2.2.trans (by norm_num)) rng
  have hU1 := unifWeight_default_bound Acorn.Cslu.defaultWnlScale hSc.1 hSc.2.1
    (hSc.2.2.trans (by norm_num)) u0.2
  have hV0B : |numerical32 u0.1| ≤ 6195 / 100000 := by linarith only [hU0.2, hSc.2.2]
  have hV1B : |numerical32 u1.1| ≤ 6195 / 100000 := by linarith only [hU1.2, hSc.2.2]
  have hW0F := Conversion.widen_finite u0.1 hU0.1
  have hW1F := Conversion.widen_finite u1.1 hU1.1
  have hW0V := numerical_widen_exact u0.1 hU0.1
  have hW1V := numerical_widen_exact u1.1 hU1.1
  have hS1 := binary64_add_finite_error PortableTrig.zero64 (Conversion.widen u0.1)
    zero64_finite hW0F (by rw [zero64_val, zero_add, hW0V]; linarith only [hV0B])
  have hS1V : numerical64 (PortableTrig.zero64.add (Conversion.widen u0.1)) = numerical32 u0.1 := by
    have h1 := binary64_add_roundNearestEven PortableTrig.zero64 (Conversion.widen u0.1)
      zero64_finite hW0F hS1.1
    rw [zero64_val, Rat.cast_zero, zero_add, roundNearestEven_exact64 _ hW0F, hW0V] at h1
    exact Rat.cast_injective h1
  set s1 := PortableTrig.zero64.add (Conversion.widen u0.1)
  have hS2 := binary64_add_finite_error s1 (Conversion.widen u1.1) hS1.1 hW1F (by
    rw [hS1V, hW1V]; have hA := abs_le.mp hV0B; have hB := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2])
  set sum64 := s1.add (Conversion.widen u1.1)
  have hS2E : |numerical64 sum64 - (numerical32 u0.1 + numerical32 u1.1)| ≤ 1 / 10 ^ 10 := by
    have hE := hS2.2; rw [hS1V, hW1V] at hE; linarith only [hE]
  have hTwoEq : Binary64.ofUInt64 (max 1 2).toUInt64 = PortableTrig.two64 := by decide
  rw [hTwoEq]
  have hMean := binary64_div_finite_error sum64 PortableTrig.two64 hS2.1 two64_finite
    (by rw [two64_val]; norm_num) (by
    rw [two64_val, abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    have h1 := abs_le.mp hS2E; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    have hSA : |numerical64 sum64| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    linarith only [hSA])
  set mean64 := sum64.div PortableTrig.two64
  have hMeanE : |numerical64 mean64 - (numerical32 u0.1 + numerical32 u1.1) / 2| ≤
      1 / 10 ^ 9 := by
    have hE := abs_le.mp hMean.2; rw [two64_val] at hE
    have hS := abs_le.mp hS2E
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hS.1, hS.2]
  have hG0 : getB32 (setB32 (setB32 mat (0 * 64 + col) u0.1) (1 * 64 + col) u1.1) col = u0.1 := by
    rw [getB32_setB32_ne _ _ _ _ (by omega), show 0 * 64 + col = col by omega,
      getB32_setB32_eq _ _ _ (by rw [hSz]; omega)]
  have hG1 : getB32 (setB32 (setB32 mat (0 * 64 + col) u0.1) (1 * 64 + col) u1.1) (64 + col) =
      u1.1 := by
    rw [show 1 * 64 + col = 64 + col by omega, getB32_setB32_eq _ _ _ (by
      rw [setB32_size_eq, hSz]; omega)]
  have hSub0 := binary64_sub_finite_error (Conversion.widen u0.1) mean64 hW0F hMean.1 (by
    rw [hW0V]; have hA := abs_le.mp hMeanE; have hB := abs_le.mp hV0B; have hC := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2])
  have hSub1 := binary64_sub_finite_error (Conversion.widen u1.1) mean64 hW1F hMean.1 (by
    rw [hW1V]; have hA := abs_le.mp hMeanE; have hB := abs_le.mp hV0B; have hC := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2])
  have hD0E : |numerical64 ((Conversion.widen u0.1).sub mean64) -
      (numerical32 u0.1 - numerical32 u1.1) / 2| ≤ 1 / 10 ^ 8 := by
    have hE := abs_le.mp hSub0.2; rw [hW0V] at hE; have hM := abs_le.mp hMeanE
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hM.1, hM.2]
  have hD1E : |numerical64 ((Conversion.widen u1.1).sub mean64) -
      (numerical32 u1.1 - numerical32 u0.1) / 2| ≤ 1 / 10 ^ 8 := by
    have hE := abs_le.mp hSub1.2; rw [hW1V] at hE; have hM := abs_le.mp hMeanE
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hM.1, hM.2]
  have hN0 := narrow_err_le _ hSub0.1 0 (1 / 1000000) (by decide) (by decide) (by norm_num) (by
    have h1 := abs_le.mp hD0E; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    have hP0 : (2 : ℚ) ^ (0 : Int) = 1 := by norm_num
    rw [hP0, abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2])
  have hN1 := narrow_err_le _ hSub1.1 0 (1 / 1000000) (by decide) (by decide) (by norm_num) (by
    have h1 := abs_le.mp hD1E; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    have hP0 : (2 : ℚ) ^ (0 : Int) = 1 := by norm_num
    rw [hP0, abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2])
  have hW0Err : |numerical32 (Conversion.narrow ((Conversion.widen u0.1).sub mean64)) -
      (numerical32 u0.1 - numerical32 u1.1) / 2| ≤ 2 / 1000000 := by
    have h1 := abs_le.mp hN0.2; have h2 := abs_le.mp hD0E
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hW1Err : |numerical32 (Conversion.narrow ((Conversion.widen u1.1).sub mean64)) -
      (numerical32 u1.1 - numerical32 u0.1) / 2| ≤ 2 / 1000000 := by
    have h1 := abs_le.mp hN1.2; have h2 := abs_le.mp hD1E
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hMid0 : getB32 (setB32 (setB32 mat (0 * 64 + col) u0.1) (1 * 64 + col) u1.1)
      (0 * 64 + col) = u0.1 := by simpa using hG0
  have hMid1 : getB32 (setB32 (setB32 (setB32 mat (0 * 64 + col) u0.1) (1 * 64 + col) u1.1)
      (0 * 64 + col) (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow ((Conversion.widen (getB32 (setB32 (setB32 mat (0 * 64 + col) u0.1)
          (1 * 64 + col) u1.1) (0 * 64 + col))).sub mean64))))
      (1 * 64 + col) = u1.1 := by
    rw [getB32_setB32_ne _ _ _ _ (by omega)]; simpa using hG1
  rw [hMid1, hMid0, admitCsluOp_default, admitCsluOp_default,
    admit32_of_finite _ hN0.1, admit32_of_finite _ hN1.1]
  have hS0 : 0 * 64 + col = col := by omega
  have hS1' : 1 * 64 + col = 64 + col := by omega
  rw [hS0, hS1']
  refine ⟨by rw [setB32_size_eq, setB32_size_eq, setB32_size_eq, setB32_size_eq, hSz],
    fun idx hN0i hN1i => by
      rw [getB32_setB32_ne _ _ _ _ hN1i, getB32_setB32_ne _ _ _ _ hN0i,
        getB32_setB32_ne _ _ _ _ hN1i, getB32_setB32_ne _ _ _ _ hN0i],
    by rw [getB32_setB32_ne _ _ _ _ (by omega),
         getB32_setB32_eq _ _ _ (by rw [setB32_size_eq, setB32_size_eq, hSz]; omega)]
       exact hN0.1,
    by rw [getB32_setB32_eq _ _ _ (by
         rw [setB32_size_eq, setB32_size_eq, setB32_size_eq, hSz]; omega)]
       exact hN1.1,
    by rw [getB32_setB32_ne _ _ _ _ (by omega),
         getB32_setB32_eq _ _ _ (by rw [setB32_size_eq, setB32_size_eq, hSz]; omega)]
       have h1 := abs_le.mp hW0Err; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
       rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2],
    by rw [getB32_setB32_eq _ _ _ (by
         rw [setB32_size_eq, setB32_size_eq, setB32_size_eq, hSz]; omega)]
       have h1 := abs_le.mp hW1Err; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
       rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2],
    by rw [getB32_setB32_ne _ _ _ _ (by omega),
         getB32_setB32_eq _ _ _ (by rw [setB32_size_eq, setB32_size_eq, hSz]; omega),
         getB32_setB32_eq _ _ _ (by
           rw [setB32_size_eq, setB32_size_eq, setB32_size_eq, hSz]; omega)]
       have h1 := abs_le.mp hW0Err; have h2 := abs_le.mp hW1Err
       rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]⟩

theorem initCrossExtra_perc_props (r0 : Rng.Xoshiro256) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let cr := (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps cfg r0).1
    cr.gateWMem.size = 512 ∧
    (∀ pu, pu < 32 → getNat cr.pool1ValIdx pu = (pu * 5 + 3) % 64) ∧
    (∀ pu i, pu < 32 → i < 16 → (getB32 cr.gateWMem (pu * 16 + i)).Finite ∧
      (i % 2 = 0 → getB32 cr.gateWMem (pu * 16 + i) = .zero) ∧
      |numerical32 (getB32 cr.gateWMem (pu * 16 + i))| ≤ 3537 / 10000) := by
  dsimp only
  unfold Acorn.Cslu.initCrossExtra foldNat; dsimp only
  have hB : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.bankSize = 64 := rfl
  have hO : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim = 64 := rfl
  have hMU : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).memUnits = 16 := rfl
  rw [hB, hO, hMU]
  have hIdx : ∀ rem start (acc : Array Nat), start + rem = 32 → acc.size = start →
      (∀ j, j < start → getNat acc j = (j * 5 + 3) % 64) →
      ∀ pu, pu < 32 → getNat (foldNatRec rem start acc fun a p => a.push ((p * 5 + 3) % 64)) pu =
        (pu * 5 + 3) % 64 := by
    intro rem; induction rem with
    | zero => intro start _ hS _ hP pu hpu; exact hP pu (by omega)
    | succ rem ih =>
      intro start acc hS hSz hP pu hpu
      unfold foldNatRec; dsimp only
      refine ih (start + 1) _ (by omega) (by rw [Array.size_push, hSz]) (fun j hj => ?_) pu hpu
      by_cases hE : j = start
      · subst hE; unfold getNat; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp [Array.getElem_push, hSz]
      · have hLt : j < acc.size := by omega
        unfold getNat; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp only [Array.getElem_push, hLt, ↓reduceDIte]
        have := hP j (by omega); unfold getNat at this
        rw [dite_eq_left hLt] at this; exact this
  have hGwS := defaultGwScale_bound
  have hGw : ∀ rem start (acc : Array Binary32) (r : Rng.Xoshiro256),
      start + rem = 512 → acc.size = start →
      (∀ j, j < start → (getB32 acc j).Finite ∧
        (j % 16 % 2 = 0 → getB32 acc j = .zero) ∧
        |numerical32 (getB32 acc j)| ≤ 3537 / 10000) →
      let out := (foldNatRec rem start (acc, r) fun p idx =>
        if idx % 16 % 2 == 1 then
          let w1 := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultGwScale p.2
          (p.1.push w1.1, w1.2)
        else (p.1.push .zero, p.2)).1
      out.size = 512 ∧
      (∀ j, j < 512 → (getB32 out j).Finite ∧
        (j % 16 % 2 = 0 → getB32 out j = .zero) ∧
        |numerical32 (getB32 out j)| ≤ 3537 / 10000) := by
    intro rem; induction rem with
    | zero =>
      intro start acc r hS hSz hP
      have : start = 512 := by omega
      subst this; exact ⟨hSz, hP⟩
    | succ rem ih =>
      intro start acc r hS hSz hP
      unfold foldNatRec; dsimp only
      by_cases hOdd : (start % 16 % 2 == 1) = true
      · rw [ite_eq_left hOdd]
        have hW := unifWeight_default_bound Acorn.Cslu.defaultGwScale hGwS.1 hGwS.2.1
          (hGwS.2.2.trans (by norm_num)) r
        refine ih (start + 1) _ _ (by omega) (by rw [Array.size_push, hSz]) (fun j hj => ?_)
        by_cases hE : j = start
        · subst hE; unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          simp only [Array.getElem_push, hSz, lt_irrefl, ↓reduceDIte]
          refine ⟨hW.1, fun hEv => by simp [hEv] at hOdd, by linarith only [hW.2, hGwS.2.2]⟩
        · have hLt : j < acc.size := by omega
          unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          simp only [Array.getElem_push, hLt, ↓reduceDIte]
          have hPj := hP j (by omega); unfold getB32 at hPj
          rw [dite_eq_left hLt] at hPj; exact hPj
      · rw [ite_eq_right hOdd]
        refine ih (start + 1) _ _ (by omega) (by rw [Array.size_push, hSz]) (fun j hj => ?_)
        by_cases hE : j = start
        · subst hE; unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          simp only [Array.getElem_push, hSz, lt_irrefl, ↓reduceDIte]
          exact ⟨b32_zero_fin, fun _ => trivial, by rw [b32_zero_num, abs_zero]; norm_num⟩
        · have hLt : j < acc.size := by omega
          unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          simp only [Array.getElem_push, hLt, ↓reduceDIte]
          have hPj := hP j (by omega); unfold getB32 at hPj
          rw [dite_eq_left hLt] at hPj; exact hPj
  have hG := hGw 512 0 (Array.mkEmpty 512) r0 rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨hG.1, hIdx 32 0 (Array.mkEmpty 32) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _)),
    fun pu i hpu hi => ?_⟩
  have hGj := hG.2 (pu * 16 + i) (by omega)
  have hMod : (pu * 16 + i) % 16 = i := by omega
  rw [hMod] at hGj; exact hGj

theorem initPool1WNl_perc_props (hd : ReadoutParams) (r0 : Rng.Xoshiro256)
    (hSz : hd.wNl.size = 128) (hZ : ∀ i, getB32 hd.wNl i = .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let hd1 := (Acorn.Cslu.initPool1WNl Acorn.Cslu.defaultCsluOps hd cfg 2 r0).1
    hd1.wNl.size = 128 ∧ hd1.wBias = hd.wBias ∧ hd1.hBias = hd.hBias ∧ hd1.vBias = hd.vBias ∧
    hd1.betaBias = hd.betaBias ∧ hd1.wLin = hd.wLin ∧ hd1.hLin = hd.hLin ∧ hd1.vLin = hd.vLin ∧
    hd1.betaLin = hd.betaLin ∧ hd1.hNl = hd.hNl ∧ hd1.vNl = hd.vNl ∧ hd1.betaNl = hd.betaNl ∧
    (∀ a : Fin 2, ∀ u, u < 32 → getB32 hd1.wNl (a.val * 64 + u) = .zero) ∧
    (∀ u, 32 ≤ u → u < 64 →
      (getB32 hd1.wNl u).Finite ∧ (getB32 hd1.wNl (64 + u)).Finite ∧
      |numerical32 (getB32 hd1.wNl u)| ≤ 620 / 10000 ∧
      |numerical32 (getB32 hd1.wNl (64 + u))| ≤ 620 / 10000 ∧
      |numerical32 (getB32 hd1.wNl u) + numerical32 (getB32 hd1.wNl (64 + u))| ≤ 1 / 100000) := by
  dsimp only
  unfold Acorn.Cslu.initPool1WNl foldNat; dsimp only
  have hB : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.bankSize = 64 := rfl
  rw [hB]
  have hRec : ∀ rem start (arr : Array Binary32) (r : Rng.Xoshiro256),
      start + rem = 32 → arr.size = 128 →
      (∀ a : Fin 2, ∀ u, u < 32 → getB32 arr (a.val * 64 + u) = .zero) →
      (∀ pu, pu < start →
        (getB32 arr (32 + pu)).Finite ∧ (getB32 arr (64 + (32 + pu))).Finite ∧
        |numerical32 (getB32 arr (32 + pu))| ≤ 620 / 10000 ∧
        |numerical32 (getB32 arr (64 + (32 + pu)))| ≤ 620 / 10000 ∧
        |numerical32 (getB32 arr (32 + pu)) + numerical32 (getB32 arr (64 + (32 + pu)))| ≤
          1 / 100000) →
      let out := (foldNatRec rem start (arr, r) fun p pu =>
        Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps p.1 64 (32 + pu) 2
          Acorn.Cslu.defaultWnlScale p.2).1
      out.size = 128 ∧
      (∀ a : Fin 2, ∀ u, u < 32 → getB32 out (a.val * 64 + u) = .zero) ∧
      (∀ pu, pu < 32 →
        (getB32 out (32 + pu)).Finite ∧ (getB32 out (64 + (32 + pu))).Finite ∧
        |numerical32 (getB32 out (32 + pu))| ≤ 620 / 10000 ∧
        |numerical32 (getB32 out (64 + (32 + pu)))| ≤ 620 / 10000 ∧
        |numerical32 (getB32 out (32 + pu)) + numerical32 (getB32 out (64 + (32 + pu)))| ≤
          1 / 100000) := by
    intro rem; induction rem with
    | zero =>
      intro start arr r hS hSzA hP0 hDone
      have : start = 32 := by omega
      subst this; exact ⟨hSzA, hP0, hDone⟩
    | succ rem ih =>
      intro start arr r hS hSzA hP0 hDone
      unfold foldNatRec
      have hCol := initBalancedCol_wnl_act2_props arr (32 + start) hSzA (by omega) r
      let nxt := Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps arr 64 (32 + start) 2
        Acorn.Cslu.defaultWnlScale r
      refine ih (start + 1) nxt.1 nxt.2 (by omega) hCol.1 (fun a u hu => ?_) (fun pu hpu => ?_)
      · rw [hCol.2.1 (a.val * 64 + u)
          (by rcases a with ⟨v, hv⟩; dsimp only; omega)
          (by rcases a with ⟨v, hv⟩; dsimp only; omega)]
        exact hP0 a u hu
      · by_cases hE : pu = start
        · subst hE
          exact ⟨hCol.2.2.1, hCol.2.2.2.1, hCol.2.2.2.2.1, hCol.2.2.2.2.2.1, hCol.2.2.2.2.2.2⟩
        · rw [hCol.2.1 (32 + pu) (by omega) (by omega),
            hCol.2.1 (64 + (32 + pu)) (by omega) (by omega)]
          exact hDone pu (by omega)
  have hR := hRec 32 0 hd.wNl r0 rfl hSz (fun a u _ => hZ _)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨hR.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hR.2.1, fun u h1 h2 => ?_⟩
  have hU : 32 + (u - 32) = u := by omega
  rw [← hU]; exact hR.2.2 (u - 32) (by omega)

theorem initRecState_inIdx_perc (u k : Nat) (hu : u < 16) (hk : k < 16) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    getNat (Acorn.Cslu.initRecState cfg).wiring.inIdx (u * 16 + k) =
      Acorn.Cslu.slotChannel 64 8 u k := by
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  change getNat (Acorn.Cslu.initRecState cfg).wiring.inIdx (u * 16 + k) =
    Acorn.Cslu.slotChannel 64 8 u k
  unfold Acorn.Cslu.initRecState foldNat; dsimp only
  have hMU : cfg.memUnits = 16 := rfl
  have hSF : cfg.sparseFanIn = 16 := rfl
  rw [hMU, hSF]
  have hRec : ∀ rem start (acc : Array Nat), start + rem = 256 → acc.size = start →
      (∀ j, j < start → getNat acc j = Acorn.Cslu.slotIndexAt cfg (j / 16) (j % 16)) →
      ∀ j, j < 256 → getNat (foldNatRec rem start acc fun a idx =>
        a.push (Acorn.Cslu.slotIndexAt cfg (idx / 16) (idx % 16))) j =
        Acorn.Cslu.slotIndexAt cfg (j / 16) (j % 16) := by
    intro rem; induction rem with
    | zero => intro start _ hS _ hP j hj; exact hP j (by omega)
    | succ rem ih =>
      intro start acc hS hSz hP j hj
      unfold foldNatRec; dsimp only
      refine ih (start + 1) _ (by omega) (by rw [Array.size_push, hSz]) (fun m hm => ?_) j hj
      by_cases hE : m = start
      · subst hE; unfold getNat; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp [Array.getElem_push, hSz]
      · have hLt : m < acc.size := by omega
        unfold getNat; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp only [Array.getElem_push, hLt, ↓reduceDIte]
        have := hP m (by omega); unfold getNat at this
        rw [dite_eq_left hLt] at this; exact this
  have hJ := hRec 256 0 (Array.mkEmpty 256) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))
    (u * 16 + k) (by omega)
  have hD : (u * 16 + k) / 16 = u := by omega
  have hM : (u * 16 + k) % 16 = k := by omega
  rw [hD, hM] at hJ
  exact hJ.trans (perc_slotIndexAt_eq u k hu hk)

structure PercInitProps (seed : UInt64) : Prop where
  cfg : (percInit seed).cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  stepCount : (percInit seed).stepCount = 0
  actRng : (percInit seed).actRng = csluSeedToRng seed
  sigmaR : (percInit seed).sigmaR = .zero
  prev : (percInit seed).prev = none
  gtP0 : (percInit seed).gtAccrualP0 = .zero
  gtP1 : (percInit seed).gtAccrualP1 = .zero
  valB : ∀ u, getB32 (percInit seed).sparse.valB u = .zero
  gateB : ∀ u, getB32 (percInit seed).sparse.gateB u = .zero
  vSp : ∀ u, getB32 (percInit seed).sparse.vSp u = .zero
  valWP0 : ∀ k, k < 256 → (getB32 (percInit seed).sparse.valW k).Finite ∧
    |numerical32 (getB32 (percInit seed).sparse.valW k)| ≤ 1 / 4
  valWP1 : ∀ u, 32 ≤ u → u < 64 → getB32 (percInit seed).sparse.valW (u * 8) = Binary32.one
  valWAll : ∀ k, (getB32 (percInit seed).sparse.valW k).Finite ∧
    |numerical32 (getB32 (percInit seed).sparse.valW k)| ≤ 1
  gateW : ∀ k, (getB32 (percInit seed).sparse.gateW k).Finite ∧
    |numerical32 (getB32 (percInit seed).sparse.gateW k)| ≤ 1 / 4
  pool1ValIdx : ∀ pu, pu < 32 → getNat (percInit seed).cross.pool1ValIdx pu = (pu * 5 + 3) % 64
  gateWMem : ∀ pu i, pu < 32 → i < 16 →
    (getB32 (percInit seed).cross.gateWMem (pu * 16 + i)).Finite ∧
    (i % 2 = 0 → getB32 (percInit seed).cross.gateWMem (pu * 16 + i) = .zero) ∧
    |numerical32 (getB32 (percInit seed).cross.gateWMem (pu * 16 + i))| ≤ 3537 / 10000
  wBias : ∀ i, getB32 (percInit seed).head.wBias i = .zero
  hBias : ∀ i, getB32 (percInit seed).head.hBias i = .zero
  vBias : ∀ i, getB32 (percInit seed).head.vBias i = .zero
  betaBias : ∀ i, i < 2 → getB32 (percInit seed).head.betaBias i = r2a2BetaBiasInitConst
  wLin : ∀ i, getB32 (percInit seed).head.wLin i = .zero
  hLin : ∀ i, getB32 (percInit seed).head.hLin i = .zero
  vLin : ∀ i, getB32 (percInit seed).head.vLin i = .zero
  betaLin : ∀ i, i < 128 → getB32 (percInit seed).head.betaLin i = r2a2BetaLinInitConst
  wNlP0 : ∀ a : Fin 2, ∀ u, u < 32 → getB32 (percInit seed).head.wNl (a.val * 64 + u) = .zero
  wNlP1 : ∀ u, 32 ≤ u → u < 64 →
    (getB32 (percInit seed).head.wNl u).Finite ∧
    (getB32 (percInit seed).head.wNl (64 + u)).Finite ∧
    |numerical32 (getB32 (percInit seed).head.wNl u)| ≤ 620 / 10000 ∧
    |numerical32 (getB32 (percInit seed).head.wNl (64 + u))| ≤ 620 / 10000 ∧
    |numerical32 (getB32 (percInit seed).head.wNl u) +
      numerical32 (getB32 (percInit seed).head.wNl (64 + u))| ≤ 1 / 100000
  hNl : ∀ i, getB32 (percInit seed).head.hNl i = .zero
  vNl : ∀ i, getB32 (percInit seed).head.vNl i = .zero
  betaNl : ∀ i, i < 128 → getB32 (percInit seed).head.betaNl i = r2a2BetaLinInitConst
  wMem : InitWMem2 perceivingProbeWireInterface rfl (percInit seed).memHead.wMem
  wMemOdd : ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 1 →
    getB32 (percInit seed).memHead.wMem (a.val * 16 + i) = .zero
  betaMem : ∀ i, i < 32 → getB32 (percInit seed).memHead.betaMem i = csluBetaMemInitConst
  hMem : ∀ i, getB32 (percInit seed).memHead.hMem i = .zero
  vMem : ∀ i, getB32 (percInit seed).memHead.vMem i = .zero
  bg : ∀ i, i < 16 → getB32 (percInit seed).mem.params.bg i = Acorn.Cslu.initBgForUnit i
  bv : ∀ i, getB32 (percInit seed).mem.params.bv i = .zero
  wg : ∀ idx, getB32 (percInit seed).mem.params.wg idx = .zero
  wv : ∀ idx, getB32 (percInit seed).mem.params.wv idx = .zero
  hCur : ∀ i, getB32 (percInit seed).mem.dyn.hCur i = .zero
  eBg : ∀ i, getB32 (percInit seed).mem.traces.eBg i = .zero
  eBv : ∀ i, getB32 (percInit seed).mem.traces.eBv i = .zero
  eWg : ∀ idx, getB32 (percInit seed).mem.traces.eWg idx = .zero
  eWv : ∀ idx, getB32 (percInit seed).mem.traces.eWv idx = .zero
  vBg : ∀ i, getB32 (percInit seed).mem.traces.vBg i = .zero
  vBv : ∀ i, getB32 (percInit seed).mem.traces.vBv i = .zero
  vWg : ∀ idx, getB32 (percInit seed).mem.traces.vWg idx = .zero
  vWv : ∀ idx, getB32 (percInit seed).mem.traces.vWv idx = .zero
  inIdx : ∀ u k, u < 16 → k < 16 →
    getNat (percInit seed).mem.wiring.inIdx (u * 16 + k) = Acorn.Cslu.slotChannel 64 8 u k
  wf : Acorn.Cslu.WellFormedState perceivingProbeWireInterface (percInit seed)


end AcornVerif.V2.CsluPerceiving
