module

public import AcornContractsVerif.OnceOnly
public import AcornVerif.CsluContracts
public import AcornVerif.Intent.Cslu
public import AcornVerif.Intent.R2A2CapImplBeta
public import AcornVerif.PortableActivationError

@[expose] public section

namespace AcornVerif.Intent.CsluImplementation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.R2A2CapImplementation
open AcornVerif.Intent.R2A2CapImplementation.Internal
open Float.Model (Format)

namespace Internal

def csluProbeWire : WireInterface := AcornVerif.Intent.R2A2CapImplementation.probeWire

def csluProbePercept0 : PolyPercept csluProbeWire.iface :=
  AcornVerif.OnceOnly.rewardPercept csluProbeWire.iface Binary32.zero

def csluProbePercept1 : PolyPercept csluProbeWire.iface :=
  AcornVerif.OnceOnly.rewardPercept csluProbeWire.iface Binary32.one

def toExecParamKind : AcornVerif.Intent.Cslu.ParamKind → Acorn.Cslu.ParamKind
  | .gateBias => .gateBias
  | .valBias => .valBias
  | .weight => .weight

def toExecActKind : AcornVerif.Intent.Cslu.ActKind → Acorn.Cslu.ActKind
  | .gate => .gate
  | .value => .value

theorem defaultBgMin_val : numerical32 defaultBgMin = -6 := by
  change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-21 : Int) = -6; norm_num

theorem defaultBgMax_val : numerical32 defaultBgMax = 4 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = 4; norm_num

theorem defaultBvBound_val : numerical32 defaultBvBound = 4 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = 4; norm_num

theorem defaultGateL2Max_val : numerical32 defaultGateL2Max = 6 := by
  change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-21 : Int) = 6; norm_num

theorem defaultValL2Max_val : numerical32 defaultValL2Max = 6 := by
  change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-21 : Int) = 6; norm_num

theorem defaultAlphaRec_val : numerical32 defaultAlphaRec = 13421773 / 268435456 := by
  change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-28 : Int) = 13421773 / 268435456; norm_num

theorem defaultEtaRec_val : numerical32 defaultEtaRec = 13421773 / 134217728 := by
  change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-27 : Int) = 13421773 / 134217728; norm_num

theorem defaultLambdaV_val : numerical32 defaultLambdaV = 5368709 / 536870912 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) = 5368709 / 536870912; norm_num

theorem defaultEpsSlot_val : numerical32 defaultEpsSlot = 13743895 / 137438953472 := by
  change (1 : ℚ) * 13743895 * (2 : ℚ) ^ (-37 : Int) = 13743895 / 137438953472; norm_num

theorem defaultEtaMem_val : numerical32 defaultEtaMem = 5033165 / 33554432 := by
  change (1 : ℚ) * 10066330 * (2 : ℚ) ^ (-26 : Int) = 5033165 / 33554432; norm_num

theorem defaultAlphaInitMem_val : numerical32 defaultAlphaInitMem = 1 / 128 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) = 1 / 128; norm_num

theorem defaultTrDecay_val : numerical32 defaultTrDecay = 5368709 / 1073741824 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-31 : Int) = 5368709 / 1073741824; norm_num

theorem defaultVarDecay_val : numerical32 defaultVarDecay = 5368709 / 536870912 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) = 5368709 / 536870912; norm_num

theorem defaultTdEmaRate_val : numerical32 defaultTdEmaRate = 5368709 / 1073741824 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-31 : Int) = 5368709 / 1073741824; norm_num

theorem defaultEnergyEps_val : numerical32 defaultEnergyEps = 8796093 / 8796093022208 := by
  change (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) = 8796093 / 8796093022208; norm_num

theorem defaultSlotUtilCeiling_val :
    numerical32 defaultSlotUtilCeiling = 13421773 / 268435456 := by
  change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-28 : Int) = 13421773 / 268435456; norm_num

theorem defaultEvictRatio_val : numerical32 defaultEvictRatio = 1 / 2 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num

theorem defaultMinProposalScore_val : numerical32 defaultMinProposalScore = 1 / 4 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = 1 / 4; norm_num

theorem one64_finite : PortableTrig.one64.Finite := by decide
theorem two64_finite : PortableTrig.two64.Finite := by decide
theorem zero64_finite : PortableTrig.zero64.Finite := by decide

theorem one64_val : numerical64 PortableTrig.one64 = 1 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num

theorem two64_val : numerical64 PortableTrig.two64 = 2 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-51 : Int) = 2; norm_num

theorem zero64_val : numerical64 PortableTrig.zero64 = 0 := by decide

theorem one32_finite : Binary32.one.Finite := by decide
theorem negOne32_finite : Binary32.one.negate.Finite := by decide
theorem zero32_finite : Binary32.zero.Finite := by decide

theorem one32_val : numerical32 Binary32.one = 1 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num

theorem negOne32_val : numerical32 Binary32.one.negate = -1 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num

theorem zero32_val : numerical32 Binary32.zero = 0 := by decide

theorem nonneg_of_bits_lt (x : Binary32) (h : x.bits < (0x7f800000 : UInt32)) :
    x.Finite ∧ 0 ≤ numerical32 x := by
  have hLt : x.bits.toNat < 0x7f800000 := h
  have hFin : x.Finite := by
    unfold Binary32.Finite Binary32.magnitude
    rw [UInt32.toNat_and]
    change x.bits.toNat &&& (2 ^ 31 - 1) < 0x7f800000
    rw [Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31]
    omega
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) x.bits.toBitVec =
      0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (x.bits.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨hFin, ?_⟩
  rw [numerical32_units x hFin, hSign]
  have hSign0 : Float.Model.UnpackedFloat.Sign.ofBitVec 0#1 = .positive := rfl
  rw [hSign0, signCoefficient, one_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _)

private theorem magnitude_eq_zero_of_units_eq_zero (x : Binary32)
    (hUnits0 : Conversion.magnitudeUnits32 x = 0) : x.magnitude = 0 := by
  by_contra hMagNe
  have hGt : 0 < Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32
    dsimp only
    by_cases hExp : x.magnitude / 2 ^ 23 = 0
    · rw [ite_eq_left hExp]
      have hFracPos : 0 < x.magnitude % 2 ^ 23 := by omega
      exact Nat.mul_pos hFracPos (Nat.two_pow_pos 925)
    · rw [ite_eq_right hExp]
      exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  omega

theorem bits_lt_or_negZero_of_nonneg (x : Binary32) (hx : x.Finite) (hnn : 0 ≤ numerical32 x) :
    x.bits < (0x7f800000 : UInt32) ∨ x = ⟨0x80000000⟩ := by
  have hMag : x.magnitude < 0x7f800000 := hx
  have hMagEq : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    change x.bits.toNat &&& (2 ^ 31 - 1) = x.bits.toNat % 2 ^ 31
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  rw [hMagEq] at hMag
  by_cases hTop : x.bits.toNat < 2 ^ 31
  · left
    change x.bits.toNat < 0x7f800000
    rw [Nat.mod_eq_of_lt hTop] at hMag
    exact hMag
  · right
    have hLt32 := x.bits.toNat_lt
    have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) x.bits.toBitVec =
        1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [numerical32_units x hx, hSign] at hnn
    have hSign1 : Float.Model.UnpackedFloat.Sign.ofBitVec 1#1 = .negative := rfl
    rw [hSign1, signCoefficient, neg_mul, one_mul] at hnn
    have hPowPos : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos (by norm_num : (0 : ℚ) < 2) _
    have hUnits0 : Conversion.magnitudeUnits32 x = 0 := by
      by_contra hNe
      have hPos : (0 : ℚ) < (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)) hPowPos
      linarith only [hnn, hPos]
    have hMag0 := magnitude_eq_zero_of_units_eq_zero x hUnits0
    rw [hMagEq] at hMag0
    cases x with
    | mk bits =>
      dsimp only at hTop hMag0 hLt32
      congr 1
      apply UInt32.toNat_inj.mp
      change bits.toNat = 0x80000000
      omega

theorem zero_or_negZero_of_numerical_eq_zero (x : Binary32) (hx : x.Finite)
    (hz : numerical32 x = 0) : x = .zero ∨ x = ⟨0x80000000⟩ := by
  have hMagEq : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    change x.bits.toNat &&& (2 ^ 31 - 1) = x.bits.toNat % 2 ^ 31
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  rcases bits_lt_or_negZero_of_nonneg x hx (by rw [hz]) with hB | hNeg
  · left
    have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) x.bits.toBitVec =
        0#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 0
      rw [Nat.shiftRight_eq_div_pow]
      have : x.bits.toNat < 0x7f800000 := hB
      omega
    have hUnits := numerical32_units x hx
    rw [hz, hSign] at hUnits
    have hSign0 : Float.Model.UnpackedFloat.Sign.ofBitVec 0#1 = .positive := rfl
    rw [hSign0, signCoefficient, one_mul] at hUnits
    have hPowPos : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos (by norm_num : (0 : ℚ) < 2) _
    have hUnits0 : Conversion.magnitudeUnits32 x = 0 := by
      by_contra hNe
      have hPos : (0 : ℚ) < (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)) hPowPos
      linarith only [hUnits, hPos]
    have hMag0 := magnitude_eq_zero_of_units_eq_zero x hUnits0
    rw [hMagEq] at hMag0
    cases x with
    | mk bits =>
      dsimp only at hMag0 hB
      congr 1
      apply UInt32.toNat_inj.mp
      change bits.toNat = 0
      have : bits.toNat < 0x7f800000 := hB
      omega
  · exact Or.inr hNeg

theorem admitNonneg32_props (x : Binary32) :
    (admitNonneg32 x).Finite ∧
      0 ≤ numerical32 (admitNonneg32 x) ∧
      (x.bits < (0x7f800000 : UInt32) → admitNonneg32 x = x) ∧
      (x.Finite → 0 ≤ numerical32 x → numerical32 (admitNonneg32 x) = numerical32 x) := by
  have hLt := admitNonneg32_bits_lt x
  have hNon := nonneg_of_bits_lt (admitNonneg32 x) hLt
  refine ⟨hNon.1, hNon.2, fun h => by unfold admitNonneg32; simp [h], ?_⟩
  intro hx hnn
  rcases bits_lt_or_negZero_of_nonneg x hx hnn with hB | rfl
  · unfold admitNonneg32; simp [hB]
  · decide

theorem ulp32_le_of_abs_le_zpow {y : ℝ} {k : Int} (hk : -126 ≤ k)
    (hy : |y| ≤ (2 : ℝ) ^ k) :
    ulp Format.binary32 y ≤ (2 : ℝ) ^ (k - 23) := by
  have hmono := ulp_mono Format.binary32 (abs_nonneg y) hy
  rw [ulp_abs] at hmono
  have hz := ulp_zpow Format.binary32 k
  unfold Format.targetExponent at hz
  have hmax : max (k + 1 - (Format.binary32.mantissaBits : Int)) Format.binary32.minExponent =
      k - 23 := by
    change max (k + 1 - 24) (-149) = k - 23
    omega
  rw [hmax] at hz
  exact hmono.trans_eq hz

theorem narrow_finite_and_error (y : Binary64) (hy : y.Finite) {B : ℝ}
    (hB : B ≤ 2048) (hyB : |(numerical64 y : ℝ)| ≤ B) :
    (Conversion.narrow y).Finite ∧
      |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
        ulp Format.binary32 (numerical64 y : ℝ) / 2 := by
  have hLt : |(numerical64 y : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    have hBig : (2048 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
    linarith only [hyB, hB, hBig]
  have hFin := narrow_finite_of_abs_lt y hy hLt
  refine ⟨hFin, ?_⟩
  rw [narrow_roundNearestEven y hy hFin]
  exact roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ)

theorem cslu_b64_to_b32_nonneg_of_nonneg (y : Binary64) (hy : y.Finite)
    (hnn : 0 ≤ numerical64 y) (hle : numerical64 y ≤ 2048) :
    (Conversion.narrow y).Finite ∧
      0 ≤ numerical32 (Conversion.narrow y) ∧
      (admitNonneg32 (Conversion.narrow y)).Finite ∧
      numerical32 (admitNonneg32 (Conversion.narrow y)) = numerical32 (Conversion.narrow y) := by
  have hyAbs : |(numerical64 y : ℝ)| ≤ 2048 := by
    rw [abs_of_nonneg (Rat.cast_nonneg.mpr hnn)]
    exact_mod_cast hle
  have hN := narrow_finite_and_error y hy le_rfl hyAbs
  have hNn32 : 0 ≤ numerical32 (Conversion.narrow y) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, narrow_roundNearestEven y hy hN.1]
    exact roundNearestEven_nonneg Format.binary32 (Rat.cast_nonneg.mpr hnn)
  have hAd := admitNonneg32_props (Conversion.narrow y)
  exact ⟨hN.1, hNn32, hAd.1, hAd.2.2.2 hN.1 hNn32⟩

theorem cast_abs_le_real {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ (c : ℝ) := by
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_abs] using hR

end Internal

open Internal

theorem cslu_isFiniteBits32_eq_spec (b : UInt32) :
    Acorn.R2A2Cap.isFiniteBits32 b = AcornVerif.Intent.Cslu.isFiniteBits32 b := rfl

private theorem nodup_map_of_inj_on_cslu {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨b, hb, hEq⟩
    exact hnd.1 (hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hEq ▸ hb)

theorem buildSlotIndices_valid :
    (buildSlotIndices 64 16 16 8).length = 16 ∧
      ∀ idxs ∈ buildSlotIndices 64 16 16 8,
        idxs.length = 16 ∧ idxs.Nodup ∧ ∀ j ∈ idxs, j < 64 := by
  refine ⟨by simp [buildSlotIndices], ?_⟩
  intro idxs hMem
  simp only [buildSlotIndices, List.mem_map, List.mem_range] at hMem
  rcases hMem with ⟨u, hu, rfl⟩
  refine ⟨by simp [slotRow], ?_, ?_⟩
  · unfold slotRow
    refine nodup_map_of_inj_on_cslu List.nodup_range ?_
    intro k1 hk1 k2 hk2 hEq
    simp only [List.mem_range] at hk1 hk2
    unfold slotChannel at hEq
    dsimp only at hEq
    set m1 := if k1 < 8 then ((u / 2 + 4) % 8) * 8 + k1 else u / 2 * 8 + (k1 - 8)
    set m2 := if k2 < 8 then ((u / 2 + 4) % 8) * 8 + k2 else u / 2 * 8 + (k2 - 8)
    have hm1 : m1 < 64 := by dsimp only [m1]; split <;> omega
    have hm2 : m2 < 64 := by dsimp only [m2]; split <;> omega
    have hCop : Nat.Coprime 5 64 := by decide
    have hOrd : ∀ a b, a < 64 → b < 64 → a ≤ b →
        (a * 5 + u % 2 * 17) % 64 = (b * 5 + u % 2 * 17) % 64 → a = b := by
      intro a b ha hb hab hMod
      have hDvd : Dvd.dvd 64 (5 * (b - a)) := by
        refine ⟨(b * 5 + u % 2 * 17) / 64 - (a * 5 + u % 2 * 17) / 64, ?_⟩
        have h1 := Nat.div_add_mod (a * 5 + u % 2 * 17) 64
        have h2 := Nat.div_add_mod (b * 5 + u % 2 * 17) 64
        rw [Nat.mul_sub_left_distrib 5, Nat.mul_sub_left_distrib 64]
        omega
      have hDvdSub : Dvd.dvd 64 (b - a) := hCop.symm.dvd_of_dvd_mul_left hDvd
      have hZero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hDvdSub (by omega)
      omega
    have hmEq : m1 = m2 := by
      rcases le_total m1 m2 with hle | hle
      · exact hOrd m1 m2 hm1 hm2 hle hEq
      · exact (hOrd m2 m1 hm2 hm1 hle hEq.symm).symm
    dsimp only [m1, m2] at hmEq
    split at hmEq <;> split at hmEq <;> omega
  · intro j hj
    simp only [slotRow, List.mem_map, List.mem_range] at hj
    rcases hj with ⟨k, _, rfl⟩
    unfold slotChannel
    exact Nat.mod_lt _ (by decide)

theorem unitAct32_props (z : Binary32) :
    (unitAct32 .gate z).Finite ∧
      0 ≤ numerical32 (unitAct32 .gate z) ∧
      numerical32 (unitAct32 .gate z) ≤ 1 ∧
      (unitAct32 .value z).Finite ∧
      -1 ≤ numerical32 (unitAct32 .value z) ∧
      numerical32 (unitAct32 .value z) ≤ 1 ∧
      unitAct32 .value .zero = .zero ∧
      (z.Finite →
        |(numerical32 (unitAct32 .gate z) : ℝ) - realSigmoid (numerical32 z : ℝ)| ≤
          (2 : ℝ) ^ (-23 : Int)) ∧
      (z.Finite →
        |(numerical32 (unitAct32 .value z) : ℝ) - realTanh (numerical32 z : ℝ)| ≤
          (2 : ℝ) ^ (-23 : Int)) := by
  have hzf := R2A2CapImplementation.admit32_finite z
  have hSgF := sigmoid_finite (admit32 z) hzf
  have hSgB := sigmoid_bounds (admit32 z) hzf
  have hThF := tanh_finite (admit32 z) hzf
  have hThB := tanh_bounds (admit32 z) hzf
  have hGateEq : unitAct32 .gate z = Portable.sigmoid (admit32 z) := by
    unfold unitAct32; dsimp only; exact admit32_of_finite _ hSgF
  have hValEq : unitAct32 .value z = Portable.tanh (admit32 z) := by
    unfold unitAct32; dsimp only; exact admit32_of_finite _ hThF
  have hVal0 : unitAct32 .value .zero = .zero := by
    unfold unitAct32; dsimp only
    rw [admit32_of_finite .zero zero32_finite, tanh_zero, admit32_of_finite .zero zero32_finite]
  refine ⟨by rw [hGateEq]; exact hSgF, by rw [hGateEq]; exact hSgB.1,
    by rw [hGateEq]; exact hSgB.2, by rw [hValEq]; exact hThF,
    by rw [hValEq]; exact hThB.1, by rw [hValEq]; exact hThB.2, hVal0, ?_, ?_⟩
  · intro hz
    rw [hGateEq, admit32_of_finite z hz]
    have hE := (sigmoid_error z hz).2.2.2.1
    have hUlp : ulp Format.binary32 (realSigmoid (numerical32 z : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) :=
      ulp32_le_m23
        (show |realSigmoid (numerical32 z : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) by
          have hb := realSigmoid_bounds (numerical32 z : ℝ)
          rw [abs_le, zpow_zero]; exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩)
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    exact hE.trans ((mul_le_mul_of_nonneg_right hC (ulp_pos Format.binary32 _).le).trans
      (by simpa using hUlp))
  · intro hz
    rw [hValEq, admit32_of_finite z hz]
    have hE := (tanh_error z hz).2.2.2.1
    have hUlp : ulp Format.binary32 (realTanh (numerical32 z : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) :=
      ulp32_le_m23
        (show |realTanh (numerical32 z : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) by
          have hb := realTanh_bounds (numerical32 z : ℝ)
          rw [abs_le, zpow_zero]; exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩)
    have hC : (1 / 2 + (2 : ℝ) ^ (-14 : Int)) ≤ 1 := by norm_num
    exact hE.trans ((mul_le_mul_of_nonneg_right hC (ulp_pos Format.binary32 _).le).trans
      (by simpa using hUlp))

theorem unitAct32_gate_open_on_bias_range (z : Binary32) (hz : z.Finite)
    (hLo : -6 ≤ numerical32 z) (hHi : numerical32 z ≤ 4) :
    0 < numerical32 (unitAct32 .gate z) ∧ numerical32 (unitAct32 .gate z) < 1 := by
  have hErr := (unitAct32_props z).2.2.2.2.2.2.2.1 hz
  have hLog2 := PortableExpError.log2_bounds
  have hExpPos6 : Real.exp (6 : ℝ) ≤ 512 := by
    have h1 := exp_le_zpow_log2 (x := (6 : ℝ)) (k := (9 : Int))
      (by push_cast; linarith only [hLog2.1])
    have h2 : (2 : ℝ) ^ (9 : Int) = 512 := by norm_num
    rwa [h2] at h1
  have hExpPos4 : Real.exp (4 : ℝ) ≤ 64 := by
    have h1 := exp_le_zpow_log2 (x := (4 : ℝ)) (k := (6 : Int))
      (by push_cast; linarith only [hLog2.1])
    have h2 : (2 : ℝ) ^ (6 : Int) = 64 := by norm_num
    rwa [h2] at h1
  have hNegZLe6 : -(numerical32 z : ℝ) ≤ 6 := by
    have hLoR : (-6 : ℝ) ≤ (numerical32 z : ℝ) := by exact_mod_cast hLo
    linarith only [hLoR]
  have hNegZGeM4 : (-4 : ℝ) ≤ -(numerical32 z : ℝ) := by
    have hHiR : (numerical32 z : ℝ) ≤ 4 := by exact_mod_cast hHi
    linarith only [hHiR]
  have hSigLo : (1 / 1000 : ℝ) ≤ realSigmoid (numerical32 z : ℝ) := by
    rw [realSigmoid_eq_div]
    have hE : Real.exp (-(numerical32 z : ℝ)) ≤ 512 :=
      (Real.exp_le_exp.mpr hNegZLe6).trans hExpPos6
    have hDen : (0 : ℝ) < 1 + Real.exp (-(numerical32 z : ℝ)) := by
      have hp := Real.exp_pos (-(numerical32 z : ℝ)); linarith only [hp]
    rw [le_div_iff₀ hDen]
    linarith only [hE]
  have hSigHi : realSigmoid (numerical32 z : ℝ) ≤ 1 - 1 / 100 := by
    rw [realSigmoid_eq_div]
    have hExpM4 : (1 / 64 : ℝ) ≤ Real.exp (-4 : ℝ) := by
      rw [Real.exp_neg]
      have hp : (0 : ℝ) < Real.exp (4 : ℝ) := Real.exp_pos _
      rw [one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 64) hp]
      exact hExpPos4
    have hE : (1 / 64 : ℝ) ≤ Real.exp (-(numerical32 z : ℝ)) :=
      hExpM4.trans (Real.exp_le_exp.mpr hNegZGeM4)
    have hDen : (0 : ℝ) < 1 + Real.exp (-(numerical32 z : ℝ)) := by
      have hp := Real.exp_pos (-(numerical32 z : ℝ)); linarith only [hp]
    rw [div_le_iff₀ hDen]
    linarith only [hE]
  have hB := abs_le.mp hErr
  have hEps : (2 : ℝ) ^ (-23 : Int) = 1 / 8388608 := by norm_num
  rw [hEps] at hB
  constructor
  · apply (Rat.cast_lt (K := ℝ)).mp; push_cast; linarith only [hB.1, hSigLo]
  · apply (Rat.cast_lt (K := ℝ)).mp; push_cast; linarith only [hB.2, hSigHi]

theorem unitAct32_strictMono_witness :
    numerical32 (unitAct32 .value Binary32.one.negate) < 0 ∧
      0 < numerical32 (unitAct32 .value Binary32.one) ∧
      numerical32 (unitAct32 .gate defaultBgMin) < numerical32 (unitAct32 .gate .zero) ∧
      numerical32 (unitAct32 .gate .zero) < numerical32 (unitAct32 .gate defaultBgMax) := by
  have hLog2 := PortableExpError.log2_bounds
  have hExpM2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    have h1 := exp_le_zpow_log2 (x := (-2 : ℝ)) (k := (-2 : Int))
      (by push_cast; linarith only [hLog2.2])
    have h2 : (2 : ℝ) ^ (-2 : Int) = 1 / 4 := by norm_num
    rwa [h2] at h1
  have hRealTanh1 : (3 / 5 : ℝ) ≤ realTanh 1 := by
    rw [realTanh_eq_neg_exp, show -(2 * (1 : ℝ)) = -2 by norm_num]
    have hDen : (0 : ℝ) < 1 + Real.exp (-2 : ℝ) := by
      have hp := Real.exp_pos (-2 : ℝ); linarith only [hp]
    rw [le_div_iff₀ hDen]; linarith only [hExpM2]
  have hRealTanhM1 : realTanh (-1) ≤ -(3 / 5 : ℝ) := by
    have hNeg : realTanh (-1 : ℝ) = -realTanh (1 : ℝ) := by
      unfold realTanh
      rw [neg_neg]
      have hDen : Real.exp (1 : ℝ) + Real.exp (-1 : ℝ) ≠ 0 := by
        have h1 := Real.exp_pos (1 : ℝ); have h2 := Real.exp_pos (-1 : ℝ); linarith only [h1, h2]
      have hDen2 : Real.exp (-1 : ℝ) + Real.exp (1 : ℝ) ≠ 0 := by
        have h1 := Real.exp_pos (1 : ℝ); have h2 := Real.exp_pos (-1 : ℝ); linarith only [h1, h2]
      field_simp [hDen, hDen2]
      ring
    rw [hNeg]
    linarith only [hRealTanh1]
  have hSig0 : realSigmoid 0 = 1 / 2 := by
    rw [realSigmoid_eq_div, neg_zero, Real.exp_zero]; norm_num
  have hSigM6 : realSigmoid (-6) ≤ 1 / 10 := by
    rw [realSigmoid_eq_div, neg_neg]
    have hE6 : (16 : ℝ) ≤ Real.exp (6 : ℝ) := by
      have h1 := exp_zpow_log2_le (x := (6 : ℝ)) (k := (4 : Int))
        (by push_cast; linarith only [hLog2.2])
      have h2 : (2 : ℝ) ^ (4 : Int) = 16 := by norm_num
      rwa [h2] at h1
    have hDen : (0 : ℝ) < 1 + Real.exp (6 : ℝ) := by linarith only [hE6]
    rw [div_le_iff₀ hDen]; linarith only [hE6]
  have hSig4 : (9 / 10 : ℝ) ≤ realSigmoid 4 := by
    rw [realSigmoid_eq_div]
    have hEM4 : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
      have h1 := exp_le_zpow_log2 (x := (-4 : ℝ)) (k := (-4 : Int))
        (by push_cast; linarith only [hLog2.2])
      have h2 : (2 : ℝ) ^ (-4 : Int) = 1 / 16 := by norm_num
      rwa [h2] at h1
    have hDen : (0 : ℝ) < 1 + Real.exp (-4 : ℝ) := by
      have hp := Real.exp_pos (-4 : ℝ); linarith only [hp]
    rw [le_div_iff₀ hDen]; linarith only [hEM4]
  have hEps : (2 : ℝ) ^ (-23 : Int) = 1 / 8388608 := by norm_num
  have hBgMinF : defaultBgMin.Finite := by decide
  have hBgMaxF : defaultBgMax.Finite := by decide
  have hEM1 := abs_le.mp ((unitAct32_props Binary32.one.negate).2.2.2.2.2.2.2.2 negOne32_finite)
  have hEP1 := abs_le.mp ((unitAct32_props Binary32.one).2.2.2.2.2.2.2.2 one32_finite)
  have hEGMin := abs_le.mp ((unitAct32_props defaultBgMin).2.2.2.2.2.2.2.1 hBgMinF)
  have hEG0 := abs_le.mp ((unitAct32_props .zero).2.2.2.2.2.2.2.1 zero32_finite)
  have hEGMax := abs_le.mp ((unitAct32_props defaultBgMax).2.2.2.2.2.2.2.1 hBgMaxF)
  rw [hEps, negOne32_val, Rat.cast_neg, Rat.cast_one] at hEM1
  rw [hEps, one32_val, Rat.cast_one] at hEP1
  rw [hEps, defaultBgMin_val, Rat.cast_neg, Rat.cast_ofNat] at hEGMin
  rw [hEps, zero32_val, Rat.cast_zero, hSig0] at hEG0
  rw [hEps, defaultBgMax_val, Rat.cast_ofNat] at hEGMax
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Rat.cast_lt (K := ℝ)).mp; push_cast; linarith only [hEM1.2, hRealTanhM1]
  · apply (Rat.cast_lt (K := ℝ)).mp; push_cast; linarith only [hEP1.1, hRealTanh1]
  · apply (Rat.cast_lt (K := ℝ)).mp; linarith only [hEGMin.2, hEG0.1, hSigM6]
  · apply (Rat.cast_lt (K := ℝ)).mp; linarith only [hEG0.2, hEGMax.1, hSig4]

theorem csluStep32_props (hPrev g v : Binary32) :
    (csluStep32 hPrev g v).Finite ∧
      (hPrev.Finite → g.Finite → v.Finite →
        -1 ≤ numerical32 hPrev → numerical32 hPrev ≤ 1 →
        0 ≤ numerical32 g → numerical32 g ≤ 1 →
        -1 ≤ numerical32 v → numerical32 v ≤ 1 →
        -1 ≤ numerical32 (csluStep32 hPrev g v) ∧
        numerical32 (csluStep32 hPrev g v) ≤ 1 ∧
        |(numerical32 (csluStep32 hPrev g v) : ℝ) -
          ((1 - (numerical32 g : ℝ)) * (numerical32 hPrev : ℝ) +
            (numerical32 g : ℝ) * (numerical32 v : ℝ))| ≤ 1 / 1000000) ∧
      (hPrev.Finite → v.Finite → -1 ≤ numerical32 hPrev → numerical32 hPrev ≤ 1 →
        -1 ≤ numerical32 v → numerical32 v ≤ 1 →
        numerical32 (csluStep32 hPrev .zero v) = numerical32 hPrev ∧
        numerical32 (csluStep32 hPrev Binary32.one v) = numerical32 v) := by
  refine ⟨R2A2CapImplementation.admit32_finite _, ?_, ?_⟩
  · intro hh hg hv hhLo hhHi hgLo hgHi hvLo hvHi
    unfold csluStep32
    dsimp only
    rw [admit32_of_finite hPrev hh, admit32_of_finite g hg, admit32_of_finite v hv]
    set h64 := Conversion.widen hPrev
    set g64 := Conversion.widen g
    set v64 := Conversion.widen v
    have hh64F : h64.Finite := Conversion.widen_finite hPrev hh
    have hg64F : g64.Finite := Conversion.widen_finite g hg
    have hv64F : v64.Finite := Conversion.widen_finite v hv
    have hh64V : numerical64 h64 = numerical32 hPrev := numerical_widen_exact hPrev hh
    have hg64V : numerical64 g64 = numerical32 g := numerical_widen_exact g hg
    have hv64V : numerical64 v64 = numerical32 v := numerical_widen_exact v hv
    have hOm := binary64_sub_finite_error PortableTrig.one64 g64 one64_finite hg64F
      (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith)
    set om := PortableTrig.one64.sub g64
    have hOmB := abs_le.mp hOm.2
    rw [one64_val, hg64V] at hOmB
    have hOmRange : |numerical64 om| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hM1 := binary64_mul_finite_error om h64 hOm.1 hh64F
      (by
        rw [abs_mul, hh64V]
        have hhA : |numerical32 hPrev| ≤ 1 := abs_le.mpr ⟨hhLo, hhHi⟩
        nlinarith [abs_nonneg (numerical64 om), abs_nonneg (numerical32 hPrev)])
    have hM2 := binary64_mul_finite_error g64 v64 hg64F hv64F
      (by
        rw [abs_mul, hg64V, hv64V]
        have hgA : |numerical32 g| ≤ 1 := abs_le.mpr ⟨by linarith, hgHi⟩
        have hvA : |numerical32 v| ≤ 1 := abs_le.mpr ⟨hvLo, hvHi⟩
        nlinarith [abs_nonneg (numerical32 g), abs_nonneg (numerical32 v)])
    have hConvB :
        |(1 - numerical32 g) * numerical32 hPrev + numerical32 g * numerical32 v| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hErrM1 : |numerical64 (om.mul h64) - (1 - numerical32 g) * numerical32 hPrev| ≤
        2 / 137438953472 := by
      have hS : numerical64 (om.mul h64) - (1 - numerical32 g) * numerical32 hPrev =
          (numerical64 (om.mul h64) - numerical64 om * numerical64 h64) +
            (numerical64 om - (1 - numerical32 g)) * numerical32 hPrev := by
        rw [hh64V]; ring
      rw [hS]
      have hTri := abs_add_le
        (numerical64 (om.mul h64) - numerical64 om * numerical64 h64)
        ((numerical64 om - (1 - numerical32 g)) * numerical32 hPrev)
      rw [abs_mul] at hTri
      have hhA : |numerical32 hPrev| ≤ 1 := abs_le.mpr ⟨hhLo, hhHi⟩
      have hOmE : |numerical64 om - (1 - numerical32 g)| ≤ 1 / 137438953472 := abs_le.mpr hOmB
      have hP : |numerical64 om - (1 - numerical32 g)| * |numerical32 hPrev| ≤
          1 / 137438953472 := by
        have := mul_le_mul hOmE hhA (abs_nonneg _) (by norm_num)
        linarith only [this]
      linarith only [hTri, hM1.2, hP]
    have hErrM2 : |numerical64 (g64.mul v64) - numerical32 g * numerical32 v| ≤
        1 / 137438953472 := by
      simpa only [hg64V, hv64V] using hM2.2
    have hSumBound : |numerical64 (om.mul h64) + numerical64 (g64.mul v64)| ≤ 65536 := by
      have hB1 := abs_le.mp hErrM1
      have hB2 := abs_le.mp hErrM2
      have hBC := abs_le.mp hConvB
      rw [abs_le]; constructor <;> linarith
    have hAdd := binary64_add_finite_error (om.mul h64) (g64.mul v64) hM1.1 hM2.1 hSumBound
    set sum64 := (om.mul h64).add (g64.mul v64)
    have hSumErr : |numerical64 sum64 -
        ((1 - numerical32 g) * numerical32 hPrev + numerical32 g * numerical32 v)| ≤
        4 / 137438953472 := by
      have hB1 := abs_le.mp hErrM1
      have hB2 := abs_le.mp hErrM2
      have hBA := abs_le.mp hAdd.2
      rw [abs_le]; constructor <;> linarith
    have hSumAbs : |(numerical64 sum64 : ℝ)| ≤ 1 + 4 / 137438953472 := by
      have hBE := abs_le.mp hSumErr
      have hBC := abs_le.mp hConvB
      have hQ : |numerical64 sum64| ≤ 1 + 4 / 137438953472 := by
        rw [abs_le]; constructor <;> linarith
      have hR := cast_abs_le_real hQ
      push_cast at hR
      exact hR
    have hNar := narrow_finite_and_error sum64 hAdd.1
      (by norm_num : (1 + 4 / 137438953472 : ℝ) ≤ 2048) hSumAbs
    rw [admit32_of_finite _ hNar.1]
    have hRne := narrow_roundNearestEven sum64 hAdd.1 hNar.1
    have hTopLt : (numerical64 sum64 : ℝ) <
        (2 : ℝ) ^ (0 : Int) + (2 : ℝ) ^ ((0 : Int) - Format.binary32.mantissaBits) := by
      have hB := (abs_le.mp hSumAbs).2
      change (numerical64 sum64 : ℝ) < (2 : ℝ) ^ (0 : Int) + (2 : ℝ) ^ ((0 : Int) - 24)
      norm_num at hB ⊢
      linarith only [hB]
    have hHi32 : (numerical32 (Conversion.narrow sum64) : ℝ) ≤ 1 := by
      rw [hRne]
      by_cases h1 : (1 : ℝ) ≤ (numerical64 sum64 : ℝ)
      · have hEq := roundNearestEven_just_above_zpow Format.binary32 0 (numerical64 sum64 : ℝ)
          (by decide) (by simpa using h1) hTopLt
        rw [zpow_zero] at hEq
        linarith only [hEq]
      · have hEx := roundNearestEven_exact32 Binary32.one one32_finite
        rw [one32_val, Rat.cast_one] at hEx
        rw [← hEx]
        exact roundNearestEven_mono Format.binary32 (le_of_not_ge h1)
    have hLo32 : (-1 : ℝ) ≤ (numerical32 (Conversion.narrow sum64) : ℝ) := by
      rw [hRne]
      have hNegTop : -(numerical64 sum64 : ℝ) <
          (2 : ℝ) ^ (0 : Int) + (2 : ℝ) ^ ((0 : Int) - Format.binary32.mantissaBits) := by
        have hB := (abs_le.mp hSumAbs).1
        change -(numerical64 sum64 : ℝ) < (2 : ℝ) ^ (0 : Int) + (2 : ℝ) ^ ((0 : Int) - 24)
        norm_num at hB ⊢
        linarith only [hB]
      have hNegLe : roundNearestEven Format.binary32 (-(numerical64 sum64 : ℝ)) ≤ 1 := by
        by_cases h1 : (1 : ℝ) ≤ -(numerical64 sum64 : ℝ)
        · have hEq := roundNearestEven_just_above_zpow Format.binary32 0 (-(numerical64 sum64 : ℝ))
            (by decide) (by simpa using h1) hNegTop
          rw [zpow_zero] at hEq
          linarith only [hEq]
        · have hEx := roundNearestEven_exact32 Binary32.one one32_finite
          rw [one32_val, Rat.cast_one] at hEx
          rw [← hEx]
          exact roundNearestEven_mono Format.binary32 (le_of_not_ge h1)
      rw [roundNearestEven_neg] at hNegLe
      linarith only [hNegLe]
    have hUlp : ulp Format.binary32 (numerical64 sum64 : ℝ) ≤ 1 / 4194304 := by
      have hLe2 : |(numerical64 sum64 : ℝ)| ≤ (2 : ℝ) ^ (1 : Int) := by
        rw [zpow_one]; linarith only [hSumAbs]
      have hU := ulp32_le_of_abs_le_zpow (k := 1) (by decide) hLe2
      have hEq : (2 : ℝ) ^ ((1 : Int) - 23) = 1 / 4194304 := by norm_num
      rwa [hEq] at hU
    have hSumErrR : |(numerical64 sum64 : ℝ) -
        ((1 - (numerical32 g : ℝ)) * (numerical32 hPrev : ℝ) +
          (numerical32 g : ℝ) * (numerical32 v : ℝ))| ≤ 4 / 137438953472 := by
      have hR := cast_abs_le_real hSumErr
      push_cast at hR
      exact hR
    have hTri := abs_add_le
      ((numerical32 (Conversion.narrow sum64) : ℝ) - (numerical64 sum64 : ℝ))
      ((numerical64 sum64 : ℝ) -
        ((1 - (numerical32 g : ℝ)) * (numerical32 hPrev : ℝ) +
          (numerical32 g : ℝ) * (numerical32 v : ℝ)))
    rw [sub_add_sub_cancel] at hTri
    refine ⟨(Rat.cast_le (K := ℝ)).mp (by push_cast; exact hLo32),
      (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hHi32), ?_⟩
    linarith only [hTri, hNar.2, hUlp, hSumErrR]
  · intro hh hv hhLo hhHi hvLo hvHi
    have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
    have hW1 : Conversion.widen Binary32.one = PortableTrig.one64 := by decide
    have hSub0 : PortableTrig.one64.sub PortableTrig.zero64 = PortableTrig.one64 := by decide
    have hSub1 : PortableTrig.one64.sub PortableTrig.one64 = PortableTrig.zero64 := by decide
    have hh64F := Conversion.widen_finite hPrev hh
    have hv64F := Conversion.widen_finite v hv
    have hh64V := numerical_widen_exact hPrev hh
    have hv64V := numerical_widen_exact v hv
    have hMul1 : ∀ x : Binary32, x.Finite → -1 ≤ numerical32 x → numerical32 x ≤ 1 →
        (PortableTrig.one64.mul (Conversion.widen x)).Finite ∧
          numerical64 (PortableTrig.one64.mul (Conversion.widen x)) = numerical32 x := by
      intro x hx hxLo hxHi
      have hx64F := Conversion.widen_finite x hx
      have hx64V := numerical_widen_exact x hx
      have hMF := (binary64_mul_finite_error PortableTrig.one64 (Conversion.widen x)
        one64_finite hx64F (by rw [one64_val, hx64V, one_mul, abs_le]; constructor <;> linarith)).1
      have hR := binary64_mul_roundNearestEven PortableTrig.one64 (Conversion.widen x)
        one64_finite hx64F hMF
      rw [one64_val, Rat.cast_one, one_mul, roundNearestEven_exact64 _ hx64F, hx64V] at hR
      exact ⟨hMF, Rat.cast_injective hR⟩
    have hMul0 : ∀ x : Binary32, x.Finite → -1 ≤ numerical32 x → numerical32 x ≤ 1 →
        (PortableTrig.zero64.mul (Conversion.widen x)).Finite ∧
          numerical64 (PortableTrig.zero64.mul (Conversion.widen x)) = 0 := by
      intro x hx _ _
      have hx64F := Conversion.widen_finite x hx
      have hMF := (binary64_mul_finite_error PortableTrig.zero64 (Conversion.widen x)
        zero64_finite hx64F (by rw [zero64_val, zero_mul, abs_zero]; norm_num)).1
      have hR := binary64_mul_roundNearestEven PortableTrig.zero64 (Conversion.widen x)
        zero64_finite hx64F hMF
      rw [zero64_val, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
      exact ⟨hMF, Rat.cast_eq_zero.mp hR⟩
    constructor
    · unfold csluStep32; dsimp only
      rw [admit32_of_finite hPrev hh, admit32_of_finite .zero zero32_finite,
        admit32_of_finite v hv, hW0, hSub0]
      have h1 := hMul1 hPrev hh hhLo hhHi
      have h2 := hMul0 v hv hvLo hvHi
      have hA := (binary64_add_finite_error _ _ h1.1 h2.1
        (by rw [h1.2, h2.2, add_zero, abs_le]; constructor <;> linarith)).1
      have hAR := binary64_add_roundNearestEven _ _ h1.1 h2.1 hA
      rw [h1.2, h2.2, Rat.cast_zero, add_zero, ← hh64V,
        roundNearestEven_exact64 _ hh64F, hh64V] at hAR
      have hAV : numerical64 ((PortableTrig.one64.mul (Conversion.widen hPrev)).add
          (PortableTrig.zero64.mul (Conversion.widen v))) = numerical32 hPrev :=
        Rat.cast_injective hAR
      have hN := (narrow_finite_and_error _ hA (by norm_num : (1 : ℝ) ≤ 2048)
        (by rw [hAV]; simpa only [Rat.cast_one] using cast_abs_le_real (abs_le.mpr ⟨hhLo, hhHi⟩))).1
      rw [admit32_of_finite _ hN]
      have hNR := narrow_roundNearestEven _ hA hN
      rw [hAV, roundNearestEven_exact32 hPrev hh] at hNR
      exact Rat.cast_injective hNR
    · unfold csluStep32; dsimp only
      rw [admit32_of_finite hPrev hh, admit32_of_finite Binary32.one one32_finite,
        admit32_of_finite v hv, hW1, hSub1]
      have h1 := hMul0 hPrev hh hhLo hhHi
      have h2 := hMul1 v hv hvLo hvHi
      have hA := (binary64_add_finite_error _ _ h1.1 h2.1
        (by rw [h1.2, h2.2, zero_add, abs_le]; constructor <;> linarith)).1
      have hAR := binary64_add_roundNearestEven _ _ h1.1 h2.1 hA
      rw [h1.2, h2.2, Rat.cast_zero, zero_add, ← hv64V,
        roundNearestEven_exact64 _ hv64F, hv64V] at hAR
      have hAV : numerical64 ((PortableTrig.zero64.mul (Conversion.widen hPrev)).add
          (PortableTrig.one64.mul (Conversion.widen v))) = numerical32 v :=
        Rat.cast_injective hAR
      have hN := (narrow_finite_and_error _ hA (by norm_num : (1 : ℝ) ≤ 2048)
        (by rw [hAV]; simpa only [Rat.cast_one] using cast_abs_le_real (abs_le.mpr ⟨hvLo, hvHi⟩))).1
      rw [admit32_of_finite _ hN]
      have hNR := narrow_roundNearestEven _ hA hN
      rw [hAV, roundNearestEven_exact32 v hv] at hNR
      exact Rat.cast_injective hNR

theorem rtrlTrace32_props (ePrev g dLoc : Binary32) :
    (rtrlTrace32 ePrev g dLoc).Finite ∧
      (ePrev.Finite → g.Finite → dLoc.Finite →
        |numerical32 ePrev| ≤ 1024 →
        0 ≤ numerical32 g → numerical32 g ≤ 1 →
        |numerical32 dLoc| ≤ 1024 →
        |(numerical32 (rtrlTrace32 ePrev g dLoc) : ℝ) -
          ((1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) +
            (numerical32 dLoc : ℝ))| ≤ 1 / 1000) ∧
      (ePrev.Finite → |numerical32 ePrev| ≤ 1024 →
        numerical32 (rtrlTrace32 ePrev .zero .zero) = numerical32 ePrev) ∧
      (g.Finite → dLoc.Finite → 0 ≤ numerical32 g → numerical32 g ≤ 1 →
        |numerical32 dLoc| ≤ 1024 →
        numerical32 (rtrlTrace32 .zero g dLoc) = numerical32 dLoc) := by
  refine ⟨R2A2CapImplementation.admit32_finite _, ?_, ?_, ?_⟩
  · intro he hg hd heA hgLo hgHi hdA
    unfold rtrlTrace32; dsimp only
    rw [admit32_of_finite ePrev he, admit32_of_finite g hg, admit32_of_finite dLoc hd]
    set e64 := Conversion.widen ePrev
    set g64 := Conversion.widen g
    set d64 := Conversion.widen dLoc
    have he64F := Conversion.widen_finite ePrev he
    have hg64F := Conversion.widen_finite g hg
    have hd64F := Conversion.widen_finite dLoc hd
    have he64V := numerical_widen_exact ePrev he
    have hg64V := numerical_widen_exact g hg
    have hd64V := numerical_widen_exact dLoc hd
    have hOm := binary64_sub_finite_error PortableTrig.one64 g64 one64_finite hg64F
      (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith)
    set om := PortableTrig.one64.sub g64
    have hOmB := abs_le.mp hOm.2
    rw [one64_val, hg64V] at hOmB
    have hOmAbs : |numerical64 om| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hM1 := binary64_mul_finite_error om e64 hOm.1 he64F
      (by
        rw [abs_mul, he64V]
        nlinarith [abs_nonneg (numerical64 om), abs_nonneg (numerical32 ePrev)])
    have hErrM1 : |numerical64 (om.mul e64) - (1 - numerical32 g) * numerical32 ePrev| ≤
        1025 / 137438953472 := by
      have hS : numerical64 (om.mul e64) - (1 - numerical32 g) * numerical32 ePrev =
          (numerical64 (om.mul e64) - numerical64 om * numerical64 e64) +
            (numerical64 om - (1 - numerical32 g)) * numerical32 ePrev := by
        rw [he64V]; ring
      rw [hS]
      have hTri := abs_add_le
        (numerical64 (om.mul e64) - numerical64 om * numerical64 e64)
        ((numerical64 om - (1 - numerical32 g)) * numerical32 ePrev)
      rw [abs_mul] at hTri
      have hOmE : |numerical64 om - (1 - numerical32 g)| ≤ 1 / 137438953472 := abs_le.mpr hOmB
      have hP : |numerical64 om - (1 - numerical32 g)| * |numerical32 ePrev| ≤
          1024 / 137438953472 := by
        have := mul_le_mul hOmE heA (abs_nonneg _) (by norm_num)
        linarith only [this]
      linarith only [hTri, hM1.2, hP]
    have hExactAbs : |(1 - numerical32 g) * numerical32 ePrev + numerical32 dLoc| ≤ 2048 := by
      have h1 := abs_le.mp heA
      have h2 := abs_le.mp hdA
      rw [abs_le]; constructor <;> nlinarith
    have hSumBound : |numerical64 (om.mul e64) + numerical64 d64| ≤ 65536 := by
      have h1 := abs_le.mp hErrM1
      have h2 := abs_le.mp hExactAbs
      rw [hd64V, abs_le]; constructor <;> linarith
    have hAdd := binary64_add_finite_error (om.mul e64) d64 hM1.1 hd64F hSumBound
    set sum64 := (om.mul e64).add d64
    have hSumErr : |numerical64 sum64 -
        ((1 - numerical32 g) * numerical32 ePrev + numerical32 dLoc)| ≤
        1026 / 137438953472 := by
      have h1 := abs_le.mp hErrM1
      have h2 := abs_le.mp hAdd.2
      rw [hd64V] at h2
      rw [abs_le]; constructor <;> linarith
    have hSumAbs : |(numerical64 sum64 : ℝ)| ≤ 2049 := by
      have h1 := abs_le.mp hSumErr
      have h2 := abs_le.mp hExactAbs
      have hQ : |numerical64 sum64| ≤ 2049 := by rw [abs_le]; constructor <;> linarith
      have hR := cast_abs_le_real hQ
      push_cast at hR
      exact hR
    have hLt : |(numerical64 sum64 : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      have hBig : (2049 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
      linarith only [hSumAbs, hBig]
    have hNarFin := narrow_finite_of_abs_lt sum64 hAdd.1 hLt
    rw [admit32_of_finite _ hNarFin]
    have hNarErr : |(numerical32 (Conversion.narrow sum64) : ℝ) - (numerical64 sum64 : ℝ)| ≤
        ulp Format.binary32 (numerical64 sum64 : ℝ) / 2 := by
      rw [narrow_roundNearestEven sum64 hAdd.1 hNarFin]
      exact roundNearestEven_half_ulp Format.binary32 _
    have hUlp : ulp Format.binary32 (numerical64 sum64 : ℝ) ≤ 1 / 2048 := by
      have hU := ulp32_le_of_abs_le_zpow (k := 12) (by decide)
        (by rw [show (2 : ℝ) ^ (12 : Int) = 4096 by norm_num]; linarith only [hSumAbs])
      have hEq : (2 : ℝ) ^ ((12 : Int) - 23) = 1 / 2048 := by norm_num
      rwa [hEq] at hU
    have hSumErrR : |(numerical64 sum64 : ℝ) -
        ((1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) + (numerical32 dLoc : ℝ))| ≤
        1026 / 137438953472 := by
      have hR := cast_abs_le_real hSumErr
      push_cast at hR
      exact hR
    have hTri := abs_add_le
      ((numerical32 (Conversion.narrow sum64) : ℝ) - (numerical64 sum64 : ℝ))
      ((numerical64 sum64 : ℝ) -
        ((1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) + (numerical32 dLoc : ℝ)))
    rw [sub_add_sub_cancel] at hTri
    linarith only [hTri, hNarErr, hUlp, hSumErrR]
  · intro he heA
    have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
    have hSub0 : PortableTrig.one64.sub PortableTrig.zero64 = PortableTrig.one64 := by decide
    have he64F := Conversion.widen_finite ePrev he
    have he64V := numerical_widen_exact ePrev he
    unfold rtrlTrace32; dsimp only
    rw [admit32_of_finite ePrev he, admit32_of_finite .zero zero32_finite, hW0, hSub0]
    have hMF := (binary64_mul_finite_error PortableTrig.one64 (Conversion.widen ePrev)
      one64_finite he64F (by rw [one64_val, he64V, one_mul]; linarith only [heA])).1
    have hMR := binary64_mul_roundNearestEven PortableTrig.one64 (Conversion.widen ePrev)
      one64_finite he64F hMF
    rw [one64_val, Rat.cast_one, one_mul, roundNearestEven_exact64 _ he64F, he64V] at hMR
    have hMV : numerical64 (PortableTrig.one64.mul (Conversion.widen ePrev)) = numerical32 ePrev :=
      Rat.cast_injective hMR
    have hAF := (binary64_add_finite_error _ PortableTrig.zero64 hMF zero64_finite
      (by rw [hMV, zero64_val, add_zero]; linarith only [heA])).1
    have hAR := binary64_add_roundNearestEven _ PortableTrig.zero64 hMF zero64_finite hAF
    rw [hMV, zero64_val, Rat.cast_zero, add_zero, ← he64V,
      roundNearestEven_exact64 _ he64F, he64V] at hAR
    have hAV : numerical64 ((PortableTrig.one64.mul (Conversion.widen ePrev)).add
        PortableTrig.zero64) = numerical32 ePrev := Rat.cast_injective hAR
    have hNF := (narrow_finite_and_error _ hAF (by norm_num : (1024 : ℝ) ≤ 2048)
      (by rw [hAV]; simpa only [Rat.cast_ofNat] using cast_abs_le_real heA)).1
    rw [admit32_of_finite _ hNF]
    have hNR := narrow_roundNearestEven _ hAF hNF
    rw [hAV, roundNearestEven_exact32 ePrev he] at hNR
    exact Rat.cast_injective hNR
  · intro hg hd hgLo hgHi hdA
    have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
    have hg64F := Conversion.widen_finite g hg
    have hg64V := numerical_widen_exact g hg
    have hd64F := Conversion.widen_finite dLoc hd
    have hd64V := numerical_widen_exact dLoc hd
    unfold rtrlTrace32; dsimp only
    rw [admit32_of_finite .zero zero32_finite, admit32_of_finite g hg,
      admit32_of_finite dLoc hd, hW0]
    have hOm := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g)
      one64_finite hg64F (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith)).1
    have hMF := (binary64_mul_finite_error _ PortableTrig.zero64 hOm zero64_finite
      (by rw [zero64_val, mul_zero, abs_zero]; norm_num)).1
    have hMR := binary64_mul_roundNearestEven _ PortableTrig.zero64 hOm zero64_finite hMF
    rw [zero64_val, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hMR
    have hMV : numerical64 ((PortableTrig.one64.sub (Conversion.widen g)).mul
        PortableTrig.zero64) = 0 :=
      Rat.cast_eq_zero.mp hMR
    have hAF := (binary64_add_finite_error _ (Conversion.widen dLoc) hMF hd64F
      (by rw [hMV, hd64V, zero_add]; linarith only [hdA])).1
    have hAR := binary64_add_roundNearestEven _ (Conversion.widen dLoc) hMF hd64F hAF
    rw [hMV, Rat.cast_zero, zero_add, roundNearestEven_exact64 _ hd64F, hd64V] at hAR
    have hAV : numerical64 (((PortableTrig.one64.sub (Conversion.widen g)).mul
        PortableTrig.zero64).add (Conversion.widen dLoc)) = numerical32 dLoc :=
      Rat.cast_injective hAR
    have hNF := (narrow_finite_and_error _ hAF (by norm_num : (1024 : ℝ) ≤ 2048)
      (by rw [hAV]; simpa only [Rat.cast_ofNat] using cast_abs_le_real hdA)).1
    rw [admit32_of_finite _ hNF]
    have hNR := narrow_roundNearestEven _ hAF hNF
    rw [hAV, roundNearestEven_exact32 dLoc hd] at hNR
    exact Rat.cast_injective hNR

theorem slotScaleUpdate32_props (cfg : Acorn.Cslu.Config) (vOld ag : Binary32) :
    (slotScaleUpdate32 cfg vOld ag).Finite ∧
      0 ≤ numerical32 (slotScaleUpdate32 cfg vOld ag) ∧
      slotScaleUpdate32 cfg vOld .zero = admitNonneg32 vOld ∧
      slotScaleUpdate32 cfg vOld ⟨0x80000000⟩ = admitNonneg32 vOld ∧
      (vOld.Finite → 0 ≤ numerical32 vOld →
        numerical32 (slotScaleUpdate32 cfg vOld .zero) = numerical32 vOld) := by
  have hRet : (slotScaleUpdate32 cfg vOld ag).Finite ∧
      0 ≤ numerical32 (slotScaleUpdate32 cfg vOld ag) := by
    unfold slotScaleUpdate32
    dsimp only
    split
    · exact ⟨(admitNonneg32_props vOld).1, (admitNonneg32_props vOld).2.1⟩
    · exact ⟨(admitNonneg32_props _).1, (admitNonneg32_props _).2.1⟩
  have hZ : slotScaleUpdate32 cfg vOld .zero = admitNonneg32 vOld := by
    unfold slotScaleUpdate32; dsimp only
    have hAd0 : admitNonneg32 .zero = .zero := by decide
    rw [hAd0]; simp
  have hNZ : slotScaleUpdate32 cfg vOld ⟨0x80000000⟩ = admitNonneg32 vOld := by
    unfold slotScaleUpdate32; dsimp only
    have hAd0 : admitNonneg32 ⟨0x80000000⟩ = .zero := by decide
    rw [hAd0]; simp
  refine ⟨hRet.1, hRet.2, hZ, hNZ, fun hv hnn => ?_⟩
  rw [hZ]
  exact (admitNonneg32_props vOld).2.2.2 hv hnn

theorem slotScaleUpdate32_peak_ge (w : WireInterface) (vOld ag : Binary32)
    (hv : vOld.Finite) (hv0 : 0 ≤ numerical32 vOld) (hvHi : numerical32 vOld ≤ 1024)
    (ha : ag.Finite) (ha0 : 0 ≤ numerical32 ag) (haHi : numerical32 ag ≤ 1024) :
    numerical32 ag ≤ numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) vOld ag) := by
  have hvAd := admitNonneg32_props vOld
  have haAd := admitNonneg32_props ag
  have hvEq := hvAd.2.2.2 hv hv0
  have haEq := haAd.2.2.2 ha ha0
  unfold slotScaleUpdate32; dsimp only
  split
  · rename_i hAz
    have hA0 : admitNonneg32 ag = .zero := beq_iff_eq.mp hAz
    rw [← haEq, hA0, zero32_val, hvEq]; exact hv0
  · set v := admitNonneg32 vOld
    set a := admitNonneg32 ag
    set v64 := Conversion.widen v
    set a64 := Conversion.widen a
    set lv64 := Conversion.widen (admitNonneg32 (Acorn.Cslu.Config.forWire w).lv)
    set eps64 := Conversion.widen (admitNonneg32 (Acorn.Cslu.Config.forWire w).epsSlot)
    have hLvAd : admitNonneg32 (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := by
      change admitNonneg32 defaultLambdaV = defaultLambdaV; decide
    have hEpsAd : admitNonneg32 (Acorn.Cslu.Config.forWire w).epsSlot = defaultEpsSlot := by
      change admitNonneg32 defaultEpsSlot = defaultEpsSlot; decide
    have hv64F := Conversion.widen_finite v hvAd.1
    have ha64F := Conversion.widen_finite a haAd.1
    have hLv64F : lv64.Finite := by
      dsimp only [lv64]; rw [hLvAd]; exact Conversion.widen_finite _ (by decide)
    have hEps64F : eps64.Finite := by
      dsimp only [eps64]; rw [hEpsAd]; exact Conversion.widen_finite _ (by decide)
    have hv64V : numerical64 v64 = numerical32 vOld := (numerical_widen_exact v hvAd.1).trans hvEq
    have ha64V : numerical64 a64 = numerical32 ag := (numerical_widen_exact a haAd.1).trans haEq
    have hLv64V : numerical64 lv64 = 5368709 / 536870912 := by
      dsimp only [lv64]; rw [hLvAd, numerical_widen_exact _ (by decide), defaultLambdaV_val]
    have hEps64V : numerical64 eps64 = 13743895 / 137438953472 := by
      dsimp only [eps64]; rw [hEpsAd, numerical_widen_exact _ (by decide), defaultEpsSlot_val]
    have hAV := binary64_add_finite_error a64 v64 ha64F hv64F
      (by rw [ha64V, hv64V, abs_le]; constructor <;> linarith)
    have hDen := binary64_add_finite_error (a64.add v64) eps64 hAV.1 hEps64F
      (by
        have h1 := abs_le.mp hAV.2
        rw [ha64V, hv64V] at h1
        rw [hEps64V, abs_le]; constructor <;> linarith)
    have hDenLo : 1 / 20000 ≤ numerical64 ((a64.add v64).add eps64) := by
      have h1 := abs_le.mp hAV.2; have h2 := abs_le.mp hDen.2
      rw [ha64V, hv64V] at h1; rw [hEps64V] at h2; linarith
    have hDenGeA : numerical32 ag ≤ numerical64 ((a64.add v64).add eps64) := by
      have h1 := abs_le.mp hAV.2; have h2 := abs_le.mp hDen.2
      rw [ha64V, hv64V] at h1; rw [hEps64V] at h2; linarith
    have hTwoLv := binary64_mul_finite_error PortableTrig.two64 lv64 two64_finite hLv64F
      (by rw [two64_val, hLv64V, abs_le]; constructor <;> norm_num)
    have hNum := binary64_mul_finite_error (PortableTrig.two64.mul lv64) a64 hTwoLv.1 ha64F
      (by
        have h1 := abs_le.mp hTwoLv.2
        rw [two64_val, hLv64V] at h1
        rw [ha64V, abs_le]; constructor <;> nlinarith)
    have hNumB : 0 ≤ numerical64 ((PortableTrig.two64.mul lv64).mul a64) ∧
        numerical64 ((PortableTrig.two64.mul lv64).mul a64) ≤
          (1 / 10 : ℚ) * numerical64 ((a64.add v64).add eps64) := by
      have h1 := abs_le.mp hTwoLv.2; have h2 := abs_le.mp hNum.2
      rw [two64_val, hLv64V] at h1; rw [ha64V] at h2
      have hR := binary64_mul_roundNearestEven
        (PortableTrig.two64.mul lv64) a64 hTwoLv.1 ha64F hNum.1
      have hNn : 0 ≤ numerical64 ((PortableTrig.two64.mul lv64).mul a64) := by
        apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_zero, hR]
        have hTwoLvNn : (0 : ℚ) ≤ numerical64 (PortableTrig.two64.mul lv64) := by linarith
        exact roundNearestEven_nonneg Format.binary64
          (mul_nonneg (by exact_mod_cast hTwoLvNn)
            (by rw [ha64V]; exact_mod_cast ha0))
      refine ⟨hNn, ?_⟩
      nlinarith
    have hDiv := binary64_div_finite_error ((PortableTrig.two64.mul lv64).mul a64)
      ((a64.add v64).add eps64) hNum.1 hDen.1 (by linarith)
      (by
        rw [abs_of_nonneg (div_nonneg hNumB.1 (by linarith)), div_le_iff₀ (by linarith)]
        linarith only [hNumB.2, hDenLo])
    set lvEff := ((PortableTrig.two64.mul lv64).mul a64).div ((a64.add v64).add eps64)
    have hLvEffB : |numerical64 lvEff| ≤ 1 := by
      have h1 := abs_le.mp hDiv.2
      have hQ0 : 0 ≤ numerical64 ((PortableTrig.two64.mul lv64).mul a64) /
          numerical64 ((a64.add v64).add eps64) := div_nonneg hNumB.1 (by linarith)
      have hQ1 : numerical64 ((PortableTrig.two64.mul lv64).mul a64) /
          numerical64 ((a64.add v64).add eps64) ≤ 1 / 10 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith only [hNumB.2])
      rw [abs_le]; constructor <;> linarith
    have hOm := binary64_sub_finite_error PortableTrig.one64 lvEff one64_finite hDiv.1
      (by rw [one64_val]; have := abs_le.mp hLvEffB; rw [abs_le]; constructor <;> linarith)
    set om := PortableTrig.one64.sub lvEff
    have hOmB : |numerical64 om| ≤ 3 := by
      have h1 := abs_le.mp hOm.2; have h2 := abs_le.mp hLvEffB
      rw [one64_val] at h1; rw [abs_le]; constructor <;> linarith
    have hvAbs : |numerical32 vOld| ≤ 1024 := by rw [abs_of_nonneg hv0]; exact hvHi
    have haAbs : |numerical32 ag| ≤ 1024 := by rw [abs_of_nonneg ha0]; exact haHi
    have hMv := binary64_mul_finite_error om v64 hOm.1 hv64F
      (by
        rw [abs_mul, hv64V]
        nlinarith only [abs_nonneg (numerical64 om), abs_nonneg (numerical32 vOld), hOmB, hvAbs])
    have hMa := binary64_mul_finite_error lvEff a64 hDiv.1 ha64F
      (by
        rw [abs_mul, ha64V]
        nlinarith only
          [abs_nonneg (numerical64 lvEff), abs_nonneg (numerical32 ag), hLvEffB, haAbs])
    have hLvEffLo : -(1 / 1000000 : ℚ) ≤ numerical64 lvEff ∧ numerical64 lvEff ≤ 1 / 5 := by
      have h1 := abs_le.mp hDiv.2
      have hQ0 : 0 ≤ numerical64 ((PortableTrig.two64.mul lv64).mul a64) /
          numerical64 ((a64.add v64).add eps64) := div_nonneg hNumB.1 (by linarith)
      have hQ1 : numerical64 ((PortableTrig.two64.mul lv64).mul a64) /
          numerical64 ((a64.add v64).add eps64) ≤ 1 / 10 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith only [hNumB.2])
      constructor <;> linarith
    have hOmLo : 1 / 2 ≤ numerical64 om ∧ numerical64 om ≤ 1 + 1 / 100000 := by
      have h1 := abs_le.mp hOm.2; rw [one64_val] at h1; constructor <;> linarith
    have hMvB : |numerical64 (om.mul v64)| ≤ 1100 := by
      have h1 := abs_le.mp hMv.2; rw [hv64V] at h1
      rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hOmLo.1, hOmLo.2, hv0, hvHi]
    have hMaB : |numerical64 (lvEff.mul a64)| ≤ 300 := by
      have h1 := abs_le.mp hMa.2; rw [ha64V] at h1
      rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hLvEffLo.1, hLvEffLo.2, ha0, haHi]
    have hVDec := binary64_add_finite_error (om.mul v64) (lvEff.mul a64) hMv.1 hMa.1
      (by
        have h1 := abs_le.mp hMvB; have h2 := abs_le.mp hMaB
        rw [abs_le]; constructor <;> linarith)
    set vDec := (om.mul v64).add (lvEff.mul a64)
    have hVDecHi : numerical64 vDec ≤ 1500 := by
      have h1 := abs_le.mp hVDec.2; have h2 := abs_le.mp hMvB; have h3 := abs_le.mp hMaB
      linarith
    set vNew := if vDec.less a64 then a64 else vDec
    have hVNewF : vNew.Finite := by
      dsimp only [vNew]; split <;> [exact ha64F; exact hVDec.1]
    have hVNewGeA : numerical32 ag ≤ numerical64 vNew := by
      dsimp only [vNew]
      rw [numerical64_less vDec a64 hVDec.1 ha64F]
      split
      · rw [ha64V]
      · rename_i hNotLt
        rw [decide_eq_true_eq, ha64V] at hNotLt
        exact not_lt.mp hNotLt
    have hVNewLe : numerical64 vNew ≤ 2048 := by
      dsimp only [vNew]; split <;> [linarith only [ha64V, haHi]; linarith only [hVDecHi]]
    have hNar := cslu_b64_to_b32_nonneg_of_nonneg vNew hVNewF (le_trans ha0 hVNewGeA) hVNewLe
    rw [hNar.2.2.2]
    apply (Rat.cast_le (K := ℝ)).mp
    rw [narrow_roundNearestEven vNew hVNewF hNar.1, ← roundNearestEven_exact32 ag ha]
    exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hVNewGeA)

set_option maxRecDepth 4096 in
theorem slotScaleUpdate32_witnesses (w : WireInterface) :
    slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) ⟨0x3f000000⟩ Binary32.one = Binary32.one ∧
      (1 / 2 : ℚ) < numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
        Binary32.one ⟨0x3f000000⟩) ∧
      numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
        Binary32.one ⟨0x3f000000⟩) < 1 ∧
      numerical32 (slotScaleUpdate32 { Acorn.Cslu.Config.forWire w with lv := ⟨0x3dcccccd⟩ }
        Binary32.one ⟨0x3f000000⟩) <
        numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
          Binary32.one ⟨0x3f000000⟩) := by
  have hLv : (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := rfl
  have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = defaultEpsSlot := rfl
  have h1 : slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) ⟨0x3f000000⟩ Binary32.one =
      Binary32.one := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  have hS1F : (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) Binary32.one ⟨0x3f000000⟩).Finite :=
    (slotScaleUpdate32_props _ _ _).1
  have hS2F : (slotScaleUpdate32 { Acorn.Cslu.Config.forWire w with lv := ⟨0x3dcccccd⟩ }
      Binary32.one ⟨0x3f000000⟩).Finite := (slotScaleUpdate32_props _ _ _).1
  have hHalfF : (⟨0x3f000000⟩ : Binary32).Finite := by decide
  have hHalfV : numerical32 ⟨0x3f000000⟩ = 1 / 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  have hLt1 : (⟨0x3f000000⟩ : Binary32).less
      (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) Binary32.one ⟨0x3f000000⟩) = true := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  have hLt2 : (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) Binary32.one ⟨0x3f000000⟩).less
      Binary32.one = true := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  have hLt3 : (slotScaleUpdate32 { Acorn.Cslu.Config.forWire w with lv := ⟨0x3dcccccd⟩ }
      Binary32.one ⟨0x3f000000⟩).less
      (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) Binary32.one ⟨0x3f000000⟩) = true := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  rw [numerical32_less _ _ hHalfF hS1F, hHalfV, decide_eq_true_eq] at hLt1
  rw [numerical32_less _ _ hS1F one32_finite, one32_val, decide_eq_true_eq] at hLt2
  rw [numerical32_less _ _ hS2F hS1F, decide_eq_true_eq] at hLt3
  exact ⟨h1, hLt1, hLt2, hLt3⟩

theorem slotNormStep32_props (w : WireInterface) (gp vNew : Binary32) :
    let cfg := Acorn.Cslu.Config.forWire w
    (slotNormStep32 cfg gp vNew).Finite ∧
      -numerical32 defaultAlphaRec ≤ numerical32 (slotNormStep32 cfg gp vNew) ∧
      numerical32 (slotNormStep32 cfg gp vNew) ≤ numerical32 defaultAlphaRec ∧
      slotNormStep32 cfg .zero .zero = .zero ∧
      slotNormStep32 cfg Binary32.one .zero = defaultAlphaRec ∧
      slotNormStep32 cfg Binary32.one.negate .zero = defaultAlphaRec.negate := by
  intro cfg
  have hArAd : admitNonneg32 cfg.alphaRec = defaultAlphaRec := by
    change admitNonneg32 defaultAlphaRec = defaultAlphaRec; decide
  have hArF : defaultAlphaRec.Finite := by decide
  have hArNegF : defaultAlphaRec.negate.Finite := by decide
  have hArNegV : numerical32 defaultAlphaRec.negate = -numerical32 defaultAlphaRec := by
    rw [defaultAlphaRec_val]
    change (-1 : ℚ) * 13421773 * (2 : ℚ) ^ (-28 : Int) = -(13421773 / 268435456); norm_num
  have hSat := saturate32_exact Binary32.one.negate Binary32.one
    (Conversion.narrow ((Conversion.widen (admit32 gp)).div
      ((Conversion.widen (admitNonneg32 vNew)).add (Conversion.widen (admitNonneg32 cfg.epsSlot)))))
    negOne32_finite one32_finite (by rw [negOne32_val, one32_val]; norm_num)
  rw [negOne32_val, one32_val] at hSat
  set ratio := (Conversion.narrow ((Conversion.widen (admit32 gp)).div
    ((Conversion.widen (admitNonneg32 vNew)).add
      (Conversion.widen (admitNonneg32 cfg.epsSlot))))).saturate Binary32.one.negate Binary32.one
  have hProdB : |numerical32 defaultAlphaRec * numerical32 ratio| ≤ 512 := by
    rw [abs_mul, defaultAlphaRec_val]
    have hRA : |numerical32 ratio| ≤ 1 := abs_le.mpr ⟨hSat.2.1, hSat.2.2.1⟩
    rw [abs_of_nonneg (by norm_num)]
    nlinarith
  have hMulF := (binary32_rounded_mul defaultAlphaRec ratio hArF hSat.1 hProdB).1
  have hRne := binary32_mul_roundNearestEven defaultAlphaRec ratio hArF hSat.1 hMulF
  have hResEq : slotNormStep32 cfg gp vNew = defaultAlphaRec.mul ratio := by
    unfold slotNormStep32; dsimp only
    rw [hArAd]
    exact admit32_of_finite _ hMulF
  have hArPos : (0 : ℝ) ≤ (numerical32 defaultAlphaRec : ℝ) := by
    rw [defaultAlphaRec_val]; norm_num
  have hLo : -numerical32 defaultAlphaRec ≤ numerical32 (defaultAlphaRec.mul ratio) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_neg, hRne]
    calc
      -(numerical32 defaultAlphaRec : ℝ)
          = (numerical32 defaultAlphaRec.negate : ℝ) := by rw [hArNegV, Rat.cast_neg]
      _ = roundNearestEven Format.binary32 (numerical32 defaultAlphaRec.negate : ℝ) :=
        (roundNearestEven_exact32 defaultAlphaRec.negate hArNegF).symm
      _ = roundNearestEven Format.binary32 (-(numerical32 defaultAlphaRec : ℝ)) := by
        rw [hArNegV, Rat.cast_neg]
      _ ≤ roundNearestEven Format.binary32
          ((numerical32 defaultAlphaRec : ℝ) * (numerical32 ratio : ℝ)) := by
        refine roundNearestEven_mono Format.binary32 ?_
        have hR1 : (-1 : ℝ) ≤ (numerical32 ratio : ℝ) := by exact_mod_cast hSat.2.1
        nlinarith
  have hHi : numerical32 (defaultAlphaRec.mul ratio) ≤ numerical32 defaultAlphaRec := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [hRne]
    calc
      roundNearestEven Format.binary32
          ((numerical32 defaultAlphaRec : ℝ) * (numerical32 ratio : ℝ))
          ≤ roundNearestEven Format.binary32 (numerical32 defaultAlphaRec : ℝ) := by
        refine roundNearestEven_mono Format.binary32 ?_
        have hR2 : (numerical32 ratio : ℝ) ≤ 1 := by exact_mod_cast hSat.2.2.1
        nlinarith
      _ = (numerical32 defaultAlphaRec : ℝ) := roundNearestEven_exact32 defaultAlphaRec hArF
  have hEpsCfg : cfg.epsSlot = defaultEpsSlot := rfl
  have hArCfg : cfg.alphaRec = defaultAlphaRec := rfl
  have hW0 : slotNormStep32 cfg .zero .zero = .zero := by
    unfold slotNormStep32; dsimp only; rw [hEpsCfg, hArCfg]; decide
  have hW1 : slotNormStep32 cfg Binary32.one .zero = defaultAlphaRec := by
    unfold slotNormStep32; dsimp only; rw [hEpsCfg, hArCfg]; decide
  have hWM1 : slotNormStep32 cfg Binary32.one.negate .zero = defaultAlphaRec.negate := by
    unfold slotNormStep32; dsimp only; rw [hEpsCfg, hArCfg]; decide
  rw [hResEq]
  exact ⟨hMulF, hLo, hHi, hW0, hW1, hWM1⟩

theorem clampParam32_exact (w : WireInterface) (k : Acorn.Cslu.ParamKind) (x : Binary32) :
    let cfg := Acorn.Cslu.Config.forWire w
    let lo := cfg.paramLo32 k
    let hi := cfg.paramHi32 k
    let res := clampParam32 cfg k x
    res.Finite ∧
      numerical32 lo ≤ numerical32 res ∧
      numerical32 res ≤ numerical32 hi ∧
      (x.Finite → numerical32 x < numerical32 lo → res = lo) ∧
      (x.Finite → numerical32 hi < numerical32 x → res = hi) ∧
      (x.Finite → numerical32 lo ≤ numerical32 x → numerical32 x ≤ numerical32 hi → res = x) := by
  intro cfg lo hi res
  have hB : lo.Finite ∧ hi.Finite ∧ numerical32 lo ≤ numerical32 hi := by
    cases k with
    | gateBias =>
      refine ⟨by change defaultBgMin.Finite; decide, by change defaultBgMax.Finite; decide, ?_⟩
      change numerical32 defaultBgMin ≤ numerical32 defaultBgMax
      rw [defaultBgMin_val, defaultBgMax_val]; norm_num
    | valBias =>
      refine ⟨by change defaultBvBound.negate.Finite; decide,
        by change defaultBvBound.Finite; decide, ?_⟩
      change numerical32 defaultBvBound.negate ≤ numerical32 defaultBvBound
      have hNeg : numerical32 defaultBvBound.negate = -4 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
      rw [hNeg, defaultBvBound_val]; norm_num
    | weight =>
      refine ⟨by change defaultWeightBound.negate.Finite; decide,
        by change defaultWeightBound.Finite; decide, ?_⟩
      change numerical32 defaultWeightBound.negate ≤ numerical32 defaultWeightBound
      have hNeg : numerical32 defaultWeightBound.negate = -512 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
      rw [hNeg, defaultWeightBound_val]; norm_num
  have hS := saturate32_exact lo hi (admit32 x) hB.1 hB.2.1 hB.2.2
  refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_, ?_, ?_⟩
  · intro hx hLt
    exact hS.2.2.2.2.2.1 (by rwa [admit32_of_finite x hx]) (by rwa [admit32_of_finite x hx])
  · intro hx hGt
    exact hS.2.2.2.2.2.2.1 (by rwa [admit32_of_finite x hx]) (by rwa [admit32_of_finite x hx])
  · intro hx hLo hHi
    have hEq := hS.2.2.2.2.2.2.2 (by rwa [admit32_of_finite x hx])
      (by rwa [admit32_of_finite x hx]) (by rwa [admit32_of_finite x hx])
    exact hEq.trans (admit32_of_finite x hx)

theorem capScale32_props (val lim : Binary32) :
    (capScale32 val lim).Finite ∧
      (val.Finite → lim.Finite → 0 < numerical32 lim →
        (numerical32 val ≤ numerical32 lim → capScale32 val lim = Binary32.one) ∧
        (numerical32 lim < numerical32 val →
          0 ≤ numerical32 (capScale32 val lim) ∧
          numerical32 (capScale32 val lim) ≤ 1 ∧
          |(numerical32 (capScale32 val lim) : ℝ) -
            (numerical32 lim : ℝ) / (numerical32 val : ℝ)| ≤ 1 / 1000000)) ∧
      capScale32 ⟨0x41400000⟩ ⟨0x40c00000⟩ = ⟨0x3f000000⟩ := by
  have hFin : (capScale32 val lim).Finite := by
    unfold capScale32; dsimp only
    split
    · exact one32_finite
    · exact R2A2CapImplementation.admit32_finite _
  refine ⟨hFin, ?_, by decide⟩
  intro hv hl hlPos
  have hAdV := admit32_of_finite val hv
  have hAdL := admit32_of_finite lim hl
  constructor
  · intro hLe
    unfold capScale32; dsimp only
    rw [hAdV, hAdL, numerical32_less lim val hl hv]
    have hNotLt : ¬ numerical32 lim < numerical32 val := not_lt.mpr hLe
    simp [hNotLt]
  · intro hLt
    unfold capScale32; dsimp only
    rw [hAdV, hAdL, numerical32_less lim val hl hv, decide_eq_true hLt]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hv64F := Conversion.widen_finite val hv
    have hl64F := Conversion.widen_finite lim hl
    have hv64V := numerical_widen_exact val hv
    have hl64V := numerical_widen_exact lim hl
    have hValPos : 0 < numerical32 val := lt_trans hlPos hLt
    have hQuot0 : 0 < numerical32 lim / numerical32 val := div_pos hlPos hValPos
    have hQuot1 : numerical32 lim / numerical32 val < 1 := (div_lt_one hValPos).mpr hLt
    have hDiv := binary64_div_finite_error (Conversion.widen lim) (Conversion.widen val)
      hl64F hv64F (by rw [hv64V]; exact ne_of_gt hValPos)
      (by rw [hl64V, hv64V, abs_of_pos hQuot0]; linarith only [hQuot1])
    set q64 := (Conversion.widen lim).div (Conversion.widen val)
    have hQ64R := binary64_div_roundNearestEven (Conversion.widen lim) (Conversion.widen val)
      hl64F hv64F (by rw [hv64V]; exact ne_of_gt hValPos) hDiv.1
    rw [hl64V, hv64V] at hQ64R
    have hQ64Nn : 0 ≤ numerical64 q64 := by
      apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_zero, hQ64R]
      exact roundNearestEven_nonneg Format.binary64 (by exact_mod_cast le_of_lt hQuot0)
    have hQ64Le1 : numerical64 q64 ≤ 1 := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_one, hQ64R]
      calc
        roundNearestEven Format.binary64 ((numerical32 lim : ℝ) / (numerical32 val : ℝ))
            ≤ roundNearestEven Format.binary64 (numerical64 PortableTrig.one64 : ℝ) := by
          refine roundNearestEven_mono Format.binary64 ?_
          rw [one64_val, Rat.cast_one]
          exact_mod_cast le_of_lt hQuot1
        _ = (numerical64 PortableTrig.one64 : ℝ) :=
          roundNearestEven_exact64 PortableTrig.one64 one64_finite
        _ = 1 := by rw [one64_val, Rat.cast_one]
    have hNar := narrow_finite_and_error q64 hDiv.1 (by norm_num : (1 : ℝ) ≤ 2048)
      (by rw [abs_of_nonneg (Rat.cast_nonneg.mpr hQ64Nn)]; exact_mod_cast hQ64Le1)
    rw [admit32_of_finite _ hNar.1]
    have hNR := narrow_roundNearestEven q64 hDiv.1 hNar.1
    have hNn32 : 0 ≤ numerical32 (Conversion.narrow q64) := by
      apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_zero, hNR]
      exact roundNearestEven_nonneg Format.binary32 (Rat.cast_nonneg.mpr hQ64Nn)
    have hLe132 : numerical32 (Conversion.narrow q64) ≤ 1 := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_one, hNR]
      calc
        roundNearestEven Format.binary32 (numerical64 q64 : ℝ)
            ≤ roundNearestEven Format.binary32 (numerical32 Binary32.one : ℝ) := by
          refine roundNearestEven_mono Format.binary32 ?_
          rw [one32_val, Rat.cast_one]
          exact_mod_cast hQ64Le1
        _ = (numerical32 Binary32.one : ℝ) := roundNearestEven_exact32 Binary32.one one32_finite
        _ = 1 := by rw [one32_val, Rat.cast_one]
    have hUlp : ulp Format.binary32 (numerical64 q64 : ℝ) ≤ 1 / 8388608 := by
      have hU := ulp32_le_m23
        (by rw [abs_of_nonneg (Rat.cast_nonneg.mpr hQ64Nn), zpow_zero]; exact_mod_cast hQ64Le1)
      have hEq : (2 : ℝ) ^ (-23 : Int) = 1 / 8388608 := by norm_num
      rwa [hEq] at hU
    have hDivErrR : |(numerical64 q64 : ℝ) - (numerical32 lim : ℝ) / (numerical32 val : ℝ)| ≤
        1 / 34359738368 := by
      have h := hDiv.2; rw [hl64V, hv64V] at h
      have hR := cast_abs_le_real h
      push_cast at hR
      exact hR
    have hTri := abs_add_le
      ((numerical32 (Conversion.narrow q64) : ℝ) - (numerical64 q64 : ℝ))
      ((numerical64 q64 : ℝ) - (numerical32 lim : ℝ) / (numerical32 val : ℝ))
    rw [sub_add_sub_cancel] at hTri
    exact ⟨hNn32, hLe132, by linarith only [hTri, hNar.2, hUlp, hDivErrR]⟩

theorem debiasEma32_props (ema mass fb : Binary32) :
    (debiasEma32 ema mass fb).Finite ∧
      (mass.Finite → numerical32 mass ≤ 0 → debiasEma32 ema mass fb = admit32 fb) ∧
      (ema.Finite → mass.Finite → 0 < numerical32 mass →
        |numerical32 ema / numerical32 mass| ≤ 1024 →
        |(numerical32 (debiasEma32 ema mass fb) : ℝ) -
          (numerical32 ema : ℝ) / (numerical32 mass : ℝ)| ≤ 1 / 1000) ∧
      debiasEma32 Binary32.one ⟨0x3f000000⟩ .zero = ⟨0x40000000⟩ := by
  have hFin : (debiasEma32 ema mass fb).Finite := by
    unfold debiasEma32; dsimp only; split <;> exact R2A2CapImplementation.admit32_finite _
  refine ⟨hFin, ?_, ?_, by decide⟩
  · intro hm hmLe
    unfold debiasEma32; dsimp only
    rw [admit32_of_finite mass hm, numerical32_less .zero mass zero32_finite hm, zero32_val]
    have hNot : ¬ (0 : ℚ) < numerical32 mass := not_lt.mpr hmLe
    simp [hNot]
  · intro he hm hmPos hQA
    unfold debiasEma32; dsimp only
    rw [admit32_of_finite mass hm, numerical32_less .zero mass zero32_finite hm, zero32_val,
      decide_eq_true hmPos, admit32_of_finite ema he]
    simp only [↓reduceIte]
    have he64F := Conversion.widen_finite ema he
    have hm64F := Conversion.widen_finite mass hm
    have he64V := numerical_widen_exact ema he
    have hm64V := numerical_widen_exact mass hm
    have hDiv := binary64_div_finite_error (Conversion.widen ema) (Conversion.widen mass)
      he64F hm64F (by rw [hm64V]; exact ne_of_gt hmPos)
      (by rw [he64V, hm64V]; linarith only [hQA])
    set q64 := (Conversion.widen ema).div (Conversion.widen mass)
    have hQ64Abs : |(numerical64 q64 : ℝ)| ≤ 1025 := by
      have h1 := abs_le.mp hDiv.2; rw [he64V, hm64V] at h1
      have h2 := abs_le.mp hQA
      have hQ : |numerical64 q64| ≤ 1025 := by rw [abs_le]; constructor <;> linarith
      have hR := cast_abs_le_real hQ
      push_cast at hR
      exact hR
    have hNar := narrow_finite_and_error q64 hDiv.1 (by norm_num : (1025 : ℝ) ≤ 2048)
      hQ64Abs
    rw [admit32_of_finite _ hNar.1]
    have hUlp : ulp Format.binary32 (numerical64 q64 : ℝ) ≤ 1 / 4096 := by
      have hU := ulp32_le_of_abs_le_zpow (k := 11) (by decide)
        (by rw [show (2 : ℝ) ^ (11 : Int) = 2048 by norm_num]; linarith only [hQ64Abs])
      have hEq : (2 : ℝ) ^ ((11 : Int) - 23) = 1 / 4096 := by norm_num
      rwa [hEq] at hU
    have hDivErrR : |(numerical64 q64 : ℝ) - (numerical32 ema : ℝ) / (numerical32 mass : ℝ)| ≤
        1 / 34359738368 := by
      have h := hDiv.2; rw [he64V, hm64V] at h
      have hR := cast_abs_le_real h
      push_cast at hR
      exact hR
    have hTri := abs_add_le
      ((numerical32 (Conversion.narrow q64) : ℝ) - (numerical64 q64 : ℝ))
      ((numerical64 q64 : ℝ) - (numerical32 ema : ℝ) / (numerical32 mass : ℝ))
    rw [sub_add_sub_cancel] at hTri
    linarith only [hTri, hNar.2, hUlp, hDivErrR]

theorem nullVarFloor32_props (a b : Binary32) :
    (nullVarFloor32 a b).Finite ∧
      0 ≤ numerical32 (nullVarFloor32 a b) ∧
      (a.Finite → 0 ≤ numerical32 a → b.Finite → 0 ≤ numerical32 b →
        numerical32 (nullVarFloor32 a b) = max (numerical32 a) (numerical32 b)) := by
  have ha := admitNonneg32_props a
  have hb := admitNonneg32_props b
  have hRet : (nullVarFloor32 a b).Finite ∧ 0 ≤ numerical32 (nullVarFloor32 a b) := by
    unfold nullVarFloor32; dsimp only; split <;> [exact ⟨hb.1, hb.2.1⟩; exact ⟨ha.1, ha.2.1⟩]
  refine ⟨hRet.1, hRet.2, fun haF ha0 hbF hb0 => ?_⟩
  unfold nullVarFloor32; dsimp only
  rw [numerical32_less _ _ ha.1 hb.1, ha.2.2.2 haF ha0, hb.2.2.2 hbF hb0]
  by_cases hLt : numerical32 a < numerical32 b
  · simp [hLt, hb.2.2.2 hbF hb0, max_eq_right (le_of_lt hLt)]
  · simp [hLt, ha.2.2.2 haF ha0, max_eq_left (not_lt.mp hLt)]

theorem eventWeight32_props (pol : Acorn.Cslu.ProposerPolicy) (e x2 : Binary32) :
    (eventWeight32 pol e x2).Finite ∧
      0 ≤ numerical32 (eventWeight32 pol e x2) ∧
      numerical32 (eventWeight32 pol e x2) ≤ 1 ∧
      eventWeight32 pol .zero x2 = .zero := by
  have hZ : eventWeight32 pol .zero x2 = .zero := by
    unfold eventWeight32; dsimp only
    have hAd0 : admitNonneg32 .zero = .zero := by decide
    rw [hAd0]; simp
  refine ⟨?_, ?_, ?_, hZ⟩
  · unfold eventWeight32; dsimp only
    split <;> [exact zero32_finite; exact (admitNonneg32_props _).1]
  · unfold eventWeight32; dsimp only
    split
    · rw [zero32_val]
    · exact (admitNonneg32_props _).2.1
  · unfold eventWeight32; dsimp only
    split
    · rw [zero32_val]; norm_num
    · set raw := Conversion.narrow ((Conversion.widen (admitNonneg32 e)).div
        (((Conversion.widen (admitNonneg32 e)).add (Conversion.widen (admitNonneg32 x2))).add
          (Conversion.widen (admitNonneg32 pol.energyEps))))
      have hSat := saturate32_exact .zero Binary32.one raw zero32_finite one32_finite
        (by rw [zero32_val, one32_val]; norm_num)
      rw [zero32_val, one32_val] at hSat
      rw [(admitNonneg32_props _).2.2.2 hSat.1 hSat.2.1]
      exact hSat.2.2.1

theorem eventWeight32_approx_and_mono :
    (∀ e x2 : Binary32, e.Finite → 0 ≤ numerical32 e → numerical32 e ≤ 1024 →
      x2.Finite → 0 ≤ numerical32 x2 → numerical32 x2 ≤ 1024 →
      |(numerical32 (eventWeight32 defaultProposerPolicy e x2) : ℝ) -
        (numerical32 e : ℝ) / ((numerical32 e : ℝ) + (numerical32 x2 : ℝ) +
          (numerical32 defaultEnergyEps : ℝ))| ≤ 1 / 10000) ∧
    numerical32 (eventWeight32 defaultProposerPolicy ⟨0x3f000000⟩ Binary32.one) <
      numerical32 (eventWeight32 defaultProposerPolicy Binary32.one Binary32.one) := by
  constructor
  · intro e x2 he he0 heHi hx hx0 hxHi
    have heAd := admitNonneg32_props e
    have hxAd := admitNonneg32_props x2
    have heEq := heAd.2.2.2 he he0
    have hxEq := hxAd.2.2.2 hx hx0
    unfold eventWeight32; dsimp only
    split
    · rename_i hEz
      have hE0 : admitNonneg32 e = .zero := beq_iff_eq.mp hEz
      have heVal0 : numerical32 e = 0 := by rw [← heEq, hE0, zero32_val]
      rw [heVal0, zero32_val, Rat.cast_zero, zero_div, sub_self, abs_zero]
      norm_num
    · set ef := admitNonneg32 e
      set x2f := admitNonneg32 x2
      have hEpsAd : admitNonneg32 defaultProposerPolicy.energyEps = defaultEnergyEps := by decide
      rw [hEpsAd]
      set e64 := Conversion.widen ef
      set x64 := Conversion.widen x2f
      set eps64 := Conversion.widen defaultEnergyEps
      have he64F := Conversion.widen_finite ef heAd.1
      have hx64F := Conversion.widen_finite x2f hxAd.1
      have hEps64F := Conversion.widen_finite defaultEnergyEps (by decide)
      have he64V : numerical64 e64 = numerical32 e := (numerical_widen_exact ef heAd.1).trans heEq
      have hx64V : numerical64 x64 = numerical32 x2 := (numerical_widen_exact x2f hxAd.1).trans hxEq
      have hEps64V : numerical64 eps64 = 8796093 / 8796093022208 := by
        rw [numerical_widen_exact _ (by decide), defaultEnergyEps_val]
      have hEX := binary64_add_finite_error e64 x64 he64F hx64F
        (by rw [he64V, hx64V, abs_le]; constructor <;> linarith)
      have hDen := binary64_add_finite_error (e64.add x64) eps64 hEX.1 hEps64F
        (by
          have h1 := abs_le.mp hEX.2; rw [he64V, hx64V] at h1
          rw [hEps64V, abs_le]; constructor <;> linarith)
      set den64 := (e64.add x64).add eps64
      have hDenErr :
          |numerical64 den64 - (numerical32 e + numerical32 x2 + 8796093 / 8796093022208)| ≤
          2 / 137438953472 := by
        have h1 := abs_le.mp hEX.2; have h2 := abs_le.mp hDen.2
        rw [he64V, hx64V] at h1; rw [hEps64V] at h2; rw [abs_le]; constructor <;> linarith
      have hDenTruePos : 8796093 / 8796093022208 ≤
          numerical32 e + numerical32 x2 + 8796093 / 8796093022208 := by
        linarith
      have hDenPos : 1 / 2000000 ≤ numerical64 den64 := by
        have h1 := abs_le.mp hDenErr; linarith
      have hDenGeE : numerical32 e ≤ numerical64 den64 := by
        have h1 := abs_le.mp hDenErr; linarith
      have hQ0 : 0 ≤ numerical64 e64 / numerical64 den64 :=
        div_nonneg (by rw [he64V]; exact he0) (by linarith)
      have hQ1 : numerical64 e64 / numerical64 den64 ≤ 1 :=
        (div_le_one (by linarith)).mpr (by rw [he64V]; exact hDenGeE)
      have hDiv := binary64_div_finite_error e64 den64 he64F hDen.1 (by linarith)
        (by rw [abs_of_nonneg hQ0]; linarith only [hQ1])
      set q64 := e64.div den64
      have hQ64R := binary64_div_roundNearestEven e64 den64 he64F hDen.1 (by linarith) hDiv.1
      have hQ64Nn : 0 ≤ numerical64 q64 := by
        apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_zero, hQ64R]
        exact roundNearestEven_nonneg Format.binary64 (by exact_mod_cast hQ0)
      have hQ64Le1 : numerical64 q64 ≤ 1 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_one, hQ64R]
        calc
          roundNearestEven Format.binary64 ((numerical64 e64 : ℝ) / (numerical64 den64 : ℝ))
              ≤ roundNearestEven Format.binary64 (numerical64 PortableTrig.one64 : ℝ) := by
            refine roundNearestEven_mono Format.binary64 ?_
            rw [one64_val, Rat.cast_one]
            exact_mod_cast hQ1
          _ = (numerical64 PortableTrig.one64 : ℝ) :=
            roundNearestEven_exact64 PortableTrig.one64 one64_finite
          _ = 1 := by rw [one64_val, Rat.cast_one]
      have hNar := narrow_finite_and_error q64 hDiv.1 (by norm_num : (1 : ℝ) ≤ 2048)
        (by rw [abs_of_nonneg (Rat.cast_nonneg.mpr hQ64Nn)]; exact_mod_cast hQ64Le1)
      have hNR := narrow_roundNearestEven q64 hDiv.1 hNar.1
      have hNn32 : 0 ≤ numerical32 (Conversion.narrow q64) := by
        apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_zero, hNR]
        exact roundNearestEven_nonneg Format.binary32 (Rat.cast_nonneg.mpr hQ64Nn)
      have hLe132 : numerical32 (Conversion.narrow q64) ≤ 1 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_one, hNR]
        calc
          roundNearestEven Format.binary32 (numerical64 q64 : ℝ)
              ≤ roundNearestEven Format.binary32 (numerical32 Binary32.one : ℝ) := by
            refine roundNearestEven_mono Format.binary32 ?_
            rw [one32_val, Rat.cast_one]
            exact_mod_cast hQ64Le1
          _ = (numerical32 Binary32.one : ℝ) := roundNearestEven_exact32 Binary32.one one32_finite
          _ = 1 := by rw [one32_val, Rat.cast_one]
      have hSatId :
          (Conversion.narrow q64).saturate .zero Binary32.one = Conversion.narrow q64 := by
        have hS := saturate32_exact .zero Binary32.one (Conversion.narrow q64)
          zero32_finite one32_finite
          (by rw [zero32_val, one32_val]; norm_num)
        rw [zero32_val, one32_val] at hS
        exact hS.2.2.2.2.2.2.2 hNar.1 hNn32 hLe132
      rw [hSatId, (admitNonneg32_props _).2.2.2 hNar.1 hNn32]
      have hUlp : ulp Format.binary32 (numerical64 q64 : ℝ) ≤ 1 / 8388608 := by
        have hU := ulp32_le_m23
          (by rw [abs_of_nonneg (Rat.cast_nonneg.mpr hQ64Nn), zpow_zero]; exact_mod_cast hQ64Le1)
        have hEq : (2 : ℝ) ^ (-23 : Int) = 1 / 8388608 := by norm_num
        rwa [hEq] at hU
      set trueDen : ℚ := numerical32 e + numerical32 x2 + 8796093 / 8796093022208
      have hRatioErr : |numerical64 e64 / numerical64 den64 - numerical32 e / trueDen| ≤
          4 / 137438953472 * 2000000 := by
        have hDiff : numerical64 e64 / numerical64 den64 - numerical32 e / trueDen =
            (numerical32 e / trueDen) * ((trueDen - numerical64 den64) / numerical64 den64) := by
          rw [he64V]
          have h1 : numerical64 den64 ≠ 0 := by linarith
          have h2 : trueDen ≠ 0 := by linarith
          field_simp [h1, h2]
        rw [hDiff, abs_mul]
        have hRatLe1 : |numerical32 e / trueDen| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg he0 (by linarith)), div_le_one (by linarith)]
          dsimp only [trueDen]; linarith
        have hDenDiff : |trueDen - numerical64 den64| ≤ 2 / 137438953472 := by
          rw [abs_sub_comm]; exact hDenErr
        have hInvLe : (|numerical64 den64|)⁻¹ ≤ 2000000 := by
          rw [abs_of_pos (by linarith)]
          rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℚ) < 2000000)]
          linarith only [hDenPos]
        have hFrac : |(trueDen - numerical64 den64) / numerical64 den64| ≤
            2 / 137438953472 * 2000000 := by
          rw [abs_div, div_eq_mul_inv]
          exact mul_le_mul hDenDiff hInvLe (inv_nonneg.mpr (abs_nonneg _)) (by norm_num)
        have hMul := mul_le_mul hRatLe1 hFrac (abs_nonneg _) zero_le_one
        linarith only [hMul]
      have hTotal64 : |(numerical64 q64 : ℝ) -
          (numerical32 e : ℝ) / ((numerical32 e : ℝ) + (numerical32 x2 : ℝ) +
            (numerical32 defaultEnergyEps : ℝ))| ≤
          1 / 34359738368 + 4 / 137438953472 * 2000000 := by
        have hTriQ := abs_add_le (numerical64 q64 - numerical64 e64 / numerical64 den64)
          (numerical64 e64 / numerical64 den64 - numerical32 e / trueDen)
        rw [sub_add_sub_cancel] at hTriQ
        have hQ : |numerical64 q64 - numerical32 e / trueDen| ≤
            1 / 34359738368 + 4 / 137438953472 * 2000000 :=
          hTriQ.trans (add_le_add hDiv.2 hRatioErr)
        rw [defaultEnergyEps_val]
        have hR := cast_abs_le_real hQ
        dsimp only [trueDen] at hR
        push_cast at hR ⊢
        exact hR
      have hTri := abs_add_le
        ((numerical32 (Conversion.narrow q64) : ℝ) - (numerical64 q64 : ℝ))
        ((numerical64 q64 : ℝ) -
          (numerical32 e : ℝ) / ((numerical32 e : ℝ) + (numerical32 x2 : ℝ) +
            (numerical32 defaultEnergyEps : ℝ)))
      rw [sub_add_sub_cancel] at hTri
      linarith only [hTri, hNar.2, hUlp, hTotal64]
  · have hF1 := (eventWeight32_props defaultProposerPolicy ⟨0x3f000000⟩ Binary32.one).1
    have hF2 := (eventWeight32_props defaultProposerPolicy Binary32.one Binary32.one).1
    have hLt : (eventWeight32 defaultProposerPolicy ⟨0x3f000000⟩ Binary32.one).less
        (eventWeight32 defaultProposerPolicy Binary32.one Binary32.one) = true := by decide
    rwa [numerical32_less _ _ hF1 hF2, decide_eq_true_eq] at hLt

theorem slotRewireEligible32_iff (q : SlotQuery32)
    (hSu : q.slotUtil.Finite) (hCur : q.currentChanScore.Finite)
    (hCand : q.candChanScore.Finite)
    (hProd : (defaultEvictRatio.mul q.candChanScore).Finite) :
    slotRewireEligible32 defaultProposerPolicy q = true ↔
      q.proposalReady = true ∧
        512 ≤ q.slotAge ∧
        numerical32 q.slotUtil < numerical32 defaultSlotUtilCeiling ∧
        numerical32 q.currentChanScore < numerical32 (defaultEvictRatio.mul q.candChanScore) := by
  unfold slotRewireEligible32
  change (q.proposalReady && decide (512 ≤ q.slotAge) &&
    (admit32 q.slotUtil).less defaultSlotUtilCeiling &&
    (admit32 q.currentChanScore).less (admit32 (defaultEvictRatio.mul (admit32 q.candChanScore)))) =
    true ↔ _
  rw [admit32_of_finite q.slotUtil hSu, admit32_of_finite q.currentChanScore hCur,
    admit32_of_finite q.candChanScore hCand, admit32_of_finite _ hProd,
    numerical32_less _ _ hSu (by decide), numerical32_less _ _ hCur hProd]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem selectTieCslu32_iff (w : WireInterface) (q qMax : Binary32)
    (hq : q.Finite) (hqMax : qMax.Finite) :
    selectTieCslu32 (Acorn.Cslu.Config.forWire w) q qMax = true ↔
      (qMax.sub q).Finite ∧
        -numerical32 defaultTieWindow ≤ numerical32 (qMax.sub q) ∧
        numerical32 (qMax.sub q) ≤ numerical32 defaultTieWindow :=
  selectTie32_iff w q qMax hq hqMax

theorem selectTieCslu32_nonfinite_false (w : WireInterface) (q qMax : Binary32)
    (hNonFin : ¬ q.Finite ∨ ¬ qMax.Finite) :
    selectTieCslu32 (Acorn.Cslu.Config.forWire w) q qMax = false :=
  selectTie32_nonfinite_false w q qMax hNonFin

end AcornVerif.Intent.CsluImplementation
