module

public import AcornVerif.V2.CsluBridgePart1a

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung

theorem unifWeight_default_bound (scale : Binary32) (hSF : scale.Finite)
    (hS0 : 0 ≤ numerical32 scale) (hS1 : numerical32 scale ≤ 1) (rng : Rng.Xoshiro256) :
    let v := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale rng).1
    v.Finite ∧ |numerical32 v| ≤ numerical32 scale + 1 / 1000000 := by
  unfold Acorn.Cslu.unifWeight Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
  dsimp only
  let u := rng.nextF64.1
  have huF : u.Finite := fraction_finite (Rng.Fraction53.ofWord rng.next.1)
  have huB : 0 ≤ numerical64 u ∧ numerical64 u < 1 := by
    have hLt := fraction_word_lt_one (Rng.Fraction53.ofWord rng.next.1)
    change u.bits.toNat < 0x3ff0000000000000 at hLt
    have hSign0 : u.bits &&& 0x8000000000000000 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [word64_sign_exact]
      have hDiv : u.bits.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hDiv, Nat.zero_mul]; rfl
    have huMag : u.magnitude = u.bits.toNat := by
      unfold Binary64.magnitude
      rw [UInt64.toNat_and, show (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have huKey : u.key = (u.bits.toNat : Int) := by
      unfold Binary64.key; rw [hSign0, huMag]; rfl
    have hZ64F : (⟨0⟩ : Binary64).Finite := by decide
    have hZ64N : numerical64 ⟨0⟩ = 0 := by decide
    have hZ64K : (⟨0⟩ : Binary64).key = 0 := by decide
    have hO64F : (⟨0x3ff0000000000000⟩ : Binary64).Finite := by decide
    have hO64N : numerical64 ⟨0x3ff0000000000000⟩ = 1 := by
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
    have hO64K : (⟨0x3ff0000000000000⟩ : Binary64).key = 0x3ff0000000000000 := by decide
    refine ⟨?_, ?_⟩
    · rw [← hZ64N]
      exact (numerical64_order ⟨0⟩ u hZ64F huF).mpr (by rw [hZ64K, huKey]; omega)
    · rw [← hO64N]
      have hLe := (numerical64_order u ⟨0x3ff0000000000000⟩ huF hO64F).mpr
        (by rw [huKey, hO64K]; omega)
      have hNe : numerical64 u ≠ numerical64 ⟨0x3ff0000000000000⟩ := fun hEq => by
        have hGe := (numerical64_order ⟨0x3ff0000000000000⟩ u hO64F huF).mp (le_of_eq hEq.symm)
        rw [huKey, hO64K] at hGe; omega
      exact lt_of_le_of_ne hLe hNe
  have h2F := AcornVerif.Intent.CsluImplementation.Internal.two64_finite
  have h2V := AcornVerif.Intent.CsluImplementation.Internal.two64_val
  have h1F := AcornVerif.Intent.CsluImplementation.Internal.one64_finite
  have h1V := AcornVerif.Intent.CsluImplementation.Internal.one64_val
  have hMul2 := binary64_mul_finite_error PortableTrig.two64 u h2F huF (by
    rw [h2V, abs_le]; constructor <;> linarith [huB.1, huB.2])
  have hMul2B : -1 / 1000000000 ≤ numerical64 (PortableTrig.two64.mul u) ∧
      numerical64 (PortableTrig.two64.mul u) ≤ 2 + 1 / 1000000000 := by
    have hE := abs_le.mp hMul2.2; rw [h2V] at hE
    constructor <;> linarith [huB.1, huB.2, hE.1, hE.2]
  have hSub := binary64_sub_finite_error _ PortableTrig.one64 hMul2.1 h1F (by
    rw [h1V, abs_le]; constructor <;> linarith [hMul2B.1, hMul2B.2])
  have hCentB : |numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64)| ≤
      1 + 1 / 100000000 := by
    have hE := abs_le.mp hSub.2; rw [h1V] at hE
    rw [abs_le]; constructor <;> linarith [hMul2B.1, hMul2B.2, hE.1, hE.2]
  have hAdS : (⟨admitWord32 scale.bits⟩ : Binary32) = scale :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite scale hSF
  rw [hAdS]
  have hWSF := Conversion.widen_finite scale hSF
  have hWSV := numerical_widen_exact scale hSF
  have hProdAbs : |numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64) *
      numerical64 (Conversion.widen scale)| ≤ (1 + 1 / 100000000) * numerical32 scale := by
    rw [hWSV, abs_mul, abs_of_nonneg hS0]
    exact mul_le_mul_of_nonneg_right hCentB hS0
  have hSc := binary64_mul_finite_error _ _ hSub.1 hWSF (hProdAbs.trans (by nlinarith))
  have hScB : |numerical64 (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
      (Conversion.widen scale))| ≤ numerical32 scale + 1 / 10000000 := by
    have hE := abs_le.mp hSc.2
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale)))
      (numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64) *
        numerical64 (Conversion.widen scale))
    nlinarith [hProdAbs, hE.1, hE.2, hT]
  have hNar := narrow_finite_err_of_le _ hSc.1 1 (1 / 4000000) (by decide) (by decide)
    (by norm_num) (hScB.trans (by norm_num; linarith))
  have hAdNar : (⟨admitWord32 (Conversion.narrow
      (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale))).bits⟩ : Binary32) =
      Conversion.narrow (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale)) :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1
  rw [hAdNar]
  refine ⟨hNar.1, ?_⟩
  have hNarErr := abs_le.mp hNar.2
  have hScR := abs_le.mp hScB
  rw [abs_le]; constructor <;> linarith [hNarErr.1, hNarErr.2, hScR.1, hScR.2]

theorem defaultWmScale_bound :
    Acorn.Cslu.defaultWmScale.Finite ∧
    0 ≤ numerical32 Acorn.Cslu.defaultWmScale ∧
    numerical32 Acorn.Cslu.defaultWmScale ≤ 89 / 1000 := by
  have hV : numerical32 Acorn.Cslu.defaultWmScale = 11863283 / 134217728 := by
    change (1 : ℚ) * 11863283 * (2 : ℚ) ^ (-27 : Int) = 11863283 / 134217728; norm_num
  refine ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩

def initGateUpper (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 64 / 128
  | 1 => 36 / 128
  | 2 => 20 / 128
  | 3 => 12 / 128
  | 4 => 6 / 128
  | 5 => 4 / 128
  | 6 => 2 / 128
  | _ => 1 / 128

private def initGateUpper32 (i : Nat) : Binary32 :=
  match i / 2 with
  | 0 => ⟨0x3f000000⟩
  | 1 => ⟨0x3e900000⟩
  | 2 => ⟨0x3e200000⟩
  | 3 => ⟨0x3dc00000⟩
  | 4 => ⟨0x3d400000⟩
  | 5 => ⟨0x3d000000⟩
  | 6 => ⟨0x3c800000⟩
  | _ => ⟨0x3c000000⟩

set_option maxRecDepth 16384 in
private theorem initGateUpper32_spec (k : Nat) (hk : k < 8) :
    ((initGateUpper32 (2 * k)).Finite ∧
      numerical32 (initGateUpper32 (2 * k)) = initGateUpper (2 * k) ∧
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))).less
        (initGateUpper32 (2 * k)) = true) ∨
    Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k)) =
      initGateUpper32 (2 * k) := by
  have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; decide
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-25 : Int) = 36 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-26 : Int) = 20 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-27 : Int) = 12 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-28 : Int) = 6 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-28 : Int) = 4 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-29 : Int) = 2 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) = 1 / 128; norm_num

theorem initBgForUnit_gate_le (k : Nat) (hk : k < 8) :
    numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))) ≤
      initGateUpper (2 * k) := by
  have hG := (AcornVerif.Intent.CsluImplementation.unitAct32_props
    (Acorn.Cslu.initBgForUnit (2 * k))).1
  rcases initGateUpper32_spec k hk with ⟨hUF, hUV, hLt⟩ | hEq
  · rw [← hUV]
    rw [numerical32_less _ _ hG hUF] at hLt
    exact le_of_lt (of_decide_eq_true hLt)
  · rw [hEq]
    have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) ≤ 64 / 128; norm_num
    · change (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-25 : Int) ≤ 36 / 128; norm_num
    · change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-26 : Int) ≤ 20 / 128; norm_num
    · change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-27 : Int) ≤ 12 / 128; norm_num
    · change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-28 : Int) ≤ 6 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-28 : Int) ≤ 4 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-29 : Int) ≤ 2 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) ≤ 1 / 128; norm_num

end AcornVerif.V2.CsluBridge
