module

public import AcornVerif.V2.CsluZeroObsPart1a1

@[expose] public section

namespace AcornVerif.V2.CsluZeroObs

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded forWire_betaMax_eq_ln_eta
  abs32_finite_and_val maxEmaNorm_props maxEmaUpdate_props)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact ulp32_le_m24 ulp32_le_m23
  defaultBetaMin_val defaultEtaBias_val etaBias_ln_spec etaLin_ln_spec
  forWire_betaMin forWire_betaMaxLin forWire_betaMaxBias forWire_betaMaxOf_bias
  forWire_betaMaxOf_linear forWire_etaOf_bias)
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge


theorem slotNormStep32_sign (w : WireInterface) (gp vNew : Binary32)
    (hgp : gp.Finite) (hgpB : |numerical32 gp| ≤ 1)
    (hv : vNew.Finite) (hv0 : 0 ≤ numerical32 vNew) (hvHi : numerical32 vNew ≤ 1024) :
    (0 ≤ numerical32 gp →
      0 ≤ numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew)) ∧
    (numerical32 gp ≤ 0 →
      numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew) ≤ 0) := by
  have hArAd : Acorn.Cslu.admitNonneg32 (Acorn.Cslu.Config.forWire w).alphaRec =
      Acorn.Cslu.defaultAlphaRec := by
    change Acorn.Cslu.admitNonneg32 Acorn.Cslu.defaultAlphaRec = Acorn.Cslu.defaultAlphaRec; decide
  have hEpsAd : Acorn.Cslu.admitNonneg32 (Acorn.Cslu.Config.forWire w).epsSlot =
      Acorn.Cslu.defaultEpsSlot := by
    change Acorn.Cslu.admitNonneg32 Acorn.Cslu.defaultEpsSlot = Acorn.Cslu.defaultEpsSlot; decide
  have hArF : Acorn.Cslu.defaultAlphaRec.Finite := by decide
  have hArPos : (0 : ℝ) ≤ (numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) := by
    rw [defaultAlphaRec_val]; norm_num
  have hvAd := admitNonneg32_props vNew
  have hvEq := hvAd.2.2.2 hv hv0
  have hv64F := Conversion.widen_finite _ hvAd.1
  have heps64F := Conversion.widen_finite Acorn.Cslu.defaultEpsSlot (by decide)
  have hgp64F := Conversion.widen_finite gp hgp
  have hv64V : numerical64 (Conversion.widen (Acorn.Cslu.admitNonneg32 vNew)) = numerical32 vNew :=
    (numerical_widen_exact _ hvAd.1).trans hvEq
  have heps64V : numerical64 (Conversion.widen Acorn.Cslu.defaultEpsSlot) =
      13743895 / 137438953472 :=
    (numerical_widen_exact Acorn.Cslu.defaultEpsSlot (by decide)).trans defaultEpsSlot_val
  have hgp64V := numerical_widen_exact gp hgp
  set v64 := Conversion.widen (Acorn.Cslu.admitNonneg32 vNew)
  set eps64 := Conversion.widen Acorn.Cslu.defaultEpsSlot
  set gp64 := Conversion.widen gp
  have hDenFin := binary64_add_finite_error v64 eps64 hv64F heps64F (by
    rw [hv64V, heps64V, abs_of_nonneg (by linarith)]; linarith)
  have hDenGe : (9 / 100000 : ℚ) ≤ numerical64 (v64.add eps64) := by
    have hE := (abs_le.mp hDenFin.2).1; rw [hv64V, heps64V] at hE; linarith
  have hDenPos : 0 < numerical64 (v64.add eps64) := by linarith
  have hDiv := binary64_div_finite_error gp64 (v64.add eps64) hgp64F hDenFin.1
    (ne_of_gt hDenPos) (by
    rw [abs_div, hgp64V, abs_of_pos hDenPos, div_le_iff₀ hDenPos]; nlinarith)
  set q64 := gp64.div (v64.add eps64)
  have hQ64B : |numerical64 q64| ≤ 15000 := by
    have hE := abs_le.mp hDiv.2; rw [hgp64V] at hE
    have hQ : |numerical32 gp / numerical64 (v64.add eps64)| ≤ 12000 := by
      rw [abs_div, abs_of_pos hDenPos, div_le_iff₀ hDenPos]; nlinarith
    have hQ' := abs_le.mp hQ
    rw [abs_le]; constructor <;> linarith
  have hNarFin : (Conversion.narrow q64).Finite :=
    narrow_finite_of_abs_lt q64 hDiv.1 (by
      have h1 := cast_abs_le_real hQ64B; push_cast at h1
      have hBig : (15000 : ℝ) <
          (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
      linarith)
  set ratio := (Conversion.narrow q64).saturate Binary32.one.negate Binary32.one
  have hSat := AcornVerif.Intent.R2A2CapImplementation.Internal.saturate32_exact
    Binary32.one.negate Binary32.one (Conversion.narrow q64)
    negOne32_finite one32_finite (by rw [negOne32_val, one32_val]; norm_num)
  rw [negOne32_val, one32_val] at hSat
  have hMulF : (Acorn.Cslu.defaultAlphaRec.mul ratio).Finite :=
    (binary32_rounded_mul Acorn.Cslu.defaultAlphaRec ratio hArF hSat.1 (by
      rw [abs_mul, defaultAlphaRec_val, abs_of_nonneg (by norm_num)]
      have hRA : |numerical32 ratio| ≤ 1 := abs_le.mpr ⟨hSat.2.1, hSat.2.2.1⟩
      nlinarith)).1
  have hResEq : Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew =
      Acorn.Cslu.defaultAlphaRec.mul ratio := by
    unfold Acorn.Cslu.slotNormStep32; dsimp only
    rw [admit32_of_finite gp hgp, hArAd, hEpsAd]
    exact admit32_of_finite _ hMulF
  rw [hResEq]
  constructor
  · intro h0
    have hq0 : 0 ≤ numerical64 q64 := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_div_roundNearestEven gp64 (v64.add eps64) hgp64F hDenFin.1
        (ne_of_gt hDenPos) hDiv.1]
      exact roundNearestEven_nonneg Format.binary64 (div_nonneg
        (by rw [hgp64V]; exact_mod_cast h0) (by exact_mod_cast hDenPos.le))
    have hN0 : 0 ≤ numerical32 (Conversion.narrow q64) := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven q64 hDiv.1 hNarFin]
      exact roundNearestEven_nonneg Format.binary32 (by exact_mod_cast hq0)
    have hR0 : 0 ≤ numerical32 ratio := by
      rw [saturate32_val _ _ _ negOne32_finite one32_finite
        (by rw [negOne32_val, one32_val]; norm_num) hNarFin, negOne32_val, one32_val]
      exact le_max_of_le_right (le_min (by norm_num) hN0)
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary32_mul_roundNearestEven Acorn.Cslu.defaultAlphaRec ratio hArF hSat.1
      hMulF]
    exact roundNearestEven_nonneg Format.binary32 (mul_nonneg hArPos (by exact_mod_cast hR0))
  · intro h0
    have hq0 : numerical64 q64 ≤ 0 := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_div_roundNearestEven gp64 (v64.add eps64) hgp64F hDenFin.1
        (ne_of_gt hDenPos) hDiv.1]
      exact (roundNearestEven_mono Format.binary64 (div_nonpos_of_nonpos_of_nonneg
        (by rw [hgp64V]; exact_mod_cast h0) (by exact_mod_cast hDenPos.le))).trans_eq
        (roundNearestEven_zero Format.binary64)
    have hN0 : numerical32 (Conversion.narrow q64) ≤ 0 := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven q64 hDiv.1 hNarFin]
      exact (roundNearestEven_mono Format.binary32 (by exact_mod_cast hq0)).trans_eq
        (roundNearestEven_zero Format.binary32)
    have hR0 : numerical32 ratio ≤ 0 := by
      rw [saturate32_val _ _ _ negOne32_finite one32_finite
        (by rw [negOne32_val, one32_val]; norm_num) hNarFin, negOne32_val, one32_val]
      exact max_le (by norm_num) (min_le_of_right_le hN0)
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary32_mul_roundNearestEven Acorn.Cslu.defaultAlphaRec ratio hArF hSat.1
      hMulF]
    exact (roundNearestEven_mono Format.binary32
      (mul_nonpos_of_nonneg_of_nonpos hArPos (by exact_mod_cast hR0))).trans_eq
      (roundNearestEven_zero Format.binary32)

end AcornVerif.V2.CsluZeroObs
