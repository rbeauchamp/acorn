module

public import AcornVerif.Intent.CsluImplScale
public import AcornVerif.V2.CsluZeroObsPart1a1
public import AcornVerif.V2.CsluPerceivingSelectPart1a

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluZeroObs
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)

theorem bank_ratio_props (g vNew : Binary32)
    (hgF : g.Finite) (hgB : |numerical32 g| ≤ 1)
    (hvF : vNew.Finite) (hv0 : 0 ≤ numerical32 vNew) (hvHi : numerical32 vNew ≤ 1024) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let denom := (Conversion.widen vNew).add (Conversion.widen (Acorn.Cslu.admitNonneg32
      cfg.epsSlot))
    let r := (Conversion.narrow ((Conversion.widen g).div denom)).saturate
      Binary32.one.negate Binary32.one
    let st := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (spLrConst.mul r)
    st.Finite ∧ |numerical32 st| ≤ 95 / 10000 ∧
    (numerical32 g = 0 → st = .zero ∨ st = ⟨0x80000000⟩) ∧
    (0 ≤ numerical32 g → 0 ≤ numerical32 st) ∧
    (numerical32 g ≤ 0 → numerical32 st ≤ 0) ∧
    (|numerical32 g| ≤ numerical32 vNew →
      |numerical32 st - numerical32 spLrConst *
        (numerical32 g / (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot))| ≤
        1 / 1000000) := by
  dsimp only
  have hEpsAd : Acorn.Cslu.admitNonneg32
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).epsSlot =
      Acorn.Cslu.defaultEpsSlot := by
    change Acorn.Cslu.admitNonneg32 Acorn.Cslu.defaultEpsSlot = Acorn.Cslu.defaultEpsSlot; decide
  rw [hEpsAd]
  have hv64F := Conversion.widen_finite vNew hvF
  have heps64F := Conversion.widen_finite Acorn.Cslu.defaultEpsSlot (by decide)
  have hg64F := Conversion.widen_finite g hgF
  have hv64V := numerical_widen_exact vNew hvF
  have heps64V : numerical64 (Conversion.widen Acorn.Cslu.defaultEpsSlot) =
      numerical32 Acorn.Cslu.defaultEpsSlot :=
    numerical_widen_exact Acorn.Cslu.defaultEpsSlot (by decide)
  have hg64V := numerical_widen_exact g hgF
  set v64 := Conversion.widen vNew
  set eps64 := Conversion.widen Acorn.Cslu.defaultEpsSlot
  set g64 := Conversion.widen g
  have hDenFin := binary64_add_finite_error v64 eps64 hv64F heps64F (by
    rw [hv64V, heps64V, defaultEpsSlot_val, abs_of_nonneg (by linarith only [hv0])]
    linarith only [hvHi])
  have hDenGe : (9 / 100000 : ℚ) ≤ numerical64 (v64.add eps64) := by
    have hE := (abs_le.mp hDenFin.2).1; rw [hv64V, heps64V, defaultEpsSlot_val] at hE
    linarith only [hE, hv0]
  have hDenPos : 0 < numerical64 (v64.add eps64) := by linarith only [hDenGe]
  have hDiv := binary64_div_finite_error g64 (v64.add eps64) hg64F hDenFin.1 (ne_of_gt hDenPos) (by
    rw [abs_div, hg64V, abs_of_pos hDenPos, div_le_iff₀ hDenPos]; linarith only [hgB, hDenGe])
  set q64 := g64.div (v64.add eps64)
  have hQ64B : |numerical64 q64| ≤ 15000 := by
    have hE := abs_le.mp hDiv.2; rw [hg64V] at hE
    have hQ : |numerical32 g / numerical64 (v64.add eps64)| ≤ 12000 := by
      rw [abs_div, abs_of_pos hDenPos, div_le_iff₀ hDenPos]; linarith only [hgB, hDenGe]
    have hQ' := abs_le.mp hQ; rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hQ'.1, hQ'.2]
  have hNarFin : (Conversion.narrow q64).Finite :=
    narrow_finite_of_abs_lt q64 hDiv.1 (by
      have h1 := cast_abs_le_real_s hQ64B; push_cast at h1
      have hBig : (15000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
      linarith only [h1, hBig])
  set ratio := (Conversion.narrow q64).saturate Binary32.one.negate Binary32.one
  have hNeg1F : Binary32.one.negate.Finite := by decide
  have hNeg1N : numerical32 Binary32.one.negate = -1 := by
    rw [← perceivingNegOne32_eq]; exact b32_negOne_num
  have hSat := AcornVerif.Intent.R2A2CapImplementation.Internal.saturate32_exact
    Binary32.one.negate Binary32.one (Conversion.narrow q64)
    hNeg1F b32_one_fin (by rw [hNeg1N, b32_one_num]; norm_num)
  rw [hNeg1N, b32_one_num] at hSat
  have hRAbs : |numerical32 ratio| ≤ 1 := abs_le.mpr ⟨hSat.2.1, hSat.2.2.1⟩
  have hMul := b32_mul_rel spLrConst ratio spLrConst_fin hSat.1 (by
    rw [abs_mul, spLrConst_num, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 10066330 / 1073741824)]
    linarith only [hRAbs])
  rw [admitCsluOp_default, admit32_of_finite _ hMul.1]
  have hStB : |numerical32 (spLrConst.mul ratio)| ≤ 95 / 10000 := by
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (spLrConst.mul ratio))
      (numerical32 spLrConst * numerical32 ratio)
    have hM2 := hMul.2
    rw [abs_mul, spLrConst_num, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 10066330 / 1073741824)] at h1
    rw [spLrConst_num] at hM2
    linarith only [h1, hM2, hRAbs]
  have hSpPos : (0 : ℝ) ≤ (numerical32 spLrConst : ℝ) := by rw [spLrConst_num]; norm_num
  have hDivNonneg : 0 ≤ numerical32 g → 0 ≤ numerical64 q64 := fun hGe => by
    have hR := binary64_div_roundNearestEven g64 (v64.add eps64) hg64F hDenFin.1 (ne_of_gt hDenPos)
      hDiv.1
    have hM : (0 : ℝ) ≤ roundNearestEven Format.binary64
        ((numerical64 g64 : ℝ) / (numerical64 (v64.add eps64) : ℝ)) := by
      rw [← roundNearestEven_zero (spec := Format.binary64)]
      exact roundNearestEven_mono Format.binary64
        (div_nonneg (by rw [hg64V]; exact_mod_cast hGe) (by exact_mod_cast le_of_lt hDenPos))
    rw [← hR] at hM; exact_mod_cast hM
  have hDivNonpos : numerical32 g ≤ 0 → numerical64 q64 ≤ 0 := fun hLe => by
    have hR := binary64_div_roundNearestEven g64 (v64.add eps64) hg64F hDenFin.1 (ne_of_gt hDenPos)
      hDiv.1
    have hM : roundNearestEven Format.binary64
        ((numerical64 g64 : ℝ) / (numerical64 (v64.add eps64) : ℝ)) ≤ (0 : ℝ) := by
      rw [← roundNearestEven_zero (spec := Format.binary64)]
      exact roundNearestEven_mono Format.binary64
        (div_nonpos_of_nonpos_of_nonneg (by rw [hg64V]; exact_mod_cast hLe)
          (by exact_mod_cast le_of_lt hDenPos))
    rw [← hR] at hM; exact_mod_cast hM
  have hNarNonneg : 0 ≤ numerical64 q64 → 0 ≤ numerical32 (Conversion.narrow q64) := fun hGe => by
    have hR := narrow_roundNearestEven q64 hDiv.1 hNarFin
    have hM : (0 : ℝ) ≤ roundNearestEven Format.binary32 (numerical64 q64 : ℝ) := by
      rw [← roundNearestEven_zero (spec := Format.binary32)]
      exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hGe)
    rw [← hR] at hM; exact_mod_cast hM
  have hNarNonpos : numerical64 q64 ≤ 0 → numerical32 (Conversion.narrow q64) ≤ 0 := fun hLe => by
    have hR := narrow_roundNearestEven q64 hDiv.1 hNarFin
    have hM : roundNearestEven Format.binary32 (numerical64 q64 : ℝ) ≤ (0 : ℝ) := by
      rw [← roundNearestEven_zero (spec := Format.binary32)]
      exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hLe)
    rw [← hR] at hM; exact_mod_cast hM
  have hStPos : 0 ≤ numerical32 g → 0 ≤ numerical32 (spLrConst.mul ratio) := fun hGe => by
    have hR0 : 0 ≤ numerical32 ratio := by
      have hN := hNarNonneg (hDivNonneg hGe)
      dsimp only [ratio]
      by_cases hLe : numerical32 (Conversion.narrow q64) ≤ 1
      · rw [hSat.2.2.2.2.2.2.2 hNarFin (by linarith only [hN]) hLe]; exact hN
      · rw [hSat.2.2.2.2.2.2.1 hNarFin (by linarith only [hLe]), b32_one_num]; norm_num
    have hR := binary32_mul_roundNearestEven spLrConst ratio spLrConst_fin hSat.1 hMul.1
    have hM : (0 : ℝ) ≤ roundNearestEven Format.binary32
        ((numerical32 spLrConst : ℝ) * (numerical32 ratio : ℝ)) := by
      rw [← roundNearestEven_zero (spec := Format.binary32)]
      exact roundNearestEven_mono Format.binary32 (mul_nonneg hSpPos (by exact_mod_cast hR0))
    rw [← hR] at hM; exact_mod_cast hM
  have hStNeg : numerical32 g ≤ 0 → numerical32 (spLrConst.mul ratio) ≤ 0 := fun hLe => by
    have hR0 : numerical32 ratio ≤ 0 := by
      have hN := hNarNonpos (hDivNonpos hLe)
      dsimp only [ratio]
      by_cases hGe : -1 ≤ numerical32 (Conversion.narrow q64)
      · rw [hSat.2.2.2.2.2.2.2 hNarFin hGe (by linarith only [hN])]; exact hN
      · rw [hSat.2.2.2.2.2.1 hNarFin (by linarith only [hGe]), hNeg1N]; norm_num
    have hR := binary32_mul_roundNearestEven spLrConst ratio spLrConst_fin hSat.1 hMul.1
    have hM : roundNearestEven Format.binary32
        ((numerical32 spLrConst : ℝ) * (numerical32 ratio : ℝ)) ≤ (0 : ℝ) := by
      rw [← roundNearestEven_zero (spec := Format.binary32)]
      exact roundNearestEven_mono Format.binary32
        (mul_nonpos_of_nonneg_of_nonpos hSpPos (by exact_mod_cast hR0))
    rw [← hR] at hM; exact_mod_cast hM
  refine ⟨hMul.1, hStB, fun hZ => ?_, hStPos, hStNeg, fun hGLeV => ?_⟩
  · have hVal0 : numerical32 (spLrConst.mul ratio) = 0 :=
      le_antisymm (hStNeg (le_of_eq hZ)) (hStPos (le_of_eq hZ.symm))
    exact zero_or_negZero_of_numerical_eq_zero _ hMul.1 hVal0
  · have hExactDenPos : 0 < numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot := by
      rw [defaultEpsSlot_val]; linarith only [hv0]
    have hExactR : |numerical32 g / (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot)| ≤
        1 - 1 / 100000 := by
      rw [abs_div, abs_of_pos hExactDenPos, div_le_iff₀ hExactDenPos]
      have hEps := defaultEpsSlot_val
      by_cases hv1 : numerical32 vNew ≤ 1
      · linarith only [hGLeV, hv1, hEps]
      · linarith only [hgB, hv1, hEps]
    have hDenDiff : |numerical64 (v64.add eps64) -
        (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot)| ≤ 1 / 100000000000 := by
      rw [← hv64V, ← heps64V]; exact hDenFin.2.trans (by norm_num)
    have hDivDiff : |numerical32 g / numerical64 (v64.add eps64) -
        numerical32 g / (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot)| ≤
        2 / 10000000 := by
      have hId : numerical32 g / numerical64 (v64.add eps64) -
          numerical32 g / (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot) =
          (numerical32 g / (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot)) *
          (((numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot) -
            numerical64 (v64.add eps64)) / numerical64 (v64.add eps64)) := by
        field_simp [ne_of_gt hDenPos, ne_of_gt hExactDenPos]
      rw [hId, abs_mul, abs_div _ (numerical64 (v64.add eps64)), abs_of_pos hDenPos,
        abs_sub_comm (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot)
          (numerical64 (v64.add eps64))]
      have h1 : |numerical32 g / (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot)| ≤ 1 :=
        hExactR.trans (by norm_num)
      have h2 : |numerical64 (v64.add eps64) -
          (numerical32 vNew + numerical32 Acorn.Cslu.defaultEpsSlot)| /
          numerical64 (v64.add eps64) ≤ 2 / 10000000 := by
        rw [div_le_iff₀ hDenPos]; linarith only [hDenDiff, hDenGe]
      exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
    have hQ64Small : |numerical64 q64| ≤ 1 := by
      have h1 := abs_le.mp hDiv.2; rw [hg64V] at h1
      have h2 := abs_le.mp hDivDiff; have h3 := abs_le.mp hExactR
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hNar := narrow_finite_and_error q64 hDiv.1 (B := 1) (by norm_num)
      (by simpa using cast_abs_le_real_s hQ64Small)
    have hUlp : ulp Format.binary32 (numerical64 q64 : ℝ) ≤ (2 : ℝ) ^ (-23 : Int) := by
      have h1 := cast_abs_le_real_s hQ64Small
      exact ulp32_le_of_abs_le_zpow (k := 0) (by norm_num) (by norm_num at h1 ⊢; exact h1)
    have hNarQ : |numerical32 (Conversion.narrow q64) - numerical64 q64| ≤ 1 / 10000000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h2 : ulp Format.binary32 (numerical64 q64 : ℝ) / 2 ≤ 1 / 10000000 := by
        norm_num at hUlp; linarith only [hUlp]
      exact hNar.2.trans h2
    have hNarIn : -1 ≤ numerical32 (Conversion.narrow q64) ∧
        numerical32 (Conversion.narrow q64) ≤ 1 := by
      have h1 := abs_le.mp hNarQ; have h2 := abs_le.mp hDiv.2; rw [hg64V] at h2
      have h3 := abs_le.mp hDivDiff; have h4 := abs_le.mp hExactR
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    have hRatioEq : numerical32 ratio = numerical32 (Conversion.narrow q64) := by
      dsimp only [ratio]; rw [hSat.2.2.2.2.2.2.2 hNarFin hNarIn.1 hNarIn.2]
    have h1 := abs_le.mp hMul.2; rw [hRatioEq] at h1
    have h2 := abs_le.mp hNarQ; have h3 := abs_le.mp hDiv.2; rw [hg64V] at h3
    have h4 := abs_le.mp hDivDiff
    have hSp : numerical32 spLrConst = 10066330 / 1073741824 := spLrConst_num
    rw [abs_le]; constructor <;>
      nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hSp]

theorem bankUnitSteps_universal_props (td wOut pPre qPre vSpOld : Binary32) (isBil : Bool)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 101 / 100)
    (hWF : wOut.Finite) (hWB : |numerical32 wOut| ≤ 1)
    (hPF : pPre.Finite) (hQF : qPre.Finite)
    (hVF : vSpOld.Finite) (hV0 : 0 ≤ numerical32 vSpOld) (hVHi : numerical32 vSpOld ≤ 1024) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let res := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut pPre qPre
      spLrConst vSpOld isBil
    res.1.Finite ∧ res.2.1.Finite ∧ res.2.2.Finite ∧
    |numerical32 res.1| ≤ 95 / 10000 ∧ |numerical32 res.2.1| ≤ 95 / 10000 ∧
    0 ≤ numerical32 res.2.2 ∧ numerical32 res.2.2 ≤ 1024 ∧
    (pPre = .zero → res.2.1 = .zero ∨ res.2.1 = ⟨0x80000000⟩) ∧
    (isBil = true → qPre = .zero → res.1 = .zero ∨ res.1 = ⟨0x80000000⟩) := by
  dsimp only
  unfold Acorn.Cslu.bankUnitSteps; dsimp only
  have hTP := tanh_finite pPre hPF
  have hTPB := tanh_bounds pPre hPF
  have hTP1 : |numerical32 (Portable.tanh pPre)| ≤ 1 := abs_le.mpr hTPB
  have hAdTP : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.tanh pPre) =
      Portable.tanh pPre := by rw [admitCsluOp_default, admit32_of_finite _ hTP]
  have hTP2 := b32_mul_rel _ _ hTP hTP
    (by rw [abs_mul]; nlinarith only [hTP1, abs_nonneg (numerical32 (Portable.tanh pPre))])
  have hDTp := b32_sub_rel .one _ b32_one_fin hTP2.1 (by
    have h1 := abs_le.mp hTP2.2; rw [b32_one_num]
    have hSq1 : 0 ≤ numerical32 (Portable.tanh pPre) * numerical32 (Portable.tanh pPre) ∧
        numerical32 (Portable.tanh pPre) * numerical32 (Portable.tanh pPre) ≤ 1 :=
      ⟨mul_self_nonneg _, by nlinarith only [hTPB.1, hTPB.2]⟩
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hSq1.1, hSq1.2])
  have hDTpB : |numerical32 (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh pPre)))| ≤
      1 + 1 / 100000 := by
    have h1 := abs_le.mp hTP2.2; have h2 := abs_le.mp hDTp.2; rw [b32_one_num] at h2
    have hSq1 : 0 ≤ numerical32 (Portable.tanh pPre) * numerical32 (Portable.tanh pPre) ∧
        numerical32 (Portable.tanh pPre) * numerical32 (Portable.tanh pPre) ≤ 1 :=
      ⟨mul_self_nonneg _, by nlinarith only [hTPB.1, hTPB.2]⟩
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hSq1.1, hSq1.2]
  have hBaseM := b32_mul_rel td wOut hTdF hWF (by
    rw [abs_mul]
    exact (mul_le_mul hTdB hWB (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hBaseB : |numerical32 (td.mul wOut)| ≤ 102 / 100 := by
    have h1 := abs_le.mp hBaseM.2
    have hP : |numerical32 td * numerical32 wOut| ≤ 101 / 100 := by
      rw [abs_mul]
      exact (mul_le_mul hTdB hWB (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hAdDTp : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh pPre))) =
      Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh pPre)) := by
    rw [admitCsluOp_default, admit32_of_finite _ hDTp.1]
  have hAdBase : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td.mul wOut) = td.mul wOut := by
    rw [admitCsluOp_default, admit32_of_finite _ hBaseM.1]
  rw [hAdTP, hAdDTp, hAdBase]
  have hGProps :
      let gPair : Binary32 × Binary32 :=
        if isBil then
          let tq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.tanh qPre)
          let dTq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Binary32.one.sub (tq.mul tq))
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (((td.mul wOut).mul tq).mul (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh
              pPre)))),
           Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (((td.mul wOut).mul (Portable.tanh pPre)).mul dTq))
        else
          let sq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.sigmoid qPre)
          let dSq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (sq.mul (Binary32.one.sub sq))
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (((td.mul wOut).mul sq).mul (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh
              pPre)))),
           Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (((td.mul wOut).mul (Portable.tanh pPre)).mul dSq))
      gPair.1.Finite ∧ |numerical32 gPair.1| ≤ 2 ∧
      gPair.2.Finite ∧ |numerical32 gPair.2| ≤ 2 ∧
      (pPre = .zero → numerical32 gPair.2 = 0) ∧
      (isBil = true → qPre = .zero → numerical32 gPair.1 = 0) := by
    dsimp only
    have hMul2 : ∀ x y z : Binary32, x.Finite → y.Finite → z.Finite →
        |numerical32 x| ≤ 11 / 10 → |numerical32 y| ≤ 1 → |numerical32 z| ≤ 11 / 10 →
        let out := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps ((x.mul y).mul z)
        out.Finite ∧ |numerical32 out| ≤ 2 ∧ (numerical32 y = 0 → numerical32 out = 0) := by
      intro x y z hx hy hz hxB hyB hzB; dsimp only
      have hXY := b32_mul_rel x y hx hy (by
        rw [abs_mul]; nlinarith only [hxB, hyB, abs_nonneg (numerical32 x)])
      have hXYB : |numerical32 (x.mul y)| ≤ 12 / 10 := by
        have h1 := abs_le.mp hXY.2
        have h2 : |numerical32 x * numerical32 y| ≤ 11 / 10 := by
          rw [abs_mul]; nlinarith only [hxB, hyB, abs_nonneg (numerical32 x)]
        have h2' := abs_le.mp h2
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
      have hXYZ := b32_mul_rel (x.mul y) z hXY.1 hz (by
        rw [abs_mul]; nlinarith only [hXYB, hzB, abs_nonneg (numerical32 (x.mul y))])
      rw [admitCsluOp_default, admit32_of_finite _ hXYZ.1]
      refine ⟨hXYZ.1, ?_, fun hy0 => ?_⟩
      · have h1 := abs_le.mp hXYZ.2
        have h2 : |numerical32 (x.mul y) * numerical32 z| ≤ (12 / 10) * (11 / 10) := by
          rw [abs_mul]; nlinarith only [hXYB, hzB, abs_nonneg (numerical32 (x.mul y))]
        have h2' := abs_le.mp h2
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
      · have hR1 := binary32_mul_roundNearestEven x y hx hy hXY.1
        rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR1
        have hN1 : numerical32 (x.mul y) = 0 := by simpa using hR1
        have hR2 := binary32_mul_roundNearestEven (x.mul y) z hXY.1 hz hXYZ.1
        rw [hN1, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR2
        simpa using hR2
    cases isBil
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hSQF := sigmoid_finite qPre hQF
      have hSQB := sigmoid_bounds qPre hQF
      have hSQ1 : |numerical32 (Portable.sigmoid qPre)| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hSQB.1], hSQB.2⟩
      have hSQLe1 : numerical32 (Portable.sigmoid qPre) ≤ 1 := hSQB.2
      have hAdSQ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.sigmoid qPre) =
          Portable.sigmoid qPre := by rw [admitCsluOp_default, admit32_of_finite _ hSQF]
      rw [hAdSQ]
      have h1mS := b32_sub_rel .one _ b32_one_fin hSQF (by
        rw [b32_one_num, abs_le]; constructor <;> linarith only [hSQB.1, hSQLe1])
      have h1mSB : |numerical32 (Binary32.one.sub (Portable.sigmoid qPre))| ≤ 1 + 1 / 100000 := by
        have h1 := abs_le.mp h1mS.2; rw [b32_one_num] at h1
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hSQB.1, hSQLe1]
      have hDSq := b32_mul_rel _ _ hSQF h1mS.1 (by
        rw [abs_mul]
        nlinarith only [hSQ1, h1mSB, abs_nonneg (numerical32 (Portable.sigmoid qPre))])
      have hDSqB : |numerical32 ((Portable.sigmoid qPre).mul
          (Binary32.one.sub (Portable.sigmoid qPre)))| ≤ 11 / 10 := by
        have h1 := abs_le.mp hDSq.2
        have h2 : |numerical32 (Portable.sigmoid qPre) *
            numerical32 (Binary32.one.sub (Portable.sigmoid qPre))| ≤ 1 + 1 / 100000 := by
          rw [abs_mul]
          nlinarith only [hSQ1, h1mSB, abs_nonneg (numerical32 (Portable.sigmoid qPre))]
        have h2' := abs_le.mp h2
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
      have hAdDSq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          ((Portable.sigmoid qPre).mul (Binary32.one.sub (Portable.sigmoid qPre))) =
          (Portable.sigmoid qPre).mul (Binary32.one.sub (Portable.sigmoid qPre)) := by
        rw [admitCsluOp_default, admit32_of_finite _ hDSq.1]
      rw [hAdDSq]
      have hP := hMul2 _ _ _ hBaseM.1 hSQF hDTp.1 (hBaseB.trans (by norm_num)) hSQ1
        (hDTpB.trans (by norm_num))
      have hQ := hMul2 _ _ _ hBaseM.1 hTP hDSq.1 (hBaseB.trans (by norm_num)) hTP1 hDSqB
      exact ⟨hP.1, hP.2.1, hQ.1, hQ.2.1,
        fun hP0 => hQ.2.2
          (by rw [hP0, tanh_zero, b32_zero_num]), fun h => False.elim h⟩
    · simp only [↓reduceIte]
      have hTQ := tanh_finite qPre hQF
      have hTQB := tanh_bounds qPre hQF
      have hTQ1 : |numerical32 (Portable.tanh qPre)| ≤ 1 := abs_le.mpr hTQB
      have hAdTQ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.tanh qPre) =
          Portable.tanh qPre := by rw [admitCsluOp_default, admit32_of_finite _ hTQ]
      rw [hAdTQ]
      have hTQ2 := b32_mul_rel _ _ hTQ hTQ (by
        rw [abs_mul]; nlinarith only [hTQ1, abs_nonneg (numerical32 (Portable.tanh qPre))])
      have hDTq := b32_sub_rel .one _ b32_one_fin hTQ2.1 (by
        have h1 := abs_le.mp hTQ2.2; rw [b32_one_num]
        have hSq1 : 0 ≤ numerical32 (Portable.tanh qPre) * numerical32 (Portable.tanh qPre) ∧
            numerical32 (Portable.tanh qPre) * numerical32 (Portable.tanh qPre) ≤ 1 :=
          ⟨mul_self_nonneg _, by nlinarith only [hTQB.1, hTQB.2]⟩
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hSq1.1, hSq1.2])
      have hDTqB : |numerical32 (Binary32.one.sub ((Portable.tanh qPre).mul (Portable.tanh
        qPre)))| ≤
          11 / 10 := by
        have h1 := abs_le.mp hTQ2.2; have h2 := abs_le.mp hDTq.2; rw [b32_one_num] at h2
        have hSq1 : 0 ≤ numerical32 (Portable.tanh qPre) * numerical32 (Portable.tanh qPre) ∧
            numerical32 (Portable.tanh qPre) * numerical32 (Portable.tanh qPre) ≤ 1 :=
          ⟨mul_self_nonneg _, by nlinarith only [hTQB.1, hTQB.2]⟩
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hSq1.1, hSq1.2]
      have hAdDTq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Binary32.one.sub ((Portable.tanh qPre).mul (Portable.tanh qPre))) =
          Binary32.one.sub ((Portable.tanh qPre).mul (Portable.tanh qPre)) := by
        rw [admitCsluOp_default, admit32_of_finite _ hDTq.1]
      rw [hAdDTq]
      have hP := hMul2 _ _ _ hBaseM.1 hTQ hDTp.1 (hBaseB.trans (by norm_num)) hTQ1
        (hDTpB.trans (by norm_num))
      have hQ := hMul2 _ _ _ hBaseM.1 hTP hDTq.1 (hBaseB.trans (by norm_num)) hTP1 hDTqB
      exact ⟨hP.1, hP.2.1, hQ.1, hQ.2.1,
        fun hP0 => hQ.2.2 (by rw [hP0, tanh_zero, b32_zero_num]),
        fun _ hQ0 => hP.2.2 (by rw [hQ0, tanh_zero, b32_zero_num])⟩
  set gPair : Binary32 × Binary32 :=
    if isBil then
      let tq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.tanh qPre)
      let dTq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Binary32.one.sub (tq.mul tq))
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (((td.mul wOut).mul tq).mul (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh
          pPre)))),
       Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (((td.mul wOut).mul (Portable.tanh pPre)).mul dTq))
    else
      let sq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.sigmoid qPre)
      let dSq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (sq.mul (Binary32.one.sub sq))
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (((td.mul wOut).mul sq).mul (Binary32.one.sub ((Portable.tanh pPre).mul (Portable.tanh
          pPre)))),
       Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (((td.mul wOut).mul (Portable.tanh pPre)).mul dSq))
  clear_value gPair
  have hAP := abs32_finite_and_val gPair.1 hGProps.1
  have hAQ := abs32_finite_and_val gPair.2 hGProps.2.2.1
  set gMag := if (abs32 gPair.1).less (abs32 gPair.2) then abs32 gPair.2 else abs32 gPair.1
  have hGMagP : gMag.Finite ∧ 0 ≤ numerical32 gMag ∧ numerical32 gMag ≤ 2 := by
    dsimp only [gMag]; split
    · exact ⟨hAQ.1, by rw [hAQ.2]; exact abs_nonneg _, by rw [hAQ.2]; exact hGProps.2.2.2.1⟩
    · exact ⟨hAP.1, by rw [hAP.2]; exact abs_nonneg _, by rw [hAP.2]; exact hGProps.2.1⟩
  set vNew := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vSpOld gMag)
  have hVScP := slotScaleUpdate32_props (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    vSpOld gMag
  have hVNewAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vSpOld gMag)
  have hVNewU := slotScaleUpdate32_universal (Acorn.Cslu.Config.forWire
    perceivingProbeWireInterface)
    vSpOld gMag (by decide)
    (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
    (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
    (by decide)
    (by change 1 / 100000 ≤
      numerical32 Acorn.Cslu.defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
    (by change numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
    hVF hV0 hVHi hGMagP.1 hGMagP.2.1 (hGMagP.2.2.trans (by norm_num))
  have hVNewHi : numerical32 vNew ≤ 1024 := by
    dsimp only [vNew]; rw [hVNewAd.2.2.2 hVScP.1 hVScP.2.1]
    exact hVNewU.2.1.trans (max_le hVHi (hGMagP.2.2.trans (by norm_num)))
  have hHalf : ∀ g : Binary32, g.Finite → |numerical32 g| ≤ 2 →
      let denom := (Conversion.widen vNew).add (Conversion.widen
        (Acorn.Cslu.admitNonneg32 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).epsSlot))
      let r := (Conversion.narrow ((Conversion.widen g).div denom)).saturate
        Binary32.one.negate Binary32.one
      let st := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (spLrConst.mul r)
      st.Finite ∧ |numerical32 st| ≤ 95 / 10000 ∧
      (numerical32 g = 0 → st = .zero ∨ st = ⟨0x80000000⟩) := by
    intro g hgF hgB; dsimp only
    have hEpsAd : Acorn.Cslu.admitNonneg32
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).epsSlot =
        Acorn.Cslu.defaultEpsSlot := by
      change Acorn.Cslu.admitNonneg32 Acorn.Cslu.defaultEpsSlot = Acorn.Cslu.defaultEpsSlot; decide
    rw [hEpsAd]
    have hv64F := Conversion.widen_finite vNew hVNewAd.1
    have heps64F := Conversion.widen_finite Acorn.Cslu.defaultEpsSlot (by decide)
    have hg64F := Conversion.widen_finite g hgF
    have hv64V := numerical_widen_exact vNew hVNewAd.1
    have heps64V : numerical64 (Conversion.widen Acorn.Cslu.defaultEpsSlot) =
        numerical32 Acorn.Cslu.defaultEpsSlot :=
      numerical_widen_exact Acorn.Cslu.defaultEpsSlot (by decide)
    have hg64V := numerical_widen_exact g hgF
    set v64 := Conversion.widen vNew
    set eps64 := Conversion.widen Acorn.Cslu.defaultEpsSlot
    set g64 := Conversion.widen g
    have hDenFin := binary64_add_finite_error v64 eps64 hv64F heps64F (by
      rw [hv64V, heps64V, defaultEpsSlot_val, abs_of_nonneg (by linarith only [hVNewAd.2.1])]
      linarith only [hVNewHi])
    have hDenGe : (9 / 100000 : ℚ) ≤ numerical64 (v64.add eps64) := by
      have hE := (abs_le.mp hDenFin.2).1; rw [hv64V, heps64V, defaultEpsSlot_val] at hE
      linarith only [hE, hVNewAd.2.1]
    have hDenPos : 0 < numerical64 (v64.add eps64) := by linarith only [hDenGe]
    have hDiv := binary64_div_finite_error g64 (v64.add eps64) hg64F hDenFin.1 (ne_of_gt hDenPos)
      (by rw [abs_div, hg64V, abs_of_pos hDenPos, div_le_iff₀ hDenPos]; linarith only [hgB, hDenGe])
    set q64 := g64.div (v64.add eps64)
    have hQ64B : |numerical64 q64| ≤ 30000 := by
      have hE := abs_le.mp hDiv.2; rw [hg64V] at hE
      have hQ : |numerical32 g / numerical64 (v64.add eps64)| ≤ 25000 := by
        rw [abs_div, abs_of_pos hDenPos, div_le_iff₀ hDenPos]; linarith only [hgB, hDenGe]
      have hQ' := abs_le.mp hQ; rw [abs_le]
      constructor <;> linarith only [hE.1, hE.2, hQ'.1, hQ'.2]
    have hNarFin : (Conversion.narrow q64).Finite :=
      narrow_finite_of_abs_lt q64 hDiv.1 (by
        have h1 := cast_abs_le_real_s hQ64B; push_cast at h1
        have hBig : (30000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
        linarith only [h1, hBig])
    set ratio := (Conversion.narrow q64).saturate Binary32.one.negate Binary32.one
    have hNeg1F : Binary32.one.negate.Finite := by decide
    have hNeg1N : numerical32 Binary32.one.negate = -1 := by
      rw [← perceivingNegOne32_eq]; exact b32_negOne_num
    have hSat := AcornVerif.Intent.R2A2CapImplementation.Internal.saturate32_exact
      Binary32.one.negate Binary32.one (Conversion.narrow q64)
      hNeg1F b32_one_fin (by rw [hNeg1N, b32_one_num]; norm_num)
    rw [hNeg1N, b32_one_num] at hSat
    have hRAbs : |numerical32 ratio| ≤ 1 := abs_le.mpr ⟨hSat.2.1, hSat.2.2.1⟩
    have hMul := b32_mul_rel spLrConst ratio spLrConst_fin hSat.1 (by
      rw [abs_mul, spLrConst_num, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 10066330 / 1073741824)]
      linarith only [hRAbs])
    rw [admitCsluOp_default, admit32_of_finite _ hMul.1]
    have hStB : |numerical32 (spLrConst.mul ratio)| ≤ 95 / 10000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (spLrConst.mul ratio))
        (numerical32 spLrConst * numerical32 ratio)
      have hM2 := hMul.2
      rw [abs_mul, spLrConst_num,
        abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 10066330 / 1073741824)] at h1
      rw [spLrConst_num] at hM2
      linarith only [h1, hM2, hRAbs]
    refine ⟨hMul.1, hStB, fun hZ => ?_⟩
    have hQ0 : numerical64 q64 = 0 := by
      have hR := binary64_div_roundNearestEven g64 (v64.add eps64) hg64F hDenFin.1 (ne_of_gt
        hDenPos)
        hDiv.1
      rw [hg64V, hZ, Rat.cast_zero, zero_div, roundNearestEven_zero] at hR; simpa using hR
    have hN0 : numerical32 (Conversion.narrow q64) = 0 := by
      have hR := narrow_roundNearestEven q64 hDiv.1 hNarFin
      rw [hQ0, Rat.cast_zero, roundNearestEven_zero] at hR; simpa using hR
    have hR0 : numerical32 ratio = 0 := by
      dsimp only [ratio]
      rw [hSat.2.2.2.2.2.2.2 hNarFin (by rw [hN0]; norm_num) (by rw [hN0]; norm_num), hN0]
    have hM0 : numerical32 (spLrConst.mul ratio) = 0 := by
      have hR := binary32_mul_roundNearestEven spLrConst ratio spLrConst_fin hSat.1 hMul.1
      rw [hR0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR; simpa using hR
    exact zero_or_negZero_of_numerical_eq_zero _ hMul.1 hM0
  have h1 := hHalf gPair.1 hGProps.1 hGProps.2.1
  have h2 := hHalf gPair.2 hGProps.2.2.1 hGProps.2.2.2.1
  exact ⟨h1.1, h2.1, hVNewAd.1, h1.2.1, h2.2.1, hVNewAd.2.1, hVNewHi,
    fun hP0 => h2.2.2 (hGProps.2.2.2.2.1 hP0),
    fun hB hQ0 => h1.2.2 (hGProps.2.2.2.2.2 hB hQ0)⟩


end AcornVerif.V2.CsluPerceiving
