module

public import AcornVerif.V2.CsluStreamRegimeShiftPart1

@[expose] public section

namespace AcornVerif.V2.CsluStreamRegimeShift

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format)
open AcornVerif.Intent.R2A2CapImplementation
  (admit32_of_finite admit32_finite updateBeta32_and_stepSize32_bounds)
open AcornVerif.Intent.R2A2CapImplementation.Internal
  (saturate32_exact ulp32_le_m23 forWire_betaMin forWire_betaMaxBias
    forWire_betaMaxOf_bias forWire_etaOf_bias defaultBetaMin_val etaBias_ln_spec)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.CsluRegimeShift
open AcornVerif.V2.CsluStream

theorem rs_stream_step6_bias {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState rsW}
    {pr6 : Acorn.Cslu.CsluPrevRecord rsW.iface.maxActions.word.toNat}
    (hSt6 : RsCsluState6 0 a0 hit1 same s6 pr6)
    (hBias6All : ∀ a : Fin 2, (getB32 s6.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s6.head.wBias a.val)| ≤ 1)
    (hWMem0Ev : ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
        (a.val * 16 + i))| ≤ 885 / 10000)
    (q6T2 : Binary32)
    (hQ6T2B :
      let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
      let t2 : Fin 2 := if same then a2 else otherFin2 a2
      q6T2.Finite ∧
      |numerical32 q6T2 - numerical32 (getB32 s6.head.wBias t2.val)| ≤
        if same then 67 / 1000 else 64 / 1000) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let upd := r2a2BiasScalarStep Binary32.one (getB32 s6.head.wBias a2.val)
      (getB32 s6.head.betaBias a2.val) (getB32 s6.head.hBias a2.val)
      (getB32 s6.head.vBias a2.val) .zero q6T2 pr6.base.qVal
    let td6 := (admit32 (Binary32.zero.add
      ((defaultGamma.mul q6T2).sub pr6.base.qVal))).project ⟨0x43800000⟩
    upd.1 = Binary32.one ∧
    td6.Finite ∧ |numerical32 td6| ≤ 45 / 100 ∧
    (same = true → |numerical32 q6T2 - numerical32 upd.2.1| ≤ 96 / 1000) ∧
    (upd.2.1.Finite ∧ |numerical32 upd.2.1| ≤ 1) ∧
    (same = true → 86 / 1000 ≤ numerical32 upd.2.1 ∧ numerical32 upd.2.1 ≤ 30 / 100) ∧
    (same = true → 145 / 1000 ≤ numerical32 upd.2.1 -
      numerical32 (getB32 s6.head.wBias (otherFin2 a2).val)) ∧
    (same = false → 32 / 1000 ≤ numerical32 (getB32 s6.head.wBias (otherFin2 a2).val) -
      numerical32 upd.2.1) ∧
    (upd.2.2.1.Finite ∧ -16 ≤ numerical32 upd.2.2.1 ∧
      numerical32 upd.2.2.1 ≤ numerical32 r2a2BetaBiasMaxConst) := by
  dsimp only
  let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let t2 : Fin 2 := if same then a2 else otherFin2 a2
  change q6T2.Finite ∧ |numerical32 q6T2 - numerical32 (getB32 s6.head.wBias t2.val)| ≤
    if same then 67 / 1000 else 64 / 1000 at hQ6T2B
  have hBias6B := r2a2BiasScalarStep_from_one_bounds rsW
    (getB32 s6.head.wBias a2.val) (getB32 s6.head.betaBias a2.val)
    (getB32 s6.head.hBias a2.val) (getB32 s6.head.vBias a2.val) .zero q6T2 pr6.base.qVal
    (hBias6All a2).1 ((hBias6All a2).2.trans (by norm_num))
    hSt6.bBiasA2F (by linarith [hSt6.bBiasA2B.1, cslu_bBias_init_bounds.1]) hSt6.bBiasA2B.2
    (Or.inl rfl) hQ6T2B.1 (by
      have h1 := abs_le.mp hQ6T2B.2; have h2 := abs_le.mp (hBias6All t2).2
      cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
        (rw [abs_le]; constructor <;> linarith))
    hSt6.prQValF (by
      cases hS : same
      · exact (hSt6.prQDiff.2 hS).2.trans (by norm_num)
      · have h1 := hSt6.prQDiff.1 hS; have h2 := abs_le.mp (hBias6All a2).2
        rw [abs_le]; constructor <;> linarith)
    (dLo := -(273 / 1000)) (dHi := 3 / 10) (by norm_num) (by norm_num)
    (by linarith [hSt6.bBiasA2B.1])
    (by linarith [hSt6.bBiasA2B.2, cslu_bBias_init_bounds.1, cslu_bBias_max_bounds.2])
  set td6 := (admit32 (Binary32.zero.add ((defaultGamma.mul q6T2).sub pr6.base.qVal))).project
    ⟨0x43800000⟩
  have hTd6Bnd :
      (same = true → -(15 / 100) ≤ numerical32 td6 ∧ numerical32 td6 ≤ 35 / 100) ∧
      (same = false → -(45 / 100) ≤ numerical32 td6 ∧
        numerical32 td6 ≤ numerical32 (getB32 s6.head.wBias (otherFin2 a2).val) -
          numerical32 (getB32 s6.head.wBias a2.val) + 124 / 1000 ∧
        numerical32 td6 ≤ 45 / 100) := by
    have hE := abs_le.mp hBias6B.2.2.1; rw [zero32_val, zero_add] at hE
    have hQ6E := abs_le.mp hQ6T2B.2
    refine ⟨fun hS => ?_, fun hS => ?_⟩
    · have hPr := hSt6.prQDiff.1 hS
      rw [hS] at hQ6E; simp only [↓reduceIte] at hQ6E
      have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
      rw [hT2A] at hQ6E
      have hWA : 99 / 1000 ≤ numerical32 (getB32 s6.head.wBias a2.val) ∧
          numerical32 (getB32 s6.head.wBias a2.val) ≤ 266 / 1000 := by
        cases hH : hit1
        · have h1 := hSt6.wBiasA2B.2.1 hS hH; exact ⟨h1.1, by linarith⟩
        · have h1 := hSt6.wBiasA2B.1 hS hH; exact ⟨by linarith, h1.2⟩
      constructor <;> linarith
    · have hPr := hSt6.prQDiff.2 hS
      rw [hS] at hQ6E; simp only [Bool.false_eq_true, ↓reduceIte] at hQ6E
      have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
      rw [hT2O] at hQ6E
      have hMemOld : |∑ k ∈ Finset.range 8,
          numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s6.mem.dyn.hCur (2 * k))| ≤ 51 / 1000 := by
        calc |∑ k ∈ Finset.range 8, _|
            ≤ ∑ k ∈ Finset.range 8,
                |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 s6.mem.dyn.hCur (2 * k))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range 8, (885 / 10000) * rsH6Abs (2 * k) :=
              Finset.sum_le_sum fun k hk => by
                have hk8 := Finset.mem_range.mp hk; rw [abs_mul]
                exact mul_le_mul (hWMem0Ev a2 (2 * k) (by omega) (by omega))
                  (le_min (hSt6.hCur (2 * k) (by omega) (by omega)).2.1
                    (hSt6.hCur (2 * k) (by omega) (by omega)).2.2) (abs_nonneg _) (by norm_num)
          _ = (885 / 10000) * (∑ k ∈ Finset.range 8, rsH6Abs (2 * k)) := by rw [← Finset.mul_sum]
          _ ≤ 51 / 1000 := by rw [sum_rsH6Abs]; norm_num
      have hMO := abs_le.mp hMemOld
      have hPrAbs := abs_le.mp hPr.2
      have hWO : -(63 / 1000) ≤ numerical32 (getB32 s6.head.wBias (otherFin2 a2).val) ∧
          numerical32 (getB32 s6.head.wBias (otherFin2 a2).val) ≤ 45 / 10000 := by
        cases hH : hit1
        · have h1 := abs_le.mp (hSt6.wBiasOthB.2 hH); constructor <;> linarith
        · have h1 := hSt6.wBiasOthB.1 hH; constructor <;> linarith
      have hWA : -(201 / 1000) ≤ numerical32 (getB32 s6.head.wBias a2.val) ∧
          numerical32 (getB32 s6.head.wBias a2.val) ≤ -(47 / 1000) := by
        cases hH : hit1
        · have h1 := hSt6.wBiasA2B.2.2.2 hS hH; constructor <;> linarith
        · have h1 := hSt6.wBiasA2B.2.2.1 hS hH; constructor <;> linarith
      refine ⟨by linarith, by linarith, by linarith⟩
  have hTd6Abs : |numerical32 td6| ≤ 45 / 100 := by
    cases hS : same
    · have h1 := hTd6Bnd.2 hS; rw [abs_le]; exact ⟨h1.1, h1.2.2⟩
    · have h1 := hTd6Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  obtain ⟨eff6, hEff6L, _, hEff6U, hWE6⟩ := hBias6B.2.2.2.2.2.2.2.2.2.2
  have hEL6 : (0 : ℚ) ≤ eff6 := by
    have : (0 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (-(273 / 1000) - 91 / 1000) / 4) ^ 4 - 1 / 100000)
        (799 / 10000) := by norm_num
    linarith
  have hEU6 : eff6 ≤ 801 / 10000 := le_trans hEff6U (min_le_left _ _)
  have hWE6A := abs_le.mp hWE6
  refine ⟨hBias6B.1, hBias6B.2.1, hTd6Abs, ?_, ⟨hBias6B.2.2.2.1, ?_⟩, ?_, ?_, ?_,
    ⟨hBias6B.2.2.2.2.1, hBias6B.2.2.2.2.2.2.1, hBias6B.2.2.2.2.2.2.2.1⟩⟩
  · intro hS
    have hQ := abs_le.mp hQ6T2B.2
    simp only [hS, ↓reduceIte] at hQ
    have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
    rw [hT2A] at hQ
    have hT := hTd6Bnd.1 hS
    rw [abs_le]
    constructor <;> nlinarith only [hWE6A.1, hWE6A.2, hQ.1, hQ.2, hT.1, hT.2, hEL6, hEU6]
  · have hW6 : |numerical32 (getB32 s6.head.wBias a2.val)| ≤ 3 / 10 := by
      cases hS : same <;> cases hH : hit1
      · have h1 := hSt6.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
    have hW6' := abs_le.mp hW6; have hT := abs_le.mp hTd6Abs
    rw [abs_le]; constructor <;> nlinarith only [hWE6A.1, hWE6A.2, hW6'.1, hW6'.2, hT.1, hT.2,
      hEL6, hEU6]
  · intro hS
    have hT := hTd6Bnd.1 hS
    have hW6 : 99 / 1000 ≤ numerical32 (getB32 s6.head.wBias a2.val) ∧
        numerical32 (getB32 s6.head.wBias a2.val) ≤ 266 / 1000 := by
      cases hH : hit1
      · have h1 := hSt6.wBiasA2B.2.1 hS hH; exact ⟨h1.1, by linarith⟩
      · have h1 := hSt6.wBiasA2B.1 hS hH; exact ⟨by linarith, h1.2⟩
    constructor <;> nlinarith only [hWE6A.1, hWE6A.2, hT.1, hT.2, hEL6, hEU6, hW6.1, hW6.2]
  · intro hS
    have hT := hTd6Bnd.1 hS
    rcases Bool.eq_false_or_eq_true hit1 with hH | hH
    · have h1 := hSt6.wBiasA2B.1 hS hH; have h2 := hSt6.wBiasOthB.1 hH
      nlinarith only [hWE6A.1, hT.1, hEL6, hEU6, h1.1, h2.2]
    · have h1 := hSt6.wBiasA2B.2.1 hS hH; have h2 := abs_le.mp (hSt6.wBiasOthB.2 hH)
      nlinarith only [hWE6A.1, hT.1, hEL6, hEU6, h1.1, h2.2]
  · intro hS
    have hT := hTd6Bnd.2 hS
    rcases Bool.eq_false_or_eq_true hit1 with hH | hH
    · have h1 := hSt6.wBiasA2B.2.2.1 hS hH; have h2 := hSt6.wBiasOthB.1 hH
      nlinarith only [hWE6A.2, hT.2.1, hEL6, hEU6, h1.2, h2.1]
    · have h1 := hSt6.wBiasA2B.2.2.2 hS hH; have h2 := abs_le.mp (hSt6.wBiasOthB.2 hH)
      nlinarith only [hWE6A.2, hT.2.1, hEL6, hEU6, h1.2, h2.1]

end AcornVerif.V2.CsluStreamRegimeShift
