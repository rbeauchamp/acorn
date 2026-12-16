module

public import AcornVerif.V2.CsluStreamPerceivingPart2a

@[expose] public section

namespace AcornVerif.V2.CsluStreamPerceiving

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.PortableErrorBase
open AcornVerif.Intent.CsluImplementation (unitAct32_props csluStep32_props
  capScale32_props)
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite admit32_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluStream

theorem perc_inr_step5_bias (wMem0 : Array Binary32) (a2 t2 : Fin 2) (hit : Bool)
    (r5 : Acorn.Cslu.CsluState percW)
    (pr5 : Acorn.Cslu.CsluPrevRecord percW.iface.maxActions.word.toNat)
    (hSt5 : PercInrSt5 wMem0 a2 t2 hit r5 pr5)
    (hT2Hit : (if hit then a2 else otherFin2 a2) = t2)
    (hWB5All : ∀ a : Fin 2, (getB32 r5.head.wBias a.val).Finite ∧
      |numerical32 (getB32 r5.head.wBias a.val)| ≤ 1)
    (q5T2 : Binary32)
    (hQ5T2Err : q5T2.Finite ∧
      |numerical32 q5T2 - numerical32 (getB32 r5.head.wBias t2.val)| ≤ 18 / 1000) :
    let upd := r2a2BiasScalarStep Binary32.one (getB32 r5.head.wBias t2.val)
      (getB32 r5.head.betaBias t2.val) (getB32 r5.head.hBias t2.val)
      (getB32 r5.head.vBias t2.val) Binary32.one q5T2 pr5.base.qVal
    let td5 := (admit32 (Binary32.one.add
      ((defaultGamma.mul q5T2).sub pr5.base.qVal))).project ⟨0x43800000⟩
    (td5.Finite ∧ 97 / 100 ≤ numerical32 td5 ∧ numerical32 td5 ≤ 105 / 100) ∧
    (upd.2.1.Finite ∧ |numerical32 upd.2.1| ≤ 10) ∧
    110 / 1000 ≤ numerical32 upd.2.1 -
      numerical32 (getB32 r5.head.wBias (otherFin2 t2).val) := by
  dsimp only
  have hBB5T2 : (getB32 r5.head.betaBias t2.val).Finite ∧
      numerical32 r2a2BetaBiasInitConst - 91 / 1000 ≤ numerical32 (getB32 r5.head.betaBias t2.val) ∧
      numerical32 (getB32 r5.head.betaBias t2.val) ≤ numerical32 r2a2BetaBiasMaxConst := by
    rcases fin2_eq_or_eq_other a2 t2 with hE | hE
    · rw [hE]; exact hSt5.bBiasA2
    · rw [hE, hSt5.bBiasO]; exact ⟨by decide, by linarith, cslu_bBias_max_bounds.1⟩
  have hBias5B := r2a2BiasScalarStep_from_one_bounds percW
    (getB32 r5.head.wBias t2.val) (getB32 r5.head.betaBias t2.val)
    (getB32 r5.head.hBias t2.val) (getB32 r5.head.vBias t2.val) Binary32.one
    q5T2 pr5.base.qVal (hWB5All t2).1 ((hWB5All t2).2.trans (by norm_num))
    hBB5T2.1 (by linarith [hBB5T2.2.1, cslu_bBias_init_val]) hBB5T2.2.2
    (Or.inr (Or.inl rfl)) hQ5T2Err.1 (by
      have h1 := abs_le.mp hQ5T2Err.2; have h2 := abs_le.mp (hWB5All t2).2
      rw [abs_le]; constructor <;> linarith)
    hSt5.prQErr.1 (by
      have h1 := abs_le.mp hSt5.prQErr.2
      rcases Bool.eq_false_or_eq_true hit with hH | hH
      · rw [hH] at h1; simp only [↓reduceIte] at h1
        rw [abs_le]; constructor <;> linarith
      · rw [hH] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [abs_le]; constructor <;> linarith)
    (dLo := -(91 / 1000)) (dHi := 3 / 10) (by norm_num) (by norm_num)
    (by linarith [hBB5T2.2.1])
    (by linarith [hBB5T2.2.2, cslu_bBias_init_val, cslu_bBias_max_bounds.2])
  have hTd5Bounds : let td5 := (admit32 (Binary32.one.add
        ((defaultGamma.mul q5T2).sub pr5.base.qVal))).project ⟨0x43800000⟩
      td5.Finite ∧ 97 / 100 ≤ numerical32 td5 ∧ numerical32 td5 ≤ 105 / 100 := by
    dsimp only
    have hE := abs_le.mp hBias5B.2.2.1
    rw [one32_val] at hE
    have hQ5 := abs_le.mp hQ5T2Err.2; have hQ4 := abs_le.mp hSt5.prQErr.2
    refine ⟨hBias5B.2.1, ?_, ?_⟩
    · rcases Bool.eq_false_or_eq_true hit with hH | hH
      · have hT2E : t2 = a2 := by rw [← hT2Hit, hH]; rfl
        have hW5 := hSt5.wBiasA2.2.1 hH
        rw [hT2E] at hQ5; rw [hH] at hQ4; simp only [↓reduceIte] at hQ4
        linarith
      · have hT2E : t2 = otherFin2 a2 := by rw [← hT2Hit, hH]; rfl
        rw [hT2E, hSt5.wBiasO, zero32_val, sub_zero] at hQ5
        rw [hH] at hQ4; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hQ4
        linarith
    · rcases Bool.eq_false_or_eq_true hit with hH | hH
      · have hT2E : t2 = a2 := by rw [← hT2Hit, hH]; rfl
        have hW5 := hSt5.wBiasA2.2.1 hH
        rw [hT2E] at hQ5; rw [hH] at hQ4; simp only [↓reduceIte] at hQ4
        linarith
      · have hT2E : t2 = otherFin2 a2 := by rw [← hT2Hit, hH]; rfl
        rw [hT2E, hSt5.wBiasO, zero32_val, sub_zero] at hQ5
        rw [hH] at hQ4; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hQ4
        linarith
  obtain ⟨eff, hEffLo, _, hEffHi, hWErr⟩ := hBias5B.2.2.2.2.2.2.2.2.2.2
  have hWE := abs_le.mp hWErr
  have hEL : (518 / 10000 : ℚ) ≤ eff := by
    have : (518 / 10000 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (-(91 / 1000) - 91 / 1000) / 4) ^ 4 -
        1 / 100000) (799 / 10000) := by norm_num
    linarith
  have hEH : eff ≤ 801 / 10000 := le_trans hEffHi (min_le_left _ _)
  refine ⟨hTd5Bounds, ⟨hBias5B.2.2.2.1, ?_⟩, ?_⟩
  · have h2 := abs_le.mp (hWB5All t2).2
    rw [abs_le]; constructor <;> nlinarith [hWE.1, hWE.2, hTd5Bounds.2.1, hTd5Bounds.2.2,
      hEL, hEH, h2.1, h2.2]
  · rcases Bool.eq_false_or_eq_true hit with hH | hH
    · have hT2E : t2 = a2 := by rw [← hT2Hit, hH]; rfl
      have hW5A := hSt5.wBiasA2.2.1 hH
      rw [hT2E, hSt5.wBiasO, zero32_val, sub_zero]; rw [hT2E] at hWE
      nlinarith [hWE.1, hTd5Bounds.2.1, hEL, hW5A.1]
    · have hT2E : t2 = otherFin2 a2 := by rw [← hT2Hit, hH]; rfl
      have hOT2E : otherFin2 t2 = a2 := by rw [hT2E, otherFin2_other]
      have hW5A := hSt5.wBiasA2.2.2 hH
      rw [hOT2E, hT2E, hSt5.wBiasO]; rw [hT2E, hSt5.wBiasO, zero32_val] at hWE
      nlinarith [hWE.1, hTd5Bounds.2.1, hEL, hW5A.2]

end AcornVerif.V2.CsluStreamPerceiving
