module

public import AcornVerif.V2.CsluPerceivingStepsPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluZeroObs

theorem perc_step2_gateB_active (seed : UInt64) (a0 : Fin 2) (rPos : Bool) (u : Nat)
    (hu : u = 38 ∨ u = 51 ∨ u = 41 ∨ u = 54) (td2 gOld vOld gNew vNew : Binary32)
    (hTdF : td2.Finite) (hTdLo : 994 / 1000 ≤ rSign rPos * numerical32 td2)
    (hTdHi : rSign rPos * numerical32 td2 ≤ 1001 / 1000)
    (_hGOldF : gOld.Finite) (hGOldB : |numerical32 gOld| ≤ 1 / 100)
    (hVOldF : vOld.Finite) (hVOld0 : 0 ≤ numerical32 vOld) (hVOld1 : numerical32 vOld ≤ 1)
    (hOldSpec :
      let w0 := getB32 (percInit seed).head.wNl (a0.val * 64 + u)
      let st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        (if rPos then Binary32.one else perceivingNegOne32) w0 cPos32 .zero spLrConst .zero true
      |numerical32 gOld - numerical32 st1.2.1| ≤ 1 / 1000000 ∧ vOld = st1.2.2)
    (_hGNewF : gNew.Finite)
    (hGNewSpec :
      let w1 := getB32 (percInit seed).head.wNl ((otherFin2 a0).val * 64 + u)
      let p2 : Binary32 := if u = 38 ∨ u = 51 then cNeg32 else cPos32
      let st2 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        td2 w1 p2 .zero spLrConst vOld true
      (w1 = .zero → gNew = gOld ∧ vNew = vOld) ∧
      (w1 ≠ .zero →
        |numerical32 gNew - (numerical32 gOld + numerical32 st2.2.1)| ≤ 1 / 1000000 ∧
        vNew = st2.2.2)) :
    |numerical32 gNew| ≤ 2 / 100 ∧
    ((u = 38 ∨ u = 51) →
      -(2 / 100000) ≤ rSign rPos * percWNl0 seed a0 u * numerical32 gNew) ∧
    ((u = 41 ∨ u = 54) → |numerical32 gNew| ≤ 19 / 10000) ∧
    vNew.Finite ∧ 0 ≤ numerical32 vNew ∧ numerical32 vNew ≤ 1024 := by
  dsimp only at hOldSpec hGNewSpec
  have hI := cslu_init_perc_props seed
  have hu1 : 32 ≤ u := by omega
  have hu2 : u < 64 := by omega
  set w0 := getB32 (percInit seed).head.wNl (a0.val * 64 + u)
  set w1 := getB32 (percInit seed).head.wNl ((otherFin2 a0).val * 64 + u)
  have hWProps : w0.Finite ∧ w1.Finite ∧ |numerical32 w0| ≤ 620 / 10000 ∧
      |numerical32 w1| ≤ 620 / 10000 ∧ |numerical32 w0 + numerical32 w1| ≤ 1 / 100000 := by
    have hP := hI.wNlP1 u hu1 hu2
    dsimp only [w0, w1]
    rcases a0 with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · have hO : (otherFin2 ⟨0, by decide⟩).val = 1 := rfl
      rw [hO]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
    · have hO : (otherFin2 ⟨1, by decide⟩).val = 0 := rfl
      rw [hO]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact ⟨hP.2.1, hP.1, hP.2.2.2.1, hP.2.2.1, by rw [add_comm]; exact hP.2.2.2.2⟩
  have hTdAbs : |numerical32 td2| ≤ 101 / 100 := by
    have h1 : |rSign rPos * numerical32 td2| = |numerical32 td2| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_of_nonneg (by linarith only [hTdLo])]; linarith only [hTdHi]
  have hLvB : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).lv.Finite ∧
      0 ≤ numerical32 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).lv ∧
      numerical32 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).lv ≤ 1 / 4 := by
    have hV : numerical32 defaultLambdaV = 10737418 / 1073741824 := by
      change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) = 10737418 / 1073741824; norm_num
    change defaultLambdaV.Finite ∧ 0 ≤ numerical32 defaultLambdaV ∧
      numerical32 defaultLambdaV ≤ 1 / 4
    exact ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩
  have hEpsC : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).epsSlot.Finite ∧
      1 / 100000 ≤ numerical32 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).epsSlot ∧
      numerical32 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).epsSlot ≤ 1 := by
    change Acorn.Cslu.defaultEpsSlot.Finite ∧
      1 / 100000 ≤ numerical32 Acorn.Cslu.defaultEpsSlot ∧
      numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1
    exact ⟨by decide, by rw [defaultEpsSlot_val]; norm_num, by rw [defaultEpsSlot_val]; norm_num⟩
  by_cases hW1Z : w1 = .zero
  · have hEq := hGNewSpec.1 hW1Z
    have hW0Tiny : |numerical32 w0| ≤ 1 / 100000 := by
      have h1 := hWProps.2.2.2.2; rw [hW1Z, b32_zero_num, add_zero] at h1; exact h1
    rw [hEq.1, hEq.2]
    refine ⟨hGOldB.trans (by norm_num), fun _ => ?_, fun _ => ?_,
      hVOldF, hVOld0, hVOld1.trans (by norm_num)⟩
    · have hA : |rSign rPos * numerical32 w0 * numerical32 gOld| ≤ 1 / 10000000 := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        exact (mul_le_mul hW0Tiny hGOldB (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have := (abs_le.mp hA).1
      change -(2 / 100000) ≤ rSign rPos * numerical32 w0 * numerical32 gOld
      linarith only [this]
    · set rew1 : Binary32 := if rPos then Binary32.one else perceivingNegOne32
      have hB1 := bankUnitSteps_pool1_active_qZero rew1 w0 cPos32 .zero
        (by cases rPos <;> [exact b32_negOne_fin; exact b32_one_fin])
        (by cases rPos <;> [simp [rew1, b32_negOne_num]; simp [rew1, b32_one_num]] <;> norm_num)
        hWProps.1 (hWProps.2.2.1.trans (by norm_num)) (Or.inl rfl)
        b32_zero_fin (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
      dsimp only at hB1
      have hTd1Abs : |numerical32 rew1| = 1 := by
        cases rPos <;> simp [rew1, b32_negOne_num, b32_one_num]
      set gq1 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (rew1.mul w0)).mul
          (Portable.tanh cPos32))
      set st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        rew1 w0 cPos32 .zero spLrConst .zero true
      have hGQ1B : |numerical32 gq1| ≤ 8 / 1000000 := by
        have h1 := hB1.2.2.2.2.2.2.1
        have hTC := percTanhC_bounds
        have hP : |numerical32 rew1 * numerical32 w0 * numerical32 (Portable.tanh cPos32)| ≤
            7 / 1000000 := by
          rw [abs_mul, abs_mul, hTd1Abs, one_mul]
          have hT : |numerical32 (Portable.tanh cPos32)| ≤ 643 / 1000 := by
            change |percTanhC| ≤ 643 / 1000
            rw [abs_of_nonneg (by linarith only [hTC.2.1])]; exact hTC.2.2
          exact (mul_le_mul hW0Tiny hT (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have h1' := abs_le.mp h1; have hP' := abs_le.mp hP
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, hP'.1, hP'.2]
      have hV1Ge : |numerical32 gq1| ≤ numerical32 st1.2.2 := by
        have hAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) .zero (abs32 gq1))
        have hScP := slotScaleUpdate32_props
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) .zero (abs32 gq1)
        have hAg := abs32_finite_and_val gq1 hB1.2.2.2.2.1
        have hScU := slotScaleUpdate32_universal
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) .zero (abs32 gq1)
          hLvB.1 hLvB.2.1 hLvB.2.2 hEpsC.1 hEpsC.2.1 hEpsC.2.2
          b32_zero_fin (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
          hAg.1 (by rw [hAg.2]; exact abs_nonneg _)
          (by rw [hAg.2]; exact hB1.2.2.2.2.2.1.trans (by norm_num))
        rw [hB1.2.2.2.1, hAd.2.2.2 hScP.1 hScP.2.1, ← hAg.2]; exact hScU.1
      have hR1 := hB1.2.2.2.2.2.2.2.2.2 hV1Ge
      have hEpsV := defaultEpsSlot_val
      have hSpV := spLrConst_num
      have hDenPos : 0 < numerical32 st1.2.2 + numerical32 Acorn.Cslu.defaultEpsSlot := by
        rw [hEpsV]; linarith only [hV1Ge, abs_nonneg (numerical32 gq1)]
      have hTerm : |numerical32 spLrConst * (numerical32 gq1 /
          (numerical32 st1.2.2 + numerical32 Acorn.Cslu.defaultEpsSlot))| ≤ 10 / 10000 := by
        rw [abs_mul, abs_div, hSpV,
          abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 10066330 / 1073741824),
          abs_of_pos hDenPos]
        have hFrac : |numerical32 gq1| /
            (numerical32 st1.2.2 + numerical32 Acorn.Cslu.defaultEpsSlot) ≤ 1 / 10 := by
          rw [div_le_iff₀ hDenPos, hEpsV]
          linarith only [hGQ1B, hV1Ge, abs_nonneg (numerical32 gq1)]
        nlinarith only [hFrac]
      have h1 := abs_le.mp hOldSpec.1; have h2' := abs_le.mp hR1; have h3 := abs_le.mp hTerm
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]
  · have hEq := hGNewSpec.2 hW1Z
    have hCan := bankUnitSteps_pool1_t12_cancel rPos td2 w0 w1 hTdF (by linarith only [hTdLo]) hTdHi
      hWProps.1 (hWProps.2.2.1.trans (by norm_num))
      hWProps.2.1 (hWProps.2.2.2.1.trans (by norm_num)) hWProps.2.2.2.2
    dsimp only at hCan
    set p2 : Binary32 := if u = 38 ∨ u = 51 then cNeg32 else cPos32
    have hP2C : p2 = cPos32 ∨ p2 = cNeg32 := by
      dsimp only [p2]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hB2 := bankUnitSteps_pool1_active_qZero td2 w1 p2 vOld hTdF hTdAbs
      hWProps.2.1 (hWProps.2.2.2.1.trans (by norm_num)) hP2C hVOldF hVOld0 hVOld1
    dsimp only at hB2
    set gq2 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (td2.mul w1)).mul (Portable.tanh p2))
    have hVNewF : vNew.Finite ∧ 0 ≤ numerical32 vNew ∧ numerical32 vNew ≤ 1024 := by
      have hAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vOld (abs32 gq2))
      have hScP := slotScaleUpdate32_props
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vOld (abs32 gq2)
      have hAg := abs32_finite_and_val gq2 hB2.2.2.2.2.1
      have hScU := slotScaleUpdate32_universal
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) vOld (abs32 gq2)
        hLvB.1 hLvB.2.1 hLvB.2.2 hEpsC.1 hEpsC.2.1 hEpsC.2.2 hVOldF hVOld0
        (hVOld1.trans (by norm_num))
        hAg.1 (by rw [hAg.2]; exact abs_nonneg _)
        (by rw [hAg.2]; exact hB2.2.2.2.2.2.1.trans (by norm_num))
      rw [hEq.2, hB2.2.2.2.1]
      refine ⟨hAd.1, hAd.2.1, ?_⟩
      rw [hAd.2.2.2 hScP.1 hScP.2.1]
      exact hScU.2.1.trans (max_le (hVOld1.trans (by norm_num))
        (by rw [hAg.2]; exact hB2.2.2.2.2.2.1.trans (by norm_num)))
    have hGNewB : |numerical32 gNew| ≤ 2 / 100 := by
      have h1 := abs_le.mp hEq.1; have h2' := abs_le.mp hGOldB; have h3 := abs_le.mp hB2.2.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]
    refine ⟨hGNewB, fun hCue => ?_, fun hMask => ?_, hVNewF.1, hVNewF.2.1, hVNewF.2.2⟩
    · have hP2E : p2 = cNeg32 := by dsimp only [p2]; rw [ite_eq_left hCue]
      set st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        (if rPos then Binary32.one else perceivingNegOne32) w0 cPos32 .zero spLrConst .zero true
      set st2c := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        td2 w1 cNeg32 .zero spLrConst st1.2.2 true
      have hDiff : |numerical32 gNew - (numerical32 st1.2.1 + numerical32 st2c.2.1)| ≤
          2 / 1000000 := by
        have h1 := abs_le.mp hEq.1; have h2' := abs_le.mp hOldSpec.1
        rw [hOldSpec.2, hP2E] at h1
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]
      have hMul : |rSign rPos * numerical32 w0 *
          (numerical32 gNew - (numerical32 st1.2.1 + numerical32 st2c.2.1))| ≤ 1 / 100000 := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        exact (mul_le_mul hWProps.2.2.1 hDiff (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hM := (abs_le.mp hMul).1
      change -(2 / 100000) ≤ rSign rPos * numerical32 w0 * numerical32 gNew
      linarith only [hCan.2.1, hM]
    · have hNC : ¬ (u = 38 ∨ u = 51) := by omega
      have hP2E : p2 = cPos32 := by dsimp only [p2]; rw [ite_eq_right hNC]
      have h1 := abs_le.mp hEq.1; have h2' := abs_le.mp hOldSpec.1
      rw [hOldSpec.2, hP2E] at h1
      have h3 := abs_le.mp hCan.2.2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]


end AcornVerif.V2.CsluPerceivingSteps
