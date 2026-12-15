module

public import AcornVerif.V2.CsluZeroObsSeeds
public import AcornVerif.V2.CsluZeroObsPart1b
public import AcornVerif.V2.CsluZeroObsPart1c
public import AcornVerif.V2.CsluZeroObsPart3a

@[expose] public section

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

private theorem recLearn_zeroObs_slot_gp (td ji eVal : Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hJF : ji.Finite) (hJB : |numerical32 ji| ≤ 1 / 10)
    (hEF : eVal.Finite) (hE0 : 0 ≤ numerical32 eVal) (hEHi : numerical32 eVal ≤ 4) :
    let ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen ji).mul (Conversion.widen eVal)))
    let gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen td).mul (Conversion.widen ph)))
    ph.Finite ∧ gp.Finite ∧
    |numerical32 ph - numerical32 ji * numerical32 eVal| ≤ 1 / 5000000 ∧
    |numerical32 gp - numerical32 td * numerical32 ji * numerical32 eVal| ≤ 1 / 1000000 ∧
    (0 ≤ numerical32 td * numerical32 ji → 0 ≤ numerical32 gp) ∧
    (numerical32 td * numerical32 ji ≤ 0 → numerical32 gp ≤ 0) ∧
    |numerical32 gp| ≤ 1 := by
  have hM1 := binary64_mul_finite_error (Conversion.widen ji) (Conversion.widen eVal)
    (Conversion.widen_finite _ hJF) (Conversion.widen_finite _ hEF) (by
      rw [numerical_widen_exact _ hJF, numerical_widen_exact _ hEF, abs_mul, abs_of_nonneg hE0]
      nlinarith only [hJB, hE0, hEHi, abs_nonneg (numerical32 ji)])
  set ph64 := (Conversion.widen ji).mul (Conversion.widen eVal)
  have hPh64E : |numerical64 ph64 - numerical32 ji * numerical32 eVal| ≤ 1 / 10 ^ 10 := by
    have h1 := hM1.2
    rw [numerical_widen_exact _ hJF, numerical_widen_exact _ hEF] at h1
    exact h1.trans (by norm_num)
  have hPh64B : |numerical64 ph64| ≤ 1 / 2 := by
    have h1 := abs_le.mp hPh64E
    have hP : |numerical32 ji * numerical32 eVal| ≤ 4 / 10 := by
      rw [abs_mul, abs_of_nonneg hE0]
      nlinarith only [hJB, hE0, hEHi, abs_nonneg (numerical32 ji)]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hPh1 : |numerical64 ph64| ≤ 1 := hPh64B.trans (by norm_num)
  have hN1 := narrow_finite_and_error ph64 hM1.1 (B := 1) (by norm_num)
    (by simpa using cast_abs_le_real hPh1)
  have hU1 := ulp32_le_m23 (by simpa using cast_abs_le_real hPh1)
  set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow ph64)
  have hPhEq : ph = Conversion.narrow ph64 := admit32_of_finite _ hN1.1
  have hPhF : ph.Finite := by rw [hPhEq]; exact hN1.1
  have hPhE : |numerical32 ph - numerical32 ji * numerical32 eVal| ≤ 1 / 5000000 := by
    rw [hPhEq]; apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hN1.2; have h2 := abs_le.mp (cast_abs_le_real hPh64E); push_cast at h2
    norm_num at hU1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hU1, h2.1, h2.2]
  have hPhB : |numerical32 ph| ≤ 41 / 100 := by
    have h1 := abs_le.mp hPhE
    have hP : |numerical32 ji * numerical32 eVal| ≤ 4 / 10 := by
      rw [abs_mul, abs_of_nonneg hE0]
      nlinarith only [hJB, hE0, hEHi, abs_nonneg (numerical32 ji)]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hM2 := binary64_mul_finite_error (Conversion.widen td) (Conversion.widen ph)
    (Conversion.widen_finite _ hTdF) (Conversion.widen_finite _ hPhF) (by
      rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF, abs_mul]
      nlinarith only [hTdB, hPhB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)])
  set gp64 := (Conversion.widen td).mul (Conversion.widen ph)
  have hGp64E : |numerical64 gp64 - numerical32 td * numerical32 ph| ≤ 1 / 10 ^ 10 := by
    have h1 := hM2.2
    rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF] at h1
    exact h1.trans (by norm_num)
  have hGp64B : |numerical64 gp64| ≤ 1 := by
    have h1 := abs_le.mp hGp64E
    have hP : |numerical32 td * numerical32 ph| ≤ 82 / 100 := by
      rw [abs_mul]
      nlinarith only [hTdB, hPhB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hN2 := narrow_finite_and_error gp64 hM2.1 (B := 1) (by norm_num)
    (by simpa using cast_abs_le_real hGp64B)
  have hU2 := ulp32_le_m23 (by simpa using cast_abs_le_real hGp64B)
  set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow gp64)
  have hGpEq : gp = Conversion.narrow gp64 := admit32_of_finite _ hN2.1
  have hGpF : gp.Finite := by rw [hGpEq]; exact hN2.1
  have hGpE : |numerical32 gp - numerical32 td * numerical32 ji * numerical32 eVal| ≤
      1 / 1000000 := by
    rw [hGpEq]; apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hN2.2; have h2 := abs_le.mp (cast_abs_le_real hGp64E); push_cast at h2
    have h3 : |(numerical32 td : ℝ) * ((numerical32 ph : ℝ) -
        (numerical32 ji : ℝ) * (numerical32 eVal : ℝ))| ≤ 2 / 5000000 := by
      rw [abs_mul]; have ht := cast_abs_le_real hTdB; have hp := cast_abs_le_real hPhE
      push_cast at ht hp; nlinarith only [ht, hp, abs_nonneg (numerical32 td : ℝ)]
    have h3' := abs_le.mp h3
    have hId : (numerical32 td : ℝ) * (numerical32 ph : ℝ) -
        (numerical32 td : ℝ) * (numerical32 ji : ℝ) * (numerical32 eVal : ℝ) =
        (numerical32 td : ℝ) * ((numerical32 ph : ℝ) -
          (numerical32 ji : ℝ) * (numerical32 eVal : ℝ)) := by ring
    norm_num at hU2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hU2, h2.1, h2.2, h3'.1, h3'.2, hId]
  have hSignPh : (0 ≤ numerical32 ji → 0 ≤ numerical32 ph) ∧
      (numerical32 ji ≤ 0 → numerical32 ph ≤ 0) := by
    constructor
    · intro h0
      have hP0 : 0 ≤ numerical64 ph64 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hJF)
          (Conversion.widen_finite _ hEF) hM1.1]
        exact roundNearestEven_nonneg Format.binary64 (mul_nonneg
          (by rw [numerical_widen_exact _ hJF]; simpa using (Rat.cast_le (K := ℝ)).mpr h0)
          (by rw [numerical_widen_exact _ hEF]; simpa using (Rat.cast_le (K := ℝ)).mpr hE0))
      rw [hPhEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven ph64 hM1.1 hN1.1]
      exact roundNearestEven_nonneg Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hP0)
    · intro h0
      have hP0 : numerical64 ph64 ≤ 0 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hJF)
          (Conversion.widen_finite _ hEF) hM1.1]
        exact (roundNearestEven_mono Format.binary64 (mul_nonpos_of_nonpos_of_nonneg
          (by rw [numerical_widen_exact _ hJF]; simpa using (Rat.cast_le (K := ℝ)).mpr h0)
          (by rw [numerical_widen_exact _ hEF]
              simpa using (Rat.cast_le (K := ℝ)).mpr hE0))).trans_eq
          (roundNearestEven_zero Format.binary64)
      rw [hPhEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven ph64 hM1.1 hN1.1]
      exact (roundNearestEven_mono Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hP0)).trans_eq
        (roundNearestEven_zero Format.binary32)
  have hSignGp : (0 ≤ numerical32 td * numerical32 ji → 0 ≤ numerical32 gp) ∧
      (numerical32 td * numerical32 ji ≤ 0 → numerical32 gp ≤ 0) := by
    constructor
    · intro h0
      have hProd : 0 ≤ numerical32 td * numerical32 ph := by
        rcases le_total 0 (numerical32 td) with ht | ht
        · rcases le_total 0 (numerical32 ji) with hj | hj
          · exact mul_nonneg ht (hSignPh.1 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htPos : 0 < numerical32 td := lt_of_le_of_ne ht (Ne.symm ht0)
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htPos, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 hj) (hSignPh.1 (by linarith only [hj0]))
              rw [hP0, mul_zero]
        · rcases le_total (numerical32 ji) 0 with hj | hj
          · exact mul_nonneg_of_nonpos_of_nonpos ht (hSignPh.2 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htNeg : numerical32 td < 0 := lt_of_le_of_ne ht ht0
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htNeg, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 (by linarith only [hj0])) (hSignPh.1 hj)
              rw [hP0, mul_zero]
      have hG0 : 0 ≤ numerical64 gp64 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hTdF)
          (Conversion.widen_finite _ hPhF) hM2.1]
        exact roundNearestEven_nonneg Format.binary64 (by
          rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF]
          simpa using (Rat.cast_le (K := ℝ)).mpr hProd)
      rw [hGpEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven gp64 hM2.1 hN2.1]
      exact roundNearestEven_nonneg Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hG0)
    · intro h0
      have hProd : numerical32 td * numerical32 ph ≤ 0 := by
        rcases le_total 0 (numerical32 td) with ht | ht
        · rcases le_total (numerical32 ji) 0 with hj | hj
          · exact mul_nonpos_of_nonneg_of_nonpos ht (hSignPh.2 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htPos : 0 < numerical32 td := lt_of_le_of_ne ht (Ne.symm ht0)
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htPos, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 (by linarith only [hj0])) (hSignPh.1 hj)
              rw [hP0, mul_zero]
        · rcases le_total 0 (numerical32 ji) with hj | hj
          · exact mul_nonpos_of_nonpos_of_nonneg ht (hSignPh.1 hj)
          · by_cases ht0 : numerical32 td = 0
            · rw [ht0, zero_mul]
            · have htNeg : numerical32 td < 0 := lt_of_le_of_ne ht ht0
              have hj0 : numerical32 ji = 0 := by nlinarith only [h0, htNeg, hj]
              have hP0 : numerical32 ph = 0 :=
                le_antisymm (hSignPh.2 hj) (hSignPh.1 (by linarith only [hj0]))
              rw [hP0, mul_zero]
      have hG0 : numerical64 gp64 ≤ 0 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hTdF)
          (Conversion.widen_finite _ hPhF) hM2.1]
        exact (roundNearestEven_mono Format.binary64 (by
          rw [numerical_widen_exact _ hTdF, numerical_widen_exact _ hPhF]
          simpa using (Rat.cast_le (K := ℝ)).mpr hProd)).trans_eq
          (roundNearestEven_zero Format.binary64)
      rw [hGpEq]; apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, narrow_roundNearestEven gp64 hM2.1 hN2.1]
      exact (roundNearestEven_mono Format.binary32
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hG0)).trans_eq
        (roundNearestEven_zero Format.binary32)
  exact ⟨hPhF, hGpF, hPhE, hGpE, hSignGp.1, hSignGp.2, by
    have h1 := abs_le.mp hGpE
    have hP : |numerical32 td * numerical32 ji * numerical32 eVal| ≤ 8 / 10 := by
      have h12 : |numerical32 td| * |numerical32 ji| ≤ 2 / 10 := by
        nlinarith only [hTdB, hJB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ji)]
      rw [abs_mul, abs_mul, abs_of_nonneg hE0]
      nlinarith only [h12, hE0, hEHi,
        mul_nonneg (abs_nonneg (numerical32 td)) (abs_nonneg (numerical32 ji))]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]⟩

theorem recLearn_zeroObs_step_detail (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hBvSz : rec.params.bv.size = 16) (hBgSz : rec.params.bg.size = 16)
    (hVBgSz : rec.traces.vBg.size = 16) (hVBvSz : rec.traces.vBv.size = 16)
    (hVWgSz : rec.traces.vWg.size = 256) (hVWvSz : rec.traces.vWv.size = 256)
    (hEWgZ : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hEWvZ : ∀ idx, IsZero32 (getB32 rec.traces.eWv idx))
    (hVWgZ : ∀ idx, IsZero32 (getB32 rec.traces.vWg idx))
    (hVWvZ : ∀ idx, IsZero32 (getB32 rec.traces.vWv idx))
    (hJPOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jPrev i))
    (hJPB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ 1 / 10)
    (hEBgB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.eBg i).Finite ∧ |numerical32 (getB32 rec.traces.eBg i)| ≤ 2)
    (hEBvB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.eBv i) ∧
      numerical32 (getB32 rec.traces.eBv i) ≤ 4)
    (hVBvB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBv i) ∧
      numerical32 (getB32 rec.traces.vBv i) ≤ 1024)
    (hBvB : ∀ i, i < 16 → (getB32 rec.params.bv i).Finite ∧
      |numerical32 (getB32 rec.params.bv i)| ≤ 3)
    (hBgB : ∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      -55 / 10 ≤ numerical32 (getB32 rec.params.bg i) ∧
      numerical32 (getB32 rec.params.bg i) ≤ 35 / 10)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2) :
    let cfg := Acorn.Cslu.Config.forWire w
    let rec' := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val
    ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec'.params.bg i).Finite ∧
      |numerical32 (getB32 rec'.params.bg i) -
        numerical32 (getB32 rec.params.bg i)| ≤ 502 / 10000 ∧
      (getB32 rec'.params.bv i).Finite ∧
      |numerical32 (getB32 rec'.params.bv i) -
        numerical32 (getB32 rec.params.bv i)| ≤ 502 / 10000 ∧
      (getB32 rec'.traces.vBv i).Finite ∧
      0 ≤ numerical32 (getB32 rec'.traces.vBv i) ∧
      numerical32 (getB32 rec'.traces.vBv i) ≤ 1024 ∧
      (0 ≤ numerical32 td * numerical32 (getB32 jPrev i) →
        numerical32 (getB32 rec.params.bv i) ≤ numerical32 (getB32 rec'.params.bv i)) ∧
      (numerical32 td * numerical32 (getB32 jPrev i) ≤ 0 →
        numerical32 (getB32 rec'.params.bv i) ≤ numerical32 (getB32 rec.params.bv i)) ∧
      (let ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen (getB32 jPrev i)).mul (Conversion.widen (getB32 rec.traces.eBv i))))
       let gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen td).mul (Conversion.widen ph)))
       (numerical32 td ≠ 0 → 1 / 1000000 ≤ |numerical32 (getB32 jPrev i) *
           numerical32 (getB32 rec.traces.eBv i)| →
         gp.Finite ∧
         |numerical32 gp - numerical32 td * numerical32 (getB32 jPrev i) *
           numerical32 (getB32 rec.traces.eBv i)| ≤ 1 / 1000000 ∧
         getB32 rec'.traces.vBv i =
           Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg
             (getB32 rec.traces.vBv i) (abs32 gp)) ∧
         |numerical32 (getB32 rec'.params.bv i) - numerical32 (getB32 rec.params.bv i)| ≤
           |numerical32 (Acorn.Cslu.slotNormStep32 cfg gp (getB32 rec'.traces.vBv i))| +
             1 / 100000 ∧
         ((9 / 10 ≤ |numerical32 td| ∧
           (∀ j, j < 16 → j % 2 = 0 → |numerical32 (getB32 rec.traces.eBg j)| ≤ 1 / 10) ∧
           (∀ j, j < 16 → j % 2 = 0 → numerical32 (getB32 rec.traces.eBv j) ≤ 2)) →
           |numerical32 (getB32 rec'.params.bv i) - (numerical32 (getB32 rec.params.bv i) +
             numerical32 (Acorn.Cslu.slotNormStep32 cfg gp (getB32 rec'.traces.vBv i)))| ≤
             1 / 100000))) := by
  intro cfg rec' i hi hEv
  dsimp only [rec']
  unfold Acorn.Cslu.recLearnCosted
  rw [CostedWith.ite_val]
  by_cases hTdZ : (td == .zero) = true
  · rw [ite_eq_left hTdZ, CostedWith.op_val]
    have hTd0 : numerical32 td = 0 := by rw [beq_iff_eq.mp hTdZ, zero32_val]
    exact ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; norm_num,
      (hBvB i hi).1, by rw [sub_self, abs_zero]; norm_num,
      (hVBvB i hi hEv).1, (hVBvB i hi hEv).2.1, (hVBvB i hi hEv).2.2,
      fun _ => le_rfl, fun _ => le_rfl, fun hNz => absurd hTd0 hNz⟩
  · rw [ite_eq_right hTdZ, costedBind_val, CostedWith.ite_val]
    by_cases hHasJ : (Acorn.Cslu.anyNonZeroCosted jPrev cfg.memUnits).val = true
    · rw [ite_eq_left hHasJ]
      generalize hOutEq : (Acorn.Cslu.recLearnCoreCosted Acorn.Cslu.defaultCsluOps cfg rec
        jPrev td).val = rOut
      rw [AcornVerif.V2.CsluBridge.recLearnCoreCosted_val] at hOutEq
      dsimp only at hOutEq
      have hC1 : cfg.memUnits = 16 := rfl
      have hC3 : cfg.etaRec = Acorn.Cslu.defaultEtaRec := rfl
      have hCapEq : Acorn.Cslu.defaultCsluOps.capScale = Acorn.Cslu.capScale32 := rfl
      rw [hC1, hC3, hCapEq] at hOutEq
      generalize hBgRes : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = bgRes at hOutEq
      have hBgD := recLearnBiasVec_detail w td jPrev rec.traces.eBg rec.traces.vBg hVBgSz
        PortableTrig.zero64 zero64_finite (M := 0) le_rfl (by rw [zero64_val, abs_zero])
        hJPOdd (J := 1 / 10) (E := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hJPB hEBgB (by norm_num)
      rw [hBgRes] at hBgD
      generalize hBvRes : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBv rec.traces.vBv bgRes.2.2).val = bvRes at hOutEq
      have hBvD := recLearnBiasVec_detail w td jPrev rec.traces.eBv rec.traces.vBv hVBvSz
        bgRes.2.2 hBgD.2.1 (M := 1) (by norm_num) (hBgD.2.2.1.trans (by norm_num))
        hJPOdd (J := 1 / 10) (E := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hJPB (fun j hj hJEv => ⟨(hEBvB j hj hJEv).1,
          by rw [abs_of_nonneg (hEBvB j hj hJEv).2.1]; exact (hEBvB j hj hJEv).2.2⟩) (by norm_num)
      rw [hBvRes] at hBvD
      generalize hWgRes : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWg rec.traces.vWg bvRes.2.2).val = wgRes at hOutEq
      generalize hWvRes : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWv rec.traces.vWv wgRes.2.2).val = wvRes at hOutEq
      generalize hEffEq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        (wvRes.2.2.div (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)))) =
        eff at hOutEq
      generalize hScEq : Acorn.Cslu.capScale32 eff Acorn.Cslu.defaultEtaRec = sc at hOutEq
      have hEffFin : eff.Finite := by rw [← hEffEq]; exact admit32_finite _
      have hScP := capScale32_props eff Acorn.Cslu.defaultEtaRec
      rw [hScEq] at hScP
      have hSc01 : 0 ≤ numerical32 sc ∧ numerical32 sc ≤ 1 := by
        have hP2 := hScP.2.1 hEffFin (by decide) (by rw [defaultEtaRec_val]; norm_num)
        rcases le_or_gt (numerical32 eff) (numerical32 Acorn.Cslu.defaultEtaRec) with hLe | hGt
        · rw [show sc = Binary32.one from hP2.1 hLe, one32_val]; norm_num
        · exact ⟨(hP2.2 hGt).1, (hP2.2 hGt).2.1⟩
      have hBgAp := applyParamSlice_gateBias_bound w sc hScP.1 hSc01.1 hSc01.2
        rec.params.bg bgRes.2.1 hBgSz
        (fun j hj => ⟨(hBgB j hj).1, by linarith only [(hBgB j hj).2.1],
          (hBgB j hj).2.2.trans (by norm_num)⟩)
        (fun j hj => ⟨(hBgD.2.2.2 j hj).2.2.1, (hBgD.2.2.2 j hj).2.2.2⟩)
      have hBvAp := applyParamSlice_valBias_detail w sc hScP.1 hSc01.1 hSc01.2
        rec.params.bv bvRes.2.1
        hBvSz hBvB (fun j hj => ⟨(hBvD.2.2.2 j hj).2.2.1, (hBvD.2.2.2 j hj).2.2.2⟩)
      have hBgI := hBgAp i hi
      have hBvI := hBvAp i hi
      have hSlotI := hBvD.2.2.2 i hi
      have hAdJ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 jPrev i) =
          getB32 jPrev i := admit32_of_finite _ (hJPB i hi hEv).1
      have hAdE : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rec.traces.eBv i) =
          getB32 rec.traces.eBv i := admit32_of_finite _ (hEBvB i hi hEv).1
      have hAdTd : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td = td :=
        admit32_of_finite _ hTdF
      have hGP := recLearn_zeroObs_slot_gp td (getB32 jPrev i) (getB32 rec.traces.eBv i)
        hTdF hTdB (hJPB i hi hEv).1 (hJPB i hi hEv).2 (hEBvB i hi hEv).1 (hEBvB i hi hEv).2.1
        (hEBvB i hi hEv).2.2
      dsimp only at hGP
      set gpVal := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen td).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
          Acorn.Cslu.defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32 jPrev i)).mul
            (Conversion.widen (getB32 rec.traces.eBv i))))))))
      have hAbsGp := abs32_finite_and_val gpVal hGP.2.1
      have hOpsS : Acorn.Cslu.defaultCsluOps.slotScaleUpdate =
          Acorn.Cslu.slotScaleUpdate32 := rfl
      have hOpsN : Acorn.Cslu.defaultCsluOps.slotNormStep = Acorn.Cslu.slotNormStep32 := rfl
      set vNewVal := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg
        (getB32 rec.traces.vBv i) (abs32 gpVal))
      have hVNewP : vNewVal.Finite ∧ 0 ≤ numerical32 vNewVal ∧
          numerical32 vNewVal ≤ 1024 := by
        have hU := slotScaleUpdate32_universal cfg (getB32 rec.traces.vBv i) (abs32 gpVal)
          (by change defaultLambdaV.Finite; decide)
          (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
          (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
          (by change defaultEpsSlot.Finite; decide)
          (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
          (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
          (hVBvB i hi hEv).1 (hVBvB i hi hEv).2.1 (hVBvB i hi hEv).2.2
          hAbsGp.1 (by rw [hAbsGp.2]; exact abs_nonneg _)
          (by rw [hAbsGp.2]; exact hGP.2.2.2.2.2.2.trans (by norm_num))
        have hAd := admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg
          (getB32 rec.traces.vBv i) (abs32 gpVal))
        have hP := slotScaleUpdate32_props cfg (getB32 rec.traces.vBv i) (abs32 gpVal)
        refine ⟨hAd.1, hAd.2.1, ?_⟩
        dsimp only [vNewVal]
        rw [hAd.2.2.2 hP.1 hP.2.1]
        refine hU.2.1.trans (max_le (hVBvB i hi hEv).2.2 ?_)
        rw [hAbsGp.2]
        exact hGP.2.2.2.2.2.2.trans (by norm_num)
      have hVBvP : (getB32 bvRes.1 i).Finite ∧ 0 ≤ numerical32 (getB32 bvRes.1 i) ∧
          numerical32 (getB32 bvRes.1 i) ≤ 1024 := by
        rw [hSlotI.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
        rw [hOpsS, hAdJ, hAdE, hAdTd]
        split
        · exact hVBvB i hi hEv
        · exact hVNewP
      rw [← hOutEq]
      refine ⟨hBgI.1, hBgI.2.1, hBvI.1, hBvI.2.1, hVBvP.1, hVBvP.2.1, hVBvP.2.2, ?_, ?_, ?_⟩
      · intro hPos
        refine hBvI.2.2.1 ?_
        rw [hSlotI.2.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
        rw [hOpsN, hOpsS, hAdJ, hAdE, hAdTd]
        split
        · rw [zero32_val]
        · exact (slotNormStep32_sign w gpVal vNewVal hGP.2.1 hGP.2.2.2.2.2.2
            hVNewP.1 hVNewP.2.1 hVNewP.2.2).1 (hGP.2.2.2.2.1 hPos)
      · intro hNeg
        refine hBvI.2.2.2.1 ?_
        rw [hSlotI.2.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
        rw [hOpsN, hOpsS, hAdJ, hAdE, hAdTd]
        split
        · rw [zero32_val]
        · exact (slotNormStep32_sign w gpVal vNewVal hGP.2.1 hGP.2.2.2.2.2.2
            hVNewP.1 hVNewP.2.1 hVNewP.2.2).2 (hGP.2.2.2.2.2.1 hNeg)
      · intro _ hPhBig
        have hPhE := hGP.2.2.1
        have hPhNeZ : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (getB32 jPrev i)).mul
              (Conversion.widen (getB32 rec.traces.eBv i)))) == .zero) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hEq
          have hV : numerical32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
              ((Conversion.widen (getB32 jPrev i)).mul
                (Conversion.widen (getB32 rec.traces.eBv i))))) = 0 := by rw [hEq, zero32_val]
          rw [hV, zero_sub, abs_neg] at hPhE
          linarith only [hPhE, hPhBig]
        have hVBvEq : getB32 bvRes.1 i =
            Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg
              (getB32 rec.traces.vBv i) (abs32 gpVal)) := by
          rw [hSlotI.1]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
          rw [hOpsS, hAdJ, hAdE, hAdTd, ite_eq_right (by rw [hPhNeZ]; decide)]
        have hStpEq : getB32 bvRes.2.1 i =
            Acorn.Cslu.slotNormStep32 cfg gpVal (getB32 bvRes.1 i) := by
          rw [hSlotI.2.1, hVBvEq]; unfold Acorn.Cslu.slotStepUpdate; dsimp only
          rw [hOpsN, hOpsS, hAdJ, hAdE, hAdTd, ite_eq_right (by rw [hPhNeZ]; decide)]
        refine ⟨hGP.2.1, hGP.2.2.2.1, hVBvEq, by rw [← hStpEq]; exact hBvI.2.2.2.2.1,
          fun ⟨hTd9, hEBg10, hEBv2⟩ => ?_⟩
        have hScOne : sc = Binary32.one := by
          rw [← hScEq, ← hEffEq, ← hWvRes, ← hWgRes, ← hBvRes, ← hBgRes]
          exact recLearnCore_sc_eq_one w rec jPrev td
            hVBgSz hVBvSz hVWgSz hVWvSz hEWgZ hEWvZ hVWgZ hVWvZ hJPOdd hJPB
            (fun j hj hJEv => ⟨(hEBgB j hj hJEv).1, hEBg10 j hj hJEv⟩)
            (fun j hj hJEv => ⟨(hEBvB j hj hJEv).1,
              by rw [abs_of_nonneg (hEBvB j hj hJEv).2.1]; exact hEBv2 j hj hJEv⟩)
            hTdF hTd9 (hTdB.trans (by norm_num))
        have hAp1 := hBvI.2.2.2.2.2 hScOne
        rwa [hStpEq] at hAp1
    · rw [ite_eq_right hHasJ, CostedWith.op_val]
      refine ⟨(hBgB i hi).1, by rw [sub_self, abs_zero]; norm_num,
        (hBvB i hi).1, by rw [sub_self, abs_zero]; norm_num,
        (hVBvB i hi hEv).1, (hVBvB i hi hEv).2.1, (hVBvB i hi hEv).2.2,
        fun _ => le_rfl, fun _ => le_rfl, fun _ hPhBig => ?_⟩
      exfalso
      have hJNz : numerical32 (getB32 jPrev i) ≠ 0 := by
        intro h0; rw [h0, zero_mul, abs_zero] at hPhBig; norm_num at hPhBig
      exact hHasJ (anyNonZero_true_of_ne_zero jPrev ⟨i, hi, hJNz⟩)

theorem recLearn_zeroObs_odd_bg_eq (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hBgSz : rec.params.bg.size = 16) (hVBgSz : rec.traces.vBg.size = 16)
    (hJPOdd : ∀ j, j < 16 → j % 2 = 1 → IsZero32 (getB32 jPrev j))
    (hJPB : ∀ j, j < 16 → j % 2 = 0 →
      (getB32 jPrev j).Finite ∧ |numerical32 (getB32 jPrev j)| ≤ 1 / 10)
    (hEBgB : ∀ j, j < 16 → j % 2 = 0 →
      (getB32 rec.traces.eBg j).Finite ∧ |numerical32 (getB32 rec.traces.eBg j)| ≤ 2)
    (hBgB : ∀ j, j < 16 →
      (getB32 rec.params.bg j).Finite ∧ -6 ≤ numerical32 (getB32 rec.params.bg j) ∧
      numerical32 (getB32 rec.params.bg j) ≤ 4)
    (i : Nat) (hi : i < 16) (hOdd : i % 2 = 1)
    (hvBgOdd : IsZero32 (getB32 rec.traces.vBg i)) :
    numerical32 (getB32 (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec jPrev td).val.params.bg i) =
      numerical32 (getB32 rec.params.bg i) := by
  unfold Acorn.Cslu.recLearnCosted
  rw [CostedWith.ite_val]; split
  · rw [CostedWith.op_val]
  · rw [costedBind_val, CostedWith.ite_val]; split
    · rw [AcornVerif.V2.CsluBridge.recLearnCoreCosted_val]; dsimp only
      have hC1 : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
      have hC3 : (Acorn.Cslu.Config.forWire w).etaRec = Acorn.Cslu.defaultEtaRec := rfl
      have hCapEq : Acorn.Cslu.defaultCsluOps.capScale = Acorn.Cslu.capScale32 := rfl
      rw [hC1, hC3, hCapEq]
      have hBgD := recLearnBiasVec_detail w td jPrev rec.traces.eBg rec.traces.vBg hVBgSz
        PortableTrig.zero64 zero64_finite (M := 0) le_rfl (by rw [zero64_val, abs_zero])
        hJPOdd (J := 1 / 10) (E := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hJPB hEBgB (by norm_num)
      have hOddR : IsZero32 (getB32 (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg
          PortableTrig.zero64).val.2.1 i) := by
        rw [(hBgD.2.2.2 i hi).2.1]
        unfold Acorn.Cslu.slotStepUpdate; dsimp only
        have hPh0 : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 jPrev i))).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (getB32 rec.traces.eBg i)))))) :=
          narrow_of_isZero64 (mul64_zero_left
            (widen_of_isZero32 (isZero32_admit32 (hJPOdd i hi hOdd)))
            (Conversion.widen_finite _ (admit32_finite (getB32 rec.traces.eBg i))))
        split
        · exact isZero32_zero
        · set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 jPrev i))).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (getB32 rec.traces.eBg i)))))
          set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
              (Conversion.widen ph)))
          have hGp : IsZero32 gp :=
            narrow_of_isZero64 (mul64_zero_right
              (Conversion.widen_finite _ (admit32_finite _)) (widen_of_isZero32 hPh0))
          have hAg : abs32 gp = .zero := abs32_of_isZero32 hGp
          have hVNew : Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
              (Acorn.Cslu.Config.forWire w) (getB32 rec.traces.vBg i) (abs32 gp)) = .zero := by
            rw [hAg]
            change Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
              (Acorn.Cslu.Config.forWire w) (getB32 rec.traces.vBg i) .zero) = .zero
            have hLv : (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := rfl
            have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = Acorn.Cslu.defaultEpsSlot := rfl
            unfold Acorn.Cslu.slotScaleUpdate32; dsimp only; rw [hLv, hEps]
            rcases isZero32_cases hvBgOdd with h | h <;> rw [h] <;> decide
          have hOpsN : Acorn.Cslu.defaultCsluOps.slotNormStep = Acorn.Cslu.slotNormStep32 := rfl
          rw [hOpsN, hVNew]
          have hAr : (Acorn.Cslu.Config.forWire w).alphaRec = Acorn.Cslu.defaultAlphaRec := rfl
          have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = Acorn.Cslu.defaultEpsSlot := rfl
          rcases isZero32_cases hGp with h | h
          · rw [h]; unfold Acorn.Cslu.slotNormStep32; dsimp only; rw [hAr, hEps]
            have hZ : admit32 ((admitNonneg32 Acorn.Cslu.defaultAlphaRec).mul
                ((Conversion.narrow ((Conversion.widen (admit32 .zero)).div
                  ((Conversion.widen (admitNonneg32 .zero)).add
                    (Conversion.widen (admitNonneg32 Acorn.Cslu.defaultEpsSlot))))).saturate
                  Binary32.one.negate Binary32.one)) = .zero := by decide
            rw [hZ]; exact isZero32_zero
          · rw [h]; unfold Acorn.Cslu.slotNormStep32; dsimp only; rw [hAr, hEps]
            have hZ : admit32 ((admitNonneg32 Acorn.Cslu.defaultAlphaRec).mul
                ((Conversion.narrow ((Conversion.widen (admit32 ⟨0x80000000⟩)).div
                  ((Conversion.widen (admitNonneg32 .zero)).add
                    (Conversion.widen (admitNonneg32 Acorn.Cslu.defaultEpsSlot))))).saturate
                  Binary32.one.negate Binary32.one)) = ⟨0x80000000⟩ := by decide
            rw [hZ]; exact ⟨by decide, by decide⟩
      set eff := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
          td jPrev rec.traces.eWv rec.traces.vWv
          (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
            td jPrev rec.traces.eWg rec.traces.vWg
            (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBv rec.traces.vBv
              (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
                (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg
                PortableTrig.zero64).val.2.2).val.2.2).val.2.2).val.2.2.div
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))
      set sc := Acorn.Cslu.capScale32 eff Acorn.Cslu.defaultEtaRec
      have hScP := capScale32_props eff Acorn.Cslu.defaultEtaRec
      have hSc01 : 0 ≤ numerical32 sc ∧ numerical32 sc ≤ 1 := by
        have hP2 := hScP.2.1 (admit32_finite _) (by decide) (by rw [defaultEtaRec_val]; norm_num)
        rcases le_or_gt (numerical32 eff) (numerical32 Acorn.Cslu.defaultEtaRec) with hLe | hGt
        · rw [show sc = Binary32.one from hP2.1 hLe, one32_val]; norm_num
        · exact ⟨(hP2.2 hGt).1, (hP2.2 hGt).2.1⟩
      have hBgAp := applyParamSlice_gateBias_bound w sc hScP.1 hSc01.1 hSc01.2
        rec.params.bg _ hBgSz hBgB
        (fun j hj => ⟨(hBgD.2.2.2 j hj).2.2.1, (hBgD.2.2.2 j hj).2.2.2⟩)
      exact (hBgAp i hi).2.2 hOddR
    · rw [CostedWith.op_val]

end AcornVerif.V2.CsluZeroObs
