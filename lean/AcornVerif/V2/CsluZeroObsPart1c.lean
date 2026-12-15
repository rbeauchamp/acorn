module

public import AcornVerif.V2.CsluBridgePart1c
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

theorem applyParamSlice_valBias_detail (w : WireInterface) (sc : Binary32)
    (hScF : sc.Finite) (hSc0 : 0 ≤ numerical32 sc) (hSc1 : numerical32 sc ≤ 1)
    (th rs : Array Binary32) (hThSz : th.size = 16)
    (hThB : ∀ i, i < 16 → (getB32 th i).Finite ∧ |numerical32 (getB32 th i)| ≤ 3)
    (hRsB : ∀ i, i < 16 →
      (getB32 rs i).Finite ∧ |numerical32 (getB32 rs i)| ≤ 501 / 10000) :
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) .valBias sc 16 th rs).val
    ∀ i, i < 16 →
      (getB32 out i).Finite ∧
      |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤ 502 / 10000 ∧
      (0 ≤ numerical32 (getB32 rs i) →
        numerical32 (getB32 th i) ≤ numerical32 (getB32 out i)) ∧
      (numerical32 (getB32 rs i) ≤ 0 →
        numerical32 (getB32 out i) ≤ numerical32 (getB32 th i)) ∧
      |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤
        |numerical32 (getB32 rs i)| + 1 / 100000 ∧
      (sc = Binary32.one →
        |numerical32 (getB32 out i) - (numerical32 (getB32 th i) + numerical32 (getB32 rs i))| ≤
          1 / 100000) := by
  have hStep := applyParamSlice_step_bound w .valBias sc 16 th rs (501 / 10000) 3
    hScF hSc0 hSc1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hRsB hThB (by rw [hThSz])
  have hAdSc : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc = sc :=
    admit32_of_finite sc hScF
  have hOneCell : ∀ (old r : Binary32),
      old.Finite → |numerical32 old| ≤ 3 → r.Finite → |numerical32 r| ≤ 501 / 10000 →
      let cur := Conversion.widen (admit32 old)
      let upd := Conversion.narrow
        (cur.add ((Conversion.widen sc).mul (Conversion.widen (admit32 r))))
      let nw := Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .valBias upd
      (0 ≤ numerical32 r → numerical32 old ≤ numerical32 nw) ∧
      (numerical32 r ≤ 0 → numerical32 nw ≤ numerical32 old) ∧
      |numerical32 nw - numerical32 old| ≤ |numerical32 r| + 1 / 100000 ∧
      (sc = Binary32.one →
        |numerical32 nw - (numerical32 old + numerical32 r)| ≤ 1 / 100000) := by
    intro old r hOF hOB hRF hRB
    dsimp only
    rw [admit32_of_finite old hOF, admit32_of_finite r hRF]
    set cur := Conversion.widen old
    set sc64 := Conversion.widen sc
    set r64 := Conversion.widen r
    have hCurF := Conversion.widen_finite old hOF
    have hSc64F := Conversion.widen_finite sc hScF
    have hR64F := Conversion.widen_finite r hRF
    have hCurV := numerical_widen_exact old hOF
    have hSc64V := numerical_widen_exact sc hScF
    have hR64V := numerical_widen_exact r hRF
    have hM := binary64_mul_finite_error sc64 r64 hSc64F hR64F (by
      rw [hSc64V, hR64V, abs_mul, abs_of_nonneg hSc0]; nlinarith)
    set prod := sc64.mul r64
    have hProdAbs : |numerical64 prod| ≤ 6 / 100 := by
      have hE := abs_le.mp hM.2; rw [hSc64V, hR64V] at hE
      have hP : |numerical32 sc * numerical32 r| ≤ 501 / 10000 := by
        rw [abs_mul, abs_of_nonneg hSc0]; nlinarith
      have hP' := abs_le.mp hP
      rw [abs_le]; constructor <;> linarith
    have hA := binary64_add_finite_error cur prod hCurF hM.1 (by
      rw [hCurV]; have := abs_le.mp hOB; have := abs_le.mp hProdAbs
      rw [abs_le]; constructor <;> linarith)
    set sum64 := cur.add prod
    have hSumAbs : |numerical64 sum64| ≤ 31 / 10 := by
      have hE := abs_le.mp hA.2; rw [hCurV] at hE
      have h1 := abs_le.mp hOB; have h2 := abs_le.mp hProdAbs
      have hB : |numerical32 old + numerical64 prod| ≤ 306 / 100 := by
        rw [abs_le]; constructor <;> linarith
      have hB' := abs_le.mp hB
      rw [abs_le]; constructor <;> linarith
    have hN := narrow_finite_and_error sum64 hA.1 (B := 4) (by norm_num) (by
      have := cast_abs_le_real hSumAbs; push_cast at this; linarith)
    have hUlp : ulp Format.binary32 (numerical64 sum64 : ℝ) ≤ (2 : ℝ) ^ (-21 : Int) := by
      have hB4 : |(numerical64 sum64 : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
        have h1 := cast_abs_le_real hSumAbs; norm_num at h1 ⊢; linarith only [h1]
      exact ulp32_le_of_abs_le_zpow (k := 2) (by norm_num) hB4
    norm_num at hUlp
    have hNarAbs : |numerical32 (Conversion.narrow sum64)| ≤ 4 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp hN.2
      have h2 := abs_le.mp (cast_abs_le_real hSumAbs); push_cast at h2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hUlp, h2.1, h2.2]
    have hClamp := clampParam32_exact w .valBias (Conversion.narrow sum64)
    have hClampEq : numerical32 (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .valBias
        (Conversion.narrow sum64)) = numerical32 (Conversion.narrow sum64) := by
      have hB := abs_le.mp hNarAbs
      have hLoV : numerical32 ((Acorn.Cslu.Config.forWire w).paramLo32 .valBias) = -4 := by
        change numerical32 defaultBvBound.negate = -4
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
      have hHiV : numerical32 ((Acorn.Cslu.Config.forWire w).paramHi32 .valBias) = 4 :=
        defaultBvBound_val
      rw [hClamp.2.2.2.2.2 hN.1 (by rw [hLoV]; exact hB.1) (by rw [hHiV]; exact hB.2)]
    rw [hClampEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr0
      have hP0 : 0 ≤ numerical64 prod := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven sc64 r64 hSc64F hR64F hM.1]
        exact roundNearestEven_nonneg Format.binary64 (mul_nonneg
          (by rw [hSc64V]; exact_mod_cast hSc0) (by rw [hR64V]; exact_mod_cast hr0))
      have hSGe : numerical32 old ≤ numerical64 sum64 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [binary64_add_roundNearestEven cur prod hCurF hM.1 hA.1, ← hCurV]
        have h1 : (numerical64 cur : ℝ) ≤
            (numerical64 cur : ℝ) + (numerical64 prod : ℝ) := by
          have : (0 : ℝ) ≤ (numerical64 prod : ℝ) := by exact_mod_cast hP0
          linarith
        exact (roundNearestEven_exact64 cur hCurF).symm.trans_le
          (roundNearestEven_mono Format.binary64 h1)
      apply (Rat.cast_le (K := ℝ)).mp
      rw [narrow_roundNearestEven sum64 hA.1 hN.1]
      have hM3 := roundNearestEven_mono Format.binary32 (by exact_mod_cast hSGe :
        (numerical32 old : ℝ) ≤ (numerical64 sum64 : ℝ))
      rwa [roundNearestEven_exact32 old hOF] at hM3
    · intro hr0
      have hP0 : numerical64 prod ≤ 0 := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_mul_roundNearestEven sc64 r64 hSc64F hR64F hM.1]
        exact (roundNearestEven_mono Format.binary64 (mul_nonpos_of_nonneg_of_nonpos
          (by rw [hSc64V]; exact_mod_cast hSc0) (by rw [hR64V]; exact_mod_cast hr0))).trans_eq
          (roundNearestEven_zero Format.binary64)
      have hSLe : numerical64 sum64 ≤ numerical32 old := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [binary64_add_roundNearestEven cur prod hCurF hM.1 hA.1, ← hCurV]
        have h1 : (numerical64 cur : ℝ) + (numerical64 prod : ℝ) ≤
            (numerical64 cur : ℝ) := by
          have : (numerical64 prod : ℝ) ≤ 0 := by exact_mod_cast hP0
          linarith
        exact (roundNearestEven_mono Format.binary64 h1).trans_eq
          (roundNearestEven_exact64 cur hCurF)
      apply (Rat.cast_le (K := ℝ)).mp
      rw [narrow_roundNearestEven sum64 hA.1 hN.1]
      have hM3 := roundNearestEven_mono Format.binary32 (by exact_mod_cast hSLe :
        (numerical64 sum64 : ℝ) ≤ (numerical32 old : ℝ))
      rwa [roundNearestEven_exact32 old hOF] at hM3
    · have hProdLe : |numerical64 prod| ≤ |numerical32 r| + 1 / 10000000 := by
        have hE := abs_le.mp hM.2; rw [hSc64V, hR64V] at hE
        have hP : |numerical32 sc * numerical32 r| ≤ |numerical32 r| := by
          rw [abs_mul, abs_of_nonneg hSc0]
          nlinarith only [hSc1, abs_nonneg (numerical32 r)]
        have hP' := abs_le.mp hP
        rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2]
      have hSumDiff : |numerical64 sum64 - numerical32 old| ≤ |numerical32 r| + 2 / 10000000 := by
        have hE := abs_le.mp hA.2; rw [hCurV] at hE
        have hP := abs_le.mp hProdLe
        rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP.1, hP.2]
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp hN.2
      have h2 := abs_le.mp (cast_abs_le_real hSumDiff); push_cast at h2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hUlp, h2.1, h2.2]
    · intro hScOne
      subst hScOne
      have hME := abs_le.mp hM.2; rw [hSc64V, one32_val, one_mul, hR64V] at hME
      have hAE := abs_le.mp hA.2; rw [hCurV] at hAE
      have hNE := abs_le.mp hN.2
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 : |(numerical64 prod : ℝ) - (numerical32 r : ℝ)| ≤ 1 / 10000000 := by
        have hQ : |numerical64 prod - numerical32 r| ≤ 1 / 10000000 := by
          rw [hSc64V, one32_val, one_mul, hR64V] at hM; exact hM.2.trans (by norm_num)
        simpa using cast_abs_le_real hQ
      have h2 : |(numerical64 sum64 : ℝ) -
          ((numerical32 old : ℝ) + (numerical64 prod : ℝ))| ≤ 1 / 10000000 := by
        have hQ : |numerical64 sum64 - (numerical32 old + numerical64 prod)| ≤ 1 / 10000000 := by
          rw [hCurV] at hA; exact hA.2.trans (by norm_num)
        simpa using cast_abs_le_real hQ
      have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
      rw [abs_le]; constructor <;> linarith only [hNE.1, hNE.2, hUlp, h1'.1, h1'.2, h2'.1, h2'.2]
  have hLoop : ∀ rem start (arr : Array Binary32), start + rem = 16 → arr.size = 16 →
      (∀ i, start ≤ i → i < 16 → getB32 arr i = getB32 th i) →
      (∀ i, i < start →
        (0 ≤ numerical32 (getB32 rs i) →
          numerical32 (getB32 th i) ≤ numerical32 (getB32 arr i)) ∧
        (numerical32 (getB32 rs i) ≤ 0 →
          numerical32 (getB32 arr i) ≤ numerical32 (getB32 th i)) ∧
        |numerical32 (getB32 arr i) - numerical32 (getB32 th i)| ≤
          |numerical32 (getB32 rs i)| + 1 / 100000 ∧
        (sc = Binary32.one →
          |numerical32 (getB32 arr i) - (numerical32 (getB32 th i) + numerical32 (getB32 rs i))| ≤
            1 / 100000)) →
      let out := (foldNatRecCosted rem start arr fun arr idx =>
        let r := getB32 rs idx
        let next :=
          if r == .zero then arr
          else
            let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 arr idx))
            let upd := Conversion.narrow (cur.add ((Conversion.widen sc).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
            setB32 arr idx (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .valBias upd)
        CostedWith.op .sparseBackprop next).val
      ∀ i, i < 16 →
        (0 ≤ numerical32 (getB32 rs i) →
          numerical32 (getB32 th i) ≤ numerical32 (getB32 out i)) ∧
        (numerical32 (getB32 rs i) ≤ 0 →
          numerical32 (getB32 out i) ≤ numerical32 (getB32 th i)) ∧
        |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤
          |numerical32 (getB32 rs i)| + 1 / 100000 ∧
        (sc = Binary32.one →
          |numerical32 (getB32 out i) - (numerical32 (getB32 th i) + numerical32 (getB32 rs i))| ≤
            1 / 100000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum _ _ hPre; dsimp only; intro i hi
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hPre i (by omega)
    | succ rem ih =>
      intro start arr hSum hSz hTail hPre; dsimp only; intro i hi
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      by_cases hZ : (getB32 rs start == .zero) = true
      · rw [ite_eq_left hZ]
        have hR0 : getB32 rs start = .zero := beq_iff_eq.mp hZ
        refine ih (start + 1) arr (by omega) hSz
          (fun j hj1 hj2 => hTail j (by omega) hj2) (fun j hj => ?_) i hi
        by_cases hJ : j < start
        · exact hPre j hJ
        · have hEq : j = start := by omega
          subst hEq
          rw [hTail j le_rfl (by omega), hR0, zero32_val, add_zero, sub_self, abs_zero]
          exact ⟨fun _ => le_rfl, fun _ => le_rfl, by norm_num, fun _ => by norm_num⟩
      · rw [ite_eq_right hZ]
        have hStLt : start < 16 := by omega
        have hOldEq : getB32 arr start = getB32 th start := hTail start le_rfl hStLt
        have hCell := hOneCell (getB32 th start) (getB32 rs start) (hThB start hStLt).1
          (hThB start hStLt).2 (hRsB start hStLt).1 (hRsB start hStLt).2
        refine ih (start + 1) _ (by omega) (by rw [setB32_size_eq, hSz])
          (fun j hj1 hj2 => by
            rw [getB32_setB32_ne arr start j _ (by omega)]; exact hTail j (by omega) hj2)
          (fun j hj => ?_) i hi
        by_cases hJ : j < start
        · rw [getB32_setB32_ne arr start j _ (by omega)]; exact hPre j hJ
        · have hEq : j = start := by omega
          subst hEq
          rw [getB32_setB32_eq arr j _ (by rw [hSz]; exact hStLt), hOldEq]
          exact hCell
  dsimp only
  intro i hi
  have hL := hLoop 16 0 th rfl hThSz (fun _ _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _))
    i hi
  have hS := hStep.2.1 i hi
  refine ⟨hS.1, by linarith [hS.2.1], ?_, ?_, ?_, ?_⟩
  · unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted; rw [hAdSc]; exact hL.1
  · unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted; rw [hAdSc]; exact hL.2.1
  · unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted; rw [hAdSc]; exact hL.2.2.1
  · unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted; rw [hAdSc]; exact hL.2.2.2

theorem applyParamSlice_gateBias_bound (w : WireInterface) (sc : Binary32)
    (hScF : sc.Finite) (hSc0 : 0 ≤ numerical32 sc) (hSc1 : numerical32 sc ≤ 1)
    (th rs : Array Binary32) (hThSz : th.size = 16)
    (hThB : ∀ i, i < 16 → (getB32 th i).Finite ∧ -6 ≤ numerical32 (getB32 th i) ∧
      numerical32 (getB32 th i) ≤ 4)
    (hRsB : ∀ i, i < 16 →
      (getB32 rs i).Finite ∧ |numerical32 (getB32 rs i)| ≤ 501 / 10000) :
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) .gateBias sc 16 th rs).val
    ∀ i, i < 16 →
      (getB32 out i).Finite ∧
      |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤ 502 / 10000 ∧
      (IsZero32 (getB32 rs i) → numerical32 (getB32 out i) = numerical32 (getB32 th i)) := by
  have hAdSc : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc = sc :=
    admit32_of_finite sc hScF
  have hLoV : numerical32 ((Acorn.Cslu.Config.forWire w).paramLo32 .gateBias) = -6 := by
    change numerical32 Acorn.Cslu.defaultBgMin = -6
    change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-21 : Int) = -6; norm_num
  have hHiV : numerical32 ((Acorn.Cslu.Config.forWire w).paramHi32 .gateBias) = 4 := by
    change numerical32 Acorn.Cslu.defaultBgMax = 4
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = 4; norm_num
  have hOneCell : ∀ (old r : Binary32),
      old.Finite → -6 ≤ numerical32 old → numerical32 old ≤ 4 →
      r.Finite → |numerical32 r| ≤ 501 / 10000 →
      let cur := Conversion.widen (admit32 old)
      let upd := Conversion.narrow
        (cur.add ((Conversion.widen sc).mul (Conversion.widen (admit32 r))))
      let nw := Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .gateBias upd
      nw.Finite ∧ |numerical32 nw - numerical32 old| ≤ 502 / 10000 ∧
      (IsZero32 r → numerical32 nw = numerical32 old) := by
    intro old r hOF hOLo hOHi hRF hRB
    dsimp only
    rw [admit32_of_finite old hOF, admit32_of_finite r hRF]
    set cur := Conversion.widen old
    set sc64 := Conversion.widen sc
    set r64 := Conversion.widen r
    have hCurF := Conversion.widen_finite old hOF
    have hSc64F := Conversion.widen_finite sc hScF
    have hR64F := Conversion.widen_finite r hRF
    have hCurV := numerical_widen_exact old hOF
    have hSc64V := numerical_widen_exact sc hScF
    have hR64V := numerical_widen_exact r hRF
    have hM := binary64_mul_finite_error sc64 r64 hSc64F hR64F (by
      rw [hSc64V, hR64V, abs_mul, abs_of_nonneg hSc0]
      nlinarith only [hSc0, hSc1, hRB, abs_nonneg (numerical32 r)])
    set prod := sc64.mul r64
    have hProdAbs : |numerical64 prod| ≤ 501 / 10000 + 1 / 10000000 := by
      have hE := abs_le.mp hM.2; rw [hSc64V, hR64V] at hE
      have hP : |numerical32 sc * numerical32 r| ≤ 501 / 10000 := by
        rw [abs_mul, abs_of_nonneg hSc0]
        nlinarith only [hSc0, hSc1, hRB, abs_nonneg (numerical32 r)]
      have hP' := abs_le.mp hP
      rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2]
    have hA := binary64_add_finite_error cur prod hCurF hM.1 (by
      rw [hCurV]; have h1 := abs_le.mp hProdAbs
      rw [abs_le]; constructor <;> linarith only [hOLo, hOHi, h1.1, h1.2])
    set sum64 := cur.add prod
    have hSumDiff : |numerical64 sum64 - numerical32 old| ≤ 501 / 10000 + 2 / 10000000 := by
      have hE := abs_le.mp hA.2; rw [hCurV] at hE
      have hP := abs_le.mp hProdAbs
      rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP.1, hP.2]
    have hSumAbs : |numerical64 sum64| ≤ 8 := by
      have h1 := abs_le.mp hSumDiff
      rw [abs_le]; constructor <;> linarith only [hOLo, hOHi, h1.1, h1.2]
    have hN := narrow_finite_and_error sum64 hA.1 (B := 8) (by norm_num) (cast_abs_le_real hSumAbs)
    have hUlp : ulp Format.binary32 (numerical64 sum64 : ℝ) ≤ (2 : ℝ) ^ (-20 : Int) := by
      have hB8 := cast_abs_le_real hSumAbs; norm_num at hB8
      exact ulp32_le_of_abs_le_zpow (k := 3) (by norm_num) (by norm_num; exact hB8)
    norm_num at hUlp
    have hUpdDiff : |numerical32 (Conversion.narrow sum64) - numerical32 old| ≤ 502 / 10000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp hN.2
      have h2 := abs_le.mp (cast_abs_le_real hSumDiff); push_cast at h2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hUlp, h2.1, h2.2]
    have hClamp := clampParam32_exact w .gateBias (Conversion.narrow sum64)
    refine ⟨hClamp.1, ?_, ?_⟩
    · have hUD := abs_le.mp hUpdDiff
      rcases lt_or_ge (numerical32 (Conversion.narrow sum64)) (-6) with hLt | hGe
      · rw [hClamp.2.2.2.1 hN.1 (by rw [hLoV]; exact hLt), hLoV, abs_le]
        constructor <;> linarith only [hOLo, hLt, hUD.1]
      · rcases lt_or_ge 4 (numerical32 (Conversion.narrow sum64)) with hGt | hLe
        · rw [hClamp.2.2.2.2.1 hN.1 (by rw [hHiV]; exact hGt), hHiV, abs_le]
          constructor <;> linarith only [hOHi, hGt, hUD.2]
        · rw [hClamp.2.2.2.2.2 hN.1 (by rw [hLoV]; exact hGe) (by rw [hHiV]; exact hLe)]
          exact hUpdDiff
    · intro hRZ
      have hProdZ : IsZero64 prod := mul64_zero_right hSc64F (widen_of_isZero32 hRZ)
      have hAddZ := add64_zero_right hCurF hProdZ (by
        rw [hCurV, abs_le]; constructor <;> linarith only [hOLo, hOHi])
      have hSumEq : numerical64 sum64 = numerical32 old := hAddZ.2.trans hCurV
      have hNarEq := (narrow_eq_of_val hA.1 hOF
        (by rw [abs_le]; constructor <;> linarith only [hOLo, hOHi]) hSumEq).2
      rw [hClamp.2.2.2.2.2 hN.1 (by rw [hLoV, hNarEq]; exact hOLo)
        (by rw [hHiV, hNarEq]; exact hOHi), hNarEq]
  have hLoop : ∀ rem start (arr : Array Binary32), start + rem = 16 → arr.size = 16 →
      (∀ i, start ≤ i → i < 16 → getB32 arr i = getB32 th i) →
      (∀ i, i < start → (getB32 arr i).Finite ∧
        |numerical32 (getB32 arr i) - numerical32 (getB32 th i)| ≤ 502 / 10000 ∧
        (IsZero32 (getB32 rs i) → numerical32 (getB32 arr i) = numerical32 (getB32 th i))) →
      let out := (foldNatRecCosted rem start arr fun arr idx =>
        let r := getB32 rs idx
        let next :=
          if r == .zero then arr
          else
            let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 arr idx))
            let upd := Conversion.narrow (cur.add ((Conversion.widen sc).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
            setB32 arr idx (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .gateBias upd)
        CostedWith.op .sparseBackprop next).val
      ∀ i, i < 16 → (getB32 out i).Finite ∧
        |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤ 502 / 10000 ∧
        (IsZero32 (getB32 rs i) → numerical32 (getB32 out i) = numerical32 (getB32 th i)) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum _ _ hPre; dsimp only; intro i hi
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hPre i (by omega)
    | succ rem ih =>
      intro start arr hSum hSz hTail hPre; dsimp only; intro i hi
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      by_cases hZ : (getB32 rs start == .zero) = true
      · rw [ite_eq_left hZ]
        refine ih (start + 1) arr (by omega) hSz
          (fun j hj1 hj2 => hTail j (by omega) hj2) (fun j hj => ?_) i hi
        by_cases hJ : j < start
        · exact hPre j hJ
        · have hEq : j = start := by omega
          subst hEq; rw [hTail j le_rfl (by omega)]
          exact ⟨(hThB j (by omega)).1, by rw [sub_self, abs_zero]; norm_num, fun _ => rfl⟩
      · rw [ite_eq_right hZ]
        have hStLt : start < 16 := by omega
        have hOldEq : getB32 arr start = getB32 th start := hTail start le_rfl hStLt
        have hCell := hOneCell (getB32 th start) (getB32 rs start) (hThB start hStLt).1
          (hThB start hStLt).2.1 (hThB start hStLt).2.2 (hRsB start hStLt).1 (hRsB start hStLt).2
        refine ih (start + 1) _ (by omega) (by rw [setB32_size_eq, hSz])
          (fun j hj1 hj2 => by
            rw [getB32_setB32_ne arr start j _ (by omega)]; exact hTail j (by omega) hj2)
          (fun j hj => ?_) i hi
        by_cases hJ : j < start
        · rw [getB32_setB32_ne arr start j _ (by omega)]; exact hPre j hJ
        · have hEq : j = start := by omega
          subst hEq
          rw [getB32_setB32_eq arr j _ (by rw [hSz]; exact hStLt), hOldEq]
          exact hCell
  dsimp only; intro i hi
  unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted; rw [hAdSc]
  exact hLoop 16 0 th rfl hThSz (fun _ _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) i hi

end AcornVerif.V2.CsluZeroObs
