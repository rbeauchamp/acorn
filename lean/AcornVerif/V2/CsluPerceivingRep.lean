module

public import AcornVerif.V2.CsluPerceivingRepPart2

import AcornVerif.PortableActivationError

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds AcornVerif.V2.CsluZeroObs
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite)
open AcornVerif.Intent.CsluImplementation.Internal (narrow_finite_and_error
  ulp32_le_of_abs_le_zpow)

private theorem cast_abs_le_real {q B : ℚ} (h : |q| ≤ B) : |(q : ℝ)| ≤ (B : ℝ) := by
  exact_mod_cast h

theorem forwardPool0Unit_perc_bound (sp : Acorn.R2A2Cap.SparseParams) (obs : Array Binary32)
    (bLim : ℚ) (u : Nat) (hu : u < 32)
    (hValW : ∀ k, k < 256 → (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 sp.gateW k).Finite ∧ |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hBLimCase : bLim = 0 ∨ bLim = 192 / 10000)
    (hValB : (getB32 sp.valB u).Finite ∧ (u % 2 = 0 → getB32 sp.valB u = .zero) ∧
      (bLim = 0 → getB32 sp.valB u = .zero) ∧ |numerical32 (getB32 sp.valB u)| ≤ bLim)
    (hGateB : (getB32 sp.gateB u).Finite ∧ (u % 2 = 0 → getB32 sp.gateB u = .zero) ∧
      (bLim = 0 → getB32 sp.gateB u = .zero) ∧ |numerical32 (getB32 sp.gateB u)| ≤ bLim)
    (hObs : ∀ i, (getB32 obs i).Finite ∧ (percSupport i = false → getB32 obs i = .zero) ∧
      |numerical32 (getB32 obs i)| ≤ 77 / 100) :
    let res := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) sp obs u).val
    res.1.Finite ∧ res.2.1.Finite ∧ res.2.2.Finite ∧
    |numerical32 res.1| ≤ (if bLim = 0 then percB0 u else percB5 u) := by
  have hb0 : 0 ≤ bLim := by rcases hBLimCase with rfl | rfl <;> norm_num
  have hbHi : bLim ≤ 1 / 50 := by rcases hBLimCase with rfl | rfl <;> norm_num
  let uLim : ℚ := if u % 2 = 0 then 0 else bLim
  have huLim0 : 0 ≤ uLim := by dsimp only [uLim]; split <;> [exact le_rfl; exact hb0]
  have huLimHi : uLim ≤ 1 / 50 := by dsimp only [uLim]; split <;> [norm_num; exact hbHi]
  have hFold := pool0_fold_perc_bound sp obs u hu hValW hGateW hObs uLim huLim0 huLimHi
    ⟨hValB.1, by
        dsimp only [uLim]; split
        · rw [hValB.2.1 ‹_›, b32_zero_num, abs_zero]
        · exact hValB.2.2.2,
      fun hz => by
        dsimp only [uLim] at hz; by_cases hEv : u % 2 = 0
        · exact hValB.2.1 hEv
        · rw [ite_eq_right hEv] at hz; exact hValB.2.2.1 hz⟩
    ⟨hGateB.1, by
        dsimp only [uLim]; split
        · rw [hGateB.2.1 ‹_›, b32_zero_num, abs_zero]
        · exact hGateB.2.2.2,
      fun hz => by
        dsimp only [uLim] at hz; by_cases hEv : u % 2 = 0
        · exact hGateB.2.1 hEv
        · rw [ite_eq_right hEv] at hz; exact hGateB.2.2.1 hz⟩
  unfold Acorn.Cslu.forwardPool0UnitCosted
  dsimp only
  rw [costedBind_val, CostedWith.op_val]
  have hObsD :
      max 1 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim = 64 := rfl
  have hHalfF :
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2 = 8 := rfl
  simp only [hObsD, hHalfF]
  set out := (foldNatCosted 8 _ _).val
  have hpLe2 : (percPCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percPCnt_le_two (by omega))
  have hqLe2 : (percQCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percQCnt_le_two (by omega))
  have hpNn : (0 : ℚ) ≤ percPCnt u := Nat.cast_nonneg _
  have hqNn : (0 : ℚ) ≤ percQCnt u := Nat.cast_nonneg _
  have hULimLe : uLim ≤ 192 / 10000 := by
    dsimp only [uLim]; split
    · norm_num
    · rcases hBLimCase with rfl | rfl <;> norm_num
  have hOut1Le2 : |numerical64 out.1| ≤ 2 := by linarith only [hFold.2.1, hpLe2, hULimLe]
  have hOut2Le2 : |numerical64 out.2| ≤ 2 := by linarith only [hFold.2.2.2.2.1, hqLe2, hULimLe]
  have hNP := narrow_finite_and_error out.1 hFold.1 (B := 2) (by norm_num)
    (cast_abs_le_real hOut1Le2)
  have hNQ := narrow_finite_and_error out.2 hFold.2.2.2.1 (B := 2) (by norm_num)
    (cast_abs_le_real hOut2Le2)
  have hUlpP : ulp Format.binary32 (numerical64 out.1 : ℝ) ≤ (2 : ℝ) ^ (-22 : Int) := by
    have h1 := cast_abs_le_real hOut1Le2
    exact ulp32_le_of_abs_le_zpow (k := 1) (by norm_num) (by norm_num at h1 ⊢; exact h1)
  have hUlpQ : ulp Format.binary32 (numerical64 out.2 : ℝ) ≤ (2 : ℝ) ^ (-22 : Int) := by
    have h1 := cast_abs_le_real hOut2Le2
    exact ulp32_le_of_abs_le_zpow (k := 1) (by norm_num) (by norm_num at h1 ⊢; exact h1)
  have hNarPErr : |numerical32 (Conversion.narrow out.1) - numerical64 out.1| ≤ 1 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h2 : ulp Format.binary32 (numerical64 out.1 : ℝ) / 2 ≤ 1 / 100000 := by
      norm_num at hUlpP; linarith only [hUlpP]
    exact hNP.2.trans h2
  have hNarQErr : |numerical32 (Conversion.narrow out.2) - numerical64 out.2| ≤ 1 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h2 : ulp Format.binary32 (numerical64 out.2 : ℝ) / 2 ≤ 1 / 100000 := by
      norm_num at hUlpQ; linarith only [hUlpQ]
    exact hNQ.2.trans h2
  set pVal := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow out.1)
  set qVal := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow out.2)
  have hPF : pVal.Finite := by
    dsimp only [pVal]; rw [admitCsluOp_default, admit32_of_finite _ hNP.1]; exact hNP.1
  have hQF : qVal.Finite := by
    dsimp only [qVal]; rw [admitCsluOp_default, admit32_of_finite _ hNQ.1]; exact hNQ.1
  have hPB : |numerical32 pVal| ≤
      (percPCnt u : ℚ) * (193 / 1000) + (if uLim = 0 then 0 else uLim + 1 / 100000) := by
    have hEq : numerical32 pVal = numerical32 (Conversion.narrow out.1) := by
      dsimp only [pVal]; rw [admitCsluOp_default, admit32_of_finite _ hNP.1]
    rw [hEq]
    by_cases hp0 : percPCnt u = 0
    · by_cases hu0 : uLim = 0
      · have hZ := hFold.2.2.1 hp0 hu0
        rw [hZ, show Conversion.narrow PortableTrig.zero64 = .zero by decide, b32_zero_num,
          abs_zero, hp0, ite_eq_left hu0]; norm_num
      · rw [ite_eq_right hu0]
        have h1' := abs_le.mp hNarPErr; have h2' := abs_le.mp hFold.2.1
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hpNn]
    · have hp1 : (1 : ℚ) ≤ percPCnt u := by
        have h1 : 1 ≤ percPCnt u := by omega
        exact_mod_cast h1
      have h1' := abs_le.mp hNarPErr; have h2' := abs_le.mp hFold.2.1
      by_cases hu0 : uLim = 0
      · rw [ite_eq_left hu0]; rw [hu0, add_zero] at h2'
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hp1]
      · rw [ite_eq_right hu0]
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hp1]
  have hQB : |numerical32 qVal| ≤
      (percQCnt u : ℚ) * (193 / 1000) + (if uLim = 0 then 0 else uLim + 1 / 100000) := by
    have hEq : numerical32 qVal = numerical32 (Conversion.narrow out.2) := by
      dsimp only [qVal]; rw [admitCsluOp_default, admit32_of_finite _ hNQ.1]
    rw [hEq]
    by_cases hq0 : percQCnt u = 0
    · by_cases hu0 : uLim = 0
      · have hZ := hFold.2.2.2.2.2 hq0 hu0
        rw [hZ, show Conversion.narrow PortableTrig.zero64 = .zero by decide, b32_zero_num,
          abs_zero, hq0, ite_eq_left hu0]; norm_num
      · rw [ite_eq_right hu0]
        have h1' := abs_le.mp hNarQErr; have h2' := abs_le.mp hFold.2.2.2.2.1
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hqNn]
    · have hq1 : (1 : ℚ) ≤ percQCnt u := by
        have h1 : 1 ≤ percQCnt u := by omega
        exact_mod_cast h1
      have h1' := abs_le.mp hNarQErr; have h2' := abs_le.mp hFold.2.2.2.2.1
      by_cases hu0 : uLim = 0
      · rw [ite_eq_left hu0]; rw [hu0, add_zero] at h2'
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hq1]
      · rw [ite_eq_right hu0]
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hq1]
  have hPZ : percPCnt u = 0 → uLim = 0 → pVal = .zero := fun hp0 hu0 => by
    dsimp only [pVal]; rw [hFold.2.2.1 hp0 hu0]
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hQZ : percQCnt u = 0 → uLim = 0 → qVal = .zero := fun hq0 hu0 => by
    dsimp only [qVal]; rw [hFold.2.2.2.2.2 hq0 hu0]
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  refine ⟨?_, hPF, hQF, ?_⟩ <;> [skip; skip]
  all_goals
    unfold sparseUnit32 unitKindOf
    dsimp only
    have hAdmit : ∀ x : Binary32, admit32 x = admitOp defaultR2A2CapOps x := fun _ => rfl
    simp only [hAdmit]
    rw [admitOp_eq_self pVal hPF, admitOp_eq_self qVal hQF]
  · by_cases hEv : u % 2 = 0
    · rw [ite_eq_left (by simp [hEv])]
      have hTP := portable_tanh_abs_bound pVal hPF
      have hTQ := portable_tanh_abs_bound qVal hQF
      have hMul := b32_mul_rel _ _ hTP.1 hTQ.1 (by
        rw [abs_mul]
        have hP1 := abs_le.mpr (tanh_bounds pVal hPF)
        have hQ1 := abs_le.mpr (tanh_bounds qVal hQF)
        nlinarith only [hP1, hQ1, abs_nonneg (numerical32 (Portable.tanh pVal)),
          abs_nonneg (numerical32 (Portable.tanh qVal))])
      rw [admitOp_eq_self _ hMul.1]; exact hMul.1
    · rw [ite_eq_right (by simp [hEv])]
      have hTP := portable_tanh_abs_bound pVal hPF
      have hSQ := portable_sigmoid_abs_bound qVal hQF
      have hMul := b32_mul_rel _ _ hTP.1 hSQ.1 (by
        rw [abs_mul]
        have hP1 := abs_le.mpr (tanh_bounds pVal hPF)
        have hQ1 := sigmoid_bounds qVal hQF
        have hQA : |numerical32 (Portable.sigmoid qVal)| ≤ 1 := by
          rw [abs_of_nonneg hQ1.1]; exact hQ1.2
        nlinarith only [hP1, hQA, abs_nonneg (numerical32 (Portable.tanh pVal)),
          abs_nonneg (numerical32 (Portable.sigmoid qVal))])
      rw [admitOp_eq_self _ hMul.1]; exact hMul.1
  · by_cases hEv : u % 2 = 0
    · rw [ite_eq_left (by simp [hEv])]
      have huLimZ : uLim = 0 := ite_eq_left hEv
      have hTP := portable_tanh_abs_bound pVal hPF
      have hTQ := portable_tanh_abs_bound qVal hQF
      have hMul := b32_mul_rel _ _ hTP.1 hTQ.1 (by
        rw [abs_mul]
        have hP1 := abs_le.mpr (tanh_bounds pVal hPF)
        have hQ1 := abs_le.mpr (tanh_bounds qVal hQF)
        nlinarith only [hP1, hQ1, abs_nonneg (numerical32 (Portable.tanh pVal)),
          abs_nonneg (numerical32 (Portable.tanh qVal))])
      rw [admitOp_eq_self _ hMul.1]
      have hB5Eq : (if bLim = 0 then percB0 u else percB5 u) =
          ((percPCnt u : ℚ) / 5) * ((percQCnt u : ℚ) / 5) := by
        unfold percB0 percB5; rw [ite_eq_left hEv, ite_eq_left hEv, ite_self]
      rw [hB5Eq]
      by_cases hp0 : percPCnt u = 0
      · have hPV0 := hPZ hp0 huLimZ
        have hM0 := b32_signedZero_mul .zero (Portable.tanh qVal) (Or.inl rfl) hTQ.1
        rw [hPV0, tanh_zero]
        have hN0 : numerical32 (Binary32.zero.mul (Portable.tanh qVal)) = 0 := by
          rcases hM0 with h | h <;> rw [h] <;> decide
        rw [hN0, abs_zero, hp0]; norm_num
      · by_cases hq0 : percQCnt u = 0
        · have hQV0 := hQZ hq0 huLimZ
          have hM0 := b32_mul_signedZero_eq (Portable.tanh pVal) .zero hTP.1 (Or.inl rfl)
          rw [hQV0, tanh_zero]
          have hN0 : numerical32 ((Portable.tanh pVal).mul Binary32.zero) = 0 := by
            rcases hM0 with h | h <;> rw [h] <;> decide
          rw [hN0, abs_zero, hq0]; norm_num
        · have hp1 : (1 : ℚ) ≤ percPCnt u := by
            have : 1 ≤ percPCnt u := by omega
            exact_mod_cast this
          have hq1 : (1 : ℚ) ≤ percQCnt u := by
            have : 1 ≤ percQCnt u := by omega
            exact_mod_cast this
          have hTPB : |numerical32 (Portable.tanh pVal)| ≤ (percPCnt u : ℚ) * (194 / 1000) := by
            rw [huLimZ, ite_eq_left rfl, add_zero] at hPB; linarith only [hTP.2, hPB, hp1]
          have hTQB : |numerical32 (Portable.tanh qVal)| ≤ (percQCnt u : ℚ) * (194 / 1000) := by
            rw [huLimZ, ite_eq_left rfl, add_zero] at hQB; linarith only [hTQ.2, hQB, hq1]
          have hTri := abs_sub_abs_le_abs_sub
            (numerical32 ((Portable.tanh pVal).mul (Portable.tanh qVal)))
            (numerical32 (Portable.tanh pVal) * numerical32 (Portable.tanh qVal))
          rw [abs_mul] at hTri
          have hMulB := mul_le_mul hTPB hTQB (abs_nonneg _) (by positivity)
          nlinarith only [hTri, hMulB, hMul.2, hp1, hq1]
    · rw [ite_eq_right (by simp [hEv])]
      have huLimEq : uLim = bLim := ite_eq_right hEv
      have hTP := portable_tanh_abs_bound pVal hPF
      have hSQ := portable_sigmoid_abs_bound qVal hQF
      have hMul := b32_mul_rel _ _ hTP.1 hSQ.1 (by
        rw [abs_mul]
        have hP1 := abs_le.mpr (tanh_bounds pVal hPF)
        have hQ1 := sigmoid_bounds qVal hQF
        have hQA : |numerical32 (Portable.sigmoid qVal)| ≤ 1 := by
          rw [abs_of_nonneg hQ1.1]; exact hQ1.2
        nlinarith only [hP1, hQA, abs_nonneg (numerical32 (Portable.tanh pVal)),
          abs_nonneg (numerical32 (Portable.sigmoid qVal))])
      rw [admitOp_eq_self _ hMul.1]
      have hTri := abs_sub_abs_le_abs_sub
        (numerical32 ((Portable.tanh pVal).mul (Portable.sigmoid qVal)))
        (numerical32 (Portable.tanh pVal) * numerical32 (Portable.sigmoid qVal))
      rw [abs_mul, abs_of_nonneg hSQ.2.1] at hTri
      rcases hBLimCase with rfl | rfl
      · rw [ite_eq_left rfl]; unfold percB0; rw [ite_eq_right hEv]
        by_cases hp0 : percPCnt u = 0
        · have hPV0 := hPZ hp0 huLimEq
          have hM0 := b32_signedZero_mul .zero (Portable.sigmoid qVal) (Or.inl rfl) hSQ.1
          rw [hPV0, tanh_zero]
          have hN0 : numerical32 (Binary32.zero.mul (Portable.sigmoid qVal)) = 0 := by
            rcases hM0 with h | h <;> rw [h] <;> decide
          rw [hN0, abs_zero, hp0]; norm_num
        · have hp1 : (1 : ℚ) ≤ percPCnt u := by
            have : 1 ≤ percPCnt u := by omega
            exact_mod_cast this
          have hTPB : |numerical32 (Portable.tanh pVal)| ≤ (percPCnt u : ℚ) * (194 / 1000) := by
            rw [huLimEq, ite_eq_left rfl, add_zero] at hPB; linarith only [hTP.2, hPB, hp1]
          have hSQB : numerical32 (Portable.sigmoid qVal) ≤
              1 / 2 + (percQCnt u : ℚ) * (193 / 4000) + 1 / 4000000 := by
            rw [huLimEq, ite_eq_left rfl, add_zero] at hQB; linarith only [hSQ.2.2, hQB]
          have hMulB := mul_le_mul hTPB hSQB hSQ.2.1 (by positivity)
          nlinarith only [hTri, hMulB, hMul.2, hp1, hqNn]
      · rw [ite_eq_right (by norm_num)]; unfold percB5; rw [ite_eq_right hEv]
        have hTPB : |numerical32 (Portable.tanh pVal)| ≤
            (percPCnt u : ℚ) * (193 / 1000) + 193 / 10000 := by
          rw [huLimEq, ite_eq_right (by norm_num)] at hPB; linarith only [hTP.2, hPB]
        have hSQB : numerical32 (Portable.sigmoid qVal) ≤
            1 / 2 + (percQCnt u : ℚ) * (193 / 4000) + 193 / 40000 := by
          rw [huLimEq, ite_eq_right (by norm_num)] at hQB; linarith only [hSQ.2.2, hQB]
        have hMulB := mul_le_mul hTPB hSQB hSQ.2.1 (by positivity)
        nlinarith only [hTri, hMulB, hMul.2, hpNn, hqNn]

theorem forwardPool0Unit_empty_exact (sp : Acorn.R2A2Cap.SparseParams) (obs : Array Binary32)
    (u : Nat) (hObs : ∀ i, getB32 obs i = .zero)
    (hValB : (getB32 sp.valB u).Finite ∧ (u % 2 = 0 → getB32 sp.valB u = .zero) ∧
      |numerical32 (getB32 sp.valB u)| ≤ 96 / 10000)
    (hGateB : (getB32 sp.gateB u).Finite ∧ (u % 2 = 0 → getB32 sp.gateB u = .zero) ∧
      |numerical32 (getB32 sp.gateB u)| ≤ 96 / 10000) :
    let res := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) sp obs u).val
    res.1.Finite ∧ res.2.1.Finite ∧ res.2.2.Finite ∧
    (u % 2 = 0 → res.1 = .zero ∧ res.2.1 = .zero ∧ res.2.2 = .zero) ∧
    |numerical32 res.1| ≤ 1 / 180 ∧
    numerical32 res.2.1 = numerical32 (getB32 sp.valB u) ∧
    numerical32 res.2.2 = numerical32 (getB32 sp.gateB u) := by
  unfold Acorn.Cslu.forwardPool0UnitCosted foldNatCosted
  dsimp only
  rw [costedBind_val, CostedWith.op_val]
  have hLoop : ∀ rem start (acc : Binary64 × Binary64),
      (foldNatRecCosted rem start acc fun (ps, qs) k =>
        let idxP := (u * 17 + k * 5) %
          max 1 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim
        let idxQ := (u * 17 +
          ((Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2 + k) * 5) %
          max 1 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim
        let xp := getB32 obs idxP
        let xq := getB32 obs idxQ
        let ps' := if xp == .zero then ps
          else ps.add ((Conversion.widen (getB32 sp.valW
            (u * ((Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2) +
              k))).mul (Conversion.widen xp))
        let qs' := if xq == .zero then qs
          else qs.add ((Conversion.widen (getB32 sp.gateW
            (u * ((Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2) +
              k))).mul (Conversion.widen xq))
        CostedWith.op .sparseForward (ps', qs')).val = acc := by
    intro rem; induction rem with
    | zero => intro _ _; unfold foldNatRecCosted; rw [CostedWith.op_val]
    | succ rem ih =>
      intro start acc
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      dsimp only
      rw [hObs, hObs]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ih (start + 1) acc
  rw [hLoop]
  have hNW : ∀ x : Binary32, x.Finite → |numerical32 x| ≤ 1 →
      let y := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps x)))
      y.Finite ∧ numerical32 y = numerical32 x ∧ (x = .zero → y = .zero) := fun x hx hB => by
    dsimp only
    simp only [admitCsluOp_default]
    rw [admit32_of_finite x hx]
    have hEq := narrow_eq_of_val (Conversion.widen_finite x hx) hx
      (hB.trans (by norm_num)) (numerical_widen_exact x hx)
    rw [admit32_of_finite _ hEq.1]
    exact ⟨hEq.1, hEq.2, fun hZ => by rw [hZ]; decide⟩
  have hP := hNW (getB32 sp.valB u) hValB.1 (hValB.2.2.trans (by norm_num))
  have hQ := hNW (getB32 sp.gateB u) hGateB.1 (hGateB.2.2.trans (by norm_num))
  set pSum := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    (Conversion.narrow (Conversion.widen
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.valB u))))
  set qSum := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    (Conversion.narrow (Conversion.widen
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.gateB u))))
  have hActProps : (sparseUnit32 (unitKindOf u) pSum qSum).Finite ∧
      (u % 2 = 0 → sparseUnit32 (unitKindOf u) pSum qSum = .zero) ∧
      |numerical32 (sparseUnit32 (unitKindOf u) pSum qSum)| ≤ 1 / 180 := by
    unfold sparseUnit32 unitKindOf
    dsimp only
    have hAdmit : ∀ x : Binary32, admit32 x = admitOp defaultR2A2CapOps x := fun _ => rfl
    simp only [hAdmit]
    rw [admitOp_eq_self pSum hP.1, admitOp_eq_self qSum hQ.1]
    by_cases hEv : u % 2 = 0
    · rw [ite_eq_left (by simp [hEv]), hP.2.2 (hValB.2.1 hEv), hQ.2.2 (hGateB.2.1 hEv), tanh_zero]
      have hAd : admitOp defaultR2A2CapOps (Binary32.zero.mul Binary32.zero) = .zero := by
        unfold admitOp defaultR2A2CapOps; decide
      rw [hAd]
      exact ⟨b32_zero_fin, fun _ => rfl, by rw [b32_zero_num, abs_zero]; norm_num⟩
    · rw [ite_eq_right (by simp [hEv])]
      have hTP := portable_tanh_abs_bound pSum hP.1
      have hSQ := portable_sigmoid_abs_bound qSum hQ.1
      have hTPB : |numerical32 (Portable.tanh pSum)| ≤ 97 / 10000 := by
        rw [hP.2.1] at hTP; linarith only [hTP.2, hValB.2.2]
      have hSQB : numerical32 (Portable.sigmoid qSum) ≤ 51 / 100 := by
        rw [hQ.2.1] at hSQ; linarith only [hSQ.2.2, hGateB.2.2]
      have hProd : |numerical32 (Portable.tanh pSum) * numerical32 (Portable.sigmoid qSum)| ≤
          (97 / 10000) * (51 / 100) := by
        rw [abs_mul, abs_of_nonneg hSQ.2.1]
        exact mul_le_mul hTPB hSQB hSQ.2.1 (by norm_num)
      have hMul := b32_mul_rel _ _ hTP.1 hSQ.1 (hProd.trans (by norm_num))
      rw [admitOp_eq_self _ hMul.1]
      refine ⟨hMul.1, fun h => absurd h hEv, ?_⟩
      have hTri := abs_sub_abs_le_abs_sub
        (numerical32 ((Portable.tanh pSum).mul (Portable.sigmoid qSum)))
        (numerical32 (Portable.tanh pSum) * numerical32 (Portable.sigmoid qSum))
      linarith only [hTri, hProd, hMul.2]
  exact ⟨hActProps.1, hP.1, hQ.1, fun hEv =>
    ⟨hActProps.2.1 hEv, hP.2.2 (hValB.2.1 hEv), hQ.2.2 (hGateB.2.1 hEv)⟩,
    hActProps.2.2, hP.2.1, hQ.2.1⟩

theorem forwardPool1Unit_zeroObs_exact (sp : Acorn.R2A2Cap.SparseParams)
    (cross : Acorn.Cslu.CrossExtra) (obs hNext : Array Binary32) (u : Nat)
    (hValB : getB32 sp.valB u = .zero)
    (hObsZ : getB32 obs (getNat cross.pool1ValIdx (u - 32)) = .zero)
    (hGateB : (getB32 sp.gateB u).Finite ∧ |numerical32 (getB32 sp.gateB u)| ≤ 1)
    (hGW : ∀ i, i < 16 → (getB32 cross.gateWMem ((u - 32) * 16 + i)).Finite ∧
      |numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i))| ≤ 1)
    (hHN : ∀ i, i < 16 → (getB32 hNext i).Finite ∧ |numerical32 (getB32 hNext i)| ≤ 1) :
    let res := (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) sp cross obs hNext u).val
    (res.1 = .zero ∨ res.1 = ⟨0x80000000⟩) ∧ res.2.1 = .zero ∧ res.2.2.Finite ∧
    |numerical32 res.2.2 - (numerical32 (getB32 sp.gateB u) +
      ∑ i ∈ Finset.range 16,
        numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)) *
          numerical32 (getB32 hNext i))| ≤ 1 / 100000 := by
  unfold Acorn.Cslu.forwardPool1UnitCosted
  dsimp only
  rw [costedBind_val, CostedWith.op_val]
  have hHB :
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.bankSize / 2 = 32 := rfl
  have hMU : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).memUnits = 16 := rfl
  simp only [hHB, hMU, hValB, hObsZ, beq_self_eq_true, ↓reduceIte]
  have hP0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Conversion.narrow (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        Binary32.zero))) = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hDot := dotWide_general_sum_approx cross.gateWMem hNext 16 ((u - 32) * 16)
    (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.gateB u)))
    (by decide)
    (by
      rw [admitCsluOp_default, admit32_of_finite _ hGateB.1]
      exact Conversion.widen_finite _ hGateB.1)
    (by rw [admitCsluOp_default, admit32_of_finite _ hGateB.1, numerical_widen_exact _ hGateB.1]
        exact hGateB.2.trans (by norm_num))
    hGW hHN
  set q64 := (Acorn.Cslu.dotWideCosted cross.gateWMem hNext 16 ((u - 32) * 16) _).val
  have hSumB : |∑ i ∈ Finset.range 16,
      numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)) * numerical32 (getB32 hNext i)| ≤
      16 := by
    calc |∑ i ∈ Finset.range 16, _|
        ≤ ∑ i ∈ Finset.range 16,
            |numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)) *
              numerical32 (getB32 hNext i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range 16, (1 : ℚ) := Finset.sum_le_sum fun i hi => by
          rw [abs_mul]
          nlinarith only [(hGW i (Finset.mem_range.mp hi)).2, (hHN i (Finset.mem_range.mp hi)).2,
            abs_nonneg (numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)))]
      _ = 16 := by simp
  have hQ64B : |numerical64 q64| ≤ 20 := by
    have h1 := abs_le.mp hDot.2
    rw [admitCsluOp_default, admit32_of_finite _ hGateB.1, numerical_widen_exact _ hGateB.1] at h1
    have h2 := abs_le.mp hGateB.2; have h3 := abs_le.mp hSumB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hNar := narrow_finite_and_error q64 hDot.1 (B := 20) (by norm_num) (cast_abs_le_real hQ64B)
  set q32 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow q64)
  have hQ32Eq : q32 = Conversion.narrow q64 := by
    dsimp only [q32]; rw [admitCsluOp_default, admit32_of_finite _ hNar.1]
  have hF0 : sparseUnit32 .bilinear .zero q32 = .zero ∨
      sparseUnit32 .bilinear .zero q32 = ⟨0x80000000⟩ := by
    unfold sparseUnit32; dsimp only
    rw [admit32_of_finite Binary32.zero b32_zero_fin, admit32_of_finite q32 (hQ32Eq ▸ hNar.1),
      tanh_zero]
    have hM := b32_signedZero_mul .zero (Portable.tanh q32) (Or.inl rfl)
      (portable_tanh_abs_bound q32 (hQ32Eq ▸ hNar.1)).1
    rcases hM with h | h <;> rw [h]
    · left; decide
    · right; decide
  refine ⟨by rw [hP0]; exact hF0, hP0, hQ32Eq ▸ hNar.1, ?_⟩
  have hUlp : ulp Format.binary32 (numerical64 q64 : ℝ) ≤ (2 : ℝ) ^ (-18 : Int) := by
    have h1 := cast_abs_le_real (hQ64B.trans (by norm_num : (20 : ℚ) ≤ 32))
    exact ulp32_le_of_abs_le_zpow (k := 5) (by norm_num) (by norm_num at h1 ⊢; exact h1)
  have hNarQ : |numerical32 (Conversion.narrow q64) - numerical64 q64| ≤ 5 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h2 : ulp Format.binary32 (numerical64 q64 : ℝ) / 2 ≤ 5 / 1000000 := by
      norm_num at hUlp; linarith only [hUlp]
    exact hNar.2.trans h2
  have h1 := abs_le.mp hNarQ; have h2 := abs_le.mp hDot.2
  rw [admitCsluOp_default, admit32_of_finite _ hGateB.1, numerical_widen_exact _ hGateB.1] at h2
  rw [hQ32Eq, abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem forwardPool1Unit_active_exact (sp : Acorn.R2A2Cap.SparseParams)
    (cross : Acorn.Cslu.CrossExtra) (obs hNext : Array Binary32) (u : Nat) (x : Binary32)
    (hValB : getB32 sp.valB u = .zero)
    (hValW : getB32 sp.valW (u * 8) = Binary32.one)
    (hObsX : getB32 obs (getNat cross.pool1ValIdx (u - 32)) = x)
    (hxC : x = cPos32 ∨ x = cNeg32)
    (hGateB : (getB32 sp.gateB u).Finite ∧ |numerical32 (getB32 sp.gateB u)| ≤ 1)
    (hGW : ∀ i, i < 16 → (getB32 cross.gateWMem ((u - 32) * 16 + i)).Finite ∧
      |numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i))| ≤ 1)
    (hHN : ∀ i, i < 16 → (getB32 hNext i).Finite ∧ |numerical32 (getB32 hNext i)| ≤ 1) :
    let res := (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) sp cross obs hNext u).val
    res.1 = sparseUnit32 .bilinear x res.2.2 ∧ res.2.1 = x ∧ res.2.2.Finite ∧
    |numerical32 res.2.2 - (numerical32 (getB32 sp.gateB u) +
      ∑ i ∈ Finset.range 16,
        numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)) *
          numerical32 (getB32 hNext i))| ≤ 1 / 100000 ∧
    (getB32 sp.gateB u = .zero → (∀ i, i < 16 → getB32 hNext i = .zero) →
      res.2.2 = .zero ∧ (res.1 = .zero ∨ res.1 = ⟨0x80000000⟩)) := by
  unfold Acorn.Cslu.forwardPool1UnitCosted
  dsimp only
  rw [costedBind_val, CostedWith.op_val]
  have hHB :
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.bankSize / 2 = 32 := rfl
  have hHF : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2 = 8 := rfl
  have hMU : (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).memUnits = 16 := rfl
  simp only [hHB, hHF, hMU, hValB, hValW, hObsX]
  have hXNe : (x == .zero) = false := by rcases hxC with rfl | rfl <;> decide
  rw [ite_eq_right (by rw [hXNe]; exact Bool.false_ne_true)]
  have hPX : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Conversion.narrow ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        Binary32.zero)).add ((Conversion.widen Binary32.one).mul (Conversion.widen x)))) = x := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    rcases hxC with rfl | rfl <;> decide
  have hDot := dotWide_general_sum_approx cross.gateWMem hNext 16 ((u - 32) * 16)
    (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.gateB u)))
    (by decide)
    (by
      rw [admitCsluOp_default, admit32_of_finite _ hGateB.1]
      exact Conversion.widen_finite _ hGateB.1)
    (by rw [admitCsluOp_default, admit32_of_finite _ hGateB.1, numerical_widen_exact _ hGateB.1]
        exact hGateB.2.trans (by norm_num))
    hGW hHN
  set q64 := (Acorn.Cslu.dotWideCosted cross.gateWMem hNext 16 ((u - 32) * 16) _).val
  have hSumB : |∑ i ∈ Finset.range 16,
      numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)) * numerical32 (getB32 hNext i)| ≤
      16 := by
    calc |∑ i ∈ Finset.range 16, _|
        ≤ ∑ i ∈ Finset.range 16,
            |numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)) *
              numerical32 (getB32 hNext i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range 16, (1 : ℚ) := Finset.sum_le_sum fun i hi => by
          rw [abs_mul]
          nlinarith only [(hGW i (Finset.mem_range.mp hi)).2, (hHN i (Finset.mem_range.mp hi)).2,
            abs_nonneg (numerical32 (getB32 cross.gateWMem ((u - 32) * 16 + i)))]
      _ = 16 := by simp
  have hQ64B : |numerical64 q64| ≤ 20 := by
    have h1 := abs_le.mp hDot.2
    rw [admitCsluOp_default, admit32_of_finite _ hGateB.1, numerical_widen_exact _ hGateB.1] at h1
    have h2 := abs_le.mp hGateB.2; have h3 := abs_le.mp hSumB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hNar := narrow_finite_and_error q64 hDot.1 (B := 20) (by norm_num) (cast_abs_le_real hQ64B)
  set q32 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow q64)
  have hQ32Eq : q32 = Conversion.narrow q64 := by
    dsimp only [q32]; rw [admitCsluOp_default, admit32_of_finite _ hNar.1]
  refine ⟨by rw [hPX], hPX, hQ32Eq ▸ hNar.1, ?_, fun hGBZ hHNZ => ?_⟩
  · have hUlp : ulp Format.binary32 (numerical64 q64 : ℝ) ≤ (2 : ℝ) ^ (-18 : Int) := by
      have h1 := cast_abs_le_real (hQ64B.trans (by norm_num : (20 : ℚ) ≤ 32))
      exact ulp32_le_of_abs_le_zpow (k := 5) (by norm_num) (by norm_num at h1 ⊢; exact h1)
    have hNarQ : |numerical32 (Conversion.narrow q64) - numerical64 q64| ≤ 5 / 1000000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h2 : ulp Format.binary32 (numerical64 q64 : ℝ) / 2 ≤ 5 / 1000000 := by
        norm_num at hUlp; linarith only [hUlp]
      exact hNar.2.trans h2
    have h1 := abs_le.mp hNarQ; have h2 := abs_le.mp hDot.2
    rw [admitCsluOp_default, admit32_of_finite _ hGateB.1, numerical_widen_exact _ hGateB.1] at h2
    rw [hQ32Eq, abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  · have hQ0 : q32 = .zero := by
      dsimp only [q32, q64]
      rw [dotWide_zero_xs_exact _ _ 16 _ _ hHNZ, hGBZ]
      unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
    refine ⟨hQ0, ?_⟩
    rw [hPX, hQ0]
    have hxF : x.Finite := by rcases hxC with rfl | rfl <;> [exact cPos32_fin; exact cNeg32_fin]
    unfold sparseUnit32; dsimp only
    rw [admit32_of_finite x hxF, admit32_of_finite Binary32.zero b32_zero_fin, tanh_zero]
    have hM := b32_mul_signedZero_eq (Portable.tanh x) .zero
      (portable_tanh_abs_bound x hxF).1 (Or.inl rfl)
    rcases hM with h | h <;> rw [h]
    · left; decide
    · right; decide


end AcornVerif.V2.CsluPerceiving
