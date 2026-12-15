module

public import AcornVerif.V2.CsluZeroObsPart2a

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

theorem recAdvanceTraces_zeroObs_detail (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (_hObs : ∀ j, getB32 obs j = .zero)
    (hEBgSz : rec.traces.eBg.size = 16) (hEBvSz : rec.traces.eBv.size = 16) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec obs fwdG fwdV fwdHNext).val
    ∀ i, i < 16 →
      let g := getB32 fwdG i
      let v := getB32 fwdV i
      let g64 := Conversion.widen (admit32 g)
      let v64 := Conversion.widen (admit32 v)
      let h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur i))
      let a64 := PortableTrig.one64.sub g64
      let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      out.traces.eBg.size = 16 ∧ out.traces.eBv.size = 16 ∧
      getB32 out.traces.eBg i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBg i) g dg ∧
      getB32 out.traces.eBv i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBv i) g dv := by
  unfold Acorn.Cslu.recAdvanceTracesCosted foldNatCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  have hCfgK : (Acorn.Cslu.Config.forWire w).sparseFanIn = 16 := rfl
  rw [hCfgM, hCfgK]
  have hLoop : ∀ rem start (eBg eBv eWg eWv : Array Binary32),
      start + rem = 16 → eBg.size = 16 → eBv.size = 16 →
      (∀ i, start ≤ i → i < 16 → getB32 eBg i = getB32 rec.traces.eBg i ∧
        getB32 eBv i = getB32 rec.traces.eBv i) →
      (∀ i, i < start →
        let g := getB32 fwdG i
        let v := getB32 fwdV i
        let g64 := Conversion.widen (admit32 g)
        let v64 := Conversion.widen (admit32 v)
        let h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
        let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        getB32 eBg i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBg i) g dg ∧
        getB32 eBv i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBv i) g dv) →
      let out := (foldNatRecCosted rem start (eBg, eBv, eWg, eWv) fun (eBg, eBv, eWg, eWv) i =>
        let g := getB32 fwdG i
        let v := getB32 fwdV i
        let g64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps g)
        let v64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
        let h64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
        let dv := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        let eBg' := setB32 eBg i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBg i) g dg)
        let eBv' := setB32 eBv i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBv i) g dv)
        CostedWith.bind
          (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps 16 i g dg dv
            rec.wiring.inIdx obs eWg eWv)
          fun (eWg', eWv') => CostedWith.op .sparseBackprop (eBg', eBv', eWg', eWv')).val
      out.1.size = 16 ∧ out.2.1.size = 16 ∧
      ∀ i, i < 16 →
        let g := getB32 fwdG i
        let v := getB32 fwdV i
        let g64 := Conversion.widen (admit32 g)
        let v64 := Conversion.widen (admit32 v)
        let h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
        let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        getB32 out.1 i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBg i) g dg ∧
        getB32 out.2.1 i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBv i) g dv := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ _ hSum hSz1 hSz2 _ hPre
      have hE : start = 16 := by omega
      subst hE; unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact ⟨hSz1, hSz2, hPre⟩
    | succ rem ih =>
      intro start eBg eBv eWg eWv hSum hSz1 hSz2 hTail hPre
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hTail0 := hTail start le_rfl hStLt
      refine ih (start + 1) _ _ _ _ (by omega) (setB32_size_eq eBg _ _ ▸ hSz1)
        (setB32_size_eq eBv _ _ ▸ hSz2)
        (fun j hj1 hj2 =>
          ⟨by rw [getB32_setB32_ne eBg start j _ (by omega)]; exact (hTail j (by omega) hj2).1,
          by rw [getB32_setB32_ne eBv start j _ (by omega)]; exact (hTail j (by omega) hj2).2⟩)
        (fun j hj => ?_)
      by_cases hLt : j < start
      · rw [getB32_setB32_ne eBg start j _ (by omega), getB32_setB32_ne eBv start j _ (by omega)]
        exact hPre j hLt
      · have hEq : j = start := by omega
        subst hEq
        rw [getB32_setB32_eq eBg j _ (by omega), getB32_setB32_eq eBv j _ (by omega),
          hTail0.1, hTail0.2]
        exact ⟨rfl, rfl⟩
  have hRes := hLoop 16 0 rec.traces.eBg rec.traces.eBv rec.traces.eWg rec.traces.eWv rfl
    hEBgSz hEBvSz (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ h => absurd h (Nat.not_lt_zero _))
  intro i hi
  exact ⟨hRes.1, hRes.2.1, (hRes.2.2 i hi).1, (hRes.2.2 i hi).2⟩

theorem dotWide_even_sum_approx (ws xs : Array Binary32) (base : Nat) (init64 : Binary64)
    (hInitF : init64.Finite) (hInitB : |numerical64 init64| ≤ 10)
    (hXsOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 xs i))
    (hWsFinAll : ∀ i, i < 16 → (getB32 ws (base + i)).Finite)
    (hWsF : ∀ i, i < 16 → i % 2 = 0 → (getB32 ws (base + i)).Finite ∧
      |numerical32 (getB32 ws (base + i))| ≤ 1)
    (hXsF : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 xs i).Finite ∧ |numerical32 (getB32 xs i)| ≤ 1) :
    let out := (Acorn.Cslu.dotWideCosted ws xs 16 base init64).val
    out.Finite ∧
    |numerical64 out - (numerical64 init64 +
      ∑ k ∈ Finset.range 8,
        numerical32 (getB32 ws (base + 2 * k)) * numerical32 (getB32 xs (2 * k)))| ≤
      1 / 1000000 := by
  unfold Acorn.Cslu.dotWideCosted foldNatCosted
  have hLoop : ∀ rem start (acc : Binary64), start + rem = 16 → acc.Finite →
      |numerical64 acc - (numerical64 init64 +
        ∑ k ∈ Finset.range ((start + 1) / 2),
          numerical32 (getB32 ws (base + 2 * k)) * numerical32 (getB32 xs (2 * k)))| ≤
        ((start + 1) / 2 : Nat) * (1 / 10000000 : ℚ) →
      let out := (foldNatRecCosted rem start acc fun s i =>
        let wi := getB32 ws (base + i)
        let xi := getB32 xs i
        let next :=
          if wi == .zero || xi == .zero then s
          else s.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op .readoutDot next).val
      out.Finite ∧
      |numerical64 out - (numerical64 init64 +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 ws (base + 2 * k)) * numerical32 (getB32 xs (2 * k)))| ≤
        8 * (1 / 10000000 : ℚ) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum hAF hAB
      have hE : start = 16 := by omega
      subst hE; unfold foldNatRecCosted; rw [CostedWith.op_val]
      have h16 : (16 + 1) / 2 = 8 := by decide
      rw [h16] at hAB
      exact ⟨hAF, hAB⟩
    | succ rem ih =>
      intro start acc hSum hAF hAB
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hLe8N : (start + 1) / 2 ≤ 8 := by omega
      have hSumLe : |∑ k ∈ Finset.range ((start + 1) / 2),
          numerical32 (getB32 ws (base + 2 * k)) * numerical32 (getB32 xs (2 * k))| ≤ 8 := by
        calc |∑ k ∈ Finset.range ((start + 1) / 2), _|
            ≤ ∑ k ∈ Finset.range ((start + 1) / 2),
                |numerical32 (getB32 ws (base + 2 * k)) * numerical32 (getB32 xs (2 * k))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range ((start + 1) / 2), (1 : ℚ) :=
              Finset.sum_le_sum fun k hk => by
                have hk8 : k < 8 := by
                  have := Finset.mem_range.mp hk; omega
                rw [abs_mul]
                nlinarith [(hWsF (2 * k) (by omega) (by omega)).2,
                  (hXsF (2 * k) (by omega) (by omega)).2,
                  abs_nonneg (numerical32 (getB32 ws (base + 2 * k)))]
          _ = (((start + 1) / 2 : Nat) : ℚ) := by simp
          _ ≤ 8 := by exact_mod_cast hLe8N
      have hAccLe : |numerical64 acc| ≤ 20 := by
        have h1 := abs_le.mp hAB; have h2 := abs_le.mp hInitB; have h3 := abs_le.mp hSumLe
        have hCnt : (((start + 1) / 2 : Nat) : ℚ) ≤ 8 := by exact_mod_cast hLe8N
        rw [abs_le]; constructor <;> nlinarith
      by_cases hEv : start % 2 = 0
      · have hStep : ((start + 1 + 1) / 2 : Nat) = (start + 1) / 2 + 1 := by omega
        have hK : 2 * ((start + 1) / 2) = start := by omega
        have hW := hWsF start hStLt hEv
        have hX := hXsF start hStLt hEv
        by_cases hZ : (getB32 ws (base + start) == .zero || getB32 xs start == .zero) = true
        · rw [ite_eq_left hZ]
          have hProd0 : numerical32 (getB32 ws (base + start)) *
              numerical32 (getB32 xs start) = 0 := by
            rcases Bool.or_eq_true_iff.mp hZ with h1 | h2
            · rw [beq_iff_eq.mp h1, zero32_val, zero_mul]
            · rw [beq_iff_eq.mp h2, zero32_val, mul_zero]
          refine ih (start + 1) acc (by omega) hAF ?_
          rw [hStep, Finset.sum_range_succ, hK, hProd0, add_zero, Nat.cast_add, Nat.cast_one]
          linarith [hAB]
        · rw [ite_eq_right hZ]
          have hM := binary64_mul_finite_error (Conversion.widen (getB32 ws (base + start)))
            (Conversion.widen (getB32 xs start)) (Conversion.widen_finite _ hW.1)
            (Conversion.widen_finite _ hX.1) (by
              rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1, abs_mul]
              nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))])
          set pr := (Conversion.widen (getB32 ws (base + start))).mul
            (Conversion.widen (getB32 xs start))
          have hPrE : |numerical64 pr -
              numerical32 (getB32 ws (base + start)) * numerical32 (getB32 xs start)| ≤
              1 / 10 ^ 10 := by
            have h1 := hM.2
            rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1] at h1
            linarith
          have hPrB : |numerical64 pr| ≤ 2 := by
            have h1 := abs_le.mp hPrE
            have hP : |numerical32 (getB32 ws (base + start)) *
                numerical32 (getB32 xs start)| ≤ 1 := by
              rw [abs_mul]
              nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))]
            have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
          have hA := binary64_add_finite_error acc pr hAF hM.1 (by
            have := abs_le.mp hAccLe; have := abs_le.mp hPrB; rw [abs_le]; constructor <;> linarith)
          refine ih (start + 1) (acc.add pr) (by omega) hA.1 ?_
          rw [hStep, Finset.sum_range_succ, hK, Nat.cast_add, Nat.cast_one]
          have h1 := abs_le.mp hA.2; have h2 := abs_le.mp hAB; have h3 := abs_le.mp hPrE
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      · have hOdd : start % 2 = 1 := by omega
        have hStep : ((start + 1 + 1) / 2 : Nat) = (start + 1) / 2 := by omega
        have hX0 := hXsOdd start hStLt hOdd
        by_cases hZ : (getB32 ws (base + start) == .zero || getB32 xs start == .zero) = true
        · rw [ite_eq_left hZ]
          refine ih (start + 1) acc (by omega) hAF ?_
          rw [hStep]; exact hAB
        · rw [ite_eq_right hZ]
          have hM := mul64_zero_right (Conversion.widen_finite _ (hWsFinAll start hStLt))
            (widen_of_isZero32 hX0)
          have hA := add64_zero_right hAF hM (hAccLe.trans (by norm_num))
          refine ih (start + 1) _ (by omega) hA.1 ?_
          rw [hStep, hA.2]; exact hAB
  have h0 : (((0 + 1) / 2 : Nat) : ℚ) = 0 := by norm_num
  have hRes := hLoop 16 0 init64 rfl hInitF (by
    simp only [Nat.zero_add, Nat.div_eq_of_lt (by decide : 1 < 2), Finset.range_zero,
      Finset.sum_empty, add_zero, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl])
  exact ⟨hRes.1, hRes.2.trans (by norm_num)⟩

end AcornVerif.V2.CsluZeroObs
