module

public import AcornVerif.V2.CsluPerceivingStep4Part1a1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep5

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.PolyKernel AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingStep4

theorem perc_actionPerm_other_inv
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat) (a : Fin 2) :
    π.invFun (otherFin2 a) = otherFin2 (π.invFun a) := by
  have hNe : π.invFun (otherFin2 a) ≠ π.invFun a := fun h =>
    otherFin2_ne a
      ((π.right_inv (otherFin2 a)).symm.trans ((congrArg π.toFun h).trans (π.right_inv a)))
  exact (fin2_eq_or_eq_other (π.invFun a) (π.invFun (otherFin2 a))).resolve_left hNe

theorem perc_permute_singleton_other
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat) (a : Fin 2) :
    permuteActionMask π (singletonMask2 (otherFin2 (π.invFun a))) =
      singletonMask2 (otherFin2 a) := by
  have h := permuteActionMask_singletonMask2 π (otherFin2 (π.invFun a))
  have hTo : π.toFun (otherFin2 (π.invFun a)) = otherFin2 a := by
    rw [← perc_actionPerm_other_inv π a]; exact π.right_inv (otherFin2 a)
  rw [hTo] at h; exact h


private theorem realTanh_linear_approx (x : ℝ) (hx : |x| ≤ 162 / 1000) :
    |realTanh x - (9935 / 10000) * x| ≤ 37 / 100000 := by
  have hNonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 162 / 1000 →
      |realTanh t - (9935 / 10000) * t| ≤ 37 / 100000 := by
    intro t ht0 htB
    have hU : |(2 * t : ℝ)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hSumLo := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      pow_zero, pow_one] at hSumLo
    have hExpLo : 1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 + (2 / 3) * t ^ 4 ≤
        Real.exp (2 * t) := by linarith only [hSumLo]
    have hExp := Real.exp_bound (x := 2 * t) hU (n := 4) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
      pow_zero, pow_one] at hExp
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * t)] at hExp
    have hExpHi : Real.exp (2 * t) ≤
        1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 + (5 / 6) * t ^ 4 := by
      linarith only [(abs_le.mp hExp).2]
    have hDen : 0 < 1 + Real.exp (2 * t) := by linarith [Real.exp_pos (2 * t)]
    have hTanhEq : realTanh t = (Real.exp (2 * t) - 1) / (1 + Real.exp (2 * t)) := by
      rw [realTanh_eq_expm1]; congr 1; ring
    have hTLo : t - t ^ 3 / 3 ≤ realTanh t := by
      rw [hTanhEq, le_div_iff₀ hDen]
      have hC : 0 ≤ 1 - t + t ^ 3 / 3 := by
        have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3; linarith only [htB, h3]
      have hM := mul_le_mul_of_nonneg_left hExpLo hC
      have hId : (1 - t + t ^ 3 / 3) *
            (1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 + (2 / 3) * t ^ 4) -
            (1 + t - t ^ 3 / 3) = (4 / 9) * t ^ 6 + (2 / 9) * t ^ 7 := by ring
      have hP : 0 ≤ (4 / 9) * t ^ 6 + (2 / 9) * t ^ 7 := by
        have h6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
        have h7 : 0 ≤ t ^ 7 := pow_nonneg ht0 7
        linarith only [h6, h7]
      linarith only [hM, hId, hP]
    have hTHi : realTanh t ≤ t - (3 / 10) * t ^ 3 := by
      rw [hTanhEq, div_le_iff₀ hDen]
      have hC : 0 ≤ 1 - t + (3 / 10) * t ^ 3 := by
        have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3; linarith only [htB, h3]
      have hM := mul_le_mul_of_nonneg_left hExpHi hC
      have hId : (1 + t - (3 / 10) * t ^ 3) - (1 - t + (3 / 10) * t ^ 3) *
            (1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 + (5 / 6) * t ^ 4) =
          (1 / 15) * t ^ 3 - (1 / 10) * t ^ 4 + (7 / 30) * t ^ 5 -
            (2 / 5) * t ^ 6 - (1 / 4) * t ^ 7 := by ring
      have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
      have h5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
      have hT4 : t ^ 4 ≤ t ^ 3 / 5 := by
        nlinarith only [h3, htB, show t ^ 4 = t ^ 3 * t by ring]
      have hT6 : t ^ 6 ≤ t ^ 3 / 125 := by
        have h2 : t ^ 2 ≤ 1 / 25 := by nlinarith only [ht0, htB]
        have h3b : t ^ 3 ≤ 1 / 125 := by
          nlinarith only [h2, ht0, htB, show t ^ 3 = t ^ 2 * t by ring]
        nlinarith only [h3, h3b, show t ^ 6 = t ^ 3 * t ^ 3 by ring]
      have hT7 : t ^ 7 ≤ t ^ 3 / 125 := by
        have h6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
        nlinarith only [h6, hT6, htB, show t ^ 7 = t ^ 6 * t by ring]
      have hP : 0 ≤ (1 / 15) * t ^ 3 - (1 / 10) * t ^ 4 + (7 / 30) * t ^ 5 -
          (2 / 5) * t ^ 6 - (1 / 4) * t ^ 7 := by
        linarith only [h3, h5, hT4, hT6, hT7]
      linarith only [hM, hId, hP]
    rw [abs_le]; constructor
    · have hSq : t ^ 2 ≤ (162 / 1000) ^ 2 := by nlinarith only [ht0, htB]
      have hCub : t ^ 3 / 3 - (65 / 10000) * t ≤ 37 / 100000 := by
        have hFac : t ^ 3 / 3 - (65 / 10000) * t = t * (t ^ 2 / 3 - 65 / 10000) := by ring
        rw [hFac]
        by_cases hSign : t ^ 2 / 3 - 65 / 10000 ≤ 0
        · nlinarith only [ht0, hSign]
        · nlinarith only [ht0, htB, hSq, hSign]
      linarith only [hTLo, hCub]
    · have hId : (37 / 100000 : ℝ) - ((65 / 10000) * t - (3 / 10) * t ^ 3) =
          (3 / 10) * (t - 85 / 1000) ^ 2 * (t + 170 / 1000) +
          (1 / 400000) * t + 61 / 40000000 := by ring
      have hNN : 0 ≤ (3 / 10) * (t - 85 / 1000) ^ 2 * (t + 170 / 1000) := by
        nlinarith only [sq_nonneg (t - 85 / 1000), ht0]
      linarith only [hTHi, hId, hNN, ht0]
  by_cases hx0 : 0 ≤ x
  · exact hNonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx)
  · push Not at hx0
    have hNeg := hNonneg (-x) (by linarith) (by rwa [abs_of_neg hx0] at hx)
    rw [realTanh_odd] at hNeg
    have hEq : realTanh x - (9935 / 10000) * x = -(-realTanh x - (9935 / 10000) * -x) := by ring
    rwa [hEq, abs_neg]

theorem perc_step5_pool1_actUnit (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 h5Arr feats5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hH5B : ∀ i, i < 16 → (getB32 h5Arr i).Finite ∧ |numerical32 (getB32 h5Arr i)| ≤ 1 / 2)
    (hSumOdd : ∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k + 1))| ≤ 398 / 1000)
    (hF5 : ∀ u, 32 ≤ u → u < 64 → getB32 feats5 u =
      (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse s5.cross
        obs5 h5Arr u).val.1) :
    ∀ pu, pu = 6 ∨ pu = 9 ∨ pu = 19 ∨ pu = 22 →
      let u := 32 + pu
      let sgn : ℚ := if pu = 6 ∨ pu = 19 then cSign cPos else 1
      let qEx : ℚ := numerical32 (getB32 s5.sparse.gateB u) +
        ∑ k ∈ Finset.range 8, percGW0 seed pu (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))
      |qEx| ≤ 162 / 1000 ∧
      |numerical32 (getB32 feats5 u) - sgn * percTanhC * ((9935 / 10000) * qEx)| ≤
        25 / 100000 := by
  have hI := cslu_init_perc_props seed
  have hT := percTanhC_bounds
  intro pu hpu
  dsimp only
  set u := 32 + pu
  have hIdx : getNat s5.cross.pool1ValIdx (u - 32) = (pu * 5 + 3) % 64 := by
    rw [h5.cross_idx_eq, show u - 32 = pu by omega]
    exact hI.pool1ValIdx pu (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)
  let x : Binary32 := if pu = 6 ∨ pu = 19 then (if cPos then cPos32 else cNeg32) else cPos32
  have hOX : getB32 obs5 (getNat s5.cross.pool1ValIdx (u - 32)) = x := by
    rw [hIdx, hObs5]
    rcases hpu with rfl | rfl | rfl | rfl
    · rw [percPool1_ch_6]; simp [x]
    · rw [percPool1_ch_9]; simp [x]
    · rw [percPool1_ch_19]; simp [x]
    · rw [percPool1_ch_22]; simp [x]
  have hxC : x = cPos32 ∨ x = cNeg32 := by
    dsimp only [x]; split
    · cases cPos <;> [exact Or.inr rfl; exact Or.inl rfl]
    · exact Or.inl rfl
  have hAct := forwardPool1Unit_active_exact s5.sparse s5.cross obs5 h5Arr u x
    ((h5.valB_bound u (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)).2.2.2 (by omega))
    ((h5.valW_eq (u * 8)).2.2 u (by omega) (by rcases hpu with rfl | rfl | rfl | rfl <;> omega))
    hOX hxC
    ⟨(h5.gateB_props u (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)).1,
      ((h5.gateB_props u (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)).2.2.2.1
        (by omega)).trans (by norm_num)⟩
    (fun i hi => ⟨(h5.gwMem_eq (u - 32) i
      (by rcases hpu with rfl | rfl | rfl | rfl <;> omega) hi).1, by
        rw [(h5.gwMem_eq (u - 32) i (by rcases hpu with rfl | rfl | rfl | rfl <;> omega) hi).2]
        exact (hI.gateWMem (u - 32) i
          (by rcases hpu with rfl | rfl | rfl | rfl <;> omega) hi).2.2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hH5B i hi).1, (hH5B i hi).2.trans (by norm_num)⟩)
  set res := (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse s5.cross obs5 h5Arr u).val
  have hSumOddEq : (∑ i ∈ Finset.range 16,
      numerical32 (getB32 s5.cross.gateWMem ((u - 32) * 16 + i)) *
        numerical32 (getB32 h5Arr i)) =
      ∑ k ∈ Finset.range 8, percGW0 seed pu (2 * k + 1) *
        numerical32 (getB32 h5Arr (2 * k + 1)) := by
    have hRec : ∀ n, n ≤ 8 → (∑ i ∈ Finset.range (2 * n),
        numerical32 (getB32 s5.cross.gateWMem ((u - 32) * 16 + i)) *
          numerical32 (getB32 h5Arr i)) =
        ∑ k ∈ Finset.range n, percGW0 seed pu (2 * k + 1) *
          numerical32 (getB32 h5Arr (2 * k + 1)) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ,
          show u - 32 = pu by omega,
          (h5.gwMem_eq pu (2 * n) (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)
            (by omega)).2,
          (h5.gwMem_eq pu (2 * n + 1) (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)
            (by omega)).2]
        have hEvZ : percGW0 seed pu (2 * n) = 0 := by
          unfold percGW0
          rw [(hI.gateWMem pu (2 * n) (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)
            (by omega)).2.1 (by omega), b32_zero_num]
        rw [hEvZ, zero_mul, add_zero]
    exact hRec 8 le_rfl
  have hQExB : |numerical32 (getB32 s5.sparse.gateB u) +
      ∑ k ∈ Finset.range 8, percGW0 seed pu (2 * k + 1) *
        numerical32 (getB32 h5Arr (2 * k + 1))| ≤ 162 / 1000 := by
    have hS : |∑ k ∈ Finset.range 8, percGW0 seed pu (2 * k + 1) *
        numerical32 (getB32 h5Arr (2 * k + 1))| ≤ 142 / 1000 := by
      calc |∑ k ∈ Finset.range 8, _|
          ≤ ∑ k ∈ Finset.range 8, |percGW0 seed pu (2 * k + 1) *
              numerical32 (getB32 h5Arr (2 * k + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range 8, (3537 / 10000) * |numerical32 (getB32 h5Arr (2 * k + 1))| :=
            Finset.sum_le_sum fun k hk => by
              have hk8 : k < 8 := Finset.mem_range.mp hk
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hI.gateWMem pu (2 * k + 1)
                (by rcases hpu with rfl | rfl | rfl | rfl <;> omega) (by omega)).2.2
                (abs_nonneg _)
        _ = (3537 / 10000) * ∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k + 1))| := by
            rw [← Finset.mul_sum]
        _ ≤ 142 / 1000 := by linarith only [hSumOdd]
    have hGB := (h5.gateB_props u (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)).2.2.2.1
      (by omega)
    exact (abs_add_le _ _).trans (by linarith only [hGB, hS])
  have hQE := hAct.2.2.2.1; rw [hSumOddEq] at hQE
  have hXF : x.Finite := by
    rcases hxC with hX | hX <;> rw [hX]
    · exact cPos32_fin
    · exact cNeg32_fin
  have hTanhX : (Portable.tanh x).Finite ∧
      numerical32 (Portable.tanh x) =
        (if pu = 6 ∨ pu = 19 then cSign cPos else 1) * percTanhC := by
    have hCN : cPos32.negate = cNeg32 := by decide
    have hNegN : numerical32 (Portable.tanh cNeg32) = -percTanhC := by
      rw [← hCN, tanh_odd cPos32 cPos32_fin]; rfl
    dsimp only [x]
    split
    · cases cPos
      · simp only [Bool.false_eq_true, ↓reduceIte, cSign, neg_one_mul]
        exact ⟨(tanh_error_one_ulp cNeg32 cNeg32_fin).1, hNegN⟩
      · simp only [↓reduceIte, cSign, one_mul]; exact ⟨hT.1, rfl⟩
    · simp only [one_mul]; exact ⟨hT.1, rfl⟩
  refine ⟨hQExB, ?_⟩
  rw [hF5 u (by omega) (by rcases hpu with rfl | rfl | rfl | rfl <;> omega), hAct.1]
  unfold sparseUnit32; dsimp only
  rw [admit32_of_finite _ hXF, admit32_of_finite _ hAct.2.2.1]
  set tq := Portable.tanh res.2.2
  have hTQ := tanh_error_one_ulp res.2.2 hAct.2.2.1
  have hTQB := tanh_bounds res.2.2 hAct.2.2.1
  have hTQAbs : |numerical32 tq| ≤ 1 := abs_le.mpr hTQB
  have hTQErr : |(numerical32 tq : ℝ) - realTanh (numerical32 res.2.2 : ℝ)| ≤ 1 / 4000000 :=
    (hTQ.2.trans (ulp32_le_one_p (by exact_mod_cast hTQAbs))).trans (by norm_num)
  set qEx : ℚ := numerical32 (getB32 s5.sparse.gateB u) +
    ∑ k ∈ Finset.range 8, percGW0 seed pu (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))
  have hTQLin : |numerical32 tq - (9935 / 10000) * qEx| ≤ 381 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hLip := realTanh_lipschitz (qEx : ℝ) (numerical32 res.2.2 : ℝ)
    have hQER : |(numerical32 res.2.2 : ℝ) - (qEx : ℝ)| ≤ 1 / 100000 := by
      simpa [Rat.cast_abs, Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr hQE
    have hQBR : |(qEx : ℝ)| ≤ 162 / 1000 := by
      simpa [Rat.cast_abs] using (Rat.cast_le (K := ℝ)).mpr hQExB
    have hLin := realTanh_linear_approx (qEx : ℝ) hQBR
    have h1 := abs_le.mp hTQErr; have h2 := abs_le.mp (hLip.trans hQER)
    have h3 := abs_le.mp hLin
    rw [abs_le]; constructor <;> linarith
  have hM := b32_mul_rel (Portable.tanh x) tq hTanhX.1 hTQ.1 (by
    rw [abs_mul, hTanhX.2, abs_mul]
    have hSgnA : |(if pu = 6 ∨ pu = 19 then cSign cPos else (1 : ℚ))| = 1 := by
      split <;> [exact cSign_abs cPos; norm_num]
    rw [hSgnA, one_mul, abs_of_nonneg (by linarith only [hT.2.1])]
    nlinarith only [hT.2.2, hTQAbs, abs_nonneg (numerical32 tq)])
  rw [admit32_of_finite _ hM.1]
  have h1 := abs_le.mp hM.2; rw [hTanhX.2] at h1
  have h2 : |(if pu = 6 ∨ pu = 19 then cSign cPos else (1 : ℚ)) * percTanhC *
      (numerical32 tq - (9935 / 10000) * qEx)| ≤ 246 / 1000000 := by
    rw [abs_mul, abs_mul]
    have hSgnA : |(if pu = 6 ∨ pu = 19 then cSign cPos else (1 : ℚ))| = 1 := by
      split <;> [exact cSign_abs cPos; norm_num]
    rw [hSgnA, one_mul, abs_of_nonneg (by linarith only [hT.2.1])]
    nlinarith only [hTQLin, hT.2.2, abs_nonneg (numerical32 tq - (9935 / 10000) * qEx)]
  have h2' := abs_le.mp h2
  rw [abs_le]; constructor <;> linarith

end AcornVerif.V2.CsluPerceivingStep5
