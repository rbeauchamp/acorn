module

public import AcornVerif.V2.CsluPerceivingStep5FwdPart1a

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

theorem perc_step5_q_bounds (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 feats5 h5Arr : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hF5P0 : ∀ u, u < 32 → getB32 feats5 u =
      (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse obs5 u).val.1)
    (hF5P1 : ∀ u, 32 ≤ u → u < 64 → getB32 feats5 u =
      (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse s5.cross
        obs5 h5Arr u).val.1)
    (hH5B : ∀ i, i < 16 → (getB32 h5Arr i).Finite ∧ |numerical32 (getB32 h5Arr i)| ≤ 1 / 2)
    (hSum16 : ∑ i ∈ Finset.range 16, |numerical32 (getB32 h5Arr i)| ≤ 1) :
    let qVals5 :=
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 feats5 h5Arr).val
    ∀ a : Fin 2,
      let q := getB32 qVals5 a.val
      let ex := numerical32 (getB32 s5.head.wBias a.val) +
        (∑ k ∈ Finset.range 64,
          numerical32 (getB32 s5.head.wLin (a.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
        (∑ u ∈ Finset.range 64,
          numerical32 (getB32 s5.head.wNl (a.val * 64 + u)) * numerical32 (getB32 feats5 u)) +
        (∑ i ∈ Finset.range 16,
          numerical32 (getB32 s5.memHead.wMem (a.val * 16 + i)) *
            numerical32 (getB32 h5Arr i))
      q.Finite ∧ |numerical32 q - ex| ≤ 1 / 100000 ∧ |numerical32 q| ≤ 1 := by
  let a1 := otherFin2 a0
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hI := cslu_init_perc_props seed
  dsimp only; intro a
  have hFeats1 : ∀ u, u < 64 → (getB32 feats5 u).Finite ∧
      |numerical32 (getB32 feats5 u)| ≤ 1 := by
    intro u hu
    by_cases h32 : u < 32
    · rw [hF5P0 u h32]
      have hObsP : ∀ i, (getB32 obs5 i).Finite ∧ (percSupport i = false → getB32 obs5 i = .zero) ∧
          |numerical32 (getB32 obs5 i)| ≤ 77 / 100 := fun i => by
        refine ⟨?_, fun hS => ?_, ?_⟩
        · rw [hObs5 i]; split
          · cases cPos <;> [exact cNeg32_fin; exact cPos32_fin]
          · split <;> [exact cPos32_fin; exact b32_zero_fin]
        · unfold percSupport at hS
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hS
          rw [hObs5 i, ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [hObs5 i]; split
          · cases cPos <;> simp only [Bool.false_eq_true, ↓reduceIte, cPos32_num, cNeg32_num] <;>
              norm_num
          · split
            · rw [cPos32_num]; norm_num
            · rw [b32_zero_num, abs_zero]; norm_num
      have hP0 := forwardPool0Unit_perc_bound s5.sparse obs5 (192 / 10000) u h32
        (fun k hk => ⟨(h5.valW_eq k).1, by rw [(h5.valW_eq k).2.1]; exact (hI.valWP0 k hk).2⟩)
        (fun k => ⟨(h5.gateW_eq k).1, by rw [(h5.gateW_eq k).2]; exact (hI.gateW k).2⟩)
        (Or.inr rfl)
        ⟨(h5.valB_bound u hu).1, (h5.valB_bound u hu).2.1 h32, fun h0 => by norm_num at h0,
          (h5.valB_bound u hu).2.2.1 h32⟩
        ⟨(h5.gateB_props u hu).1, (h5.gateB_props u hu).2.1 h32, fun h0 => by norm_num at h0,
          (h5.gateB_props u hu).2.2.1 h32⟩ hObsP
      rw [ite_eq_right (by norm_num)] at hP0
      exact ⟨hP0.1, hP0.2.2.2.trans (percB5_le_one hu)⟩
    · rw [hF5P1 u (by omega) hu]
      by_cases hSup : percPool1Support (u - 32) = true
      · have hCh := (percPool1Support_iff (u - 32) (by omega)).mp hSup
        have hIdx : getNat s5.cross.pool1ValIdx (u - 32) = ((u - 32) * 5 + 3) % 64 := by
          rw [h5.cross_idx_eq]; exact hI.pool1ValIdx (u - 32) (by omega)
        let x : Binary32 := if (u - 32) = 6 ∨ (u - 32) = 19 then
          (if cPos then cPos32 else cNeg32) else cPos32
        have hOX : getB32 obs5 (getNat s5.cross.pool1ValIdx (u - 32)) = x := by
          rw [hIdx, hObs5]
          rcases hCh with h6 | h9 | h19 | h22
          · rw [h6, percPool1_ch_6]; simp [x, h6]
          · rw [h9, percPool1_ch_9]; simp [x, h9]
          · rw [h19, percPool1_ch_19]; simp [x, h19]
          · rw [h22, percPool1_ch_22]; simp [x, h22]
        have hxC : x = cPos32 ∨ x = cNeg32 := by
          dsimp only [x]; split
          · cases cPos <;> [exact Or.inr rfl; exact Or.inl rfl]
          · exact Or.inl rfl
        have hAct := forwardPool1Unit_active_exact s5.sparse s5.cross obs5 h5Arr u x
          ((h5.valB_bound u hu).2.2.2 (by omega)) ((h5.valW_eq (u * 8)).2.2 u (by omega) hu)
          hOX hxC
          ⟨(h5.gateB_props u hu).1,
            ((h5.gateB_props u hu).2.2.2.1 (by omega)).trans (by norm_num)⟩
          (fun i hi => ⟨(h5.gwMem_eq (u - 32) i (by omega) hi).1, by
            rw [(h5.gwMem_eq (u - 32) i (by omega) hi).2]
            exact (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
          (fun i hi => ⟨(hH5B i hi).1, (hH5B i hi).2.trans (by norm_num)⟩)
        set res := (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps cfg s5.sparse
          s5.cross obs5 h5Arr u).val
        have hQB : |numerical32 res.2.2| ≤ 15 / 10 := by
          have hS : |∑ i ∈ Finset.range 16,
              numerical32 (getB32 s5.cross.gateWMem ((u - 32) * 16 + i)) *
                numerical32 (getB32 h5Arr i)| ≤ 142 / 100 := by
            calc |∑ i ∈ Finset.range 16, _|
                ≤ ∑ i ∈ Finset.range 16,
                    |numerical32 (getB32 s5.cross.gateWMem ((u - 32) * 16 + i)) *
                      numerical32 (getB32 h5Arr i)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i ∈ Finset.range 16, (if i % 2 = 1 then (3537 / 10000) * (1 / 2) else 0) :=
                  Finset.sum_le_sum fun i hi => by
                    have hi16 : i < 16 := Finset.mem_range.mp hi
                    by_cases hEv : i % 2 = 0
                    · rw [ite_eq_right (by omega), (h5.gwMem_eq (u - 32) i (by omega) hi16).2]
                      unfold percGW0
                      rw [(hI.gateWMem (u - 32) i (by omega) hi16).2.1 hEv, b32_zero_num,
                        zero_mul, abs_zero]
                    · rw [ite_eq_left (by omega), abs_mul,
                        (h5.gwMem_eq (u - 32) i (by omega) hi16).2]
                      exact mul_le_mul (hI.gateWMem (u - 32) i (by omega) hi16).2.2
                        (hH5B i hi16).2 (abs_nonneg _) (by norm_num)
              _ ≤ 142 / 100 := by simp [Finset.sum_range_succ]; norm_num
          have h1 := abs_le.mp hAct.2.2.2.1; have h2 := abs_le.mp hS
          have h3 := abs_le.mp ((h5.gateB_props u hu).2.2.2.1 (by omega))
          rw [abs_le]; constructor <;> linarith
        have hXF : x.Finite := by
          rcases hxC with hX | hX <;> rw [hX]
          · exact cPos32_fin
          · exact cNeg32_fin
        have hTF : (Portable.tanh x).Finite ∧ |numerical32 (Portable.tanh x)| ≤ 643 / 1000 := by
          have hCN : cPos32.negate = cNeg32 := by decide
          have hT := percTanhC_bounds
          have hTNN : 0 ≤ numerical32 (Portable.tanh cPos32) := by
            change 0 ≤ percTanhC; linarith only [hT.2.1]
          rcases hxC with hX | hX <;> rw [hX]
          · exact ⟨hT.1, by rw [abs_of_nonneg hTNN]; exact hT.2.2⟩
          · refine ⟨(tanh_error_one_ulp cNeg32 cNeg32_fin).1, ?_⟩
            rw [← hCN, tanh_odd cPos32 cPos32_fin, abs_neg, abs_of_nonneg hTNN]
            exact hT.2.2
        rw [hAct.1]; unfold sparseUnit32; dsimp only
        rw [admit32_of_finite _ hXF, admit32_of_finite _ hAct.2.2.1]
        have hTQ := tanh_error_one_ulp res.2.2 hAct.2.2.1
        have hTQB : |numerical32 (Portable.tanh res.2.2)| ≤ 1 :=
          abs_le.mpr (tanh_bounds res.2.2 hAct.2.2.1)
        have hM := b32_mul_rel (Portable.tanh x) (Portable.tanh res.2.2) hTF.1 hTQ.1 (by
          rw [abs_mul]
          nlinarith [hTF.2, hTQB, abs_nonneg (numerical32 (Portable.tanh x))])
        rw [admit32_of_finite _ hM.1]
        refine ⟨hM.1, ?_⟩
        have h1 := abs_le.mp hM.2
        have hP : |numerical32 (Portable.tanh x) * numerical32 (Portable.tanh res.2.2)| ≤
            65 / 100 := by
          rw [abs_mul]
          exact (mul_le_mul hTF.2 hTQB (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
      · have hSupF : percPool1Support (u - 32) = false := Bool.eq_false_iff.mpr hSup
        have hIdx : getNat s5.cross.pool1ValIdx (u - 32) = ((u - 32) * 5 + 3) % 64 := by
          rw [h5.cross_idx_eq]; exact hI.pool1ValIdx (u - 32) (by omega)
        have hNotIn : ¬ (32 ≤ ((u - 32) * 5 + 3) % 64 ∧ ((u - 32) * 5 + 3) % 64 < 36) ∧
            ¬ (48 ≤ ((u - 32) * 5 + 3) % 64 ∧ ((u - 32) * 5 + 3) % 64 < 52) := by
          unfold percPool1Support percSupport at hSupF
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            decide_eq_false_iff_not] at hSupF
          omega
        have hOZ : getB32 obs5 (getNat s5.cross.pool1ValIdx (u - 32)) = .zero := by
          rw [hIdx, hObs5, ite_eq_right hNotIn.1, ite_eq_right hNotIn.2]
        have hZ := forwardPool1Unit_zeroObs_exact s5.sparse s5.cross obs5 h5Arr u
          ((h5.valB_bound u hu).2.2.2 (by omega)) hOZ
          ⟨(h5.gateB_props u hu).1,
            ((h5.gateB_props u hu).2.2.2.1 (by omega)).trans (by norm_num)⟩
          (fun i hi => ⟨(h5.gwMem_eq (u - 32) i (by omega) hi).1, by
            rw [(h5.gwMem_eq (u - 32) i (by omega) hi).2]
            exact (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
          (fun i hi => ⟨(hH5B i hi).1, (hH5B i hi).2.trans (by norm_num)⟩)
        rcases hZ.1 with h | h <;> rw [h]
        · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
        · exact ⟨by decide, by rw [negZero32_num_s, abs_zero]; norm_num⟩
  have hWBA : (getB32 s5.head.wBias a.val).Finite ∧ |numerical32 (getB32 s5.head.wBias a.val)| ≤
      7 / 100 := by
    rcases fin2_eq_or_eq_other a0 a with hEq | hEq
    · rw [hEq]; refine ⟨h5.wBias_a0.1, ?_⟩
      have h1 : |rSign rPos * numerical32 (getB32 s5.head.wBias a0.val)| =
          |numerical32 (getB32 s5.head.wBias a0.val)| := by rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [h5.wBias_a0.2.1, h5.wBias_a0.2.2]
    · rw [hEq]; refine ⟨h5.wBias_a1.1, ?_⟩
      have h1 : |rSign rPos * numerical32 (getB32 s5.head.wBias a1.val)| =
          |numerical32 (getB32 s5.head.wBias a1.val)| := by rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [h5.wBias_a1.2.1, h5.wBias_a1.2.2]
  have hWLinA : ∀ k, k < 64 → (getB32 s5.head.wLin (a.val * 64 + k)).Finite ∧
      |numerical32 (getB32 s5.head.wLin (a.val * 64 + k))| ≤ 2 / 1000 := by
    intro k hk
    rcases fin2_eq_or_eq_other a0 a with rfl | rfl
    · rw [h5.wLin_a0 k hk]; split
      · cases rPos
        · exact ⟨wStepM_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
        · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
      · split
        · cases rPos
          · exact ⟨wStepM_fin,
              by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
          · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
        · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
    · have hW := h5.wLin_a1 k hk; refine ⟨hW.1, ?_⟩
      have hC := cPos32_bounds_p
      by_cases h32 : 32 ≤ k ∧ k < 36
      · have h1 := abs_le.mp (hW.2.1 h32)
        have hP : |-rSign rPos * numerical32 cPos32 / 512| ≤ 15 / 10000 := by
          rw [abs_div, abs_mul, abs_neg, rSign_abs, one_mul,
            abs_of_nonneg (by linarith only [hC.1]), abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
          linarith only [hC.2]
        have hP' := abs_le.mp hP
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
      · by_cases h48 : 48 ≤ k ∧ k < 52
        · have h1 := abs_le.mp (hW.2.2.1 h48)
          have hP : |rSign rPos * numerical32 cPos32 / 512| ≤ 15 / 10000 := by
            rw [abs_div, abs_mul, rSign_abs, one_mul,
              abs_of_nonneg (by linarith only [hC.1]),
              abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
            linarith only [hC.2]
          have hP' := abs_le.mp hP
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
        · rw [hW.2.2.2 h32 h48, abs_zero]; norm_num
  have hObsA : ∀ k, k < 64 → (getB32 obs5 k).Finite ∧ |numerical32 (getB32 obs5 k)| ≤ 1 := by
    intro k _; rw [hObs5 k]; split
    · cases cPos <;>
        [exact ⟨cNeg32_fin, by simp only [Bool.false_eq_true, ↓reduceIte, cNeg32_num]; norm_num⟩;
         exact ⟨cPos32_fin, by simp only [↓reduceIte, cPos32_num]; norm_num⟩]
    · split
      · exact ⟨cPos32_fin, by rw [cPos32_num]; norm_num⟩
      · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  have hWNlA : ∀ u, u < 64 → (getB32 s5.head.wNl (a.val * 64 + u)).Finite ∧
      |numerical32 (getB32 s5.head.wNl (a.val * 64 + u))| ≤ 620 / 10000 := by
    intro u hu
    by_cases h32 : u < 32
    · rcases fin2_eq_or_eq_other a0 a with rfl | rfl
      · exact ⟨(h5.wNl_p0_a0 u h32).1,
          (h5.wNl_p0_a0 u h32).2.1.trans (by linarith only [percB0_le_one hu])⟩
      · exact ⟨(h5.wNl_p0_a1 u h32).1,
          (h5.wNl_p0_a1 u h32).2.1.trans (by linarith only [percB0_le_one hu])⟩
    · have hW := h5.wNl_p1 a u (by omega) hu; refine ⟨hW.1, ?_⟩
      rw [hW.2]; unfold percWNl0
      rcases a with ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simpa using (hI.wNlP1 u (by omega) hu).2.2.1
      · simpa using (hI.wNlP1 u (by omega) hu).2.2.2.1
  have hWMemA : ∀ i, i < 16 → (getB32 s5.memHead.wMem (a.val * 16 + i)).Finite ∧
      |numerical32 (getB32 s5.memHead.wMem (a.val * 16 + i))| ≤ 9 / 100 := by
    intro i hi
    rcases fin2_eq_or_eq_other a0 a with hEq | hEq
    · rw [hEq]; refine ⟨(h5.wMem_a0 i hi).1, ?_⟩
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)))
        (percW0 seed a0 i)
      linarith only [h1, (h5.wMem_a0 i hi).2, percW0_abs_le seed a0 i hi]
    · rw [hEq]; refine ⟨(h5.wMem_a1 i hi).1, ?_⟩
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)))
        (percW0 seed a1 i)
      linarith only [h1, (h5.wMem_a1 i hi).2, percW0_abs_le seed a1 i hi]
  have hSumSmall : |numerical32 (getB32 s5.head.wBias a.val) +
      (∑ k ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wLin (a.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
      (∑ u ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wNl (a.val * 64 + u)) * numerical32 (getB32 feats5 u)) +
      (∑ i ∈ Finset.range 16,
        numerical32 (getB32 s5.memHead.wMem (a.val * 16 + i)) *
          numerical32 (getB32 h5Arr i))| ≤ 3 / 4 := by
    have hS1 : |∑ k ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wLin (a.val * 64 + k)) * numerical32 (getB32 obs5 k)| ≤
        13 / 100 := by
      calc |∑ k ∈ Finset.range 64, _|
          ≤ ∑ k ∈ Finset.range 64, |numerical32 (getB32 s5.head.wLin (a.val * 64 + k)) *
              numerical32 (getB32 obs5 k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range 64, (2 / 1000 : ℚ) := Finset.sum_le_sum fun k hk => by
            rw [abs_mul]; nlinarith [(hWLinA k (Finset.mem_range.mp hk)).2,
              (hObsA k (Finset.mem_range.mp hk)).2,
              abs_nonneg (numerical32 (getB32 s5.head.wLin (a.val * 64 + k)))]
        _ ≤ 13 / 100 := by simp; norm_num
    have hS2 : |∑ u ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wNl (a.val * 64 + u)) *
          numerical32 (getB32 feats5 u)| ≤ 32 / 100 := by
      rw [show (64 : Nat) = 32 + 32 by rfl, Finset.sum_range_add]
      have hP0S : |∑ u ∈ Finset.range 32,
          numerical32 (getB32 s5.head.wNl (a.val * 64 + u)) *
            numerical32 (getB32 feats5 u)| ≤ 7 / 100 := by
        calc |∑ u ∈ Finset.range 32, _|
            ≤ ∑ u ∈ Finset.range 32, |numerical32 (getB32 s5.head.wNl (a.val * 64 + u)) *
                numerical32 (getB32 feats5 u)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range 32, (2 / 1000 : ℚ) := Finset.sum_le_sum fun u hu => by
              have hu32 : u < 32 := Finset.mem_range.mp hu
              rw [abs_mul]
              have hW : |numerical32 (getB32 s5.head.wNl (a.val * 64 + u))| ≤ 2 / 1000 := by
                rcases fin2_eq_or_eq_other a0 a with rfl | rfl
                · exact (h5.wNl_p0_a0 u hu32).2.1.trans
                    (by linarith only [percB0_le_one (by omega : u < 64)])
                · exact (h5.wNl_p0_a1 u hu32).2.1.trans
                    (by linarith only [percB0_le_one (by omega : u < 64)])
              nlinarith [hW, (hFeats1 u (by omega)).2,
                abs_nonneg (numerical32 (getB32 s5.head.wNl (a.val * 64 + u)))]
          _ ≤ 7 / 100 := by simp; norm_num
      have hP1S : |∑ pu ∈ Finset.range 32,
          numerical32 (getB32 s5.head.wNl (a.val * 64 + (32 + pu))) *
            numerical32 (getB32 feats5 (32 + pu))| ≤ 25 / 100 := by
        have hSub4 : ({6, 9, 19, 22} : Finset Nat) ⊆ Finset.range 32 := by decide
        have hEq4 : (∑ pu ∈ Finset.range 32,
            numerical32 (getB32 s5.head.wNl (a.val * 64 + (32 + pu))) *
              numerical32 (getB32 feats5 (32 + pu))) =
            ∑ pu ∈ ({6, 9, 19, 22} : Finset Nat),
              numerical32 (getB32 s5.head.wNl (a.val * 64 + (32 + pu))) *
                numerical32 (getB32 feats5 (32 + pu)) := by
          symm; refine Finset.sum_subset hSub4 fun pu hpu hNot => ?_
          have hpu32 : pu < 32 := Finset.mem_range.mp hpu
          have hNe4 : ¬ (pu = 6 ∨ pu = 9 ∨ pu = 19 ∨ pu = 22) := fun h =>
            hNot (by rcases h with rfl | rfl | rfl | rfl <;> decide)
          have hSupF : percPool1Support pu = false := by
            by_contra hT; exact hNe4 ((percPool1Support_iff pu hpu32).mp
              (Bool.eq_true_of_not_eq_false hT))
          have hIdx : getNat s5.cross.pool1ValIdx (32 + pu - 32) = (pu * 5 + 3) % 64 := by
            rw [h5.cross_idx_eq, show 32 + pu - 32 = pu by omega]; exact hI.pool1ValIdx pu hpu32
          have hNotIn : ¬ (32 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 36) ∧
              ¬ (48 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 52) := by
            unfold percPool1Support percSupport at hSupF
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at hSupF
            omega
          have hOZ : getB32 obs5 (getNat s5.cross.pool1ValIdx (32 + pu - 32)) = .zero := by
            rw [hIdx, hObs5, ite_eq_right hNotIn.1, ite_eq_right hNotIn.2]
          have hZ := forwardPool1Unit_zeroObs_exact s5.sparse s5.cross obs5 h5Arr (32 + pu)
            ((h5.valB_bound (32 + pu) (by omega)).2.2.2 (by omega)) hOZ
            ⟨(h5.gateB_props (32 + pu) (by omega)).1,
              ((h5.gateB_props (32 + pu) (by omega)).2.2.2.1 (by omega)).trans (by norm_num)⟩
            (fun i hi => ⟨(h5.gwMem_eq (32 + pu - 32) i (by omega) hi).1, by
              rw [(h5.gwMem_eq (32 + pu - 32) i (by omega) hi).2]
              exact (hI.gateWMem (32 + pu - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
            (fun i hi => ⟨(hH5B i hi).1, (hH5B i hi).2.trans (by norm_num)⟩)
          rw [hF5P1 (32 + pu) (by omega) (by omega)]
          rcases hZ.1 with h | h
          · rw [h, b32_zero_num, mul_zero]
          · rw [h, negZero32_num_s, mul_zero]
        rw [hEq4]
        calc |∑ pu ∈ ({6, 9, 19, 22} : Finset Nat), _|
            ≤ ∑ pu ∈ ({6, 9, 19, 22} : Finset Nat),
                |numerical32 (getB32 s5.head.wNl (a.val * 64 + (32 + pu))) *
                  numerical32 (getB32 feats5 (32 + pu))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ ({6, 9, 19, 22} : Finset Nat), (620 / 10000 : ℚ) :=
              Finset.sum_le_sum fun pu hpu => by
                have hpu32 : pu < 32 := Finset.mem_range.mp (hSub4 hpu)
                rw [abs_mul]
                nlinarith [(hWNlA (32 + pu) (by omega)).2, (hFeats1 (32 + pu) (by omega)).2,
                  abs_nonneg (numerical32 (getB32 s5.head.wNl (a.val * 64 + (32 + pu))))]
          _ ≤ 25 / 100 := by
              have hCard : ({6, 9, 19, 22} : Finset Nat).card = 4 := by decide
              rw [Finset.sum_const, hCard]; norm_num
      exact (abs_add_le _ _).trans (by linarith only [hP0S, hP1S])
    have hS3 : |∑ i ∈ Finset.range 16,
        numerical32 (getB32 s5.memHead.wMem (a.val * 16 + i)) *
          numerical32 (getB32 h5Arr i)| ≤ 11 / 100 := by
      calc |∑ i ∈ Finset.range 16, _|
          ≤ ∑ i ∈ Finset.range 16, |numerical32 (getB32 s5.memHead.wMem (a.val * 16 + i)) *
              numerical32 (getB32 h5Arr i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range 16, (9 / 100) * |numerical32 (getB32 h5Arr i)| :=
            Finset.sum_le_sum fun i hi => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hWMemA i (Finset.mem_range.mp hi)).2
                (abs_nonneg _)
        _ = (9 / 100) * ∑ i ∈ Finset.range 16, |numerical32 (getB32 h5Arr i)| := by
            rw [← Finset.mul_sum]
        _ ≤ 11 / 100 := by linarith only [hSum16]
    have hT1 := abs_add_le (numerical32 (getB32 s5.head.wBias a.val) +
      (∑ k ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wLin (a.val * 64 + k)) * numerical32 (getB32 obs5 k)) +
      (∑ u ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wNl (a.val * 64 + u)) * numerical32 (getB32 feats5 u)))
      (∑ i ∈ Finset.range 16,
        numerical32 (getB32 s5.memHead.wMem (a.val * 16 + i)) *
          numerical32 (getB32 h5Arr i))
    have hT2 := abs_add_le (numerical32 (getB32 s5.head.wBias a.val) +
      (∑ k ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wLin (a.val * 64 + k)) * numerical32 (getB32 obs5 k)))
      (∑ u ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wNl (a.val * 64 + u)) * numerical32 (getB32 feats5 u))
    have hT3 := abs_add_le (numerical32 (getB32 s5.head.wBias a.val))
      (∑ k ∈ Finset.range 64,
        numerical32 (getB32 s5.head.wLin (a.val * 64 + k)) * numerical32 (getB32 obs5 k))
    linarith only [hT1, hT2, hT3, hWBA.2, hS1, hS2, hS3]
  have hTight := evalQValuesCslu_tight s5 obs5 feats5 h5Arr a h5.cfg_eq
    ⟨hWBA.1, hWBA.2.trans (by norm_num)⟩
    (fun k hk => ⟨(hWLinA k hk).1, (hWLinA k hk).2.trans (by norm_num)⟩)
    hObsA (fun u hu => ⟨(hWNlA u hu).1, (hWNlA u hu).2.trans (by norm_num)⟩)
    hFeats1 (fun i hi => ⟨(hWMemA i hi).1, (hWMemA i hi).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hH5B i hi).1, (hH5B i hi).2.trans (by norm_num)⟩) hSumSmall
  have h1 := abs_le.mp hTight.2; have h2 := abs_le.mp hSumSmall
  exact ⟨hTight.1, hTight.2, by rw [abs_le]; constructor <;> linarith⟩

end AcornVerif.V2.CsluPerceivingStep5
