module

public import AcornVerif.V2.CsluPerceivingStep5Part1a1
public import AcornVerif.V2.CsluPerceivingStep4Part1a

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

theorem perc_step5_pool1_gap (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 h5Arr feats5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hH5B : ∀ i, i < 16 → (getB32 h5Arr i).Finite ∧ |numerical32 (getB32 h5Arr i)| ≤ 1 / 2)
    (hSumOdd : ∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k + 1))| ≤ 398 / 1000)
    (hH5Odd : ∀ k, k < 8 →
      let i := 2 * k + 1
      let g0 := g0Val i
      let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
      let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
      if cPos then
        -(20 / 10000) * (|j1| * g0 * (1 - g0) ^ 2) - (14 / 10000) * (|j1| * g0 * (1 - g0)) -
          (339 / 100000) * (|j1| * g0) - (1 - g0) ^ 2 * (9 / 1000000) - (1 - g0) * (7 / 1000000) -
          126 / 10000000 ≤ rSign rPos * j1 * numerical32 (getB32 h5Arr i)
      else
        (|j2| ≤ 283 / 10000 →
          -(283 / 10000) * (503 / 10000) * g0 * (1 - g0) ^ 3 -
            (55 / 100000) * g0 * (1 - g0) * (2 - g0) - (55 / 100000) * g0 -
            (10 / 10000) * (283 / 10000) * (762 / 1000) * g0 -
            (1 - g0) * (16 / 1000000) - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 h5Arr i)) ∧
        (283 / 10000 < |j2| →
          -|j2| * (503 / 10000) * g0 * (1 - g0) ^ 3 -
            (14 / 10000) * (|j2| * g0 * (1 - g0) * (2 - g0)) - (14 / 10000) * (|j2| * g0) -
            (10 / 10000) * (|j2| * (762 / 1000) * g0) -
            (1 - g0) * (16 / 1000000) - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 h5Arr i)))
    (hF5 : ∀ u, 32 ≤ u → u < 64 → getB32 feats5 u =
      (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse s5.cross
        obs5 h5Arr u).val.1) :
    let a1 := otherFin2 a0
    (if cPos then -(157 / 100000) else -(479 / 100000)) ≤ rSign rPos * cSign cPos *
      ∑ pu ∈ Finset.range 32,
        (numerical32 (getB32 s5.head.wNl (a0.val * 64 + (32 + pu))) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + (32 + pu)))) *
          numerical32 (getB32 feats5 (32 + pu)) := by
  dsimp only
  let a1 := otherFin2 a0
  have hI := cslu_init_perc_props seed
  have hT := percTanhC_bounds
  have hWNlClose : ∀ u, 32 ≤ u → u < 64 →
      |numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
        numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)) - 2 * percWNl0 seed a0 u| ≤
        1 / 100000 ∧ |percWNl0 seed a0 u| ≤ 620 / 10000 := fun u hu1 hu2 => by
    rw [(h5.wNl_p1 a0 u hu1 hu2).2, (h5.wNl_p1 a1 u hu1 hu2).2]
    have hP := hI.wNlP1 u hu1 hu2
    have hEq : percWNl0 seed a0 u - percWNl0 seed a1 u - 2 * percWNl0 seed a0 u =
        -(percWNl0 seed a0 u + percWNl0 seed a1 u) := by ring
    rw [hEq, abs_neg]
    unfold percWNl0
    dsimp only [a1]
    rcases a0 with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · have h0 : (otherFin2 ⟨0, hv⟩).val = 1 := rfl
      rw [h0, show (⟨0, hv⟩ : Fin 2).val * 64 + u = u by dsimp; omega,
        show 1 * 64 + u = 64 + u by omega]
      exact ⟨hP.2.2.2.2, hP.2.2.1⟩
    · have h1 : (otherFin2 ⟨1, hv⟩).val = 0 := rfl
      rw [h1, show (⟨1, hv⟩ : Fin 2).val * 64 + u = 64 + u by dsimp,
        show 0 * 64 + u = u by omega]
      rw [add_comm]; exact ⟨hP.2.2.2.2, hP.2.2.2.1⟩
  have hActUnit := perc_step5_pool1_actUnit seed a0 rPos cPos s5 h5 obs5 h5Arr feats5
    hObs5 hH5B hSumOdd hF5
  have hSub4 : ({6, 9, 19, 22} : Finset Nat) ⊆ Finset.range 32 := by decide
  have hSum4 : (∑ pu ∈ Finset.range 32,
      (numerical32 (getB32 s5.head.wNl (a0.val * 64 + (32 + pu))) -
        numerical32 (getB32 s5.head.wNl (a1.val * 64 + (32 + pu)))) *
        numerical32 (getB32 feats5 (32 + pu))) =
      ∑ pu ∈ ({6, 9, 19, 22} : Finset Nat),
        (numerical32 (getB32 s5.head.wNl (a0.val * 64 + (32 + pu))) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + (32 + pu)))) *
          numerical32 (getB32 feats5 (32 + pu)) := by
    symm; refine Finset.sum_subset hSub4 fun pu hpu hNot => ?_
    have hpu32 : pu < 32 := Finset.mem_range.mp hpu
    have hNe4 : ¬ (pu = 6 ∨ pu = 9 ∨ pu = 19 ∨ pu = 22) := by
      intro h; apply hNot; rcases h with rfl | rfl | rfl | rfl <;> decide
    have hSupF : percPool1Support pu = false := by
      by_contra hT
      exact hNe4 ((percPool1Support_iff pu hpu32).mp (Bool.eq_true_of_not_eq_false hT))
    have hIdx : getNat s5.cross.pool1ValIdx (32 + pu - 32) = (pu * 5 + 3) % 64 := by
      rw [h5.cross_idx_eq, show 32 + pu - 32 = pu by omega]; exact hI.pool1ValIdx pu hpu32
    have hNotIn : ¬ (32 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 36) ∧
        ¬ (48 ≤ (pu * 5 + 3) % 64 ∧ (pu * 5 + 3) % 64 < 52) := by
      unfold percPool1Support percSupport at hSupF
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hSupF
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
    rw [hF5 (32 + pu) (by omega) (by omega)]
    rcases hZ.1 with h | h <;> simp [h, b32_zero_num, negZero32_num_s]
  rw [hSum4]
  have hPairApprox : ∀ pu, pu = 6 ∨ pu = 9 ∨ pu = 19 ∨ pu = 22 →
      let u := 32 + pu
      let sgn : ℚ := if pu = 6 ∨ pu = 19 then cSign cPos else 1
      let qEx : ℚ := numerical32 (getB32 s5.sparse.gateB u) +
        ∑ k ∈ Finset.range 8, percGW0 seed pu (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))
      |rSign rPos * cSign cPos *
          ((numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
            numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))) * numerical32 (getB32 feats5 u)) -
        (9935 / 10000) *
          (2 * rSign rPos * (cSign cPos * sgn) * percWNl0 seed a0 u * percTanhC * qEx)| ≤
        34 / 1000000 := by
    intro pu hpu; dsimp only
    set u := 32 + pu
    have hW := hWNlClose u (by omega) (by rcases hpu with rfl | rfl | rfl | rfl <;> omega)
    have hA := hActUnit pu hpu; dsimp only at hA
    set wD := numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
      numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))
    set sgn : ℚ := if pu = 6 ∨ pu = 19 then cSign cPos else 1
    set qEx : ℚ := numerical32 (getB32 s5.sparse.gateB u) +
      ∑ k ∈ Finset.range 8, percGW0 seed pu (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))
    have hSgnA : |sgn| = 1 := by dsimp only [sgn]; split <;> [exact cSign_abs cPos; norm_num]
    have hWDA : |wD| ≤ 125 / 1000 := by
      have h1 := abs_le.mp hW.1; have h2 := abs_le.mp hW.2; rw [abs_le]; constructor <;> linarith
    have hId : rSign rPos * cSign cPos * (wD * numerical32 (getB32 feats5 u)) -
          (9935 / 10000) *
            (2 * rSign rPos * (cSign cPos * sgn) * percWNl0 seed a0 u * percTanhC * qEx) =
        rSign rPos * cSign cPos * wD *
          (numerical32 (getB32 feats5 u) - sgn * percTanhC * ((9935 / 10000) * qEx)) +
        rSign rPos * cSign cPos * (wD - 2 * percWNl0 seed a0 u) *
          (sgn * percTanhC * ((9935 / 10000) * qEx)) := by ring
    rw [hId]
    have hT1 : |rSign rPos * cSign cPos * wD *
        (numerical32 (getB32 feats5 u) - sgn * percTanhC * ((9935 / 10000) * qEx))| ≤
        32 / 1000000 := by
      rw [abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul]
      exact (mul_le_mul hWDA hA.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hT2 : |rSign rPos * cSign cPos * (wD - 2 * percWNl0 seed a0 u) *
        (sgn * percTanhC * ((9935 / 10000) * qEx))| ≤ 2 / 1000000 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, hSgnA,
        one_mul, one_mul, one_mul, abs_of_nonneg (show 0 ≤ percTanhC by linarith only [hT.2.1]),
        abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 9935 / 10000)]
      have hP1 : percTanhC * ((9935 / 10000) * |qEx|) ≤ 2 / 10 := by
        have hM1 := mul_le_mul hT.2.2 hA.1 (abs_nonneg _) (by norm_num)
        nlinarith only [hM1]
      nlinarith only [hW.1, hP1, abs_nonneg (wD - 2 * percWNl0 seed a0 u)]
    exact (abs_add_le _ _).trans (by linarith only [hT1, hT2])
  have hGB38 : -(26 / 1000000) ≤
      2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 38 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 38) := by
    rw [cSign_sq cPos, mul_one]
    have h := (h5.gateB_props 38 (by omega)).2.2.2.2.2.1 (Or.inl rfl)
    have hM := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * percTanhC by linarith only [hT.2.1])
    nlinarith only [hM, hT.2.2]
  have hGB51 : -(26 / 1000000) ≤
      2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 51 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 51) := by
    rw [cSign_sq cPos, mul_one]
    have h := (h5.gateB_props 51 (by omega)).2.2.2.2.2.1 (Or.inr rfl)
    have hM := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * percTanhC by linarith only [hT.2.1])
    nlinarith only [hM, hT.2.2]
  have hGB41 : -(152 / 1000000) ≤
      2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 41 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 41) := by
    have hW := (hWNlClose 41 (by omega) (by omega)).2
    have hG := (h5.gateB_props 41 (by omega)).2.2.2.2.2.2 (Or.inl rfl)
    have hA : |2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 41 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 41)| ≤ 152 / 1000000 := by
      rw [mul_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs,
        abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2),
        abs_of_nonneg (show 0 ≤ percTanhC by linarith only [hT.2.1]),
        mul_one, mul_one]
      have h1 := mul_le_mul hW hT.2.2 (by linarith only [hT.2.1]) (by norm_num)
      have h2 := mul_le_mul h1 hG (abs_nonneg _) (by norm_num)
      linarith only [h2]
    linarith only [(abs_le.mp hA).1]
  have hGB54 : -(152 / 1000000) ≤
      2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 54 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 54) := by
    have hW := (hWNlClose 54 (by omega) (by omega)).2
    have hG := (h5.gateB_props 54 (by omega)).2.2.2.2.2.2 (Or.inr rfl)
    have hA : |2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 54 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 54)| ≤ 152 / 1000000 := by
      rw [mul_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs,
        abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2),
        abs_of_nonneg (show 0 ≤ percTanhC by linarith only [hT.2.1]),
        mul_one, mul_one]
      have h1 := mul_le_mul hW hT.2.2 (by linarith only [hT.2.1]) (by norm_num)
      have h2 := mul_le_mul h1 hG (abs_nonneg _) (by norm_num)
      linarith only [h2]
    linarith only [(abs_le.mp hA).1]
  have hMemComb : (if cPos then -(108 / 100000) else -(432 / 100000)) ≤
      2 * ∑ k ∈ Finset.range 8,
        rSign rPos * (percOddC seed a0 (2 * k + 1) + cSign cPos * percOddM seed a0 (2 * k + 1)) *
          numerical32 (getB32 h5Arr (2 * k + 1)) := by
    cases cPos
    · simp only [Bool.false_eq_true, ↓reduceIte, cSign, neg_one_mul]
      have hS : ∑ k ∈ Finset.range 8,
            (-(283 / 10000) * (503 / 10000) * g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 -
              (55 / 100000) * g0Val (2 * k) * (1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) -
              (55 / 100000) * g0Val (2 * k) -
              (10 / 10000) * (283 / 10000) * (762 / 1000) * g0Val (2 * k) -
              (33 / 1000000) * g0Val (2 * k) -
              (1 - g0Val (2 * k)) * (16 / 1000000) - 9 / 1000000) ≤
          ∑ k ∈ Finset.range 8,
            rSign rPos * (percOddC seed a0 (2 * k + 1) + -(percOddM seed a0 (2 * k + 1))) *
              numerical32 (getB32 h5Arr (2 * k + 1)) :=
        Finset.sum_le_sum fun k hk => by
          have hk8 : k < 8 := Finset.mem_range.mp hk
          have hP := hH5Odd k hk8; simp only [Bool.false_eq_true, ↓reduceIte] at hP
          have hEqG : g0Val (2 * k + 1) = g0Val (2 * k) := by
            rw [g0Val_eq_pair (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
          rw [hEqG] at hP
          have hG := g0Val_all_bounds (2 * k) (by omega)
          have hGNN : 0 ≤ g0Val (2 * k) := by linarith only [hG.1]
          have hGU : g0Val (2 * k) ≤ 1 / 2 := hG.2.2
          have h1mNN : 0 ≤ 1 - g0Val (2 * k) := by linarith only [hGU]
          have hP3 : 0 ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 :=
            mul_nonneg hGNN (pow_nonneg h1mNN 3)
          have hP2 : 0 ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) :=
            mul_nonneg (mul_nonneg hGNN h1mNN) (by linarith only [hGU])
          set j2 : ℚ := percOddC seed a0 (2 * k + 1) - percOddM seed a0 (2 * k + 1)
          have hJ2B : |j2| ≤ 566 / 10000 := by
            have h := abs_sub_le (percOddC seed a0 (2 * k + 1)) 0 (percOddM seed a0 (2 * k + 1))
            rw [sub_zero, zero_sub, abs_neg] at h
            linarith only [h, percOddC_abs_le seed a0 (2 * k + 1) (by omega),
              percOddM_abs_le seed a0 (2 * k + 1) (by omega)]
          have hSubEq : percOddC seed a0 (2 * k + 1) + -(percOddM seed a0 (2 * k + 1)) = j2 := by
            dsimp only [j2]; ring
          rw [hSubEq]
          by_cases hSm : |j2| ≤ 283 / 10000
          · have h1 := hP.1 hSm; linarith only [h1, hGNN]
          · push Not at hSm
            have h1 := hP.2 hSm
            have hDom : (283 / 10000) * (503 / 10000) * (1 - g0Val (2 * k)) ^ 3 -
                (55 / 100000 - (14 / 10000) * (566 / 10000)) *
                  ((1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) + 1) +
                (10 / 10000) * (283 / 10000) * (762 / 1000) ≤ 33 / 1000000 := by
              have hPoly : (283 / 10000) * (503 / 10000) * (1 - g0Val (2 * k)) ^ 3 -
                  (55 / 100000 - (14 / 10000) * (566 / 10000)) *
                    ((1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) + 1) +
                  (10 / 10000) * (283 / 10000) * (762 / 1000) =
                  327746 / 10000000000 + g0Val (2 * k) *
                    (-(285819 / 100000000) + (379971 / 100000000) * g0Val (2 * k) -
                      (142349 / 100000000) * g0Val (2 * k) ^ 2) := by ring
              rw [hPoly]
              have hNeg : -(285819 / 100000000) + (379971 / 100000000) * g0Val (2 * k) -
                  (142349 / 100000000) * g0Val (2 * k) ^ 2 ≤ 0 := by
                nlinarith only [hGNN, hGU, sq_nonneg (g0Val (2 * k))]
              nlinarith only [hGNN, hNeg]
            have hDomG := mul_le_mul_of_nonneg_left hDom hGNN
            nlinarith only [h1, hJ2B, hP3, hP2, hGNN, hDomG]
      have hEval : ∑ k ∈ Finset.range 8,
          (-(283 / 10000) * (503 / 10000) * g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 -
            (55 / 100000) * g0Val (2 * k) * (1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) -
            (55 / 100000) * g0Val (2 * k) -
            (10 / 10000) * (283 / 10000) * (762 / 1000) * g0Val (2 * k) -
            (33 / 1000000) * g0Val (2 * k) -
            (1 - g0Val (2 * k)) * (16 / 1000000) - 9 / 1000000) =
          -(283 / 10000) * (503 / 10000) *
            (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3) -
          (55 / 100000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) -
          (55 / 100000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) -
          ((55 / 100000) + (10 / 10000) * (283 / 10000) * (762 / 1000) + 17 / 1000000) *
            (∑ k ∈ Finset.range 8, g0Val (2 * k)) - 8 * (25 / 1000000) := by
        have h8 : 8 * (25 / 1000000 : ℚ) = ∑ _ ∈ Finset.range 8, (25 / 1000000 : ℚ) := by simp
        rw [h8, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hEval] at hS
      linarith only [hS, sum_g0Val_even_mul_one_sub_cb_le, sum_g0Val_even_mul_one_sub_sq_le,
        sum_g0Val_even_mul_one_sub_tight_le, sum_g0Val_even_tight_le]
    · simp only [↓reduceIte, cSign, one_mul]
      have hS : ∑ k ∈ Finset.range 8,
            (-(20 / 10000) * ((566 / 10000) * g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) -
              (14 / 10000) * ((566 / 10000) * g0Val (2 * k) * (1 - g0Val (2 * k))) -
              (339 / 100000) * ((566 / 10000) * g0Val (2 * k)) -
              (1 - g0Val (2 * k)) ^ 2 * (9 / 1000000) -
              (1 - g0Val (2 * k)) * (7 / 1000000) - 126 / 10000000) ≤
          ∑ k ∈ Finset.range 8,
            rSign rPos * (percOddC seed a0 (2 * k + 1) + percOddM seed a0 (2 * k + 1)) *
              numerical32 (getB32 h5Arr (2 * k + 1)) :=
        Finset.sum_le_sum fun k hk => by
          have hk8 : k < 8 := Finset.mem_range.mp hk
          have hP := hH5Odd k hk8; simp only [↓reduceIte] at hP
          have hEqG : g0Val (2 * k + 1) = g0Val (2 * k) := by
            rw [g0Val_eq_pair (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
          rw [hEqG] at hP
          have hG := g0Val_all_bounds (2 * k) (by omega)
          have hGNN : 0 ≤ g0Val (2 * k) := by linarith only [hG.1]
          have h1mNN : 0 ≤ 1 - g0Val (2 * k) := by linarith only [hG.2.2]
          have hJ1B : |percOddC seed a0 (2 * k + 1) + percOddM seed a0 (2 * k + 1)| ≤ 566 / 10000 :=
            (abs_add_le _ _).trans (by
              linarith only [percOddC_abs_le seed a0 (2 * k + 1) (by omega),
                percOddM_abs_le seed a0 (2 * k + 1) (by omega)])
          have hP1 : 0 ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) := mul_nonneg hGNN h1mNN
          have hP2 : 0 ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 := mul_nonneg hGNN (sq_nonneg _)
          nlinarith only [hP, hJ1B, hGNN, hP1, hP2]
      have hEval : ∑ k ∈ Finset.range 8,
          (-(20 / 10000) * ((566 / 10000) * g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) -
            (14 / 10000) * ((566 / 10000) * g0Val (2 * k) * (1 - g0Val (2 * k))) -
            (339 / 100000) * ((566 / 10000) * g0Val (2 * k)) -
            (1 - g0Val (2 * k)) ^ 2 * (9 / 1000000) -
            (1 - g0Val (2 * k)) * (7 / 1000000) - 126 / 10000000) =
          -(20 / 10000) * (566 / 10000) *
            (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) -
          (14 / 10000) * (566 / 10000) *
            (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) -
          ((339 / 100000) * (566 / 10000) - 7 / 1000000) *
            (∑ k ∈ Finset.range 8, g0Val (2 * k)) -
          (9 / 1000000) * (∑ k ∈ Finset.range 8, (1 - g0Val (2 * k)) ^ 2) -
            8 * (196 / 10000000) := by
        have h8 : 8 * (196 / 10000000 : ℚ) = ∑ _ ∈ Finset.range 8, (196 / 10000000 : ℚ) := by simp
        rw [h8, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hEval] at hS
      linarith only [hS, sum_g0Val_even_mul_one_sub_sq_le, sum_g0Val_even_mul_one_sub_tight_le,
        sum_g0Val_even_tight_le, sum_g0Val_even_1m_sq_le]
  have hP6 := abs_le.mp (hPairApprox 6 (Or.inl rfl))
  have hP9 := abs_le.mp (hPairApprox 9 (Or.inr (Or.inl rfl)))
  have hP19 := abs_le.mp (hPairApprox 19 (Or.inr (Or.inr (Or.inl rfl))))
  have hP22 := abs_le.mp (hPairApprox 22 (Or.inr (Or.inr (Or.inr rfl))))
  simp only [↓reduceIte, or_true, true_or, show ¬ (9 = 6 ∨ 9 = 19) by omega,
    show ¬ (22 = 6 ∨ 22 = 19) by omega] at hP6 hP9 hP19 hP22
  have hSumExp : rSign rPos * cSign cPos * ∑ pu ∈ ({6, 9, 19, 22} : Finset Nat),
      (numerical32 (getB32 s5.head.wNl (a0.val * 64 + (32 + pu))) -
        numerical32 (getB32 s5.head.wNl (a1.val * 64 + (32 + pu)))) *
        numerical32 (getB32 feats5 (32 + pu)) =
      rSign rPos * cSign cPos *
        ((numerical32 (getB32 s5.head.wNl (a0.val * 64 + 38)) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + 38))) * numerical32 (getB32 feats5 38)) +
      rSign rPos * cSign cPos *
        ((numerical32 (getB32 s5.head.wNl (a0.val * 64 + 41)) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + 41))) * numerical32 (getB32 feats5 41)) +
      rSign rPos * cSign cPos *
        ((numerical32 (getB32 s5.head.wNl (a0.val * 64 + 51)) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + 51))) * numerical32 (getB32 feats5 51)) +
      rSign rPos * cSign cPos *
        ((numerical32 (getB32 s5.head.wNl (a0.val * 64 + 54)) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + 54))) *
            numerical32 (getB32 feats5 54)) := by
    have hS4 : ∀ f : Nat → ℚ, ∑ pu ∈ ({6, 9, 19, 22} : Finset Nat), f pu =
        f 6 + f 9 + f 19 + f 22 := fun f => by
      simp only [Finset.sum_insert (by decide : (6 : Nat) ∉ ({9, 19, 22} : Finset Nat)),
        Finset.sum_insert (by decide : (9 : Nat) ∉ ({19, 22} : Finset Nat)),
        Finset.sum_insert (by decide : (19 : Nat) ∉ ({22} : Finset Nat)),
        Finset.sum_singleton]; ring
    rw [hS4]; ring
  have hAlg :
      2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 38 * percTanhC *
        (numerical32 (getB32 s5.sparse.gateB 38) +
          ∑ k ∈ Finset.range 8,
            percGW0 seed 6 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) +
      2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 41 * percTanhC *
        (numerical32 (getB32 s5.sparse.gateB 41) +
          ∑ k ∈ Finset.range 8,
            percGW0 seed 9 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) +
      2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 51 * percTanhC *
        (numerical32 (getB32 s5.sparse.gateB 51) +
          ∑ k ∈ Finset.range 8,
            percGW0 seed 19 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) +
      2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 54 * percTanhC *
        (numerical32 (getB32 s5.sparse.gateB 54) +
          ∑ k ∈ Finset.range 8,
            percGW0 seed 22 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) =
      2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 38 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 38) +
      2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 41 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 41) +
      2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 51 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 51) +
      2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 54 * percTanhC *
        numerical32 (getB32 s5.sparse.gateB 54) +
      2 * ∑ k ∈ Finset.range 8,
        rSign rPos * (percOddC seed a0 (2 * k + 1) + cSign cPos * percOddM seed a0 (2 * k + 1)) *
          numerical32 (getB32 h5Arr (2 * k + 1)) := by
    rw [mul_add, mul_add, mul_add, mul_add]
    have h4S :
        2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 38 * percTanhC *
          (∑ k ∈ Finset.range 8,
            percGW0 seed 6 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) +
        2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 41 * percTanhC *
          (∑ k ∈ Finset.range 8,
            percGW0 seed 9 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) +
        2 * rSign rPos * (cSign cPos * cSign cPos) * percWNl0 seed a0 51 * percTanhC *
          (∑ k ∈ Finset.range 8,
            percGW0 seed 19 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) +
        2 * rSign rPos * (cSign cPos * 1) * percWNl0 seed a0 54 * percTanhC *
          (∑ k ∈ Finset.range 8,
            percGW0 seed 22 (2 * k + 1) * numerical32 (getB32 h5Arr (2 * k + 1))) =
        2 * ∑ k ∈ Finset.range 8,
          rSign rPos * (percOddC seed a0 (2 * k + 1) + cSign cPos * percOddM seed a0 (2 * k + 1)) *
            numerical32 (getB32 h5Arr (2 * k + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold percOddC percOddM; rw [cSign_sq cPos]; ring
    linarith only [h4S]
  have hAlgS := congrArg ((9935 / 10000 : ℚ) * ·) hAlg
  rw [hSumExp]
  cases cPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMemComb ⊢ <;>
    linarith only [hP6.1, hP9.1, hP19.1, hP22.1, hGB38, hGB51, hGB41, hGB54, hMemComb, hAlgS]

end AcornVerif.V2.CsluPerceivingStep5
