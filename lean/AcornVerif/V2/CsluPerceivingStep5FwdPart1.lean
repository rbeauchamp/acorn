module

public import AcornVerif.V2.CsluPerceivingStep5FwdPart1b
public import AcornVerif.V2.CsluPerceivingStep5FwdPart1c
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
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingStep4

private theorem forwardPool0Unit_perc_close_init (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (u : Nat) (hu : u < 32) :
    let res := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse obs5 u).val
    let base := getB32 (if cPos then percFeats0 seed else percFeats1 seed) u
    base.Finite ∧ |numerical32 base| ≤ percB0 u ∧
    |numerical32 res.1 - numerical32 base| ≤ if u % 2 = 0 then 1 / 10000 else 15 / 1000 := by
  dsimp only
  have hI := cslu_init_perc_props seed
  have hObsP : ∀ i, (getB32 obs5 i).Finite ∧ (percSupport i = false → getB32 obs5 i = .zero) ∧
      |numerical32 (getB32 obs5 i)| ≤ 77 / 100 := fun i => by
    refine ⟨?_, fun hS => ?_, ?_⟩
    · rw [hObs5 i]; split
      · cases cPos <;> [exact cNeg32_fin; exact cPos32_fin]
      · split
        · exact cPos32_fin
        · exact b32_zero_fin
    · unfold percSupport at hS
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hS
      have hOut : ¬(32 ≤ i ∧ i < 36) ∧ ¬(48 ≤ i ∧ i < 52) := by omega
      rw [hObs5 i, ite_eq_right hOut.1, ite_eq_right hOut.2]
    · rw [hObs5 i]; split
      · cases cPos <;>
          simp only [Bool.false_eq_true, ↓reduceIte, cPos32_num, cNeg32_num] <;> norm_num
      · split
        · rw [cPos32_num]; norm_num
        · rw [b32_zero_num, abs_zero]; norm_num
  rw [forwardPool0Unit_perc_base_eq seed cPos obs5 hObs5 u hu]
  have hBaseB := forwardPool0Unit_perc_bound (percInit seed).sparse obs5 0 u hu hI.valWP0 hI.gateW
    (Or.inl rfl)
    ⟨by rw [hI.valB u]; exact b32_zero_fin, fun _ => hI.valB u, fun _ => hI.valB u,
      by rw [hI.valB u, b32_zero_num, abs_zero]⟩
    ⟨by rw [hI.gateB u]; exact b32_zero_fin, fun _ => hI.gateB u, fun _ => hI.gateB u,
      by rw [hI.gateB u, b32_zero_num, abs_zero]⟩ hObsP
  simp only [↓reduceIte] at hBaseB
  have hA5 := pool0_fold_sum_approx s5.sparse obs5 u hu
    (fun k hk => ⟨(h5.valW_eq k).1, by rw [(h5.valW_eq k).2.1]; exact (hI.valWP0 k hk).2⟩)
    (fun k _ => ⟨(h5.gateW_eq k).1, by rw [(h5.gateW_eq k).2]; exact (hI.gateW k).2⟩)
    ⟨(h5.valB_bound u (by omega)).1, ((h5.valB_bound u (by omega)).2.2.1 hu).trans (by norm_num)⟩
    ⟨(h5.gateB_props u (by omega)).1, ((h5.gateB_props u (by omega)).2.2.1 hu).trans (by norm_num)⟩
    hObsP
  have hA0 := pool0_fold_sum_approx (percInit seed).sparse obs5 u hu hI.valWP0
    (fun k _ => hI.gateW k)
    ⟨by rw [hI.valB u]; exact b32_zero_fin, by rw [hI.valB u, b32_zero_num, abs_zero]; norm_num⟩
    ⟨by rw [hI.gateB u]; exact b32_zero_fin, by rw [hI.gateB u, b32_zero_num, abs_zero]; norm_num⟩
    hObsP
  have hSPEq : (∑ k ∈ Finset.range 8,
      numerical32 (getB32 s5.sparse.valW (u * 8 + k)) *
        numerical32 (getB32 obs5 ((u * 17 + k * 5) % 64))) =
      ∑ k ∈ Finset.range 8, numerical32 (getB32 (percInit seed).sparse.valW (u * 8 + k)) *
        numerical32 (getB32 obs5 ((u * 17 + k * 5) % 64)) :=
    Finset.sum_congr rfl fun k _ => by rw [(h5.valW_eq (u * 8 + k)).2.1]
  have hSQEq : (∑ k ∈ Finset.range 8,
      numerical32 (getB32 s5.sparse.gateW (u * 8 + k)) *
        numerical32 (getB32 obs5 ((u * 17 + (8 + k) * 5) % 64))) =
      ∑ k ∈ Finset.range 8, numerical32 (getB32 (percInit seed).sparse.gateW (u * 8 + k)) *
        numerical32 (getB32 obs5 ((u * 17 + (8 + k) * 5) % 64)) :=
    Finset.sum_congr rfl fun k _ => by rw [(h5.gateW_eq (u * 8 + k)).2]
  dsimp only at hA5 hA0 hBaseB ⊢
  generalize (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse obs5 u).val = res5 at hA5 ⊢
  generalize (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (percInit seed).sparse obs5 u).val = res0 at hA0 hBaseB ⊢
  have hP0B : |numerical32 res0.2.1| ≤ 4 / 10 := by
    have h1 := abs_le.mp hA0.2.2.2.2.1; rw [hI.valB u, b32_zero_num, zero_add] at h1
    have h2 := abs_le.mp hA0.2.2.1; rw [abs_le]; constructor <;> linarith
  have hQ0B : |numerical32 res0.2.2| ≤ 4 / 10 := by
    have h1 := abs_le.mp hA0.2.2.2.2.2.1; rw [hI.gateB u, b32_zero_num, zero_add] at h1
    have h2 := abs_le.mp hA0.2.2.2.1; rw [abs_le]; constructor <;> linarith
  have hPDiff : |numerical32 res5.2.1 - numerical32 res0.2.1| ≤
      |numerical32 (getB32 s5.sparse.valB u)| + 4 / 100000 := by
    have h1 := abs_le.mp hA5.2.2.2.2.1; rw [hSPEq] at h1
    have h2 := abs_le.mp hA0.2.2.2.2.1; rw [hI.valB u, b32_zero_num, zero_add] at h2
    have h3 := abs_le.mp (le_rfl : |numerical32 (getB32 s5.sparse.valB u)| ≤ _)
    rw [abs_le]; constructor <;> linarith
  have hQDiff : |numerical32 res5.2.2 - numerical32 res0.2.2| ≤
      |numerical32 (getB32 s5.sparse.gateB u)| + 4 / 100000 := by
    have h1 := abs_le.mp hA5.2.2.2.2.2.1; rw [hSQEq] at h1
    have h2 := abs_le.mp hA0.2.2.2.2.2.1; rw [hI.gateB u, b32_zero_num, zero_add] at h2
    have h3 := abs_le.mp (le_rfl : |numerical32 (getB32 s5.sparse.gateB u)| ≤ _)
    rw [abs_le]; constructor <;> linarith
  refine ⟨hBaseB.1, hBaseB.2.2.2, ?_⟩
  rw [hA5.2.2.2.2.2.2, hA0.2.2.2.2.2.2]
  exact sparseUnit32_pool0_close u res5.2.1 res5.2.2 res0.2.1 res0.2.2
    hA5.1 hA5.2.1 hA0.1 hA0.2.1 hP0B hQ0B
    (fun hEv => by
      rw [(h5.valB_bound u (by omega)).2.1 hu hEv, b32_zero_num, abs_zero, zero_add] at hPDiff
      exact hPDiff)
    (fun hEv => by
      rw [(h5.gateB_props u (by omega)).2.1 hu hEv, b32_zero_num, abs_zero, zero_add] at hQDiff
      exact hQDiff)
    (by linarith only [hPDiff, (h5.valB_bound u (by omega)).2.2.1 hu])
    (by linarith only [hQDiff, (h5.gateB_props u (by omega)).2.2.1 hu])

theorem perc_step5_pool0_gap (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 feats5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hF5 : ∀ u, u < 32 → getB32 feats5 u =
      (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s5.sparse obs5 u).val.1) :
    let a1 := otherFin2 a0;
    -(35 / 100000) ≤ rSign rPos * cSign cPos *
      ∑ u ∈ Finset.range 32,
        (numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))) *
          numerical32 (getB32 feats5 u) := by
  dsimp only
  let a1 := otherFin2 a0
  have hOtherB : ∀ u, u < 32 →
      |numerical32 (getB32 (if cPos then percFeats1 seed else percFeats0 seed) u)| ≤ percB0 u := by
    intro u hu
    have h := forwardPool0Unit_perc_close_init seed a0 rPos (!cPos) s5 h5
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
        (if !cPos then perceivingPlusObs else perceivingMinusObs)).val
      (fun i => by
        rw [encodeObsCosted_r2a2OpsFor_eq, cslu_perc_cfg_base]; exact encodeObs_perc (!cPos) i) u hu
    cases cPos <;> simpa using h.2.1
  rw [Finset.mul_sum]
  have hTerm : ∀ u, u < 32 →
      -(percB0 u * percB0 u / 2048) - (4 / 100000) * percB0 u -
        (2 / 500) * percB0 u * (if u % 2 = 0 then 1 / 10000 else 15 / 1000) ≤
      rSign rPos * cSign cPos *
        ((numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
          numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))) *
          numerical32 (getB32 feats5 u)) := by
    intro u hu
    have hCl := forwardPool0Unit_perc_close_init seed a0 rPos cPos s5 h5 obs5 hObs5 u hu
    dsimp only at hCl
    rw [← hF5 u hu] at hCl
    set fBase := numerical32 (getB32 (if cPos then percFeats0 seed else percFeats1 seed) u)
    set fOth := numerical32 (getB32 (if cPos then percFeats1 seed else percFeats0 seed) u)
    set f5 := numerical32 (getB32 feats5 u)
    set wD := numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
      numerical32 (getB32 s5.head.wNl (a1.val * 64 + u))
    have hFBB : |fBase| ≤ percB0 u := hCl.2.1
    have hFOB : |fOth| ≤ percB0 u := hOtherB u hu
    have hW0 := (h5.wNl_p0_a0 u hu).2.2
    have hW1 := (h5.wNl_p0_a1 u hu).2.2
    have hWDB : |wD| ≤ (2 / 500) * percB0 u := by
      have hT := abs_sub_le (numerical32 (getB32 s5.head.wNl (a0.val * 64 + u))) 0
        (numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)))
      rw [sub_zero, zero_sub, abs_neg] at hT
      linarith only [hT, (h5.wNl_p0_a0 u hu).2.1, (h5.wNl_p0_a1 u hu).2.1]
    have hWDApp : |rSign rPos * cSign cPos * wD - (1 / 512) * (fBase - fOth)| ≤ 4 / 100000 := by
      have hDiff : |wD - rSign rPos * (1 / 512) * (numerical32 (getB32 (percFeats0 seed) u) -
          numerical32 (getB32 (percFeats1 seed) u))| ≤ 4 / 100000 := by
        have hId : wD - rSign rPos * (1 / 512) * (numerical32 (getB32 (percFeats0 seed) u) -
              numerical32 (getB32 (percFeats1 seed) u)) =
            (numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
              rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats0 seed) u)) -
            (numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)) -
              rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats1 seed) u)) := by ring
        rw [hId]
        have hT := abs_sub_le (numerical32 (getB32 s5.head.wNl (a0.val * 64 + u)) -
          rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats0 seed) u)) (0 : ℚ)
          (numerical32 (getB32 s5.head.wNl (a1.val * 64 + u)) -
            rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats1 seed) u))
        rw [sub_zero, zero_sub, abs_neg] at hT; linarith only [hT, hW0, hW1]
      have hMul : |rSign rPos * cSign cPos * (wD - rSign rPos * (1 / 512) *
          (numerical32 (getB32 (percFeats0 seed) u) -
            numerical32 (getB32 (percFeats1 seed) u)))| ≤ 4 / 100000 := by
        rw [abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul]; exact hDiff
      cases cPos
      · have hEq' : rSign rPos * cSign false * (wD - rSign rPos * (1 / 512) *
              (numerical32 (getB32 (percFeats0 seed) u) -
                numerical32 (getB32 (percFeats1 seed) u))) =
            rSign rPos * cSign false * wD - (1 / 512) * (fBase - fOth) := by
          dsimp only [fBase, fOth, cSign]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hRS := rSign_sq rPos
          linear_combination (1 / 512 : ℚ) * (numerical32 (getB32 (percFeats0 seed) u) -
            numerical32 (getB32 (percFeats1 seed) u)) * hRS
        rwa [hEq'] at hMul
      · have hEq' : rSign rPos * cSign true * (wD - rSign rPos * (1 / 512) *
              (numerical32 (getB32 (percFeats0 seed) u) -
                numerical32 (getB32 (percFeats1 seed) u))) =
            rSign rPos * cSign true * wD - (1 / 512) * (fBase - fOth) := by
          dsimp only [fBase, fOth, cSign]; simp only [↓reduceIte]
          have hRS := rSign_sq rPos
          linear_combination -(1 / 512 : ℚ) * (numerical32 (getB32 (percFeats0 seed) u) -
            numerical32 (getB32 (percFeats1 seed) u)) * hRS
        rwa [hEq'] at hMul
    have hSq : -(percB0 u * percB0 u / 2048) ≤ (1 / 512) * (fBase - fOth) * fBase := by
      have hFO : fOth * fOth ≤ percB0 u * percB0 u := by
        have h1 := abs_le.mp hFOB; nlinarith only [h1.1, h1.2, percB0_nonneg u]
      nlinarith only [sq_nonneg (fBase - fOth / 2), hFO]
    have hErr1 : -(4 / 100000) * percB0 u ≤
        (rSign rPos * cSign cPos * wD - (1 / 512) * (fBase - fOth)) * fBase := by
      have hA : |(rSign rPos * cSign cPos * wD - (1 / 512) * (fBase - fOth)) * fBase| ≤
          (4 / 100000) * percB0 u := by
        rw [abs_mul]; exact mul_le_mul hWDApp hFBB (abs_nonneg _) (by norm_num)
      linarith only [(abs_le.mp hA).1]
    have hErr2 : -((2 / 500) * percB0 u * (if u % 2 = 0 then 1 / 10000 else 15 / 1000)) ≤
        rSign rPos * cSign cPos * wD * (f5 - fBase) := by
      have hA : |rSign rPos * cSign cPos * wD * (f5 - fBase)| ≤
          (2 / 500) * percB0 u * (if u % 2 = 0 then 1 / 10000 else 15 / 1000) := by
        rw [abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul]
        exact mul_le_mul hWDB hCl.2.2 (abs_nonneg _) (by linarith only [percB0_nonneg u])
      linarith only [(abs_le.mp hA).1]
    have hDecomp : rSign rPos * cSign cPos * (wD * f5) =
        (1 / 512) * (fBase - fOth) * fBase +
        (rSign rPos * cSign cPos * wD - (1 / 512) * (fBase - fOth)) * fBase +
        rSign rPos * cSign cPos * wD * (f5 - fBase) := by ring
    rw [hDecomp]; linarith only [hSq, hErr1, hErr2]
  have hS := Finset.sum_le_sum fun u hu => hTerm u (Finset.mem_range.mp hu)
  have hEval : ∑ u ∈ Finset.range 32,
      (-(percB0 u * percB0 u / 2048) - (4 / 100000) * percB0 u -
        (2 / 500) * percB0 u * (if u % 2 = 0 then 1 / 10000 else 15 / 1000)) ≥ -(35 / 100000) := by
    have hSplit : ∑ u ∈ Finset.range 32,
        ((2 / 500) * percB0 u * (if u % 2 = 0 then (1 / 10000 : ℚ) else 15 / 1000)) ≤
        (2 / 500) * (1 / 10000) * (∑ u ∈ Finset.range 32, percB0 u) +
        (2 / 500) * (15 / 1000) * (∑ u ∈ Finset.range 32, if u % 2 = 1 then percB0 u else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hEv : u % 2 = 0
      · have hNO : u % 2 ≠ 1 := by omega
        rw [ite_eq_left hEv, ite_eq_right hNO, mul_zero, add_zero]; ring_nf; exact le_rfl
      · have hO : u % 2 = 1 := by omega
        rw [ite_eq_right hEv, ite_eq_left hO]
        have hNN := percB0_nonneg u; linarith
    have hEq : ∑ u ∈ Finset.range 32,
        (-(percB0 u * percB0 u / 2048) - (4 / 100000) * percB0 u -
          (2 / 500) * percB0 u * (if u % 2 = 0 then 1 / 10000 else 15 / 1000)) =
        -(∑ u ∈ Finset.range 32, percB0 u * percB0 u) / 2048 -
        (4 / 100000) * (∑ u ∈ Finset.range 32, percB0 u) -
        ∑ u ∈ Finset.range 32,
          (2 / 500) * percB0 u * (if u % 2 = 0 then 1 / 10000 else 15 / 1000) := by
      have hDiv : ∑ u ∈ Finset.range 32, percB0 u * percB0 u / 2048 =
          (∑ u ∈ Finset.range 32, percB0 u * percB0 u) / 2048 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        hDiv, ← Finset.mul_sum]
      ring
    rw [hEq]
    linarith only [hSplit, sum_percB0_sq_p0_le, sum_percB0_p0_le, sum_percB0_odd_p0_le]
  linarith only [hS, hEval]

end AcornVerif.V2.CsluPerceivingStep5
