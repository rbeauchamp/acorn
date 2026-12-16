module

public import AcornVerif.V2.CsluPerceivingStepsPart4a
public import AcornVerif.V2.CsluPerceivingStepsPart4c
public import AcornVerif.V2.CsluPerceivingStepsPart4d
public import AcornVerif.V2.CsluPerceivingStepsPart4b
public import AcornVerif.V2.CsluPerceivingStepsPart4
public import AcornVerif.V2.CsluPerceivingStepsPart5a
public import AcornVerif.V2.CsluPerceivingDynPart3a
public import AcornVerif.V2.CsluPerceivingDyn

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

theorem perc_step2_rec_learn (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2)
    (pr : Acorn.Cslu.CsluPrevRecord 2)
    (hPrAct : pr.base.action = otherFin2 a0)
    (hPrP1 : ∀ u, 32 ≤ u → u < 64 →
      (percPool1Support (u - 32) = false → getB32 pr.base.pPre u = .zero) ∧
      (u = 38 ∨ u = 51 → getB32 pr.base.pPre u = cNeg32) ∧
      (u = 41 ∨ u = 54 → getB32 pr.base.pPre u = cPos32))
    (hPrQ1 : ∀ u, 32 ≤ u → u < 64 → getB32 pr.base.qPre u = .zero)
    (td : Binary32) (hTdF : td.Finite)
    (hTdLo : 994 / 1000 ≤ rSign rPos * numerical32 td)
    (hTdHi : rSign rPos * numerical32 td ≤ 1001 / 1000)
    (rec1 : Acorn.Cslu.RecState)
    (hRec1 : rec1 =
      let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
      let jp := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps cfg s2.memHead.wMem
        s2.head.wNl s2.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s2.mem jp td).val) :
    (rec1.params.bg.size = 16 ∧ rec1.params.bv.size = 16 ∧
      rec1.params.wg.size = 256 ∧ rec1.params.wv.size = 256 ∧
      rec1.traces.vBg.size = 16 ∧ rec1.traces.vBv.size = 16 ∧
      rec1.traces.vWg.size = 256 ∧ rec1.traces.vWv.size = 256) ∧
    (rec1.traces.eBg = s2.mem.traces.eBg ∧ rec1.traces.eBv = s2.mem.traces.eBv ∧
      rec1.traces.eWg = s2.mem.traces.eWg ∧ rec1.traces.eWv = s2.mem.traces.eWv ∧
      rec1.dyn = s2.mem.dyn ∧ rec1.wiring = s2.mem.wiring) ∧
    (∀ i, i < 16 → (getB32 rec1.params.bg i).Finite ∧
      numerical32 (getB32 rec1.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i)) ∧
    (∀ idx, getB32 rec1.params.wg idx = .zero) ∧
    (∀ idx, IsZero32 (getB32 rec1.traces.vWg idx)) ∧
    (∀ i, i < 16 → IsZero32 (getB32 rec1.traces.vBg i)) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec1.params.bv i).Finite ∧ |numerical32 (getB32 rec1.params.bv i)| ≤ 101 / 1000 ∧
      |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 rec1.params.bv i)| ≤
        (14 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000 ∧
      (getB32 rec1.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec1.traces.vBv i) ∧
      numerical32 (getB32 rec1.traces.vBv i) ≤ 1 ∧
      (99 / 100) * (|percW0 seed a0 i| * g0Val i * (2 - g0Val i)) - 1 / 100000 ≤
        numerical32 (getB32 rec1.traces.vBv i)) ∧
    (∀ i, i < 16 → i % 2 = 1 →
      let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
      let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
      (getB32 rec1.params.bv i).Finite ∧ |numerical32 (getB32 rec1.params.bv i)| ≤ 101 / 1000 ∧
      -(14 / 10000) * (|j1| * g0Val i) - 6 / 1000000 ≤
        rSign rPos * j1 * g0Val i * numerical32 (getB32 rec1.params.bv i) ∧
      (|j2| ≤ 283 / 10000 →
        -(55 / 100000) * g0Val i - 6 / 1000000 ≤
          rSign rPos * j2 * g0Val i * numerical32 (getB32 rec1.params.bv i)) ∧
      (283 / 10000 < |j2| →
        -(14 / 10000) * (|j2| * g0Val i) - 6 / 1000000 ≤
          rSign rPos * j2 * g0Val i * numerical32 (getB32 rec1.params.bv i)) ∧
      (getB32 rec1.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec1.traces.vBv i) ∧
      numerical32 (getB32 rec1.traces.vBv i) ≤ 1) ∧
    (∀ u k, u < 16 → k < 16 → percSlotKind u k = 0 →
      getB32 rec1.params.wv (u * 16 + k) = .zero ∧
      IsZero32 (getB32 rec1.traces.vWv (u * 16 + k))) ∧
    (∀ u k, u < 16 → k < 16 → u % 2 = 0 →
      let idx := u * 16 + k
      let w0 := percW0 seed a0 u
      (getB32 rec1.params.wv idx).Finite ∧ |numerical32 (getB32 rec1.params.wv idx)| ≤ 101 / 1000 ∧
      (getB32 rec1.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 rec1.traces.vWv idx) ∧
      numerical32 (getB32 rec1.traces.vWv idx) ≤ 1 ∧
      (percSlotKind u k = 1 →
        0 ≤ rSign rPos * w0 * numerical32 (getB32 rec1.params.wv idx) + 1 / 100000 ∧
        (2 / 10000 ≤ |w0| * g0Val u →
          265 / 10000 * |w0| ≤ rSign rPos * w0 * numerical32 (getB32 rec1.params.wv idx)) ∧
        (97 / 100) * (|w0| * g0Val u * numerical32 cPos32) - 31 / 1000000 ≤
          numerical32 (getB32 rec1.traces.vWv idx)) ∧
      (percSlotKind u k = 2 →
        |w0| * g0Val u * |numerical32 (getB32 rec1.params.wv idx)| ≤
          (14 / 10000) * (|w0| * g0Val u) + 8 / 1000000 ∧
        (99 / 100) * (|w0| * g0Val u * (2 - g0Val u) * numerical32 cPos32) - 1 / 100000 ≤
          numerical32 (getB32 rec1.traces.vWv idx))) ∧
    (∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 → u % 2 = 1 →
      percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
      let wc := getB32 rec1.params.wv (u * 16 + k1)
      let wm := getB32 rec1.params.wv (u * 16 + k2)
      let j1 : ℚ := percOddC seed a0 u + percOddM seed a0 u
      let j2 : ℚ := percOddC seed a0 u - percOddM seed a0 u
      wc.Finite ∧ |numerical32 wc| ≤ 101 / 1000 ∧ wm.Finite ∧ |numerical32 wm| ≤ 101 / 1000 ∧
      |numerical32 wc + numerical32 wm| ≤ 156 / 1000 ∧
      |-numerical32 wc + numerical32 wm| ≤ 101 / 1000 ∧
      (getB32 rec1.traces.vWv (u * 16 + k1)).Finite ∧
      0 ≤ numerical32 (getB32 rec1.traces.vWv (u * 16 + k1)) ∧
      numerical32 (getB32 rec1.traces.vWv (u * 16 + k1)) ≤ 1 ∧
      (getB32 rec1.traces.vWv (u * 16 + k2)).Finite ∧
      0 ≤ numerical32 (getB32 rec1.traces.vWv (u * 16 + k2)) ∧
      numerical32 (getB32 rec1.traces.vWv (u * 16 + k2)) ≤ 1 ∧
      -(26 / 10000) * (|j1| * g0Val u * numerical32 cPos32) - 6 / 1000000 ≤
        rSign rPos * j1 * g0Val u * numerical32 cPos32 * (numerical32 wc + numerical32 wm) ∧
      -(10 / 10000) * (|j2| * g0Val u * numerical32 cPos32) - 2 / 1000000 ≤
        rSign rPos * j2 * g0Val u * numerical32 cPos32 * (-numerical32 wc + numerical32 wm)) := by
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let a1 := otherFin2 a0
  have hA1Ne : a1 ≠ a0 := otherFin2_ne a0
  set jp := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps cfg s2.memHead.wMem
    s2.head.wNl s2.cross.gateWMem pr.base.pPre pr.base.qPre a1.val).val
  have hJP := computeJPrev_perc_t12 seed a0 a1 false s2.memHead.wMem s2.head.wNl s2.cross.gateWMem
    pr.base.pPre pr.base.qPre
    (fun i hi => (h2.wMem_eq a1 i hi).2.2.2 rfl)
    (fun u hu1 hu2 => (h2.wNl_p1 a1 u hu1 hu2).2.2 rfl)
    h2.gwMem_eq
    (fun pu hpu => by
      have hP := hPrP1 (32 + pu) (by omega) (by omega)
      have hSub : 32 + pu - 32 = pu := by omega
      rw [hSub] at hP
      by_cases hC : pu = 6 ∨ pu = 19
      · rw [ite_eq_left hC, ite_eq_right Bool.false_ne_true]
        exact hP.2.1 (by rcases hC with rfl | rfl <;> omega)
      · rw [ite_eq_right hC]
        by_cases hM : pu = 9 ∨ pu = 22
        · rw [ite_eq_left hM]; exact hP.2.2 (by rcases hM with rfl | rfl <;> omega)
        · rw [ite_eq_right hM]
          exact hP.1 (by
            have hCases : ∀ m < 32, m ≠ 6 → m ≠ 19 → m ≠ 9 → m ≠ 22 →
                percPool1Support m = false := by decide
            exact hCases pu hpu (fun h => hC (Or.inl h)) (fun h => hC (Or.inr h))
              (fun h => hM (Or.inl h)) (fun h => hM (Or.inr h))))
    (fun pu hpu => hPrQ1 (32 + pu) (by omega) (by omega))
  dsimp only at hJP
  have hJPB : ∀ i, i < 16 → (getB32 jp i).Finite ∧ |numerical32 (getB32 jp i)| ≤ 9 / 100 := by
    intro i hi
    have hJi := hJP i hi
    refine ⟨hJi.1, ?_⟩
    by_cases hEv : i % 2 = 0
    · rw [hJi.2.1 hEv, (h2.wMem_eq a1 i hi).2.1]
      exact (percW0_abs_le seed a1 i hi).trans (by norm_num)
    · have hO := hJi.2.2 (by omega)
      rw [ite_eq_right hA1Ne] at hO
      change |numerical32 (getB32 jp i) -
        (-1) * ((-1) * percOddC seed a0 i + percOddM seed a0 i)| ≤ 2 / 100000 at hO
      have hc := abs_le.mp (percOddC_abs_le seed a0 i hi)
      have hm := abs_le.mp (percOddM_abs_le seed a0 i hi)
      have ho := abs_le.mp hO
      rw [abs_le]; constructor <;> linarith only [hc.1, hc.2, hm.1, hm.2, ho.1, ho.2]
  have hTdAbsLo : 9 / 10 ≤ |numerical32 td| := by
    have h1 : |rSign rPos * numerical32 td| = |numerical32 td| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_of_nonneg (by linarith only [hTdLo])]; linarith only [hTdLo]
  have hTdAbsHi : |numerical32 td| ≤ 101 / 100 := by
    have h1 : |rSign rPos * numerical32 td| = |numerical32 td| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_of_nonneg (by linarith only [hTdLo])]; linarith only [hTdHi]
  have hC := cPos32_bounds_s
  have hEBvB : ∀ i, i < 16 → |numerical32 (getB32 s2.mem.traces.eBv i)| ≤ (21 / 10) * g0Val i := by
    intro i hi
    have hG := g0Val_all_bounds i hi
    have hU : g0Val i ≤ 1 / 2 := hG.2.2
    have hE := abs_le.mp (h2.eBv_props i hi).2
    have hQ0 : 0 ≤ g0Val i * (2 - g0Val i) := by nlinarith only [hG.1, hU]
    have hQ2 : g0Val i * (2 - g0Val i) ≤ 2 * g0Val i := by nlinarith only [hG.1]
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hQ0, hQ2, hG.1]
  have hEWvB : ∀ u k, u < 16 → k < 16 →
      |numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k))| ≤ (21 / 10) * g0Val u := by
    intro u k hu hk
    have hG := g0Val_all_bounds u hu
    have hU : g0Val u ≤ 1 / 2 := hG.2.2
    have hEp := h2.eWv_props u k hu hk
    by_cases hK0 : percSlotKind u k = 0
    · rw [(hEp.2.1 hK0).2, abs_zero]; linarith only [hG.1]
    · by_cases hK1 : percSlotKind u k = 1
      · have hE := abs_le.mp (hEp.2.2.1 hK1)
        have hQ0 : 0 ≤ g0Val u * g0Val u * numerical32 cPos32 := by nlinarith only [hG.1, hC.1]
        have hQ2 : g0Val u * g0Val u * numerical32 cPos32 ≤ g0Val u := by
          nlinarith only [hG.1, hU, hC.1, hC.2]
        rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hQ0, hQ2, hG.1]
      · have hK2 : percSlotKind u k = 2 := by
          by_cases h1 : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
              Acorn.Cslu.slotChannel 64 8 u k < 36
          · exact absurd ((percSlotKind_eq_1_iff u k).mpr h1) hK1
          · by_cases h2 : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                Acorn.Cslu.slotChannel 64 8 u k < 52
            · exact (percSlotKind_eq_2_iff u k).mpr h2
            · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨h1, h2⟩) hK0
        have hE := abs_le.mp (hEp.2.2.2 hK2)
        have hG2 : 0 ≤ g0Val u * (2 - g0Val u) :=
          mul_nonneg (by linarith only [hG.1]) (by linarith only [hU])
        have hG2U : g0Val u * (2 - g0Val u) ≤ 2 * g0Val u := by nlinarith only [hG.1]
        have hQ0 : 0 ≤ g0Val u * (2 - g0Val u) * numerical32 cPos32 := by
          nlinarith only [hG2, hC.1]
        have hQ2 : g0Val u * (2 - g0Val u) * numerical32 cPos32 ≤ 2 * g0Val u := by
          nlinarith only [hG2, hG2U, hC.1, hC.2]
        rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hQ0, hQ2, hG.1]
  have hSz := h2.sizes
  have hRL := recLearn_perc_detail s2.mem jp td (fun _ => 0)
    (fun i => (9 / 100) * ((21 / 10) * g0Val i)) (fun i => (9 / 100) * ((21 / 10) * g0Val i))
    ⟨hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hTdF hTdAbsLo (hTdAbsHi.trans (by norm_num)) h2.wg_zero h2.eWg_zero h2.vWg_zero
    (fun i hi => ⟨(h2.bg_eq i hi).1, by rw [(h2.bg_eq i hi).2, sub_self, abs_zero]; norm_num⟩)
    (fun i hi => ⟨(h2.bv_props i hi).1, (h2.bv_props i hi).2.1.trans (by norm_num)⟩)
    (fun u k hu hk => ⟨(h2.wv_props u k hu hk).1,
      (h2.wv_props u k hu hk).2.1.trans (by norm_num),
      fun h0 => ((h2.wv_props u k hu hk).2.2.1 h0).1⟩)
    (fun i hi => ⟨(hJPB i hi).1, (hJPB i hi).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(h2.eBg_zero i).1, by rw [(h2.eBg_zero i).2, abs_zero]; norm_num,
      (h2.vBg_zero i hi).1, by rw [(h2.vBg_zero i hi).2],
      by rw [(h2.vBg_zero i hi).2]; norm_num,
      by rw [(h2.eBg_zero i).2, abs_zero, mul_zero]⟩)
    (fun i hi =>
      have hG := g0Val_all_bounds i hi
      ⟨(h2.eBv_props i hi).1, (hEBvB i hi).trans (by linarith only [hG.2.2]),
      (h2.bv_props i hi).2.2.2.1, (h2.bv_props i hi).2.2.2.2.1,
      (h2.bv_props i hi).2.2.2.2.2.1.trans (by norm_num),
      mul_le_mul (hJPB i hi).2 (hEBvB i hi) (abs_nonneg _) (by norm_num)⟩)
    (fun u k hu hk =>
      have hG := g0Val_all_bounds u hu
      ⟨(h2.eWv_props u k hu hk).1, (hEWvB u k hu hk).trans (by linarith only [hG.2.2]),
      (h2.wv_props u k hu hk).2.2.2.2.1, (h2.wv_props u k hu hk).2.2.2.2.2.1,
      (h2.wv_props u k hu hk).2.2.2.2.2.2.trans (by norm_num),
      (h2.eWv_props u k hu hk).2.1,
      fun _ => mul_le_mul (hJPB u hu).2 (hEWvB u k hu hk) (abs_nonneg _) (by norm_num)⟩)
    (fun i hi => have hG := (g0Val_all_bounds i hi).1; ⟨le_rfl, by linarith only [hG],
      by linarith only [hG]⟩)
    (by
      have hS1 : (∑ _i ∈ Finset.range 16, (0 : ℚ)) = 0 := by simp
      have hS2 : ∑ i ∈ Finset.range 16, (9 / 100) * ((21 / 10) * g0Val i) =
          (189 / 1000) * ∑ i ∈ Finset.range 16, g0Val i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hS1, hS2]; linarith only [sum_g0Val_all_le])
  rw [hPrAct] at hRec1
  change rec1 = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s2.mem jp td).val at hRec1
  dsimp only at hRL
  rw [← hRec1] at hRL
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hE1, hE2, hE3, hE4, hDyn, hWir,
    hWgO, hVWgO, hUnitO, hMatO⟩ := hRL
  refine ⟨⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8⟩, ⟨hE1, hE2, hE3, hE4, hDyn, hWir⟩,
    fun i hi => ⟨(hUnitO i hi).1,
      ((hUnitO i hi).2.2.1 (Or.inr (h2.eBg_zero i))).trans (h2.bg_eq i hi).2⟩,
    hWgO, hVWgO,
    fun i hi => by
      have hU := hUnitO i hi
      have hSp := slotStepUpdate_perc_props td (getB32 jp i) (getB32 s2.mem.traces.eBg i)
        (getB32 s2.mem.traces.vBg i) hTdF (hTdAbsHi.trans (by norm_num))
        (hJPB i hi).1 ((hJPB i hi).2.trans (by norm_num))
        (h2.eBg_zero i).1 (by rw [(h2.eBg_zero i).2, abs_zero]; norm_num)
        (h2.vBg_zero i hi).1 (by rw [(h2.vBg_zero i hi).2])
        (by rw [(h2.vBg_zero i hi).2]; norm_num)
      exact ⟨hU.2.2.2.1, hU.2.2.2.2.1.trans
        ((hSp.2.2.2.2.2.2.2.1 (Or.inr (h2.eBg_zero i))).1.trans (h2.vBg_zero i hi).2)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hEv
    have hU := hUnitO i hi
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hBV := h2.bv_props i hi
    have hOC := percW0_other_close seed a0 i hi
    have hSp := slotStepUpdate_perc_props td (getB32 jp i) (getB32 s2.mem.traces.eBv i)
      (getB32 s2.mem.traces.vBv i) hTdF (hTdAbsHi.trans (by norm_num))
      (hJPB i hi).1 ((hJPB i hi).2.trans (by norm_num))
      (h2.eBv_props i hi).1 ((hEBvB i hi).trans (by linarith only [hGU]))
      hBV.2.2.2.1 hBV.2.2.2.2.1 (hBV.2.2.2.2.2.1.trans (by norm_num))
    have hJpEq : numerical32 (getB32 jp i) = percW0 seed a1 i :=
      ((hJP i hi).2.1 hEv).trans (h2.wMem_eq a1 i hi).2.1
    have hBvA := hBV.2.2.1; simp only [hEv, ↓reduceIte] at hBvA
    have hV1E := hBV.2.2.2.2.2.2; simp only [hEv, ↓reduceIte] at hV1E
    have hVNewEq := hU.2.2.2.2.2.2.2.2.2
    have hCan := perc_t2_even_cancel (rSign rPos) (percW0 seed a0 i) (percW0 seed a1 i)
      (g0Val i) 1 (numerical32 td) (numerical32 (getB32 s2.mem.traces.eBv i))
      (numerical32 (getB32 s2.mem.params.bv i)) (numerical32 (getB32 s2.mem.traces.vBv i))
      (numerical32 (getB32 rec1.params.bv i))
      (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp i)
        (getB32 s2.mem.traces.eBv i) (getB32 s2.mem.traces.vBv i)).2.1)
      (numerical32 (getB32 rec1.traces.vBv i))
      (rSign_abs rPos) hOC.1 hOC.2.2 hG.1 hGU (by norm_num) (by norm_num) hTdLo hTdHi
      (by simpa [mul_one] using (h2.eBv_props i hi).2) hBV.2.1
      (by simpa [mul_one] using hBvA) (by simpa [mul_one] using hV1E)
      hU.2.2.2.2.2.2.1 hSp.2.2.2.2.2.1
      (by rw [hVNewEq, ← hJpEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hVNewEq, ← hJpEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hVNewEq]; exact hSp.2.2.2.1)
      (by rw [hVNewEq, ← hJpEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hBv2B : |numerical32 (getB32 rec1.params.bv i)| ≤ 101 / 1000 := by
      have h1 := abs_le.mp hU.2.2.2.2.2.2.1
      have h2' := abs_le.mp hBV.2.1; have h3 := abs_le.mp hSp.2.2.2.2.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]
    have hV2Le1 : numerical32 (getB32 rec1.traces.vBv i) ≤ 1 := by
      rw [hVNewEq]
      have hGpB : |numerical32 td * numerical32 (getB32 jp i) *
          numerical32 (getB32 s2.mem.traces.eBv i)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hTdAbsHi (hJPB i hi).2 (abs_nonneg _) (by norm_num)
        have hEB2 : |numerical32 (getB32 s2.mem.traces.eBv i)| ≤ 2 :=
          (hEBvB i hi).trans (by linarith only [hGU])
        have h2' := mul_le_mul h1 hEB2 (abs_nonneg _) (by norm_num)
        exact h2'.trans (by norm_num)
      exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (max_le hBV.2.2.2.2.2.1 (by linarith only [hGpB]))
    refine ⟨hU.2.2.2.2.2.1, hBv2B, by simpa [mul_one] using hCan.1,
      hU.2.2.2.2.2.2.2.2.1, by rw [hVNewEq]; exact hSp.2.2.2.1, hV2Le1,
      by simpa [mul_one] using hCan.2⟩
  · intro i hi hOdd
    have hU := hUnitO i hi
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hBV := h2.bv_props i hi
    have hSp := slotStepUpdate_perc_props td (getB32 jp i) (getB32 s2.mem.traces.eBv i)
      (getB32 s2.mem.traces.vBv i) hTdF (hTdAbsHi.trans (by norm_num))
      (hJPB i hi).1 ((hJPB i hi).2.trans (by norm_num))
      (h2.eBv_props i hi).1 ((hEBvB i hi).trans (by linarith only [hGU]))
      hBV.2.2.2.1 hBV.2.2.2.2.1 (hBV.2.2.2.2.2.1.trans (by norm_num))
    have hNotEv : ¬ (i % 2 = 0) := by omega
    have hBvA := hBV.2.2.1; simp only [hNotEv, ↓reduceIte] at hBvA
    have hV1E := hBV.2.2.2.2.2.2; simp only [hNotEv, ↓reduceIte] at hV1E
    have hJ2E : |numerical32 (getB32 jp i) - (percOddC seed a0 i - percOddM seed a0 i)| ≤
        2 / 100000 := by
      have hO := (hJP i hi).2.2 hOdd
      rw [ite_eq_right hA1Ne] at hO
      change |numerical32 (getB32 jp i) -
        (-1) * ((-1) * percOddC seed a0 i + percOddM seed a0 i)| ≤ 2 / 100000 at hO
      convert hO using 2; ring
    have hVNewEq := hU.2.2.2.2.2.2.2.2.2
    have hOddP := perc_t2_bv_odd (rSign rPos) (percOddC seed a0 i) (percOddM seed a0 i)
      (g0Val i) (numerical32 td) (numerical32 (getB32 jp i))
      (numerical32 (getB32 s2.mem.traces.eBv i))
      (numerical32 (getB32 s2.mem.params.bv i)) (numerical32 (getB32 s2.mem.traces.vBv i))
      (numerical32 (getB32 rec1.params.bv i))
      (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp i)
        (getB32 s2.mem.traces.eBv i) (getB32 s2.mem.traces.vBv i)).2.1)
      (numerical32 (getB32 rec1.traces.vBv i))
      (rSign_abs rPos) (percOddC_abs_le seed a0 i hi) (percOddM_abs_le seed a0 i hi)
      hG.1 hGU hTdLo hTdHi hJ2E (h2.eBv_props i hi).2 hBV.2.1 hBvA hV1E
      hU.2.2.2.2.2.2.1 hSp.2.2.2.2.2.1
      (by rw [hVNewEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hVNewEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hVNewEq]; exact hSp.2.2.2.1)
      (by rw [hVNewEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hBv2B : |numerical32 (getB32 rec1.params.bv i)| ≤ 101 / 1000 := by
      have h1 := abs_le.mp hU.2.2.2.2.2.2.1
      have h2' := abs_le.mp hBV.2.1; have h3 := abs_le.mp hSp.2.2.2.2.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]
    have hV2Le1 : numerical32 (getB32 rec1.traces.vBv i) ≤ 1 := by
      rw [hVNewEq]
      have hGpB : |numerical32 td * numerical32 (getB32 jp i) *
          numerical32 (getB32 s2.mem.traces.eBv i)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hTdAbsHi (hJPB i hi).2 (abs_nonneg _) (by norm_num)
        have hEB2 : |numerical32 (getB32 s2.mem.traces.eBv i)| ≤ 2 :=
          (hEBvB i hi).trans (by linarith only [hGU])
        have h2' := mul_le_mul h1 hEB2 (abs_nonneg _) (by norm_num)
        exact h2'.trans (by norm_num)
      exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (max_le hBV.2.2.2.2.2.1 (by linarith only [hGpB]))
    exact ⟨hU.2.2.2.2.2.1, hBv2B, hOddP.1, hOddP.2.1, hOddP.2.2,
      hU.2.2.2.2.2.2.2.2.1, by rw [hVNewEq]; exact hSp.2.2.2.1, hV2Le1⟩
  · intro u k hu hk hK0
    have hM := hMatO u k hu hk
    have hWV := h2.wv_props u k hu hk
    have hSp := slotStepUpdate_perc_props td (getB32 jp u) (getB32 s2.mem.traces.eWv (u * 16 + k))
      (getB32 s2.mem.traces.vWv (u * 16 + k)) hTdF (hTdAbsHi.trans (by norm_num))
      (hJPB u hu).1 ((hJPB u hu).2.trans (by norm_num))
      (h2.eWv_props u k hu hk).1 (by rw [((h2.eWv_props u k hu hk).2.1 hK0).2, abs_zero]; norm_num)
      hWV.2.2.2.2.1 hWV.2.2.2.2.2.1 (hWV.2.2.2.2.2.2.trans (by norm_num))
    exact ⟨hM.2.2.2.1 hK0, hM.2.2.2.2.1, hM.2.2.2.2.2.trans
      ((hSp.2.2.2.2.2.2.2.1 (Or.inr ((h2.eWv_props u k hu hk).2.1 hK0))).1.trans
        (hWV.2.2.1 hK0).2.2)⟩
  · intro u k hu hk hEv
    have hM := hMatO u k hu hk
    have hG := g0Val_all_bounds u hu
    have hGU : g0Val u ≤ 1 / 2 := hG.2.2
    have hWV := h2.wv_props u k hu hk
    have hOC := percW0_other_close seed a0 u hu
    have hSp := slotStepUpdate_perc_props td (getB32 jp u) (getB32 s2.mem.traces.eWv (u * 16 + k))
      (getB32 s2.mem.traces.vWv (u * 16 + k)) hTdF (hTdAbsHi.trans (by norm_num))
      (hJPB u hu).1 ((hJPB u hu).2.trans (by norm_num))
      (h2.eWv_props u k hu hk).1 ((hEWvB u k hu hk).trans (by linarith only [hGU]))
      hWV.2.2.2.2.1 hWV.2.2.2.2.2.1 (hWV.2.2.2.2.2.2.trans (by norm_num))
    have hJpEq : numerical32 (getB32 jp u) = percW0 seed a1 u :=
      ((hJP u hu).2.1 hEv).trans (h2.wMem_eq a1 u hu).2.1
    have hVNewEq := hM.2.2.2.2.2
    have hWv2B : |numerical32 (getB32 rec1.params.wv (u * 16 + k))| ≤ 101 / 1000 := by
      have h1 := abs_le.mp hM.2.1
      have h2' := abs_le.mp hWV.2.1; have h3 := abs_le.mp hSp.2.2.2.2.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]
    have hV2Le1 : numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) ≤ 1 := by
      rw [hVNewEq]
      have hGpB : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k))| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hTdAbsHi (hJPB u hu).2 (abs_nonneg _) (by norm_num)
        have hEW2 : |numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k))| ≤ 2 :=
          (hEWvB u k hu hk).trans (by linarith only [hGU])
        have h2' := mul_le_mul h1 hEW2 (abs_nonneg _) (by norm_num)
        exact h2'.trans (by norm_num)
      exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (max_le hWV.2.2.2.2.2.2 (by linarith only [hGpB]))
    refine ⟨hM.1, hWv2B, hM.2.2.2.2.1, by rw [hVNewEq]; exact hSp.2.2.2.1, hV2Le1,
      fun hK1 => ?_, fun hK2 => ?_⟩
    · have hNz : percSlotKind u k ≠ 0 := by omega
      have hWVA := hWV.2.2.2.1 hNz
      have hA1 := hWVA.1; simp only [hEv, ↓reduceIte] at hA1
      have hV1E := hWVA.2; simp only [hEv, ↓reduceIte] at hV1E
      have hK1P := perc_t2_wv_even_k1 (rSign rPos) (percW0 seed a0 u) (percW0 seed a1 u) (g0Val u)
        (numerical32 cPos32) (numerical32 td)
        (numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k)))
        (numerical32 (getB32 s2.mem.params.wv (u * 16 + k)))
        (numerical32 (getB32 s2.mem.traces.vWv (u * 16 + k)))
        (numerical32 (getB32 rec1.params.wv (u * 16 + k)))
        (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp u)
          (getB32 s2.mem.traces.eWv (u * 16 + k)) (getB32 s2.mem.traces.vWv (u * 16 + k))).2.1)
        (numerical32 (getB32 rec1.traces.vWv (u * 16 + k)))
        (rSign_abs rPos) hOC.1 hOC.2.2 hG.1 hGU hC.1 hC.2 hTdLo hTdHi
        ((h2.eWv_props u k hu hk).2.2.1 hK1) hA1 hV1E
        (hM.2.1.trans (by norm_num))
        (fun hLo => by rw [hVNewEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hLo)
        (by rw [hVNewEq]; exact hSp.2.2.2.1)
        (by rw [hVNewEq, ← hJpEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      refine ⟨hK1P.1, hK1P.2, ?_⟩
      have hG0NN : 0 ≤ g0Val u := by linarith only [hG.1]
      have hCN : 0 ≤ numerical32 cPos32 := by linarith only [hC.1]
      have hAbsGp : |rSign rPos * percW0 seed a0 u * (g0Val u * numerical32 cPos32)| =
          |percW0 seed a0 u| * g0Val u * numerical32 cPos32 := by
        rw [abs_mul, abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hG0NN,
          abs_of_nonneg hCN]; ring
      rw [hAbsGp] at hV1E
      have hV1Lo : |percW0 seed a0 u| * g0Val u * numerical32 cPos32 - 3 / 100000 ≤
          numerical32 (getB32 s2.mem.traces.vWv (u * 16 + k)) := by
        linarith only [(abs_le.mp hV1E).1]
      by_cases hV1Big : 1 / 1000000 ≤ numerical32 (getB32 s2.mem.traces.vWv (u * 16 + k))
      · have hDec := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hV1Big
        rw [← hVNewEq] at hDec
        linarith only [hDec, hV1Lo]
      · push Not at hV1Big
        have hV20 : 0 ≤ numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) := by
          rw [hVNewEq]; exact hSp.2.2.2.1
        linarith only [hV1Lo, hV1Big, hV20]
    · have hNz : percSlotKind u k ≠ 0 := by omega
      have hWVA := hWV.2.2.2.1 hNz
      have hA1 := hWVA.1; simp only [hEv, ↓reduceIte] at hA1
      have hV1E := hWVA.2; simp only [hEv, ↓reduceIte] at hV1E
      have hCan := perc_t2_even_cancel (rSign rPos) (percW0 seed a0 u) (percW0 seed a1 u)
        (g0Val u) (numerical32 cPos32) (numerical32 td)
        (numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k)))
        (numerical32 (getB32 s2.mem.params.wv (u * 16 + k)))
        (numerical32 (getB32 s2.mem.traces.vWv (u * 16 + k)))
        (numerical32 (getB32 rec1.params.wv (u * 16 + k)))
        (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp u)
          (getB32 s2.mem.traces.eWv (u * 16 + k)) (getB32 s2.mem.traces.vWv (u * 16 + k))).2.1)
        (numerical32 (getB32 rec1.traces.vWv (u * 16 + k)))
        (rSign_abs rPos) hOC.1 hOC.2.2 hG.1 hGU hC.1 (hC.2.trans (by norm_num)) hTdLo hTdHi
        ((h2.eWv_props u k hu hk).2.2.2 hK2) hWV.2.1 hA1 hV1E
        (hM.2.1.trans (by norm_num)) hSp.2.2.2.2.2.1
        (by rw [hVNewEq, ← hJpEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [hVNewEq, ← hJpEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [hVNewEq]; exact hSp.2.2.2.1)
        (by rw [hVNewEq, ← hJpEq]; exact hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      refine ⟨?_, by
        have hEq : |percW0 seed a0 u| * g0Val u * (2 - g0Val u) * numerical32 cPos32 =
            |percW0 seed a0 u| * g0Val u * numerical32 cPos32 * (2 - g0Val u) := by ring
        rw [hEq]; exact hCan.2⟩
      have hCPos : 0 < numerical32 cPos32 := by linarith only [hC.1]
      have hMulC : (|percW0 seed a0 u| * g0Val u *
          |numerical32 (getB32 rec1.params.wv (u * 16 + k))|) * numerical32 cPos32 ≤
          ((14 / 10000) * (|percW0 seed a0 u| * g0Val u) + 8 / 1000000) *
            numerical32 cPos32 := by
        nlinarith only [hCan.1, hC.1]
      exact le_of_mul_le_mul_right hMulC hCPos
  · intro u k1 k2 hu hk1 hk2 hOdd hK1 hK2
    have hM1 := hMatO u k1 hu hk1
    have hM2 := hMatO u k2 hu hk2
    have hG := g0Val_all_bounds u hu
    have hGU : g0Val u ≤ 1 / 2 := hG.2.2
    have hW1 := h2.wv_props u k1 hu hk1
    have hW2 := h2.wv_props u k2 hu hk2
    have hSym := h2.wv_sym u k1 k2 hu hk1 hk2 hK1 hK2
    have hSp1 := slotStepUpdate_perc_props td (getB32 jp u)
      (getB32 s2.mem.traces.eWv (u * 16 + k1)) (getB32 s2.mem.traces.vWv (u * 16 + k1))
      hTdF (hTdAbsHi.trans (by norm_num))
      (hJPB u hu).1 ((hJPB u hu).2.trans (by norm_num))
      (h2.eWv_props u k1 hu hk1).1 ((hEWvB u k1 hu hk1).trans (by linarith only [hGU]))
      hW1.2.2.2.2.1 hW1.2.2.2.2.2.1 (hW1.2.2.2.2.2.2.trans (by norm_num))
    have hSp2 := slotStepUpdate_perc_props td (getB32 jp u)
      (getB32 s2.mem.traces.eWv (u * 16 + k2)) (getB32 s2.mem.traces.vWv (u * 16 + k2))
      hTdF (hTdAbsHi.trans (by norm_num))
      (hJPB u hu).1 ((hJPB u hu).2.trans (by norm_num))
      (h2.eWv_props u k2 hu hk2).1 ((hEWvB u k2 hu hk2).trans (by linarith only [hGU]))
      hW2.2.2.2.2.1 hW2.2.2.2.2.2.1 (hW2.2.2.2.2.2.2.trans (by norm_num))
    have hNotEv : ¬ (u % 2 = 0) := by omega
    have hA1 := (hW1.2.2.2.1 (by omega)).1; simp only [hNotEv, ↓reduceIte] at hA1
    have hA2 := (hW2.2.2.2.1 (by omega)).1; simp only [hNotEv, ↓reduceIte] at hA2
    have hJ2E : |numerical32 (getB32 jp u) - (percOddC seed a0 u - percOddM seed a0 u)| ≤
        2 / 100000 := by
      have hO := (hJP u hu).2.2 hOdd
      rw [ite_eq_right hA1Ne] at hO
      change |numerical32 (getB32 jp u) -
        (-1) * ((-1) * percOddC seed a0 u + percOddM seed a0 u)| ≤ 2 / 100000 at hO
      convert hO using 2; ring
    have hV1Eq := hM1.2.2.2.2.2
    have hV2Eq := hM2.2.2.2.2.2
    have hSumP := perc_t2_wv_odd_sum (rSign rPos) (percOddC seed a0 u) (percOddM seed a0 u)
      (g0Val u) (numerical32 cPos32) (numerical32 td) (numerical32 (getB32 jp u))
      (numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k1)))
      (numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k2)))
      (numerical32 (getB32 s2.mem.params.wv (u * 16 + k1)))
      (numerical32 (getB32 s2.mem.params.wv (u * 16 + k2)))
      (numerical32 (getB32 rec1.params.wv (u * 16 + k1)))
      (numerical32 (getB32 rec1.params.wv (u * 16 + k2)))
      (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp u)
        (getB32 s2.mem.traces.eWv (u * 16 + k1)) (getB32 s2.mem.traces.vWv (u * 16 + k1))).2.1)
      (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp u)
        (getB32 s2.mem.traces.eWv (u * 16 + k2)) (getB32 s2.mem.traces.vWv (u * 16 + k2))).2.1)
      (numerical32 (getB32 rec1.traces.vWv (u * 16 + k1)))
      (numerical32 (getB32 rec1.traces.vWv (u * 16 + k2)))
      (rSign_abs rPos) (percOddC_abs_le seed a0 u hu) (percOddM_abs_le seed a0 u hu)
      hG.1 hGU hC.1 hC.2 hTdLo hTdHi hJ2E
      ((h2.eWv_props u k1 hu hk1).2.2.1 hK1) ((h2.eWv_props u k2 hu hk2).2.2.2 hK2)
      hW1.2.1 hW2.2.1 hSym.1 hA1 hA2 hM1.2.1 hM2.2.1 hSp1.2.2.2.2.2.1 hSp2.2.2.2.2.2.1
      (by rw [hV1Eq]; exact hSp1.2.2.2.1) (by rw [hV2Eq]; exact hSp2.2.2.2.1)
      (by rw [hV1Eq]; exact hSp1.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hV1Eq]; exact hSp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (by rw [hV2Eq]; exact hSp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hJ2P := perc_t2_wv_odd_j2 (rSign rPos) (percOddC seed a0 u) (percOddM seed a0 u)
      (g0Val u) (numerical32 cPos32) (numerical32 td) (numerical32 (getB32 jp u))
      (numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k1)))
      (numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k2)))
      (numerical32 (getB32 s2.mem.params.wv (u * 16 + k1)))
      (numerical32 (getB32 s2.mem.params.wv (u * 16 + k2)))
      (numerical32 (getB32 s2.mem.traces.vWv (u * 16 + k1)))
      (numerical32 (getB32 rec1.params.wv (u * 16 + k1)))
      (numerical32 (getB32 rec1.params.wv (u * 16 + k2)))
      (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp u)
        (getB32 s2.mem.traces.eWv (u * 16 + k1)) (getB32 s2.mem.traces.vWv (u * 16 + k1))).2.1)
      (numerical32 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td (getB32 jp u)
        (getB32 s2.mem.traces.eWv (u * 16 + k2)) (getB32 s2.mem.traces.vWv (u * 16 + k2))).2.1)
      (numerical32 (getB32 rec1.traces.vWv (u * 16 + k1)))
      (numerical32 (getB32 rec1.traces.vWv (u * 16 + k2)))
      (rSign_abs rPos) (percOddC_abs_le seed a0 u hu) (percOddM_abs_le seed a0 u hu)
      hG.1 hGU hC.1 hC.2 hTdLo hTdHi hJ2E
      ((h2.eWv_props u k1 hu hk1).2.2.1 hK1) ((h2.eWv_props u k2 hu hk2).2.2.2 hK2)
      hSym.1 hM1.2.1 hM2.2.1
      (by rw [hV1Eq]; exact hSp1.2.2.2.1) (by rw [hV2Eq]; exact hSp2.2.2.2.1)
      (fun hLo => by rw [hV1Eq]; exact hSp1.2.2.2.2.2.2.2.2.2.2.2.2.1 hLo)
      (by rw [hV2Eq, hSym.2]; exact hSp2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hV1Eq]; exact hSp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (by rw [hV2Eq]; exact hSp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hWC2B : |numerical32 (getB32 rec1.params.wv (u * 16 + k1))| ≤ 101 / 1000 := by
      have h1 := abs_le.mp hM1.2.1
      have h2' := abs_le.mp hW1.2.1; have h3 := abs_le.mp hSp1.2.2.2.2.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]
    have hWM2B : |numerical32 (getB32 rec1.params.wv (u * 16 + k2))| ≤ 101 / 1000 := by
      have h1 := abs_le.mp hM2.2.1
      have h2' := abs_le.mp hW2.2.1; have h3 := abs_le.mp hSp2.2.2.2.2.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, h3.1, h3.2]
    have hV1Le1 : numerical32 (getB32 rec1.traces.vWv (u * 16 + k1)) ≤ 1 := by
      rw [hV1Eq]
      have hGpB : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k1))| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hTdAbsHi (hJPB u hu).2 (abs_nonneg _) (by norm_num)
        have hEW1 : |numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k1))| ≤ 2 :=
          (hEWvB u k1 hu hk1).trans (by linarith only [hGU])
        have h2' := mul_le_mul h1 hEW1 (abs_nonneg _) (by norm_num)
        exact h2'.trans (by norm_num)
      exact hSp1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (max_le hW1.2.2.2.2.2.2 (by linarith only [hGpB]))
    have hV2Le1 : numerical32 (getB32 rec1.traces.vWv (u * 16 + k2)) ≤ 1 := by
      rw [hV2Eq]
      have hGpB : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k2))| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hTdAbsHi (hJPB u hu).2 (abs_nonneg _) (by norm_num)
        have hEW2 : |numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k2))| ≤ 2 :=
          (hEWvB u k2 hu hk2).trans (by linarith only [hGU])
        have h2' := mul_le_mul h1 hEW2 (abs_nonneg _) (by norm_num)
        exact h2'.trans (by norm_num)
      exact hSp2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (max_le hW2.2.2.2.2.2.2 (by linarith only [hGpB]))
    exact ⟨hM1.1, hWC2B, hM2.1, hWM2B, hSumP.1, hSumP.2.1,
      hM1.2.2.2.2.1, by rw [hV1Eq]; exact hSp1.2.2.2.1, hV1Le1,
      hM2.2.2.2.2.1, by rw [hV2Eq]; exact hSp2.2.2.2.1, hV2Le1, hSumP.2.2, hJ2P⟩


end AcornVerif.V2.CsluPerceivingSteps
