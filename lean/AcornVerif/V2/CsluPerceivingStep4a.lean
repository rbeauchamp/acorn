module

public import AcornVerif.V2.CsluPerceivingStep4a1
public import AcornVerif.V2.CsluPerceivingStep4Part1a1
public import AcornVerif.V2.CsluPerceivingStepsPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep4

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingSteps

theorem perc_step4_rec_learn (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s4 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h4 : PercInv4 seed a0 rPos s4)
    (jp : Array Binary32) (td : Binary32)
    (hJP : ∀ i, i < 16 → (getB32 jp i).Finite ∧
      numerical32 (getB32 jp i) = percW0 seed a0 i ∧ (i % 2 = 1 → IsZero32 (getB32 jp i)))
    (hTdF : td.Finite) (hTdAbs : |numerical32 td| ≤ 81 / 10000) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let rec1 := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s4.mem jp td).val
    (rec1.params.bg.size = 16 ∧ rec1.params.bv.size = 16 ∧
      rec1.params.wg.size = 256 ∧ rec1.params.wv.size = 256) ∧
    (∀ i, i < 16 → (getB32 rec1.params.bg i).Finite ∧
      |numerical32 (getB32 rec1.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        6 / 100 ∧
      (i % 2 = 1 →
        numerical32 (getB32 rec1.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i))) ∧
    (∀ idx, getB32 rec1.params.wg idx = .zero) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec1.params.bv i).Finite ∧ |numerical32 (getB32 rec1.params.bv i)| ≤ 12 / 100 ∧
      |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 rec1.params.bv i)| ≤
        (95 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000) ∧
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
          rSign rPos * j2 * g0Val i * numerical32 (getB32 rec1.params.bv i))) ∧
    (∀ u k, u < 16 → k < 16 → percSlotKind u k = 0 →
      getB32 rec1.params.wv (u * 16 + k) = .zero) ∧
    (∀ u k, u < 16 → k < 16 → u % 2 = 0 →
      let idx := u * 16 + k
      let w0 := percW0 seed a0 u
      (getB32 rec1.params.wv idx).Finite ∧ |numerical32 (getB32 rec1.params.wv idx)| ≤ 13 / 100 ∧
      (percSlotKind u k = 1 →
        -(16 / 10000) * |w0| - 2 / 100000 ≤
          rSign rPos * w0 * numerical32 (getB32 rec1.params.wv idx) ∧
        (2 / 10000 ≤ |w0| * g0Val u →
          25 / 1000 * |w0| ≤ rSign rPos * w0 * numerical32 (getB32 rec1.params.wv idx))) ∧
      (percSlotKind u k = 2 →
        |w0| * g0Val u * |numerical32 (getB32 rec1.params.wv idx)| ≤
          (67 / 10000) * (|w0| * g0Val u) + 8 / 1000000)) ∧
    (∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 → u % 2 = 1 →
      percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
      let wc := getB32 rec1.params.wv (u * 16 + k1)
      let wm := getB32 rec1.params.wv (u * 16 + k2)
      let j1 : ℚ := percOddC seed a0 u + percOddM seed a0 u
      let j2 : ℚ := percOddC seed a0 u - percOddM seed a0 u
      wc.Finite ∧ |numerical32 wc| ≤ 101 / 1000 ∧ wm.Finite ∧ |numerical32 wm| ≤ 101 / 1000 ∧
      |numerical32 wc + numerical32 wm| ≤ 156 / 1000 ∧
      |-numerical32 wc + numerical32 wm| ≤ 101 / 1000 ∧
      -(26 / 10000) * (|j1| * g0Val u * numerical32 cPos32) - 6 / 1000000 ≤
        rSign rPos * j1 * g0Val u * numerical32 cPos32 * (numerical32 wc + numerical32 wm) ∧
      -(10 / 10000) * (|j2| * g0Val u * numerical32 cPos32) - 2 / 1000000 ≤
        rSign rPos * j2 * g0Val u * numerical32 cPos32 * (-numerical32 wc + numerical32 wm)) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hSz := h4.sizes
  have hRL := recLearn_perc_small_td s4.mem jp td
    ⟨hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hTdF (hTdAbs.trans (by norm_num)) h4.wg_zero h4.eWg_zero h4.vWg_zero
    (fun i hi => by
      refine ⟨(h4.bg_props i hi).1, ?_⟩
      have hB := (initBgForUnit_finite_bounds i hi).2
      have h1 := abs_le.mp (h4.bg_props i hi).2.1
      constructor <;> linarith only [h1.1, h1.2, hB.1, hB.2])
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact ⟨(h4.bv_even i hi hEv).1, (h4.bv_even i hi hEv).2.1.trans (by norm_num)⟩
      · exact ⟨(h4.bv_odd i hi (by omega)).1, (h4.bv_odd i hi (by omega)).2.1.trans (by norm_num)⟩)
    (fun u k hu hk => by
      by_cases hEv : u % 2 = 0
      · exact ⟨(h4.wv_even u k hu hk hEv).1, (h4.wv_even u k hu hk hEv).2.1.trans (by norm_num),
          fun h0 => (h4.wv_inactive u k hu hk h0).1⟩
      · by_cases h0 : percSlotKind u k = 0
        · exact ⟨by rw [(h4.wv_inactive u k hu hk h0).1]; exact b32_zero_fin,
            by rw [(h4.wv_inactive u k hu hk h0).1, b32_zero_num, abs_zero]; norm_num,
            fun _ => (h4.wv_inactive u k hu hk h0).1⟩
        · obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists u hu (by omega)
          have hO := h4.wv_odd u k1 k2 hu hk1 hk2 (by omega) hK1 hK2; dsimp only at hO
          by_cases h1 : percSlotKind u k = 1
          · have hEq := percSlotKind_odd_unique u k k1 hu hk hk1 (by omega) h0
              (h1.trans hK1.symm)
            refine ⟨by rw [hEq]; exact hO.1, by rw [hEq]; exact hO.2.1.trans (by norm_num),
              fun h => absurd h h0⟩
          · have h2 : percSlotKind u k = 2 := by
              by_cases hc : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                  Acorn.Cslu.slotChannel 64 8 u k < 36
              · exact absurd ((percSlotKind_eq_1_iff u k).mpr hc) h1
              · by_cases hm : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                    Acorn.Cslu.slotChannel 64 8 u k < 52
                · exact (percSlotKind_eq_2_iff u k).mpr hm
                · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨hc, hm⟩) h0
            have hEq := percSlotKind_odd_unique u k k2 hu hk hk2 (by omega) h0
              (h2.trans hK2.symm)
            refine ⟨by rw [hEq]; exact hO.2.2.1,
              by rw [hEq]; exact hO.2.2.2.1.trans (by norm_num), fun h => absurd h h0⟩)
    (fun i hi => ⟨(hJP i hi).1, by
      rw [(hJP i hi).2.1]; exact (percW0_abs_le seed a0 i hi).trans (by norm_num)⟩)
    (fun i hi => ⟨(h4.eBg_props i hi).1, (h4.eBg_props i hi).2.trans (by norm_num),
      (h4.vBg_bound i hi).1, (h4.vBg_bound i hi).2.1, (h4.vBg_bound i hi).2.2⟩)
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact ⟨(h4.eBv_props i hi).1,
          by rw [abs_of_nonneg (h4.eBv_props i hi).2.1]; exact (h4.eBv_props i hi).2.2.1,
          (h4.bv_even i hi hEv).2.2.2.1, (h4.bv_even i hi hEv).2.2.2.2.1,
          (h4.bv_even i hi hEv).2.2.2.2.2.1⟩
      · exact ⟨(h4.eBv_props i hi).1,
          by rw [abs_of_nonneg (h4.eBv_props i hi).2.1]; exact (h4.eBv_props i hi).2.2.1,
          (h4.bv_odd i hi (by omega)).2.2.2.2.2.1, (h4.bv_odd i hi (by omega)).2.2.2.2.2.2.1,
          (h4.bv_odd i hi (by omega)).2.2.2.2.2.2.2⟩)
    (fun u k hu hk => by
      by_cases hEv : u % 2 = 0
      · exact ⟨(h4.eWv_props u k hu hk).1, (h4.eWv_props u k hu hk).2.1,
          (h4.wv_even u k hu hk hEv).2.2.1, (h4.wv_even u k hu hk hEv).2.2.2.1,
          (h4.wv_even u k hu hk hEv).2.2.2.2.1, (h4.eWv_props u k hu hk).2.2.1⟩
      · by_cases h0 : percSlotKind u k = 0
        · exact ⟨(h4.eWv_props u k hu hk).1, (h4.eWv_props u k hu hk).2.1,
            (h4.wv_inactive u k hu hk h0).2.1, (h4.wv_inactive u k hu hk h0).2.2.1,
            (h4.wv_inactive u k hu hk h0).2.2.2, (h4.eWv_props u k hu hk).2.2.1⟩
        · obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists u hu (by omega)
          have hO := h4.wv_odd u k1 k2 hu hk1 hk2 (by omega) hK1 hK2; dsimp only at hO
          by_cases h1 : percSlotKind u k = 1
          · have hEq := percSlotKind_odd_unique u k k1 hu hk hk1 (by omega) (by omega)
              (h1.trans hK1.symm)
            rw [hEq]
            exact ⟨(h4.eWv_props u k1 hu hk1).1, (h4.eWv_props u k1 hu hk1).2.1,
              hO.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.1,
              (h4.eWv_props u k1 hu hk1).2.2.1⟩
          · have h2 : percSlotKind u k = 2 := by
              by_cases hc : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                  Acorn.Cslu.slotChannel 64 8 u k < 36
              · exact absurd ((percSlotKind_eq_1_iff u k).mpr hc) h1
              · by_cases hm : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                    Acorn.Cslu.slotChannel 64 8 u k < 52
                · exact (percSlotKind_eq_2_iff u k).mpr hm
                · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨hc, hm⟩) h0
            have hEq := percSlotKind_odd_unique u k k2 hu hk hk2 (by omega) (by omega)
              (h2.trans hK2.symm)
            rw [hEq]
            exact ⟨(h4.eWv_props u k2 hu hk2).1, (h4.eWv_props u k2 hu hk2).2.1,
              hO.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.1,
              (h4.eWv_props u k2 hu hk2).2.2.1⟩)
  dsimp only at hRL
  set rec1 := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s4.mem jp td).val
  obtain ⟨hS1, hS2, hS3, hS4, _, _, _, _, _, _, _, _, _, _, hWgZ, _, hUnitO, hWvO⟩ := hRL
  refine ⟨⟨hS1, hS2, hS3, hS4⟩, ?_, hWgZ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hU := hUnitO i hi
    have hSp := slotStepUpdate_perc_props td (getB32 jp i) (getB32 s4.mem.traces.eBg i)
      (getB32 s4.mem.traces.vBg i) hTdF (hTdAbs.trans (by norm_num))
      (hJP i hi).1 (by rw [(hJP i hi).2.1]; exact (percW0_abs_le seed a0 i hi).trans (by norm_num))
      (h4.eBg_props i hi).1 ((h4.eBg_props i hi).2.trans (by norm_num))
      (h4.vBg_bound i hi).1 (h4.vBg_bound i hi).2.1 ((h4.vBg_bound i hi).2.2.trans (by norm_num))
    set rBg := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
      (getB32 jp i) (getB32 s4.mem.traces.eBg i) (getB32 s4.mem.traces.vBg i)
    have hGpB : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s4.mem.traces.eBg i)| ≤ 72 / 1000000 := by
      rw [abs_mul, abs_mul, (hJP i hi).2.1]
      have h1 := mul_le_mul hTdAbs (percW0_abs_le seed a0 i hi) (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 (h4.eBg_props i hi).2 (abs_nonneg _) (by norm_num)
      exact h2.trans (by norm_num)
    have hDenPos : 0 < numerical32 rBg.1 + 1 / 10000 := by linarith only [hSp.2.2.2.1]
    have hFrac : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s4.mem.traces.eBg i)| / (numerical32 rBg.1 + 1 / 10000) ≤
        43 / 100 := by
      rw [div_le_iff₀ hDenPos]
      nlinarith only [hGpB, hSp.2.2.2.2.2.2.2.2.2.2.2.1, hSp.2.2.2.1]
    have hRB : |numerical32 rBg.2.1| ≤ 22 / 1000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rBg.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp i) *
          numerical32 (getB32 s4.mem.traces.eBg i)) / (numerical32 rBg.1 + 1 / 10000))
      have h2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      linarith only [h1, h2, hFrac]
    have hDiff : |numerical32 (getB32 rec1.params.bg i) -
        numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ 6 / 100 := by
      have hTri : numerical32 (getB32 rec1.params.bg i) -
            numerical32 (Acorn.Cslu.initBgForUnit i) =
          (numerical32 (getB32 rec1.params.bg i) - numerical32 (getB32 s4.mem.params.bg i)) +
          (numerical32 (getB32 s4.mem.params.bg i) -
            numerical32 (Acorn.Cslu.initBgForUnit i)) := by ring
      rw [hTri]
      exact (abs_add_le _ _).trans (by linarith only [hU.2.1, hRB, (h4.bg_props i hi).2.1])
    exact ⟨hU.1, hDiff, fun hOdd =>
      (hU.2.2.1 ((hJP i hi).2.2 hOdd)).trans ((h4.bg_props i hi).2.2 hOdd)⟩
  · intro i hi hEv
    have hU := hUnitO i hi
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hBV := h4.bv_even i hi hEv
    have hSp := slotStepUpdate_perc_props td (getB32 jp i) (getB32 s4.mem.traces.eBv i)
      (getB32 s4.mem.traces.vBv i) hTdF (hTdAbs.trans (by norm_num))
      (hJP i hi).1 (by rw [(hJP i hi).2.1]; exact (percW0_abs_le seed a0 i hi).trans (by norm_num))
      (h4.eBv_props i hi).1 (by
        rw [abs_of_nonneg (h4.eBv_props i hi).2.1]
        exact (h4.eBv_props i hi).2.2.1.trans (by norm_num))
      hBV.2.2.2.1 hBV.2.2.2.2.1 (hBV.2.2.2.2.2.1.trans (by norm_num))
    have hSpTight := slotStepUpdate_perc_small_td td (getB32 jp i) (getB32 s4.mem.traces.eBv i)
      (getB32 s4.mem.traces.vBv i) hTdF (hTdAbs.trans (by norm_num))
      (hJP i hi).1 (by rw [(hJP i hi).2.1]; exact (percW0_abs_le seed a0 i hi).trans (by norm_num))
      (h4.eBv_props i hi).1 (by
        rw [abs_of_nonneg (h4.eBv_props i hi).2.1]
        exact (h4.eBv_props i hi).2.2.1)
      hBV.2.2.2.1 hBV.2.2.2.2.1 hBV.2.2.2.2.2.1
    set rBv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
      (getB32 jp i) (getB32 s4.mem.traces.eBv i) (getB32 s4.mem.traces.vBv i)
    dsimp only at hSpTight
    have hSpTight' : |numerical32 rBv.2.1 -
        (1 / 20) * (numerical32 td * numerical32 (getB32 jp i) *
          numerical32 (getB32 s4.mem.traces.eBv i)) /
          (numerical32 rBv.1 + 1 / 10000)| ≤ 2 / 100000 := hSpTight
    set X := |percW0 seed a0 i| * g0Val i * (2 - g0Val i)
    have hXNN : 0 ≤ X :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith only [hG.1])) (by linarith only [hGU])
    have hR1Lo : (93 / 100) * X - 12 / 1000000 ≤ numerical32 rBv.1 := by
      by_cases hVBig : 1 / 1000000 ≤ numerical32 (getB32 s4.mem.traces.vBv i)
      · have hD := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hVBig
        linarith only [hD, hBV.2.2.2.2.2.2, hXNN]
      · push Not at hVBig
        linarith only [hBV.2.2.2.2.2.2, hVBig, hSp.2.2.2.1, hXNN]
    have hGpB : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s4.mem.traces.eBv i)| ≤ (205 / 10000) * X + 2 / 1000000 := by
      rw [abs_mul, abs_mul, (hJP i hi).2.1, abs_of_nonneg (h4.eBv_props i hi).2.1]
      have hP1 : |percW0 seed a0 i| * numerical32 (getB32 s4.mem.traces.eBv i) ≤
          (5 / 2) * X + 18 / 1000000 := by
        have hM := mul_le_mul_of_nonneg_left (h4.eBv_props i hi).2.2.2
          (abs_nonneg (percW0 seed a0 i))
        have hW := percW0_abs_le seed a0 i hi
        dsimp only [X]; nlinarith only [hM, hW]
      have hP2 := mul_le_mul hTdAbs hP1
        (mul_nonneg (abs_nonneg _) (h4.eBv_props i hi).2.1) (by norm_num)
      rw [mul_assoc]; linarith only [hP2, hXNN]
    have hDenPos : 0 < numerical32 rBv.1 + 1 / 10000 := by linarith only [hSp.2.2.2.1]
    have hFrac : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s4.mem.traces.eBv i)| / (numerical32 rBv.1 + 1 / 10000) ≤
        23 / 1000 := by
      rw [div_le_iff₀ hDenPos]; linarith only [hGpB, hR1Lo, hXNN]
    have hStepB : |numerical32 (getB32 rec1.params.bv i) -
        numerical32 (getB32 s4.mem.params.bv i)| ≤ 15 / 10000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rBv.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp i) *
          numerical32 (getB32 s4.mem.traces.eBv i)) / (numerical32 rBv.1 + 1 / 10000))
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      linarith only [hU.2.2.2.2.2.2.2.1, h1, hSpTight', hFrac]
    have hBvB : |numerical32 (getB32 rec1.params.bv i)| ≤ 12 / 100 := by
      have h1 := abs_le.mp hStepB; have h2 := abs_le.mp hBV.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hWG : |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 rec1.params.bv i)| ≤
        (95 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 rec1.params.bv i))
        (numerical32 (getB32 s4.mem.params.bv i))
      have h2 : |numerical32 (getB32 rec1.params.bv i)| ≤
          |numerical32 (getB32 s4.mem.params.bv i)| + 15 / 10000 := by linarith only [h1, hStepB]
      have hNN : 0 ≤ |percW0 seed a0 i| * g0Val i :=
        mul_nonneg (abs_nonneg _) (by linarith only [hG.1])
      have hM := mul_le_mul_of_nonneg_left h2 hNN
      linarith only [hM, hBV.2.2.1, hNN]
    exact ⟨hU.2.2.2.2.2.2.1, hBvB, hWG⟩
  · intro i hi hOdd
    have hU := hUnitO i hi
    have hEq := hU.2.2.2.2.2.2.2.2.1 ((hJP i hi).2.2 hOdd)
    have hBV := h4.bv_odd i hi hOdd; rw [hEq]
    exact ⟨hU.2.2.2.2.2.2.1, hBV.2.1, hBV.2.2.1, hBV.2.2.2.1, hBV.2.2.2.2.1⟩
  · intro u k hu hk hK0
    exact (hWvO u k hu hk).2.2.2.2.2.1 hK0
  · intro u k hu hk hEv
    have hW := hWvO u k hu hk
    have hG := g0Val_all_bounds u hu
    have hGU : g0Val u ≤ 1 / 2 := hG.2.2
    have hC := cPos32_bounds_p
    have hOld := h4.wv_even u k hu hk hEv; dsimp only at hOld
    have hEW := h4.eWv_props u k hu hk
    have hSp := slotStepUpdate_perc_props td (getB32 jp u) (getB32 s4.mem.traces.eWv (u * 16 + k))
      (getB32 s4.mem.traces.vWv (u * 16 + k)) hTdF (hTdAbs.trans (by norm_num))
      (hJP u hu).1 (by rw [(hJP u hu).2.1]; exact (percW0_abs_le seed a0 u hu).trans (by norm_num))
      hEW.1 (hEW.2.1.trans (by norm_num)) hOld.2.2.1 hOld.2.2.2.1
      (hOld.2.2.2.2.1.trans (by norm_num))
    have hSpTight := slotStepUpdate_perc_small_td td (getB32 jp u)
      (getB32 s4.mem.traces.eWv (u * 16 + k)) (getB32 s4.mem.traces.vWv (u * 16 + k))
      hTdF (hTdAbs.trans (by norm_num))
      (hJP u hu).1 (by rw [(hJP u hu).2.1]; exact (percW0_abs_le seed a0 u hu).trans (by norm_num))
      hEW.1 hEW.2.1 hOld.2.2.1 hOld.2.2.2.1 hOld.2.2.2.2.1
    set rWv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
      (getB32 jp u) (getB32 s4.mem.traces.eWv (u * 16 + k))
      (getB32 s4.mem.traces.vWv (u * 16 + k))
    dsimp only at hSpTight
    have hSpTight' : |numerical32 rWv.2.1 -
        (1 / 20) * (numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))) /
          (numerical32 rWv.1 + 1 / 10000)| ≤ 2 / 100000 := hSpTight
    have hDel1 : percSlotKind u k = 1 →
        |numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
          numerical32 (getB32 s4.mem.params.wv (u * 16 + k))| ≤ 6 / 10000 := fun hK1 => by
      have hO1 := hOld.2.2.2.2.2.1 hK1
      set Y := |percW0 seed a0 u| * g0Val u * numerical32 cPos32
      have hYNN : 0 ≤ Y :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith only [hG.1])) (by linarith only [hC.1])
      have hR1Lo : (91 / 100) * Y - 36 / 1000000 ≤ numerical32 rWv.1 := by
        by_cases hVBig : 1 / 1000000 ≤ numerical32 (getB32 s4.mem.traces.vWv (u * 16 + k))
        · have hD := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hVBig
          linarith only [hD, hO1.2.2, hYNN]
        · push Not at hVBig; linarith only [hO1.2.2, hVBig, hSp.2.2.2.1, hYNN]
      have hGpB : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))| ≤
          (81 / 10000) * Y + 2 / 10000000 := by
        rw [abs_mul, abs_mul, (hJP u hu).2.1]
        have hP1 : |percW0 seed a0 u| * |numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))| ≤
            Y + 18 / 1000000 := by
          have hM := mul_le_mul_of_nonneg_left (hEW.2.2.2.1 hK1).2 (abs_nonneg (percW0 seed a0 u))
          have hW0 := percW0_abs_le seed a0 u hu
          dsimp only [Y]; nlinarith only [hM, hW0]
        have hP2 := mul_le_mul hTdAbs hP1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        rw [mul_assoc]; linarith only [hP2, hYNN]
      have hDenPos : 0 < numerical32 rWv.1 + 1 / 10000 := by linarith only [hSp.2.2.2.1]
      have hFrac : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))| /
          (numerical32 rWv.1 + 1 / 10000) ≤ 9 / 1000 := by
        rw [div_le_iff₀ hDenPos]; linarith only [hGpB, hR1Lo, hYNN]
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rWv.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))) /
          (numerical32 rWv.1 + 1 / 10000))
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      linarith only [hW.2.1, h1, hSpTight', hFrac]
    have hDel2 : percSlotKind u k = 2 →
        |numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
          numerical32 (getB32 s4.mem.params.wv (u * 16 + k))| ≤ 7 / 10000 := fun hK2 => by
      have hO2 := hOld.2.2.2.2.2.2 hK2
      set Z := |percW0 seed a0 u| * g0Val u * (2 - g0Val u) * numerical32 cPos32
      have hZNN : 0 ≤ Z :=
        mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith only [hG.1]))
          (by linarith only [hGU])) (by linarith only [hC.1])
      have hR1Lo : (93 / 100) * Z - 12 / 1000000 ≤ numerical32 rWv.1 := by
        by_cases hVBig : 1 / 1000000 ≤ numerical32 (getB32 s4.mem.traces.vWv (u * 16 + k))
        · have hD := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hVBig
          linarith only [hD, hO2.2, hZNN]
        · push Not at hVBig; linarith only [hO2.2, hVBig, hSp.2.2.2.1, hZNN]
      have hGpB : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))| ≤
          (81 / 10000) * Z + 2 / 10000000 := by
        rw [abs_mul, abs_mul, (hJP u hu).2.1]
        have hP1 : |percW0 seed a0 u| * |numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))| ≤
            Z + 18 / 1000000 := by
          have hM := mul_le_mul_of_nonneg_left (hEW.2.2.2.2 hK2) (abs_nonneg (percW0 seed a0 u))
          have hW0 := percW0_abs_le seed a0 u hu
          dsimp only [Z]; nlinarith only [hM, hW0]
        have hP2 := mul_le_mul hTdAbs hP1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        rw [mul_assoc]; linarith only [hP2, hZNN]
      have hDenPos : 0 < numerical32 rWv.1 + 1 / 10000 := by linarith only [hSp.2.2.2.1]
      have hFrac : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))| /
          (numerical32 rWv.1 + 1 / 10000) ≤ 9 / 1000 := by
        rw [div_le_iff₀ hDenPos]; linarith only [hGpB, hR1Lo, hZNN]
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rWv.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s4.mem.traces.eWv (u * 16 + k))) /
          (numerical32 rWv.1 + 1 / 10000))
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      linarith only [hW.2.1, h1, hSpTight', hFrac]
    have hWvB : |numerical32 (getB32 rec1.params.wv (u * 16 + k))| ≤ 13 / 100 := by
      have hKind : percSlotKind u k = 0 ∨ percSlotKind u k = 1 ∨ percSlotKind u k = 2 := by
        unfold percSlotKind; dsimp only
        split
        · exact Or.inr (Or.inl rfl)
        · split
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
      rcases hKind with hK0 | hK1 | hK2
      · rw [hW.2.2.2.2.2.1 hK0, b32_zero_num, abs_zero]; norm_num
      · have h1 := abs_le.mp (hDel1 hK1); have h2 := abs_le.mp hOld.2.1
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
      · have h1 := abs_le.mp (hDel2 hK2); have h2 := abs_le.mp hOld.2.1
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    refine ⟨hW.1, hWvB, fun hK1 => ?_, fun hK2 => ?_⟩
    · have hO1 := hOld.2.2.2.2.2.1 hK1
      have hDel := hDel1 hK1
      have hSh : |rSign rPos * percW0 seed a0 u *
          (numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
            numerical32 (getB32 s4.mem.params.wv (u * 16 + k)))| ≤
          (6 / 10000) * |percW0 seed a0 u| := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        have hM := mul_le_mul_of_nonneg_left hDel (abs_nonneg (percW0 seed a0 u))
        linarith only [hM]
      have hSh1 := (abs_le.mp hSh).1
      exact ⟨by linarith only [hO1.1, hSh1], fun hBig => by
        linarith only [hO1.2.1 hBig, hSh1, abs_nonneg (percW0 seed a0 u)]⟩
    · have hO2 := hOld.2.2.2.2.2.2 hK2
      have hDel := hDel2 hK2
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 rec1.params.wv (u * 16 + k)))
        (numerical32 (getB32 s4.mem.params.wv (u * 16 + k)))
      have h2 : |numerical32 (getB32 rec1.params.wv (u * 16 + k))| ≤
          |numerical32 (getB32 s4.mem.params.wv (u * 16 + k))| + 7 / 10000 := by
        linarith only [h1, hDel]
      have hNN : 0 ≤ |percW0 seed a0 u| * g0Val u :=
        mul_nonneg (abs_nonneg _) (by linarith only [hG.1])
      have hM := mul_le_mul_of_nonneg_left h2 hNN
      linarith only [hM, hO2.1, hNN]
  · intro u k1 k2 hu hk1 hk2 hOdd hK1 hK2
    have hW1 := hWvO u k1 hu hk1
    have hW2 := hWvO u k2 hu hk2
    have hEq1 := hW1.2.2.1 ((hJP u hu).2.2 hOdd)
    have hEq2 := hW2.2.2.1 ((hJP u hu).2.2 hOdd)
    have hO := h4.wv_odd u k1 k2 hu hk1 hk2 hOdd hK1 hK2; dsimp only at hO
    rw [hEq1, hEq2]
    exact ⟨hW1.1, hO.2.1, hW2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.2⟩


end AcornVerif.V2.CsluPerceivingStep4
