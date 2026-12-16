module

public import AcornVerif.V2.CsluPerceivingStepsPart1
public import AcornVerif.V2.CsluPerceivingStepsPart4a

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

theorem perc_step3_rec_learn (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s3 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h3 : PercInv3 seed a0 rPos s3)
    (jp : Array Binary32) (td : Binary32)
    (hJP : ∀ i, i < 16 → (getB32 jp i).Finite ∧
      numerical32 (getB32 jp i) = percW0 seed (otherFin2 a0) i ∧
      (i % 2 = 1 → IsZero32 (getB32 jp i)))
    (hTdF : td.Finite) (hTdLo : 587 / 10000 ≤ rSign rPos * numerical32 td)
    (hTdHi : rSign rPos * numerical32 td ≤ 683 / 10000) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let rec1 := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s3.mem jp td).val
    (rec1.params.bg.size = 16 ∧ rec1.params.bv.size = 16 ∧
      rec1.params.wg.size = 256 ∧ rec1.params.wv.size = 256 ∧
      rec1.traces.vBg.size = 16 ∧ rec1.traces.vBv.size = 16 ∧
      rec1.traces.vWg.size = 256 ∧ rec1.traces.vWv.size = 256) ∧
    (rec1.traces.eBg = s3.mem.traces.eBg ∧ rec1.traces.eBv = s3.mem.traces.eBv ∧
      rec1.traces.eWg = s3.mem.traces.eWg ∧ rec1.traces.eWv = s3.mem.traces.eWv ∧
      rec1.dyn = s3.mem.dyn ∧ rec1.wiring = s3.mem.wiring) ∧
    (∀ i, i < 16 → (getB32 rec1.params.bg i).Finite ∧
      |numerical32 (getB32 rec1.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        3 / 100 ∧
      (i % 2 = 1 →
        numerical32 (getB32 rec1.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i))) ∧
    (∀ idx, getB32 rec1.params.wg idx = .zero) ∧
    (∀ idx, IsZero32 (getB32 rec1.traces.vWg idx)) ∧
    (∀ i, i < 16 → (getB32 rec1.traces.vBg i).Finite ∧
      0 ≤ numerical32 (getB32 rec1.traces.vBg i) ∧
      numerical32 (getB32 rec1.traces.vBg i) ≤ 1024) ∧
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec1.params.bv i).Finite ∧ |numerical32 (getB32 rec1.params.bv i)| ≤ 11 / 100 ∧
      |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 rec1.params.bv i)| ≤
        (80 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000 ∧
      (getB32 rec1.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec1.traces.vBv i) ∧
      numerical32 (getB32 rec1.traces.vBv i) ≤ 1024 ∧
      (96 / 100) * (|percW0 seed a0 i| * g0Val i * (2 - g0Val i)) - 11 / 1000000 ≤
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
      numerical32 (getB32 rec1.traces.vBv i) ≤ 1024) ∧
    (∀ u k, u < 16 → k < 16 → percSlotKind u k = 0 →
      getB32 rec1.params.wv (u * 16 + k) = .zero ∧
      (getB32 rec1.traces.vWv (u * 16 + k)).Finite ∧
      0 ≤ numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) ∧
      numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) ≤ 1024) ∧
    (∀ u k, u < 16 → k < 16 → u % 2 = 0 →
      let idx := u * 16 + k
      let w0 := percW0 seed a0 u
      (getB32 rec1.params.wv idx).Finite ∧ |numerical32 (getB32 rec1.params.wv idx)| ≤ 11 / 100 ∧
      (getB32 rec1.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 rec1.traces.vWv idx) ∧
      numerical32 (getB32 rec1.traces.vWv idx) ≤ 1024 ∧
      (percSlotKind u k = 1 →
        -(1 / 1000) * |w0| - 2 / 100000 ≤
          rSign rPos * w0 * numerical32 (getB32 rec1.params.wv idx) ∧
        (2 / 10000 ≤ |w0| * g0Val u →
          258 / 10000 * |w0| ≤ rSign rPos * w0 * numerical32 (getB32 rec1.params.wv idx)) ∧
        (94 / 100) * (|w0| * g0Val u * numerical32 cPos32) - 35 / 1000000 ≤
          numerical32 (getB32 rec1.traces.vWv idx)) ∧
      (percSlotKind u k = 2 →
        |w0| * g0Val u * |numerical32 (getB32 rec1.params.wv idx)| ≤
          (60 / 10000) * (|w0| * g0Val u) + 8 / 1000000 ∧
        (96 / 100) * (|w0| * g0Val u * (2 - g0Val u) * numerical32 cPos32) - 11 / 1000000 ≤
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
      numerical32 (getB32 rec1.traces.vWv (u * 16 + k1)) ≤ 1024 ∧
      (getB32 rec1.traces.vWv (u * 16 + k2)).Finite ∧
      0 ≤ numerical32 (getB32 rec1.traces.vWv (u * 16 + k2)) ∧
      numerical32 (getB32 rec1.traces.vWv (u * 16 + k2)) ≤ 1024 ∧
      -(26 / 10000) * (|j1| * g0Val u * numerical32 cPos32) - 6 / 1000000 ≤
        rSign rPos * j1 * g0Val u * numerical32 cPos32 * (numerical32 wc + numerical32 wm) ∧
      -(10 / 10000) * (|j2| * g0Val u * numerical32 cPos32) - 2 / 1000000 ≤
        rSign rPos * j2 * g0Val u * numerical32 cPos32 * (-numerical32 wc + numerical32 wm)) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let a1 := otherFin2 a0
  have hC := cPos32_bounds_s
  have hTdAbs : |numerical32 td| ≤ 683 / 10000 := by
    have h1 : |rSign rPos * numerical32 td| = |numerical32 td| := by
      rw [abs_mul, rSign_abs, one_mul]
    rw [← h1, abs_of_nonneg (by linarith only [hTdLo])]; exact hTdHi
  have hSz := h3.sizes
  have hRL := recLearn_perc_small_td s3.mem jp td
    ⟨hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hTdF (hTdAbs.trans (by norm_num)) h3.wg_zero h3.eWg_zero h3.vWg_zero
    (fun i hi => ⟨(h3.bg_eq i hi).1, by
      rw [(h3.bg_eq i hi).2]; have hB := initBgForUnit_finite_bounds i hi
      constructor <;> linarith only [hB.2.1, hB.2.2]⟩)
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact ⟨(h3.bv_even i hi hEv).1, (h3.bv_even i hi hEv).2.1.trans (by norm_num)⟩
      · exact ⟨(h3.bv_odd i hi (by omega)).1, (h3.bv_odd i hi (by omega)).2.1.trans (by norm_num)⟩)
    (fun u k hu hk => by
      by_cases hEv : u % 2 = 0
      · exact ⟨(h3.wv_even u k hu hk hEv).1,
          (h3.wv_even u k hu hk hEv).2.1.trans (by norm_num),
          fun h0 => (h3.wv_inactive u k hu hk h0).1⟩
      · by_cases hK0 : percSlotKind u k = 0
        · rw [(h3.wv_inactive u k hu hk hK0).1]
          exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num, fun _ => rfl⟩
        · have hOdd : u % 2 = 1 := by omega
          obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists u hu hOdd
          by_cases h1 : percSlotKind u k = 1
          · have hW := h3.wv_odd u k k2 hu hk hk2 hOdd h1 hK2
            exact ⟨hW.1, hW.2.1.trans (by norm_num), fun h0 => absurd h0 hK0⟩
          · have h2 : percSlotKind u k = 2 := by
              by_cases ha : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                  Acorn.Cslu.slotChannel 64 8 u k < 36
              · exact absurd ((percSlotKind_eq_1_iff u k).mpr ha) h1
              · by_cases hb : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                    Acorn.Cslu.slotChannel 64 8 u k < 52
                · exact (percSlotKind_eq_2_iff u k).mpr hb
                · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨ha, hb⟩) hK0
            have hW := h3.wv_odd u k1 k hu hk1 hk hOdd hK1 h2
            exact ⟨hW.2.2.1, hW.2.2.2.1.trans (by norm_num), fun h0 => absurd h0 hK0⟩)
    (fun i hi => ⟨(hJP i hi).1, by
      rw [(hJP i hi).2.1]; exact (percW0_abs_le seed a1 i hi).trans (by norm_num)⟩)
    (fun i hi => ⟨(h3.eBg_props i hi).1, (h3.eBg_props i hi).2.trans (by norm_num),
      (h3.vBg_zero i hi).1, by rw [(h3.vBg_zero i hi).2],
      by rw [(h3.vBg_zero i hi).2]; norm_num⟩)
    (fun i hi => ⟨(h3.eBv_props i hi).1,
      by rw [abs_of_nonneg (h3.eBv_props i hi).2.1]
         exact (h3.eBv_props i hi).2.2.1.trans (by norm_num),
      by by_cases hEv : i % 2 = 0
         · exact (h3.bv_even i hi hEv).2.2.2.1
         · exact (h3.bv_odd i hi (by omega)).2.2.2.2.2.1,
      by by_cases hEv : i % 2 = 0
         · exact (h3.bv_even i hi hEv).2.2.2.2.1
         · exact (h3.bv_odd i hi (by omega)).2.2.2.2.2.2.1,
      by by_cases hEv : i % 2 = 0
         · exact (h3.bv_even i hi hEv).2.2.2.2.2.1.trans (by norm_num)
         · exact (h3.bv_odd i hi (by omega)).2.2.2.2.2.2.2.trans (by norm_num)⟩)
    (fun u k hu hk => ⟨(h3.eWv_props u k hu hk).1, (h3.eWv_props u k hu hk).2.1,
      by by_cases hEv : u % 2 = 0
         · exact (h3.wv_even u k hu hk hEv).2.2.1
         · by_cases hK0 : percSlotKind u k = 0
           · exact (h3.wv_inactive u k hu hk hK0).2.1
           · have hOdd : u % 2 = 1 := by omega
             obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists u hu hOdd
             by_cases h1 : percSlotKind u k = 1
             · exact (h3.wv_odd u k k2 hu hk hk2 hOdd h1 hK2).2.2.2.2.2.2.1
             · have h2 : percSlotKind u k = 2 := by
                 by_cases ha : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                     Acorn.Cslu.slotChannel 64 8 u k < 36
                 · exact absurd ((percSlotKind_eq_1_iff u k).mpr ha) h1
                 · by_cases hb : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                       Acorn.Cslu.slotChannel 64 8 u k < 52
                   · exact (percSlotKind_eq_2_iff u k).mpr hb
                   · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨ha, hb⟩) hK0
               exact (h3.wv_odd u k1 k hu hk1 hk hOdd hK1 h2).2.2.2.2.2.2.2.2.2.1,
      by by_cases hEv : u % 2 = 0
         · exact (h3.wv_even u k hu hk hEv).2.2.2.1
         · by_cases hK0 : percSlotKind u k = 0
           · rw [(h3.wv_inactive u k hu hk hK0).2.2]
           · have hOdd : u % 2 = 1 := by omega
             obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists u hu hOdd
             by_cases h1 : percSlotKind u k = 1
             · exact (h3.wv_odd u k k2 hu hk hk2 hOdd h1 hK2).2.2.2.2.2.2.2.1
             · have h2 : percSlotKind u k = 2 := by
                 by_cases ha : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                     Acorn.Cslu.slotChannel 64 8 u k < 36
                 · exact absurd ((percSlotKind_eq_1_iff u k).mpr ha) h1
                 · by_cases hb : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                       Acorn.Cslu.slotChannel 64 8 u k < 52
                   · exact (percSlotKind_eq_2_iff u k).mpr hb
                   · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨ha, hb⟩) hK0
               exact (h3.wv_odd u k1 k hu hk1 hk hOdd hK1 h2).2.2.2.2.2.2.2.2.2.2.1,
      by by_cases hEv : u % 2 = 0
         · exact (h3.wv_even u k hu hk hEv).2.2.2.2.1.trans (by norm_num)
         · by_cases hK0 : percSlotKind u k = 0
           · rw [(h3.wv_inactive u k hu hk hK0).2.2]; norm_num
           · have hOdd : u % 2 = 1 := by omega
             obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists u hu hOdd
             by_cases h1 : percSlotKind u k = 1
             · exact (h3.wv_odd u k k2 hu hk hk2 hOdd h1 hK2).2.2.2.2.2.2.2.2.1.trans (by norm_num)
             · have h2 : percSlotKind u k = 2 := by
                 by_cases ha : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                     Acorn.Cslu.slotChannel 64 8 u k < 36
                 · exact absurd ((percSlotKind_eq_1_iff u k).mpr ha) h1
                 · by_cases hb : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                       Acorn.Cslu.slotChannel 64 8 u k < 52
                   · exact (percSlotKind_eq_2_iff u k).mpr hb
                   · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨ha, hb⟩) hK0
               exact (h3.wv_odd u k1 k hu hk1 hk hOdd hK1 h2).2.2.2.2.2.2.2.2.2.2.2.1.trans
                 (by norm_num),
      (h3.eWv_props u k hu hk).2.2.1⟩)
  dsimp only at hRL
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hE1, hE2, hE3, hE4, hDyn, hWir,
    hWgO, hVWgO, hUnitO, hMatO⟩ := hRL
  set rec1 := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s3.mem jp td).val
  refine ⟨⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8⟩, ⟨hE1, hE2, hE3, hE4, hDyn, hWir⟩,
    ?_, hWgO, hVWgO, fun i hi => ⟨(hUnitO i hi).2.2.2.1, (hUnitO i hi).2.2.2.2.1,
      (hUnitO i hi).2.2.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hU := hUnitO i hi
    have hSp := slotStepUpdate_perc_props td (getB32 jp i) (getB32 s3.mem.traces.eBg i)
      (getB32 s3.mem.traces.vBg i) hTdF (hTdAbs.trans (by norm_num))
      (hJP i hi).1 (by rw [(hJP i hi).2.1]; exact (percW0_abs_le seed a1 i hi).trans (by norm_num))
      (h3.eBg_props i hi).1 ((h3.eBg_props i hi).2.trans (by norm_num))
      (h3.vBg_zero i hi).1 (by rw [(h3.vBg_zero i hi).2])
      (by rw [(h3.vBg_zero i hi).2]; norm_num)
    have hGpB : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s3.mem.traces.eBg i)| ≤ 125 / 1000000 := by
      rw [abs_mul, abs_mul, (hJP i hi).2.1]
      have h1 := mul_le_mul hTdAbs (percW0_abs_le seed a1 i hi) (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 (h3.eBg_props i hi).2 (abs_nonneg _) (by norm_num)
      exact h2.trans (by norm_num)
    set rBg := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
      (getB32 jp i) (getB32 s3.mem.traces.eBg i) (getB32 s3.mem.traces.vBg i)
    have hDenPos : 0 < numerical32 rBg.1 + 1 / 10000 := by linarith only [hSp.2.2.2.1]
    have hFrac : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s3.mem.traces.eBg i)| / (numerical32 rBg.1 + 1 / 10000) ≤
        56 / 100 := by
      rw [div_le_iff₀ hDenPos]
      have hVGe := hSp.2.2.2.2.2.2.2.2.2.2.2.1
      nlinarith only [hGpB, hVGe, hSp.2.2.2.1]
    have hRB : |numerical32 rBg.2.1| ≤ 29 / 1000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rBg.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp i) *
          numerical32 (getB32 s3.mem.traces.eBg i)) / (numerical32 rBg.1 + 1 / 10000))
      have h2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      linarith only [h1, h2, hFrac]
    refine ⟨hU.1, ?_, fun hOdd => (hU.2.2.1 ((hJP i hi).2.2 hOdd)).trans (h3.bg_eq i hi).2⟩
    rw [← (h3.bg_eq i hi).2]; linarith only [hU.2.1, hRB]
  · intro i hi hEv
    have hU := hUnitO i hi
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hBV := h3.bv_even i hi hEv
    have hOC := percW0_other_close seed a0 i hi
    have hSp := slotStepUpdate_perc_props td (getB32 jp i) (getB32 s3.mem.traces.eBv i)
      (getB32 s3.mem.traces.vBv i) hTdF (hTdAbs.trans (by norm_num))
      (hJP i hi).1 (by rw [(hJP i hi).2.1]; exact (percW0_abs_le seed a1 i hi).trans (by norm_num))
      (h3.eBv_props i hi).1
      (by rw [abs_of_nonneg (h3.eBv_props i hi).2.1]
          exact (h3.eBv_props i hi).2.2.1.trans (by norm_num))
      hBV.2.2.2.1 hBV.2.2.2.2.1 (hBV.2.2.2.2.2.1.trans (by norm_num))
    set rBv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
      (getB32 jp i) (getB32 s3.mem.traces.eBv i) (getB32 s3.mem.traces.vBv i)
    set X := |percW0 seed a0 i| * g0Val i * (2 - g0Val i)
    have hXNN : 0 ≤ X :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith only [hG.1])) (by linarith only [hGU])
    have hVNewLo : (96 / 100) * X - 11 / 1000000 ≤ numerical32 (getB32 rec1.traces.vBv i) := by
      by_cases hVBig : 1 / 1000000 ≤ numerical32 (getB32 s3.mem.traces.vBv i)
      · have hD := hU.2.2.2.2.2.2.2.2.2.2.2.2 hVBig
        linarith only [hD, hBV.2.2.2.2.2.2, hXNN]
      · push Not at hVBig
        linarith only [hBV.2.2.2.2.2.2, hVBig, hU.2.2.2.2.2.2.2.2.2.2.1, hXNN]
    have hR1Lo : (96 / 100) * X - 11 / 1000000 ≤ numerical32 rBv.1 := by
      by_cases hVBig : 1 / 1000000 ≤ numerical32 (getB32 s3.mem.traces.vBv i)
      · have hD := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hVBig
        linarith only [hD, hBV.2.2.2.2.2.2, hXNN]
      · push Not at hVBig
        linarith only [hBV.2.2.2.2.2.2, hVBig, hSp.2.2.2.1, hXNN]
    have hGpB : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s3.mem.traces.eBv i)| ≤ (103 / 1000) * X + 2 / 1000000 := by
      rw [abs_mul, abs_mul, (hJP i hi).2.1, abs_of_nonneg (h3.eBv_props i hi).2.1]
      have hW1 : |percW0 seed a1 i| ≤ |percW0 seed a0 i| + 1 / 100000 := by
        have h1 := abs_sub_abs_le_abs_sub (percW0 seed a1 i) (-percW0 seed a0 i)
        rw [abs_neg, sub_neg_eq_add, add_comm] at h1; linarith only [h1, hOC.2.2]
      have hG2 : g0Val i * (2 - g0Val i) ≤ 3 / 4 := by
        nlinarith only [sq_nonneg (g0Val i - 1 / 2), hG.1, hGU]
      have hG2NN : 0 ≤ g0Val i * (2 - g0Val i) :=
        mul_nonneg (by linarith only [hG.1]) (by linarith only [hGU])
      have hEB := (h3.eBv_props i hi).2.2.2
      have hP1 : |percW0 seed a1 i| * numerical32 (getB32 s3.mem.traces.eBv i) ≤
          (|percW0 seed a0 i| + 1 / 100000) * ((3 / 2) * (g0Val i * (2 - g0Val i)) + 1 / 10000) :=
        mul_le_mul hW1 hEB (h3.eBv_props i hi).2.1
          (by linarith only [abs_nonneg (percW0 seed a0 i)])
      have hP2 : (|percW0 seed a0 i| + 1 / 100000) *
          ((3 / 2) * (g0Val i * (2 - g0Val i)) + 1 / 10000) ≤ (3 / 2) * X + 25 / 1000000 := by
        dsimp only [X]; nlinarith only [hOC.1, hG2, hG2NN, abs_nonneg (percW0 seed a0 i)]
      have hP3 := hP1.trans hP2
      have hP4 := mul_le_mul hTdAbs hP3
        (mul_nonneg (abs_nonneg _) (h3.eBv_props i hi).2.1) (by norm_num)
      rw [mul_assoc]; linarith only [hP4, hXNN]
    have hDenPos : 0 < numerical32 rBv.1 + 1 / 10000 := by linarith only [hSp.2.2.2.1]
    have hFrac : |numerical32 td * numerical32 (getB32 jp i) *
        numerical32 (getB32 s3.mem.traces.eBv i)| / (numerical32 rBv.1 + 1 / 10000) ≤
        11 / 100 := by
      rw [div_le_iff₀ hDenPos]; linarith only [hGpB, hR1Lo, hXNN]
    have hStepB : |numerical32 (getB32 rec1.params.bv i) -
        numerical32 (getB32 s3.mem.params.bv i)| ≤ 60 / 10000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rBv.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp i) *
          numerical32 (getB32 s3.mem.traces.eBv i)) / (numerical32 rBv.1 + 1 / 10000))
      have h2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      linarith only [hU.2.2.2.2.2.2.2.1, h1, h2, hFrac]
    have hBvB : |numerical32 (getB32 rec1.params.bv i)| ≤ 11 / 100 := by
      have h1 := abs_le.mp hStepB; have h2 := abs_le.mp hBV.2.1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hWG : |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 rec1.params.bv i)| ≤
        (80 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 rec1.params.bv i))
        (numerical32 (getB32 s3.mem.params.bv i))
      have h2 : |numerical32 (getB32 rec1.params.bv i)| ≤
          |numerical32 (getB32 s3.mem.params.bv i)| + 60 / 10000 := by linarith only [h1, hStepB]
      have hNN : 0 ≤ |percW0 seed a0 i| * g0Val i :=
        mul_nonneg (abs_nonneg _) (by linarith only [hG.1])
      have hM := mul_le_mul_of_nonneg_left h2 hNN
      linarith only [hM, hBV.2.2.1, hNN]
    exact ⟨hU.2.2.2.2.2.2.1, hBvB, hWG, hU.2.2.2.2.2.2.2.2.2.1,
      hU.2.2.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.1, hVNewLo⟩
  · intro i hi hOdd
    have hU := hUnitO i hi
    have hEq := hU.2.2.2.2.2.2.2.2.1 ((hJP i hi).2.2 hOdd)
    have hBV := h3.bv_odd i hi hOdd
    rw [hEq]
    exact ⟨hU.2.2.2.2.2.2.1, hBV.2.1, hBV.2.2.1, hBV.2.2.2.1, hBV.2.2.2.2.1,
      hU.2.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro u k hu hk hK0
    have hM := hMatO u k hu hk
    exact ⟨hM.2.2.2.2.2.1 hK0, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1⟩
  · intro u k hu hk hEv
    have hM := hMatO u k hu hk
    have hG := g0Val_all_bounds u hu
    have hGU : g0Val u ≤ 1 / 2 := hG.2.2
    have hG0NN : 0 ≤ g0Val u := by linarith only [hG.1]
    have hWV := h3.wv_even u k hu hk hEv
    have hOC := percW0_other_close seed a0 u hu
    have hSp := slotStepUpdate_perc_props td (getB32 jp u)
      (getB32 s3.mem.traces.eWv (u * 16 + k)) (getB32 s3.mem.traces.vWv (u * 16 + k))
      hTdF (hTdAbs.trans (by norm_num))
      (hJP u hu).1 (by rw [(hJP u hu).2.1]; exact (percW0_abs_le seed a1 u hu).trans (by norm_num))
      (h3.eWv_props u k hu hk).1 ((h3.eWv_props u k hu hk).2.1.trans (by norm_num))
      hWV.2.2.1 hWV.2.2.2.1 (hWV.2.2.2.2.1.trans (by norm_num))
    set rWv := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
      (getB32 jp u) (getB32 s3.mem.traces.eWv (u * 16 + k)) (getB32 s3.mem.traces.vWv (u * 16 + k))
    have hDenPos : 0 < numerical32 rWv.1 + 1 / 10000 := by linarith only [hSp.2.2.2.1]
    have hW1 : |percW0 seed a1 u| ≤ |percW0 seed a0 u| + 1 / 100000 := by
      have h1 := abs_sub_abs_le_abs_sub (percW0 seed a1 u) (-percW0 seed a0 u)
      rw [abs_neg, sub_neg_eq_add, add_comm] at h1; linarith only [h1, hOC.2.2]
    have hStepK1 : percSlotKind u k = 1 →
        |numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
          numerical32 (getB32 s3.mem.params.wv (u * 16 + k))| ≤ 42 / 10000 ∧
        (94 / 100) * (|percW0 seed a0 u| * g0Val u * numerical32 cPos32) - 35 / 1000000 ≤
          numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) := fun hK1 => by
      set X := |percW0 seed a0 u| * g0Val u * numerical32 cPos32
      have hXNN : 0 ≤ X := mul_nonneg (mul_nonneg (abs_nonneg _) hG0NN) (by linarith only [hC.1])
      have hVOld := (hWV.2.2.2.2.2.1 hK1).2.2
      have hVNewLo : (94 / 100) * X - 35 / 1000000 ≤
          numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) := by
        by_cases hBig : 1 / 1000000 ≤ numerical32 (getB32 s3.mem.traces.vWv (u * 16 + k))
        · have hD := hM.2.2.2.2.2.2.2.2.2 hBig; linarith only [hD, hVOld, hXNN]
        · push Not at hBig; linarith only [hVOld, hBig, hM.2.2.2.2.2.2.2.1, hXNN]
      have hR1Lo : (94 / 100) * X - 35 / 1000000 ≤ numerical32 rWv.1 := by
        by_cases hBig : 1 / 1000000 ≤ numerical32 (getB32 s3.mem.traces.vWv (u * 16 + k))
        · have hD := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hBig; linarith only [hD, hVOld, hXNN]
        · push Not at hBig; linarith only [hVOld, hBig, hSp.2.2.2.1, hXNN]
      have hEB := ((h3.eWv_props u k hu hk).2.2.2.1 hK1).2
      have hGpB : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))| ≤
          (683 / 10000) * X + 2 / 1000000 := by
        rw [abs_mul, abs_mul, (hJP u hu).2.1]
        have hP1 := mul_le_mul hW1 hEB (abs_nonneg _)
          (by linarith only [abs_nonneg (percW0 seed a0 u)])
        have hGC : g0Val u * numerical32 cPos32 ≤ 4 / 10 := by
          nlinarith only [hG.1, hGU, hC.1, hC.2]
        have hGCNN : 0 ≤ g0Val u * numerical32 cPos32 := mul_nonneg hG0NN (by linarith only [hC.1])
        have hP2 : (|percW0 seed a0 u| + 1 / 100000) * (g0Val u * numerical32 cPos32 + 1 / 10000) ≤
            X + 15 / 1000000 := by
          dsimp only [X]; nlinarith only [hOC.1, hGC, hGCNN, abs_nonneg (percW0 seed a0 u)]
        have hP3 := mul_le_mul hTdAbs (hP1.trans hP2)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        rw [mul_assoc]; linarith only [hP3, hXNN]
      have hFrac : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))| / (numerical32 rWv.1 + 1 / 10000) ≤
          74 / 1000 := by
        rw [div_le_iff₀ hDenPos]; linarith only [hGpB, hR1Lo, hXNN]
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rWv.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))) / (numerical32 rWv.1 + 1 / 10000))
      have h2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      exact ⟨by linarith only [hM.2.1, h1, h2, hFrac], hVNewLo⟩
    have hStepK2 : percSlotKind u k = 2 →
        |numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
          numerical32 (getB32 s3.mem.params.wv (u * 16 + k))| ≤ 41 / 10000 ∧
        (96 / 100) * (|percW0 seed a0 u| * g0Val u * (2 - g0Val u) * numerical32 cPos32) -
          11 / 1000000 ≤ numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) := fun hK2 => by
      set X := |percW0 seed a0 u| * g0Val u * (2 - g0Val u) * numerical32 cPos32
      have hG2NN : 0 ≤ g0Val u * (2 - g0Val u) := mul_nonneg hG0NN (by linarith only [hGU])
      have hXNN : 0 ≤ X := by
        dsimp only [X]
        have h1 : |percW0 seed a0 u| * g0Val u * (2 - g0Val u) * numerical32 cPos32 =
            |percW0 seed a0 u| * (g0Val u * (2 - g0Val u)) * numerical32 cPos32 := by ring
        rw [h1]; exact mul_nonneg (mul_nonneg (abs_nonneg _) hG2NN) (by linarith only [hC.1])
      have hVOld := (hWV.2.2.2.2.2.2 hK2).2
      have hVNewLo : (96 / 100) * X - 11 / 1000000 ≤
          numerical32 (getB32 rec1.traces.vWv (u * 16 + k)) := by
        by_cases hBig : 1 / 1000000 ≤ numerical32 (getB32 s3.mem.traces.vWv (u * 16 + k))
        · have hD := hM.2.2.2.2.2.2.2.2.2 hBig; linarith only [hD, hVOld, hXNN]
        · push Not at hBig; linarith only [hVOld, hBig, hM.2.2.2.2.2.2.2.1, hXNN]
      have hR1Lo : (96 / 100) * X - 11 / 1000000 ≤ numerical32 rWv.1 := by
        by_cases hBig : 1 / 1000000 ≤ numerical32 (getB32 s3.mem.traces.vWv (u * 16 + k))
        · have hD := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1 hBig; linarith only [hD, hVOld, hXNN]
        · push Not at hBig; linarith only [hVOld, hBig, hSp.2.2.2.1, hXNN]
      have hEB := (h3.eWv_props u k hu hk).2.2.2.2 hK2
      have hGpB : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))| ≤
          (683 / 10000) * X + 2 / 1000000 := by
        rw [abs_mul, abs_mul, (hJP u hu).2.1]
        have hP1 := mul_le_mul hW1 hEB (abs_nonneg _)
          (by linarith only [abs_nonneg (percW0 seed a0 u)])
        have hG2 : g0Val u * (2 - g0Val u) ≤ 3 / 4 := by
          nlinarith only [sq_nonneg (g0Val u - 1 / 2), hG.1, hGU]
        have hG2C : g0Val u * (2 - g0Val u) * numerical32 cPos32 ≤ 6 / 10 := by
          nlinarith only [hG2, hG2NN, hC.1, hC.2]
        have hG2CNN : 0 ≤ g0Val u * (2 - g0Val u) * numerical32 cPos32 :=
          mul_nonneg hG2NN (by linarith only [hC.1])
        have hP2 : (|percW0 seed a0 u| + 1 / 100000) *
            (g0Val u * (2 - g0Val u) * numerical32 cPos32 + 1 / 10000) ≤ X + 16 / 1000000 := by
          have hId : |percW0 seed a0 u| * (g0Val u * (2 - g0Val u) * numerical32 cPos32) = X := by
            dsimp only [X]; ring
          nlinarith only [hId, hOC.1, hG2C, hG2CNN, abs_nonneg (percW0 seed a0 u)]
        have hP3 := mul_le_mul hTdAbs (hP1.trans hP2)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        rw [mul_assoc]; linarith only [hP3, hXNN]
      have hFrac : |numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))| / (numerical32 rWv.1 + 1 / 10000) ≤
          72 / 1000 := by
        rw [div_le_iff₀ hDenPos]; linarith only [hGpB, hR1Lo, hXNN]
      have h1 := abs_sub_abs_le_abs_sub (numerical32 rWv.2.1)
        ((1 / 20) * (numerical32 td * numerical32 (getB32 jp u) *
          numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))) / (numerical32 rWv.1 + 1 / 10000))
      have h2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hDenPos, mul_div_assoc] at h1
      exact ⟨by linarith only [hM.2.1, h1, h2, hFrac], hVNewLo⟩
    have hWvB : |numerical32 (getB32 rec1.params.wv (u * 16 + k))| ≤ 11 / 100 := by
      by_cases hK0 : percSlotKind u k = 0
      · rw [hM.2.2.2.2.2.1 hK0, b32_zero_num, abs_zero]; norm_num
      · by_cases hK1 : percSlotKind u k = 1
        · have h1 := abs_le.mp (hStepK1 hK1).1; have h2 := abs_le.mp hWV.2.1
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
        · have hK2 : percSlotKind u k = 2 := by
            by_cases ha : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                Acorn.Cslu.slotChannel 64 8 u k < 36
            · exact absurd ((percSlotKind_eq_1_iff u k).mpr ha) hK1
            · by_cases hb : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                  Acorn.Cslu.slotChannel 64 8 u k < 52
              · exact (percSlotKind_eq_2_iff u k).mpr hb
              · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨ha, hb⟩) hK0
          have h1 := abs_le.mp (hStepK2 hK2).1; have h2 := abs_le.mp hWV.2.1
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    refine ⟨hM.1, hWvB, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1,
      fun hK1 => ?_, fun hK2 => ?_⟩
    · have hS1' := hStepK1 hK1
      have hOld1 := hWV.2.2.2.2.2.1 hK1
      have hELe := ((h3.eWv_props u k hu hk).2.2.2.1 hK1).1
      set w0 := percW0 seed a0 u
      have hDir : -(1 / 1000) * |w0| - 2 / 100000 ≤
          rSign rPos * w0 * numerical32 (getB32 rec1.params.wv (u * 16 + k)) ∧
          (2 / 10000 ≤ |w0| * g0Val u →
            258 / 10000 * |w0| ≤
              rSign rPos * w0 * numerical32 (getB32 rec1.params.wv (u * 16 + k))) := by
        by_cases hENeg : numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k)) ≤ 0
        · by_cases hWBig : 2 / 10000 ≤ |w0|
          · have hProdNeg : w0 * numerical32 (getB32 jp u) ≤ 0 := by
              rw [(hJP u hu).2.1]
              have h1 := abs_le.mp hOC.2.2
              have hId : w0 * percW0 seed a1 u = -w0 ^ 2 + w0 * (w0 + percW0 seed a1 u) := by ring
              have h2 : w0 * (w0 + percW0 seed a1 u) ≤ |w0| * (1 / 100000) := by
                have hA := (abs_le.mp (le_rfl : |w0 * (w0 + percW0 seed a1 u)| ≤ _)).2
                rw [abs_mul] at hA
                have hM := mul_le_mul_of_nonneg_left hOC.2.2 (abs_nonneg w0)
                linarith only [hA, hM]
              have hSq : |w0| ^ 2 = w0 ^ 2 := sq_abs w0
              nlinarith only [hId, h2, hSq, hWBig]
            have hGpSign : 0 ≤ rSign rPos * w0 *
                (numerical32 td * numerical32 (getB32 jp u) *
                  numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))) := by
              have hId : rSign rPos * w0 * (numerical32 td * numerical32 (getB32 jp u) *
                  numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))) =
                  (rSign rPos * numerical32 td) *
                    (-(w0 * numerical32 (getB32 jp u))) *
                    (-numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))) := by ring
              rw [hId]
              exact mul_nonneg (mul_nonneg (by linarith only [hTdLo]) (by linarith only [hProdNeg]))
                (by linarith only [hENeg])
            have hDelta : -(41 / 100000) * |w0| ≤
                rSign rPos * w0 * (numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
                  numerical32 (getB32 s3.mem.params.wv (u * 16 + k))) := by
              by_cases hPos : 0 ≤ rSign rPos * w0
              · have hGp0 : 0 ≤ numerical32 td * numerical32 (getB32 jp u) *
                    numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k)) := by
                  rcases eq_or_lt_of_le hPos with h0 | hP
                  · rw [← h0, zero_mul] at hGpSign
                    have hW0Z : w0 = 0 := by
                      have := mul_eq_zero.mp h0.symm
                      rcases this with hR | hW
                      · exfalso; have := rSign_abs rPos; rw [hR, abs_zero] at this; norm_num at this
                      · exact hW
                    rw [hW0Z, abs_zero] at hWBig; norm_num at hWBig
                  · exact nonneg_of_mul_nonneg_right hGpSign hP
                have hRLo := hSp.2.2.2.2.2.2.2.2.2.1 hGp0
                have hAbsW : rSign rPos * w0 = |w0| := by
                  have h1 : |rSign rPos * w0| = |w0| := by rw [abs_mul, rSign_abs, one_mul]
                  rw [← h1, abs_of_nonneg hPos]
                rw [hAbsW]
                by_cases hR0 : 0 ≤ numerical32 rWv.2.1
                · have hMono := hM.2.2.2.1 hR0
                  nlinarith only [hMono, abs_nonneg w0]
                · push Not at hR0
                  have hRA : |numerical32 rWv.2.1| ≤ 4 / 10000 := by
                    rw [abs_of_neg hR0]; linarith only [hRLo]
                  have hM1 : |numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
                      numerical32 (getB32 s3.mem.params.wv (u * 16 + k))| ≤ 41 / 100000 :=
                    hM.2.1.trans (by
                      change |numerical32 rWv.2.1| + 1 / 100000 ≤ 41 / 100000
                      linarith only [hRA])
                  have hD := (abs_le.mp hM1).1
                  nlinarith only [hD, abs_nonneg w0]
              · push Not at hPos
                have hGp0 : numerical32 td * numerical32 (getB32 jp u) *
                    numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k)) ≤ 0 :=
                  nonpos_of_mul_nonneg_right hGpSign hPos
                have hRHi := hSp.2.2.2.2.2.2.2.2.2.2.1 hGp0
                have hAbsW : rSign rPos * w0 = -|w0| := by
                  have h1 : |rSign rPos * w0| = |w0| := by rw [abs_mul, rSign_abs, one_mul]
                  rw [← h1, abs_of_neg hPos]; ring
                rw [hAbsW]
                by_cases hR0 : numerical32 rWv.2.1 ≤ 0
                · have hMono := hM.2.2.2.2.1 hR0
                  nlinarith only [hMono, abs_nonneg w0]
                · push Not at hR0
                  have hRA : |numerical32 rWv.2.1| ≤ 4 / 10000 := by
                    rw [abs_of_pos hR0]; linarith only [hRHi]
                  have hM1 : |numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
                      numerical32 (getB32 s3.mem.params.wv (u * 16 + k))| ≤ 41 / 100000 :=
                    hM.2.1.trans (by
                      change |numerical32 rWv.2.1| + 1 / 100000 ≤ 41 / 100000
                      linarith only [hRA])
                  have hD := (abs_le.mp hM1).2
                  nlinarith only [hD, abs_nonneg w0]
            refine ⟨by linarith only [hDelta, hOld1.1, abs_nonneg w0], fun hBig => ?_⟩
            linarith only [hDelta, hOld1.2.1 hBig, abs_nonneg w0]
          · push Not at hWBig
            refine ⟨?_, fun hBig => by nlinarith only [hBig, hWBig, hGU, hG0NN]⟩
            have hA : |rSign rPos * w0 * (numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
                numerical32 (getB32 s3.mem.params.wv (u * 16 + k)))| ≤ 1 / 100000 := by
              rw [abs_mul, abs_mul, rSign_abs, one_mul]
              exact (mul_le_mul (le_of_lt hWBig) hS1'.1 (abs_nonneg _) (by norm_num)).trans
                (by norm_num)
            have hA' := (abs_le.mp hA).1
            linarith only [hA', hOld1.1, abs_nonneg w0]
        · push Not at hENeg
          have hGpTiny : |numerical32 td * numerical32 (getB32 jp u) *
              numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))| ≤ 4 / 10000000 := by
            rw [abs_mul, abs_mul, (hJP u hu).2.1, abs_of_pos hENeg]
            have h1 := mul_le_mul hTdAbs (percW0_abs_le seed a1 u hu) (abs_nonneg _) (by norm_num)
            have h2 := mul_le_mul h1 hELe (le_of_lt hENeg) (by norm_num)
            exact h2.trans (by norm_num)
          have hFrac : |numerical32 td * numerical32 (getB32 jp u) *
              numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))| /
              (numerical32 rWv.1 + 1 / 10000) ≤ 4 / 1000 := by
            rw [div_le_iff₀ hDenPos]; linarith only [hGpTiny, hSp.2.2.2.1]
          have hTinyStep : |numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
              numerical32 (getB32 s3.mem.params.wv (u * 16 + k))| ≤ 7 / 10000 := by
            have h1 := abs_sub_abs_le_abs_sub (numerical32 rWv.2.1)
              ((1 / 20) * (numerical32 td * numerical32 (getB32 jp u) *
                numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))) /
                (numerical32 rWv.1 + 1 / 10000))
            have h2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
              abs_of_pos hDenPos, mul_div_assoc] at h1
            linarith only [hM.2.1, h1, h2, hFrac]
          have hDelta : -(7 / 10000) * |w0| ≤
              rSign rPos * w0 * (numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
                numerical32 (getB32 s3.mem.params.wv (u * 16 + k))) := by
            have hA : |rSign rPos * w0 * (numerical32 (getB32 rec1.params.wv (u * 16 + k)) -
                numerical32 (getB32 s3.mem.params.wv (u * 16 + k)))| ≤ (7 / 10000) * |w0| := by
              rw [abs_mul, abs_mul, rSign_abs, one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right hTinyStep (abs_nonneg w0)
            linarith only [(abs_le.mp hA).1]
          refine ⟨by linarith only [hDelta, hOld1.1, abs_nonneg w0], fun hBig => ?_⟩
          linarith only [hDelta, hOld1.2.1 hBig, abs_nonneg w0]
      exact ⟨hDir.1, hDir.2, hS1'.2⟩
    · have hS2' := hStepK2 hK2
      have hOld2 := hWV.2.2.2.2.2.2 hK2
      refine ⟨?_, hS2'.2⟩
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 rec1.params.wv (u * 16 + k)))
        (numerical32 (getB32 s3.mem.params.wv (u * 16 + k)))
      have h2 : |numerical32 (getB32 rec1.params.wv (u * 16 + k))| ≤
          |numerical32 (getB32 s3.mem.params.wv (u * 16 + k))| + 41 / 10000 := by
        linarith only [h1, hS2'.1]
      have hNN : 0 ≤ |percW0 seed a0 u| * g0Val u := mul_nonneg (abs_nonneg _) hG0NN
      have hM' := mul_le_mul_of_nonneg_left h2 hNN
      linarith only [hM', hOld2.1, hNN]
  · intro u k1 k2 hu hk1 hk2 hOdd hK1 hK2
    have hM1 := hMatO u k1 hu hk1
    have hM2 := hMatO u k2 hu hk2
    have hEq1 := hM1.2.2.1 ((hJP u hu).2.2 hOdd)
    have hEq2 := hM2.2.2.1 ((hJP u hu).2.2 hOdd)
    have hWO := h3.wv_odd u k1 k2 hu hk1 hk2 hOdd hK1 hK2
    rw [hEq1, hEq2]
    exact ⟨hM1.1, hWO.2.1, hM2.1, hWO.2.2.2.1, hWO.2.2.2.2.1, hWO.2.2.2.2.2.1,
      hM1.2.2.2.2.2.2.1, hM1.2.2.2.2.2.2.2.1, hM1.2.2.2.2.2.2.2.2.1,
      hM2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2.1,
      hWO.2.2.2.2.2.2.2.2.2.2.2.2.1, hWO.2.2.2.2.2.2.2.2.2.2.2.2.2⟩


end AcornVerif.V2.CsluPerceivingSteps
