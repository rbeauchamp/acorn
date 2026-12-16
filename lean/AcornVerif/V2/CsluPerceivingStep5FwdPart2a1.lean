module

public import AcornVerif.V2.CsluPerceivingStep4Part1a1
public import AcornVerif.V2.CsluPerceivingDynPart2a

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

theorem perc_step5_rec_fwd_setup (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
    (∀ i, i < 16 → ∃ zv : Binary32, zv.Finite ∧
      |numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
        ∑ k ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + k)) *
          numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i k)))| ≤ 1 / 100000 ∧
      getB32 h5Arr i = Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i)
        (Acorn.Cslu.unitAct32 .gate (getB32 s5.mem.params.bg i))
        (Acorn.Cslu.unitAct32 .value zv)) ∧
    (∀ i k, numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i k)) =
      if percSlotKind i k = 1 then cSign cPos * numerical32 cPos32
      else if percSlotKind i k = 2 then numerical32 cPos32 else 0) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hI := cslu_init_perc_props seed
  have hInIdx : ∀ u k, u < 16 → k < 16 →
      getNat s5.mem.wiring.inIdx (u * 16 + k) =
        Acorn.Cslu.slotChannel 64 8 u k := fun u k hu hk => by
    rw [h5.mem_inIdx_eq]; exact hI.inIdx u k hu hk
  have hBgB : ∀ i, i < 16 → (getB32 s5.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s5.mem.params.bg i)| ≤ 8 := fun i hi => by
    refine ⟨(h5.bg_props i hi).1, ?_⟩
    have hInit : |numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ 6 := by
      have hIB := initBgForUnit_finite_bounds i hi
      rw [abs_le]; constructor <;> linarith only [hIB.2.1, hIB.2.2]
    have h1 := abs_le.mp (h5.bg_props i hi).2.1; have h2 := abs_le.mp hInit
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hBvB : ∀ i, i < 16 → (getB32 s5.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s5.mem.params.bv i)| ≤ 1 := fun i hi => by
    by_cases hEv : i % 2 = 0
    · exact ⟨(h5.bv_even i hi hEv).1, (h5.bv_even i hi hEv).2.1.trans (by norm_num)⟩
    · exact ⟨(h5.bv_odd i hi (by omega)).1, (h5.bv_odd i hi (by omega)).2.1.trans (by norm_num)⟩
  have hWvB : ∀ i k, i < 16 → k < 16 → (getB32 s5.mem.params.wv (i * 16 + k)).Finite ∧
      |numerical32 (getB32 s5.mem.params.wv (i * 16 + k))| ≤ 1 ∧
      (percSlotKind i k = 0 → getB32 s5.mem.params.wv (i * 16 + k) = .zero) := fun i k hi hk => by
    by_cases hEv : i % 2 = 0
    · exact ⟨(h5.wv_even i k hi hk hEv).1, (h5.wv_even i k hi hk hEv).2.1.trans (by norm_num),
        fun h0 => h5.wv_inactive i k hi hk h0⟩
    · by_cases h0 : percSlotKind i k = 0
      · exact ⟨by rw [h5.wv_inactive i k hi hk h0]; exact b32_zero_fin,
          by rw [h5.wv_inactive i k hi hk h0, b32_zero_num, abs_zero]; norm_num,
          fun _ => h5.wv_inactive i k hi hk h0⟩
      · obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists i hi (by omega)
        have hO := h5.wv_odd i k1 k2 hi hk1 hk2 (by omega) hK1 hK2; dsimp only at hO
        by_cases h1 : percSlotKind i k = 1
        · have hEq := percSlotKind_odd_unique i k k1 hi hk hk1 (by omega) h0 (h1.trans hK1.symm)
          refine ⟨by rw [hEq]; exact hO.1, by rw [hEq]; exact hO.2.1.trans (by norm_num),
            fun h => absurd h h0⟩
        · have h2 : percSlotKind i k = 2 := by
            by_cases hc : 32 ≤ Acorn.Cslu.slotChannel 64 8 i k ∧
                Acorn.Cslu.slotChannel 64 8 i k < 36
            · exact absurd ((percSlotKind_eq_1_iff i k).mpr hc) h1
            · by_cases hm : 48 ≤ Acorn.Cslu.slotChannel 64 8 i k ∧
                  Acorn.Cslu.slotChannel 64 8 i k < 52
              · exact (percSlotKind_eq_2_iff i k).mpr hm
              · exact absurd ((percSlotKind_eq_0_iff i k).mpr ⟨hc, hm⟩) h0
          have hEq := percSlotKind_odd_unique i k k2 hi hk hk2 (by omega) h0 (h2.trans hK2.symm)
          refine ⟨by rw [hEq]; exact hO.2.2.1,
            by rw [hEq]; exact hO.2.2.2.1.trans (by norm_num), fun h => absurd h h0⟩
  have hFwd := recForward_perc_t5 s5.mem obs5 cPos hObs5 hInIdx hBgB hBvB h5.wg_zero hWvB
  set h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
  have hObsSlot : ∀ i k, numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i k)) =
      if percSlotKind i k = 1 then cSign cPos * numerical32 cPos32
      else if percSlotKind i k = 2 then numerical32 cPos32 else 0 := fun i k => by
    by_cases h1 : percSlotKind i k = 1
    · rw [ite_eq_left h1, hObs5, ite_eq_left ((percSlotKind_eq_1_iff i k).mp h1)]
      cases cPos <;> simp [cSign, cPos32_num, cNeg32_num]
    · by_cases h2 : percSlotKind i k = 2
      · have hC2 := (percSlotKind_eq_2_iff i k).mp h2
        rw [ite_eq_right h1, ite_eq_left h2, hObs5, ite_eq_right (by omega), ite_eq_left hC2]
      · have h0 : percSlotKind i k = 0 := by
          unfold percSlotKind at h1 h2 ⊢; dsimp only at h1 h2 ⊢
          split_ifs at h1 h2 ⊢ <;> omega
        have hC0 := (percSlotKind_eq_0_iff i k).mp h0
        rw [ite_eq_right h1, ite_eq_right h2, hObs5, ite_eq_right hC0.1, ite_eq_right hC0.2,
          b32_zero_num]
  refine ⟨fun i hi => ?_, hObsSlot⟩
  obtain ⟨zv, hZvF, hZvE, _, _, hH5Eq⟩ := hFwd i hi
  exact ⟨zv, hZvF, hZvE, hH5Eq⟩

end AcornVerif.V2.CsluPerceivingStep5
